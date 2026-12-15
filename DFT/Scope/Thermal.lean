/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Representability
import QM.Finite.Ensemble.Response
import QM.Finite.DegenerateGroundEnergy

/-!
# Thermal representability in a finite complex scope

The internal Hamiltonian is fixed. The observables may fail to commute and
the real source parameters may be redundant.

## Main results

* `thermal_range` characterizes Gibbs expectations by the relative interior.
* `thermal_iff_full_rank` gives the equivalent full-rank witness criterion.
* `thermal_unique` recovers the Hamiltonian up to a scalar.
-/

namespace DFT.Scope

open Matrix QM.Finite Filter Topology Set
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d m : Type*} [Fintype d] [Nonempty d] [Fintype m] (S : Scope ℂ d m)

omit [Nonempty d] [Fintype m] in
/-- A positive definite witness puts the measured data in the relative interior. -/
theorem mem_intrinsicInterior_of_posDef [Finite m] {σ : Matrix d d ℂ} (hp : σ.PosDef)
    (hs : σ ∈ densMats) : S.dens σ ∈ intrinsicInterior ℝ S.Be := by
  let := Fintype.ofFinite m
  have hext : ∀ ρ' ∈ S.Be, ∃ ε > (0 : ℝ), S.dens σ + ε • (S.dens σ - ρ') ∈ S.Be := by
    rintro _ ⟨τ, hτ, rfl⟩
    let f := fun t : ℝ => σ + t • (σ - τ)
    have ht : Tendsto f (𝓝[>] 0) (𝓝 σ) := by
      have h : Continuous f := by unfold f; fun_prop
      simpa [f] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t).IsHermitian :=
      Eventually.of_forall fun t => hp.isHermitian.add
        ((hp.isHermitian.sub hτ.1.isHermitian).smul (by simp [IsSelfAdjoint] : IsSelfAdjoint t))
    have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hpos, hpd⟩ := (htpos.and (QM.Finite.eventually_posDef hp ht hh)).exists
    refine ⟨t, hpos, f t, ⟨hpd.posSemidef, ?_⟩, ?_⟩
    · simp [f, trace_add, trace_smul, trace_sub, hs.2, hτ.2]
    · have hd : S.dens (σ - τ) = S.dens σ - S.dens τ := by
        funext i
        simp [dens, trv, Matrix.sub_mul, trace_sub]
      rw [show f t = σ + t • (σ - τ) from rfl, S.dens_add, S.dens_smul, hd]
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior S.convex_Be
    (show S.Be.Nonempty from ⟨_, σ, hs, rfl⟩)
  obtain ⟨t, ht, hz⟩ := hext y (intrinsicInterior_subset hy)
  refine S.convex_Be.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy (subset_intrinsicClosure hz) ?_
  refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
  · field_simp
    ring
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

variable [DecidableEq d] {β : ℝ} {x : m → ℝ}

/-- The observable vector at inverse temperature β. -/
noncomputable def thermal (β : ℝ) (v : m → ℝ) := S.dens (gibbs (S.ham v) β)

lemma continuous_thermal (β : ℝ) : Continuous (S.thermal β) := by
  have hh : Continuous S.ham := by
    unfold ham pot
    fun_prop
  exact S.continuous_dens.comp (continuous_gibbs hh S.isHermitian_ham β)

private lemma maximize_free (hb : 0 < β) (hx : x ∈ intrinsicInterior ℝ S.Be) :
    ∃ v, ∀ w, freeEnergy (S.ham w) β - x ⬝ᵥ w ≤ freeEnergy (S.ham v) β - x ⬝ᵥ v := by
  let a := fun ρ : MState d => S.dens ρ.m - x
  let b := fun ρ : MState d => trv S.H0 ρ.m - β⁻¹ * Sᵥₙ ρ
  have ha : Continuous a :=
    (S.continuous_dens.comp MState.Continuous_Matrix).sub continuous_const
  have hc : Continuous b := ((continuous_trv _).comp MState.Continuous_Matrix).sub
    (continuous_const.mul Sᵥₙ_continuous)
  have hext : ∀ ρ ∈ (univ : Set (MState d)), ∃ t > (0 : ℝ), ∃ τ ∈ univ, a τ = -t • a ρ := by
    intro ρ _
    obtain ⟨t, ht, σ, hs, hd⟩ :=
      exists_add_smul_sub_mem_of_mem_intrinsicInterior hx
        (show S.dens ρ.m ∈ S.Be from
          ⟨ρ.m, ⟨HermitianMat.zero_le_iff.mp ρ.nonneg, ρ.tr'⟩, rfl⟩)
    let τ : MState d := {
      M := ⟨σ, hs.1.isHermitian.isSelfAdjoint⟩
      nonneg := HermitianMat.zero_le_iff.mpr hs.1
      tr := by
        refine (HermitianMat.trace_eq_re_trace (⟨σ, hs.1.isHermitian.isSelfAdjoint⟩ :
          HermitianMat d ℂ)).trans ?_
        change σ.trace.re = 1
        rw [hs.2, Complex.one_re] }
    refine ⟨t, ht, τ, mem_univ _, ?_⟩
    change S.dens σ - x = -t • (S.dens ρ.m - x)
    rw [hd]
    module
  obtain ⟨v, hv⟩ := isCompact_univ.exists_isMaxOn_sInf_affine
    ⟨gibbsState (S.isHermitian_ham 0) β, mem_univ _⟩ ha hc hext
  have he (u : m → ℝ) : sInf ((fun ρ => b ρ + a ρ ⬝ᵥ u) '' univ) =
      freeEnergy (S.ham u) β - x ⬝ᵥ u := by
    have eq (ρ : MState d) : b ρ + a ρ ⬝ᵥ u =
        trv (S.ham u) ρ.m - β⁻¹ * Sᵥₙ ρ - x ⬝ᵥ u := by
      unfold a b
      rw [S.trv_ham, sub_dotProduct]
      ring
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨gibbsState (S.isHermitian_ham u) β, mem_univ _, ?_⟩
      dsimp only
      rw [eq]
      exact congrArg (· - x ⬝ᵥ u) (freeEnergy_gibbsState (S.isHermitian_ham u) hb)
    · rintro _ ⟨ρ, _, rfl⟩
      dsimp only
      rw [eq]
      exact sub_le_sub_right (freeEnergy_le (S.isHermitian_ham u) hb ρ) _
  exact ⟨v, fun w => by rw [← he, ← he]; exact hv w⟩

omit [Nonempty d] in
private lemma work (β : ℝ) (v w : m → ℝ) :
    (gibbs (S.ham w) β * (S.ham v - S.ham w)).trace.re =
      S.thermal β w ⬝ᵥ (v - w) := by
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  change trv (S.ham v) _ - trv (S.ham w) _ = _
  rw [S.trv_ham, S.trv_ham, add_sub_add_left_eq_sub, dotProduct_sub]
  rfl

private lemma realizes (hb : 0 < β) (v : m → ℝ)
    (hv : ∀ w, freeEnergy (S.ham w) β - x ⬝ᵥ w ≤ freeEnergy (S.ham v) β - x ⬝ᵥ v) :
    S.thermal β v = x := by
  let u := S.thermal β v - x
  let w (t : ℝ) := v + t • u
  have hc : Continuous (fun t => (S.thermal β (w t) - x) ⬝ᵥ u) :=
    (((S.continuous_thermal β).comp
      (show Continuous w by unfold w; fun_prop)).sub continuous_const).dotProduct continuous_const
  have hn : (S.thermal β (w 0) - x) ⬝ᵥ u ≤ 0 := by
    apply le_of_tendsto (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hu := peierls_bogoliubov (S.isHermitian_ham v) (S.isHermitian_ham (w t)) hb
    rw [S.work] at hu
    have hle : (S.thermal β (w t) - x) ⬝ᵥ (w t - v) ≤ 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      rw [dotProduct_sub] at hu
      linarith [hv (w t)]
    rw [show w t - v = t • u by simp [w], dotProduct_smul, smul_eq_mul] at hle
    exact nonpos_of_mul_nonpos_right hle ht
  rw [show w 0 = v by simp [w]] at hn
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm hn
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))))

/-- With a fixed internal Hamiltonian the Gibbs family fills the relative interior. -/
theorem thermal_range (hb : 0 < β) :
    Set.range (S.thermal β) = intrinsicInterior ℝ S.Be := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hp := gibbs_posDef (S.isHermitian_ham v) β
    exact S.mem_intrinsicInterior_of_posDef hp
      ⟨hp.posSemidef, trace_gibbs (S.isHermitian_ham v) β⟩
  · intro hx
    obtain ⟨v, hv⟩ := S.maximize_free hb hx
    exact ⟨v, S.realizes hb v hv⟩

/-- Only the measured expectations need a full-rank representative. -/
theorem thermal_iff_full_rank (hb : 0 < β) :
    (∃ v, S.thermal β v = x) ↔
      ∃ σ ∈ densMats, σ.PosDef ∧ S.dens σ = x := by
  constructor
  · rintro ⟨v, rfl⟩
    have hp := gibbs_posDef (S.isHermitian_ham v) β
    exact ⟨_, ⟨hp.posSemidef, trace_gibbs (S.isHermitian_ham v) β⟩, hp, rfl⟩
  · rintro ⟨σ, hs, hp, rfl⟩
    change S.dens σ ∈ Set.range (S.thermal β)
    rw [S.thermal_range hb]
    exact S.mem_intrinsicInterior_of_posDef hp hs

/-- The measured expectations determine the Gibbs state even for redundant sources. -/
theorem gibbs_eq_of_thermal_eq (hb : 0 < β) {v w : m → ℝ}
    (h : S.thermal β v = S.thermal β w) :
    gibbs (S.ham v) β = gibbs (S.ham w) β := by
  apply gibbs_eq_of_response_eq (S.isHermitian_ham v) (S.isHermitian_ham w) hb
  rw [S.work]
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  change trv (S.ham v) _ - trv (S.ham w) _ = _
  rw [S.trv_ham, S.trv_ham, add_sub_add_left_eq_sub, dotProduct_sub, ← h]
  rfl

/-- At fixed temperature the only ambiguity in the Hamiltonian is its energy origin. -/
theorem thermal_unique (hb : 0 < β) {v w : m → ℝ}
    (h : S.thermal β v = S.thermal β w) :
    ∃ c : ℝ, S.ham v - S.ham w = (c : ℂ) • (1 : Matrix d d ℂ) := by
  exact scalar_of_gibbs_eq (S.isHermitian_ham v) (S.isHermitian_ham w) hb
    (S.gibbs_eq_of_thermal_eq hb h)

/-- A thermal target may have a different temperature and arbitrary interactions. -/
theorem thermal_of_gibbs (hb : 0 < β) {K : Matrix d d ℂ} (hK : K.IsHermitian) (b : ℝ) :
    ∃ v, S.thermal β v = S.dens (gibbs K b) := by
  have hp := gibbs_posDef hK b
  exact (S.thermal_iff_full_rank hb).mpr
    ⟨_, ⟨hp.posSemidef, trace_gibbs hK b⟩, hp, rfl⟩

/-- Without an internal term, all energy differences scale with temperature. -/
theorem thermal_scaling (h0 : S.H0 = 0) (hx : x ∈ intrinsicInterior ℝ S.Be) :
    ∃ v, ∀ β : ℝ, 0 < β →
      gibbs (S.ham (β⁻¹ • v)) β = gibbs (S.ham v) 1 ∧ S.thermal β (β⁻¹ • v) = x ∧
      ∀ w, S.thermal β w = x → ∃ c : ℝ,
        S.ham w - β⁻¹ • S.ham v = (c : ℂ) • (1 : Matrix d d ℂ) := by
  rw [← S.thermal_range zero_lt_one] at hx
  obtain ⟨v, rfl⟩ := hx
  refine ⟨v, fun β hb => ?_⟩
  have he : S.ham (β⁻¹ • v) = β⁻¹ • S.ham v := by
    simp [ham, h0, pot_smul]
  have hg : gibbs (S.ham (β⁻¹ • v)) β = gibbs (S.ham v) 1 := by
    have hh : boltzmann (S.ham (β⁻¹ • v)) β = boltzmann (S.ham v) 1 := by
      rw [boltzmann_eq_exp (S.isHermitian_ham _), boltzmann_eq_exp (S.isHermitian_ham _),
        he, ← Complex.coe_smul, smul_smul]
      push_cast
      rw [neg_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne')]
    rw [gibbs, gibbs, partitionFn, partitionFn, hh]
  have ht : S.thermal β (β⁻¹ • v) = S.thermal 1 v := congrArg S.dens hg
  refine ⟨hg, ht, fun w hw => ?_⟩
  rw [← he]
  exact S.thermal_unique hb (hw.trans ht.symm)

end DFT.Scope
