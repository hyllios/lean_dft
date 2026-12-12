/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Sobolev.Translation
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import ForMathlib.Analysis.Sobolev.WeakRn
import ForMathlib.Analysis.BesselBootstrap
import ForMathlib.Analysis.SphericalAverage
import QM.Schrodinger.Molecular
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# Wilson's argument: the potential from a Coulombic density

For Coulomb systems the density determines the Hamiltonian constructively (E. B. Wilson, reported
by Handy). The number of electrons is `∫ ρ`, the nuclei sit at the points where `ρ` is not
differentiable, and each charge is read off from the slope of the cusp of the spherical average,
`Z = -ρ̄'(0⁺) / (2 ρ(R))`.

This file proves the argument for every density with these features (F4 Tier 1, blueprint chapter
`chap:wilson`). The one-electron spectral application is in `DFT.Continuum.Coulomb.OneElectron`.

## Main results

* `IsCoulombicDensity`: the hypotheses on `ρ` (blueprint `def:coulombic-density`).
* `singularSet`, `cuspCharge`, `wilsonPotential`: quantities defined from `ρ` alone
  (blueprint `def:wilson-potential`).
* `IsCoulombicDensity.singularSet_eq`, `IsCoulombicDensity.cuspCharge_eq`,
  `IsCoulombicDensity.wilsonPotential_eq`, `IsCoulombicDensity.unique`,
  `IsCoulombicDensity.molecularPotential_eq`, `IsCoulombicDensity.nuclearRepulsion_eq`:
  **Wilson's argument** (blueprint `thm:wilson`).
* `exists_pos_representative_of_weak_coulomb`: pointwise positivity for a normalized,
  nonnegative one-electron weak solution at negative energy.
* `modulus_minimizes_coulomb`: taking the modulus preserves a one-electron form minimum
  expressed using distributional derivatives in L².
* `density_pos_of_weak_modulus`: a continuous orbital has strictly positive density
  everywhere if its modulus solves the weak equation at negative energy.
* `isCoulombicDensity_hydrogen`, `wilsonPotential_hydrogen`: the hypotheses are not vacuous
  (blueprint `thm:wilson-hydrogen`).
-/

open QM.Schrodinger QM.Schrodinger.Kato

namespace DFT.Continuum.Coulomb

open MeasureTheory Set Filter Topology ForMathlib

/-- Three-dimensional space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- **Coulombic density** (blueprint `def:coulombic-density`). `ρ` is a Coulombic density for
`N` electrons and nuclei at the distinct points `R k` with charges `Z k > 0` if `ρ ≥ 0`,
`∫ ρ = N`, `ρ` is differentiable away from the nuclei, `ρ(R k) > 0`, and the spherical average
of `ρ` about `R k` has right derivative `-2 Z_k ρ(R_k)` at `0` (the density cusp). -/
structure IsCoulombicDensity (ρ : R3 → ℝ) (N : ℕ) {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ) :
    Prop where
  injective : Function.Injective R
  charge_pos : ∀ k, 0 < Z k
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  integral_eq : ∫ x, ρ x = N
  differentiableAt : ∀ x, x ∉ range R → DifferentiableAt ℝ ρ x
  pos : ∀ k, 0 < ρ (R k)
  cusp : ∀ k, HasDerivWithinAt (sphericalAvg ρ (R k)) (-2 * Z k * ρ (R k)) (Ici 0) 0

/-- The set of points where `ρ` is not differentiable. -/
def singularSet (ρ : R3 → ℝ) : Set R3 := {x | ¬ DifferentiableAt ℝ ρ x}

/-- The charge read off from the cusp at `y`: `-ρ̄_y'(0⁺) / (2 ρ(y))`. When the right derivative
does not exist, `derivWithin` is `0`, and so is the charge. -/
noncomputable def cuspCharge (ρ : R3 → ℝ) (y : R3) : ℝ :=
  -derivWithin (sphericalAvg ρ y) (Ici 0) 0 / (2 * ρ y)

/-- **Wilson potential**: `v[ρ](x) = -Σ_{y ∈ S(ρ)} Z_ρ(y) / |x - y|`, a sum over the singular set
(a `finsum`, so `0` when that set is infinite). -/
noncomputable def wilsonPotential (ρ : R3 → ℝ) (x : R3) : ℝ :=
  -∑ᶠ y ∈ singularSet ρ, cuspCharge ρ y / ‖x - y‖

namespace IsCoulombicDensity

variable {ρ : R3 → ℝ} {N K : ℕ} {R : Fin K → R3} {Z : Fin K → ℝ}

lemma uniqueDiffWithinAt_Ici : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
  uniqueDiffOn_Ici 0 0 (by simp)

/-- `ρ` is continuous on a punctured neighbourhood of each nucleus. -/
lemma eventually_continuousAt (hρ : IsCoulombicDensity ρ N R Z) (k : Fin K) :
    ∀ᶠ x in 𝓝[≠] R k, ContinuousAt ρ x := by
  have hfin : (range R \ {R k}).Finite := (finite_range R).sdiff
  have hnot : R k ∉ range R \ {R k} := fun h => h.2 rfl
  have hev : ∀ᶠ x in 𝓝 (R k), x ∉ range R \ {R k} :=
    hfin.isClosed.isOpen_compl.mem_nhds hnot
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx hne
  exact (hρ.differentiableAt x fun hr => hx ⟨hr, hne⟩).continuousAt

/-- **Wilson (1)**: `N = ∫ ρ`. -/
lemma natCast_eq_integral (hρ : IsCoulombicDensity ρ N R Z) : (N : ℝ) = ∫ x, ρ x :=
  hρ.integral_eq.symm

/-- **Wilson (2)**: the singular set of `ρ` is the set of nuclei. -/
theorem singularSet_eq (hρ : IsCoulombicDensity ρ N R Z) : singularSet ρ = range R := by
  ext x
  constructor
  · intro hx
    by_contra h
    exact hx (hρ.differentiableAt x h)
  · rintro ⟨k, rfl⟩ hdiff
    have h0 := hasDerivWithinAt_sphericalAvg_zero hdiff (hρ.eventually_continuousAt k)
    have := uniqueDiffWithinAt_Ici.eq_deriv _ h0 (hρ.cusp k)
    have : 0 < 2 * Z k * ρ (R k) := by
      have := hρ.charge_pos k; have := hρ.pos k; positivity
    linarith

/-- **Wilson (3)**: the cusp charge at a nucleus is its charge. -/
theorem cuspCharge_eq (hρ : IsCoulombicDensity ρ N R Z) (k : Fin K) :
    cuspCharge ρ (R k) = Z k := by
  rw [cuspCharge, (hρ.cusp k).derivWithin uniqueDiffWithinAt_Ici]
  have := (hρ.pos k).ne'
  field_simp

/-- **Wilson (4)**: the Wilson potential is the nuclear potential `-Σ_k Z_k / |x - R_k|`. -/
theorem wilsonPotential_eq (hρ : IsCoulombicDensity ρ N R Z) (x : R3) :
    wilsonPotential ρ x = -∑ k, Z k / ‖x - R k‖ := by
  rw [wilsonPotential, hρ.singularSet_eq, finsum_mem_range hρ.injective,
    finsum_eq_sum_of_fintype]
  simp only [hρ.cuspCharge_eq]

/-- **Wilson, uniqueness**: if `ρ` is a Coulombic density for `(N, R, Z)` and for `(N', R', Z')`,
then `N = N'` and the nuclei and charges agree up to relabelling. -/
theorem unique (hρ : IsCoulombicDensity ρ N R Z) {N' K' : ℕ} {R' : Fin K' → R3}
    {Z' : Fin K' → ℝ} (hρ' : IsCoulombicDensity ρ N' R' Z') :
    N = N' ∧ ∃ σ : Fin K ≃ Fin K', ∀ k, R' (σ k) = R k ∧ Z' (σ k) = Z k := by
  refine ⟨by exact_mod_cast hρ.natCast_eq_integral.trans hρ'.natCast_eq_integral.symm, ?_⟩
  have hrange : range R = range R' := hρ.singularSet_eq.symm.trans hρ'.singularSet_eq
  let σ : Fin K ≃ Fin K' :=
    (Equiv.ofInjective R hρ.injective).trans
      ((Equiv.subtypeEquivRight fun x => by rw [hrange]).trans
        (Equiv.ofInjective R' hρ'.injective).symm)
  have hσ : ∀ k, R' (σ k) = R k := fun k => by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm hρ'.injective]
    simp
  refine ⟨σ, fun k => ⟨hσ k, ?_⟩⟩
  rw [← hρ'.cuspCharge_eq, hσ k, hρ.cuspCharge_eq]

open QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger QM.Schrodinger.Kato in
/-- **Wilson, the Hamiltonian**: the potential of the `N`-electron molecular Hamiltonian
(`c_{ik} = -Z_k`, `c_{ij} = 1`) is `Σ_i v[ρ](x_i) + Σ_{i<j} |x_i - x_j|⁻¹`, so it is determined
by `ρ`. -/
theorem molecularPotential_eq (hρ : IsCoulombicDensity ρ N R Z) (x : Space (N * 3)) :
    molecularPotential R (fun _ k => -Z k) (fun _ _ => 1) x =
      (∑ i, wilsonPotential ρ (QM.Schrodinger.pos i x)) +
        ∑ p : {p : Fin N × Fin N // p.1 < p.2},
          1 / ‖QM.Schrodinger.pos p.1.1 x -
            QM.Schrodinger.pos p.1.2 x‖ := by
  simp only [molecularPotential, hρ.wilsonPotential_eq, neg_div, Finset.sum_neg_distrib]

/-- **Wilson, the nuclear repulsion**: `Σ_{k<l} Z_k Z_l / |R_k - R_l|` is determined by `ρ`. If
`ρ` is Coulombic for `(N, R, Z)` and `(N', R', Z')`, the two repulsions agree. -/
theorem nuclearRepulsion_eq (hρ : IsCoulombicDensity ρ N R Z) {N' K' : ℕ} {R' : Fin K' → R3}
    {Z' : Fin K' → ℝ} (hρ' : IsCoulombicDensity ρ N' R' Z') :
    (∑ k, ∑ l, if k < l then Z k * Z l / ‖R k - R l‖ else 0) =
      ∑ k, ∑ l, if k < l then Z' k * Z' l / ‖R' k - R' l‖ else 0 := by
  -- `k < l` is not preserved by the relabelling, so use the symmetric double sum.
  have hsym : ∀ {K} (R : Fin K → R3) (Z : Fin K → ℝ),
      (∑ k, ∑ l, if k < l then Z k * Z l / ‖R k - R l‖ else 0) =
        (∑ k, ∑ l, if k ≠ l then Z k * Z l / ‖R k - R l‖ else 0) / 2 := by
    intro K R Z
    have hsplit : ∀ k l : Fin K, (if k ≠ l then Z k * Z l / ‖R k - R l‖ else 0) =
        (if k < l then Z k * Z l / ‖R k - R l‖ else 0) +
          (if l < k then Z l * Z k / ‖R l - R k‖ else 0) := by
      intro k l
      rcases lt_trichotomy k l with h | rfl | h
      · rw [ite_eq_left h.ne, ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
      · simp
      · rw [ite_eq_left h.ne', ite_eq_right (lt_asymm h), ite_eq_left h, zero_add, mul_comm (Z l),
          norm_sub_rev]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l => if l < k then Z l * Z k / ‖R l - R k‖ else 0)]
    ring
  obtain ⟨-, σ, hσ⟩ := hρ.unique hρ'
  rw [hsym, hsym]
  congr 1
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [(hσ k).1, (hσ k).2, (hσ l).1, (hσ l).2, σ.injective.ne_iff]

end IsCoulombicDensity

open QM.Schrodinger.Kato in
/-- **The hypotheses are not vacuous** (blueprint `thm:wilson-hydrogen`): the hydrogen-like density
`(Z³/π) e^{-2Z|x - R|}` is a Coulombic density for one electron and one nucleus of charge `Z`. -/
theorem isCoulombicDensity_hydrogen {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    IsCoulombicDensity (hydrogenDensity Z R) 1 (fun _ : Fin 1 => R) (fun _ => Z) where
  injective := Function.injective_of_subsingleton _
  charge_pos _ := hZ
  nonneg x := (hydrogenDensity_pos hZ R x).le
  integrable := integrable_hydrogenDensity hZ R
  integral_eq := by rw [integral_hydrogenDensity hZ R]; simp
  differentiableAt x hx := differentiableAt_hydrogenDensity Z R fun h => hx ⟨0, h.symm⟩
  pos _ := hydrogenDensity_pos hZ R R
  cusp _ := hasDerivWithinAt_sphericalAvg_hydrogenDensity Z R

open QM.Schrodinger.Kato in
/-- Wilson's construction recovers the hydrogen-like potential `-Z / |x - R|`. -/
theorem wilsonPotential_hydrogen {Z : ℝ} (hZ : 0 < Z) (R x : R3) :
    wilsonPotential (hydrogenDensity Z R) x = -Z / ‖x - R‖ := by
  rw [(isCoulombicDensity_hydrogen hZ R).wilsonPotential_eq]
  simp [neg_div]

open scoped Convolution ComplexConjugate SchwartzMap

/-- A normalized nonnegative weak Coulomb orbital of negative energy admits a
continuous representative strictly positive everywhere, including at the nuclei. -/
theorem exists_pos_representative_of_weak_coulomb {K : ℕ} [NeZero K]
    (R : Fin K → R3) {Z : Fin K → ℝ} (hZ : ∀ k, 0 < Z k)
    {lam : ℝ} (hlam : 0 < lam) {u : R3 → ℝ} (hu : MemLp u 2)
    (hu_pos : 0 ≤ᵐ[volume] u) (hnorm : ∫ y, u y ^ 2 = 1)
    (hf : MemLp (fun y => (∑ k, Z k / ‖y - R k‖) * u y) 2)
    (hweak : ∀ η : 𝓢(R3, ℂ), ∫ y, conj (besselOp lam η y) * (u y : ℂ) =
      ∫ y, conj (η y) * (((∑ k, Z k / ‖y - R k‖) * u y : ℝ) : ℂ)) :
    ∃ v : R3 → ℝ, Continuous v ∧ u =ᵐ[volume] v ∧ ∀ x, 0 < v x := by
  let W := fun y : R3 => ∑ k, Z k / ‖y - R k‖
  let f := fun y => W y * u y
  have hd : 3 ≤ Module.finrank ℝ R3 := by simp [R3]
  have hg := memLp_besselKernel (E := R3) hlam hd (q := 2) (by norm_num)
    (by norm_num [dimR, R3])
  refine ⟨_, continuous_convolution_of_holderConjugate (ContinuousLinearMap.lsmul ℝ ℝ) Real.HolderConjugate.two_two
    (by simpa using (show MemLp f 2 from hf)) hg,
    ae_eq_conv_besselKernel_of_weak (f := f) hlam hu hf hweak, ?_⟩
  intro x
  have hw : ∀ᵐ y ∂volume, 0 < W y := by
    filter_upwards [Measure.ae_ne volume (R 0)] with y hy
    exact Finset.sum_pos' (fun k _ => div_nonneg (hZ k).le (norm_nonneg _))
      ⟨0, Finset.mem_univ _, div_pos (hZ _) (norm_pos_iff.mpr (sub_ne_zero.mpr hy))⟩
  have hk : ∀ᵐ y ∂volume, 0 < besselKernel lam (x - y) := by
    filter_upwards [Measure.ae_ne volume x] with y hy
    exact besselKernel_pos hlam hd (sub_ne_zero.mpr hy.symm)
  change 0 < ∫ y, f y * besselKernel lam (x - y)
  have hn : 0 ≤ᵐ[volume] fun y => f y * besselKernel lam (x - y) := by
    filter_upwards [hw, hu_pos, hk] with y hW hy hK using mul_nonneg (mul_nonneg hW.le hy) hK.le
  have hg2 : MemLp (besselKernel (E := R3) lam) 2 := by simpa using hg
  have hi := hf.integrable_mul (hg2.comp_measurePreserving (volume.measurePreserving_sub_left x))
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq.symm
  have hu0 : (fun y => u y ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hw, hk, hz] with y hW hK hy
    change W y * u y * besselKernel lam (x - y) = 0 at hy
    rw [(mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hK.ne')).resolve_left hW.ne']
    simp
  rw [integral_congr_ae hu0] at hnorm
  simp at hnorm

/-- For the one-electron variational problem in weak-gradient coordinates, taking
the pointwise modulus preserves a minimizing orbital's full Coulomb energy. -/
theorem modulus_minimizes_coulomb {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)
    (ψ : Lp ℂ 2 (volume : Measure R3)) (D : Fin 3 → Lp ℂ 2 (volume : Measure R3))
    (hD : ∀ i, HasL2DirectionalDerivative (EuclideanSpace.single i (1 : ℝ)) ψ (D i))
    (hn : ∫ x, ‖ψ x‖ ^ 2 = 1) (E : ℝ)
    (he : (1 / 2 : ℝ) * ∑ i, ‖D i‖ ^ 2 -
      (∫ x, (∑ k, Z k / ‖x - R k‖) * ‖ψ x‖ ^ 2) = E)
    (hmin : ∀ (v : Lp ℂ 2 (volume : Measure R3)) (G : Fin 3 → Lp ℂ 2 (volume : Measure R3)),
      (∀ i, HasL2DirectionalDerivative (EuclideanSpace.single i (1 : ℝ)) v (G i)) →
      (∫ x, ‖v x‖ ^ 2) = 1 → E ≤ (1 / 2 : ℝ) * ∑ i, ‖G i‖ ^ 2 -
        (∫ x, (∑ k, Z k / ‖x - R k‖) * ‖v x‖ ^ 2)) :
    ∃ (v : Lp ℂ 2 (volume : Measure R3)) (G : Fin 3 → Lp ℂ 2 (volume : Measure R3)),
      (∀ᵐ x ∂volume, v x = (‖ψ x‖ : ℂ)) ∧
      (∀ i, HasL2DirectionalDerivative (EuclideanSpace.single i (1 : ℝ)) v (G i)) ∧
      (∫ x, ‖v x‖ ^ 2) = 1 ∧
      (1 / 2 : ℝ) * ∑ i, ‖G i‖ ^ 2 - (∫ x, (∑ k, Z k / ‖x - R k‖) * ‖v x‖ ^ 2) = E := by
  let m := fun z : ℂ => (‖z‖ : ℂ)
  have hm : LipschitzWith 1 m := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simpa [m, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using abs_norm_sub_norm_le a b
  have hm0 : m 0 = 0 := by simp [m]
  let v := hm.compLp hm0 ψ
  have hv := hm.coeFn_compLp hm0 ψ
  have move (a : R3) : Lp.translateL2 v a = hm.compLp hm0 (Lp.translateL2 ψ a) := by
    apply Lp.ext
    have ha := measurePreserving_add_right volume a
    filter_upwards [Lp.coeFn_compMeasurePreserving v ha, ha.quasiMeasurePreserving.ae hv,
      hm.coeFn_compLp hm0 (Lp.translateL2 ψ a), Lp.coeFn_compMeasurePreserving ψ ha]
      with x hx h1 h2 h3
    exact hx.trans (h1.trans ((congrArg m h3.symm).trans h2.symm))
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have bounds (i : Fin 3) (t : ℝ) :
      ‖Lp.translateL2 v (t • EuclideanSpace.single i (1 : ℝ)) - v‖ ≤ |t| * ‖D i‖ := by
    rw [move]
    refine le_trans ?_ ((hD i).norm_translate_sub_le t)
    simpa [v] using hm.norm_compLp_sub_le hm0 (Lp.translateL2 ψ (t • EuclideanSpace.single i (1 : ℝ))) ψ
  choose G hG hle using fun i => exists_hasL2DirectionalDerivative_of_translate_le v
    (EuclideanSpace.single i (1 : ℝ)) ‖D i‖ (bounds i)
  have hdens : ∀ᵐ x ∂volume, ‖v x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
    filter_upwards [hv] with x hx
    change v x = (‖ψ x‖ : ℂ) at hx
    simp [hx]
  have hvn := (integral_congr_ae hdens).trans hn
  refine ⟨v, G, hv, hG, hvn, le_antisymm ?_ (hmin v G hG hvn)⟩
  rw [← he, integral_congr_ae (hdens.mono fun x hx => congrArg
    (fun s : ℝ => (∑ k, Z k / ‖x - R k‖) * s) hx)]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hle i) 2) (by norm_num)) _

/-- For a continuous L² orbital the Coulomb source is in L². Local boundedness
controls each nucleus; outside its unit ball the inverse distance is at most one. -/
theorem memLp_coulomb_source_of_continuous {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)
    {u : R3 → ℝ} (hc : Continuous u) (hu : MemLp u 2) :
    MemLp (fun x => (∑ k, Z k / ‖x - R k‖) * u x) 2 := by
  have kernel : MemLp (fun x : R3 => Real.exp (-‖x‖) / ‖x‖) 2 := by
    exact memLp_of_le_radial (E := R3) (by fun_prop) (C := 1) (c := 1) (a := -1) (q := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [dimR, R3])
      (fun x _ => by simp [div_eq_mul_inv, mul_comm, Real.rpow_neg_one])
  have single (r : R3) : MemLp (fun x => u x / ‖x - r‖) 2 := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall r 1).exists_bound_of_continuousOn hc.continuousOn
    have hC0 := (norm_nonneg _).trans (hC r (Metric.mem_closedBall_self zero_le_one))
    let g := fun x : R3 => Real.exp (-‖x - r‖) / ‖x - r‖
    have hg : MemLp g 2 := by
      simpa [g, sub_eq_add_neg, Function.comp_def] using
        kernel.comp_measurePreserving (measurePreserving_add_right volume (-r))
    apply (hu.norm.add (hg.const_mul (C * Real.exp 1))).mono' (Measurable.aestronglyMeasurable (hc.measurable.div (by fun_prop)))
    filter_upwards with x
    change ‖u x / ‖x - r‖‖ ≤ ‖u x‖ + C * Real.exp 1 * g x
    rw [norm_div, norm_norm]
    have hg0 : 0 ≤ g x := div_nonneg (Real.exp_pos _).le (norm_nonneg _)
    by_cases h : ‖x - r‖ ≤ 1
    · have h1 : 1 ≤ Real.exp 1 * Real.exp (-‖x - r‖) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      have hb := (hC x (by simpa [Metric.mem_closedBall, dist_eq_norm] using h)).trans
        (le_mul_of_one_le_right hC0 h1)
      exact le_add_of_nonneg_of_le (norm_nonneg _) (by
        simpa [g, mul_div_assoc, mul_assoc] using div_le_div_of_nonneg_right hb (norm_nonneg (x - r)))
    · exact (div_le_self (norm_nonneg _) (le_of_not_ge h)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC0 (Real.exp_pos _).le) hg0))
  simpa only [Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc] using
    memLp_finsetSum (f := fun k x => Z k * (u x / ‖x - R k‖)) Finset.univ
      (fun k _ => (single (R k)).const_mul (Z k))

/-- If the modulus of a continuous orbital solves the weak equation at negative
energy, the orbital's own density is positive at every point. -/
theorem density_pos_of_weak_modulus {K : ℕ} [NeZero K] (R : Fin K → R3)
    {Z : Fin K → ℝ} (hZ : ∀ k, 0 < Z k) {lam : ℝ} (hlam : 0 < lam)
    {ψ : R3 → ℂ} (hc : Continuous ψ) (hψ : MemLp ψ 2) (hn : ∫ x, ‖ψ x‖ ^ 2 = 1)
    (hweak : ∀ η : 𝓢(R3, ℂ), ∫ x, conj (besselOp lam η x) * (‖ψ x‖ : ℂ) =
      ∫ x, conj (η x) * (((∑ k, Z k / ‖x - R k‖) * ‖ψ x‖ : ℝ) : ℂ)) :
    ∀ x, 0 < ‖ψ x‖ ^ 2 := by
  obtain ⟨v, hv, hae, hp⟩ := exists_pos_representative_of_weak_coulomb R hZ hlam hψ.norm
    (.of_forall fun x => norm_nonneg (ψ x)) hn (memLp_coulomb_source_of_continuous R Z hc.norm hψ.norm) hweak
  have he := Measure.eq_of_ae_eq hae hc.norm hv
  intro x
  exact pow_pos ((congrFun he x).symm ▸ hp x) 2

end DFT.Continuum.Coulomb
