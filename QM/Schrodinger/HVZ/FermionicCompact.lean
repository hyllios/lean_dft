/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicEnergy

/-!
# Compactly supported fermionic approximate eigenvectors

## Main results

* `exists_compact_fermionic_approx_eigen` supplies compact normalized antisymmetric trials
  with arbitrarily small Hamiltonian defect at the fermionic ion energy.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology Metric
open scoped Laplacian

namespace QM.Schrodinger.HVZ

variable {N K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

/-- The molecular Hamiltonian maps the Schwartz space continuously to L². -/
theorem continuous_hamiltonian_schwartz (N : ℕ) :
    let Q := molecule N R Z
    Continuous (fun f ↦ Q.hamiltonianOperator (Q.schwartzDom _ (molecule_potential R Z N) f)) := by
  let Q := molecule N R Z
  let hQ := molecule_potential R Z N
  let T := molecularTerms R (fun (_ : Fin N) k ↦ -Z k) (fun _ _ ↦ (1 : ℝ))
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun g : 𝓢(Space (N * 3), ℂ) ↦ g - f) (𝓝 f) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 f)).sub (tendsto_const_nhds (x := f))
  have h₁ := ((schwartzIncl volume).continuous.tendsto _).comp h
  have h₂ := (((schwartzIncl volume).continuous.comp Q.kineticCLM.continuous).tendsto _).comp h
  apply squeeze_zero (g := fun g ↦ 3 / 2 * ‖schwartzIncl volume (Q.kineticCLM (g - f))‖ +
    sumKappa T Q ^ 2 / 2 * ‖schwartzIncl volume (g - f)‖) (fun _ ↦ norm_nonneg _)
  · intro g
    rw [← LinearPMap.map_sub, ← Q.schwartzDom_sub T hQ]
    exact Q.norm_hamiltonian_schwartz_le T hQ (g - f)
  · simpa using (h₂.norm.const_mul (3 / 2 : ℝ)).add (h₁.norm.const_mul (sumKappa T Q ^ 2 / 2))

/-- Compactly supported antisymmetric functions approximate an arbitrary fermionic graph pair. -/
theorem exists_compact_fermionic_graph_approx (u : (fermionicHamiltonian R Z N).domain)
    {δ : ℝ} (hδ : 0 < δ) :
    let Q := molecule N R Z
    ∃ f : 𝓢(Space (N * 3), ℂ), HasCompactSupport (⇑f) ∧
      schwartzIncl volume f ∈ fermionicSector N ∧ ‖schwartzIncl volume f - u.val.val‖ < δ ∧
      ‖Q.hamiltonianOperator (Q.schwartzDom _ (molecule_potential R Z N) f) -
        (fermionicHamiltonian R Z N u).val‖ < δ := by
  let Q := molecule N R Z
  let H (f : 𝓢(Space (N * 3), ℂ)) :=
    Q.hamiltonianOperator (Q.schwartzDom _ (molecule_potential R Z N) f)
  let pair (f : 𝓢(Space (N * 3), ℂ)) := (schwartzIncl volume f, H f)
  let target := (u.val.val, (fermionicHamiltonian R Z N u).val)
  have hc : Continuous pair := (schwartzIncl volume).continuous.prodMk
    (continuous_hamiltonian_schwartz R Z N)
  obtain ⟨g, hg, h1, h2⟩ := exists_fermionic_schwartz_graph_approx R Z u
  obtain ⟨j, hj⟩ := ((h1.prodMk_nhds h2).eventually (ball_mem_nhds target hδ)).exists
  have hfix : antisymmetricTrial (g j) = g j := by
    apply (injective_toLp 2 volume : Function.Injective (schwartzIncl (d := N * 3) volume))
    change schwartzIncl volume (antisymmetricTrial (g j)) = schwartzIncl volume (g j)
    rw [← antisymmetrize_schwartzIncl, antisymmetrize_eq_self (hg j)]
  obtain ⟨f, hf, he⟩ := (SchwartzMap.dense_hasCompactSupport (E := Space (N * 3)) (F := ℂ)
    ).exists_mem_open (isOpen_ball.preimage (hc.comp (continuous_antisymmetricTrial N)))
    ⟨g j, by change pair (antisymmetricTrial (g j)) ∈ ball target δ; rwa [hfix]⟩
  change dist (pair (antisymmetricTrial f)) target < δ at he
  rw [Prod.dist_eq, max_lt_iff] at he
  exact ⟨antisymmetricTrial f, hasCompactSupport_antisymmetricTrial hf,
    antisymmetrize_schwartzIncl f ▸ antisymmetrize_mem _,
    by simpa only [dist_eq_norm] using he.1, by simpa only [dist_eq_norm] using he.2⟩

/-- The fermionic ground energy admits compact normalized antisymmetric approximate eigenvectors
in the Schwartz core, with a bound on the physical differential expression. -/
theorem exists_compact_fermionic_approx_eigen (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : 𝓢(Space (n * 3), ℂ), HasCompactSupport (⇑f) ∧
      schwartzIncl volume f ∈ fermionicSector n ∧ (∫ x, ‖f x‖ ^ 2) = 1 ∧
      let d := fun x ↦ -(1 / 2 : ℂ) * (Δ (⇑f)) x + ((molecule n R Z).potential x : ℂ) * f x -
        (fermionicEnergy R Z n : ℂ) * f x
      Integrable (fun x ↦ ‖d x‖ ^ 2) ∧ (∫ x, ‖d x‖ ^ 2) ≤ δ ^ 2 := by
  let E := fermionicEnergy R Z n
  let Q := molecule n R Z
  let T := Q.hamiltonianOperator
  let hQ := molecule_potential R Z n
  let A := fermionicHamiltonian R Z n
  obtain ⟨u, hu, he⟩ := ForMathlib.exists_approx_eigen_bottom
    (isSelfAdjoint_fermionicHamiltonian R Z n)
    (fermionicEnergy_mul_le R Z) (fun ε hε ↦ by
      obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := exists_lt_of_csInf_lt (fermionicFormValues_nonempty R Z n)
        (lt_add_of_pos_right E hε)
      exact ⟨v, hv, h⟩)
  obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))).exists
  let η := min (1 / 2 : ℝ) (δ / (4 * (1 + |E|)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have heps : (1 + |E|) * η ≤ δ / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * (1 + |E|))).mp
      (show η ≤ δ / (4 * (1 + |E|)) from min_le_right _ _)
    linarith
  obtain ⟨g, hgc, hgf, h1, h2⟩ := exists_compact_fermionic_graph_approx R Z (u k) hη
  let v := schwartzIncl volume g
  let w := T (Q.schwartzDom _ hQ g)
  change ‖v - (u k).val.val‖ < η at h1
  change ‖w - (A (u k)).val‖ < η at h2
  have hn : ‖(u k).val.val‖ = 1 := hu k
  have hnorm : 1 / 2 ≤ ‖v‖ := by
    have h := norm_sub_norm_le (u k).val.val v
    rw [hn, norm_sub_rev] at h
    linarith [min_le_left (1 / 2 : ℝ) (δ / (4 * (1 + |E|)))]
  have hv : 0 < ‖v‖ := by linarith
  have hdef : ‖w - (E : ℂ) • v‖ ≤ δ / 2 := by
    have eq : w - (E : ℂ) • v = (w - (A (u k)).val) +
        ((A (u k)).val - (E : ℂ) • (u k).val.val) + (E : ℂ) • ((u k).val.val - v) := by
      rw [smul_sub]; abel
    rw [eq]
    apply (norm_add_le _ _).trans
    have h := norm_add_le (w - (A (u k)).val) ((A (u k)).val - (E : ℂ) • (u k).val.val)
    change ‖(A (u k)).val - (E : ℂ) • (u k).val.val‖ < δ / 4 at hk
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (u k).val.val]
    nlinarith [mul_le_mul_of_nonneg_left h1.le (abs_nonneg E)]
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  let f := c • g
  have hc : ‖c‖ = ‖v‖⁻¹ := by simp [c]
  have hvf : schwartzIncl volume f = c • v := map_smul _ _ _
  have hdom : Q.schwartzDom _ hQ f = c • Q.schwartzDom _ hQ g := Subtype.ext hvf
  let d := T (Q.schwartzDom _ hQ f) - (E : ℂ) • schwartzIncl volume f
  have hd : ‖d‖ ≤ δ := by
    change ‖T (Q.schwartzDom _ hQ f) - (E : ℂ) • schwartzIncl volume f‖ ≤ δ
    rw [hdom, LinearPMap.map_smul, hvf, smul_comm (E : ℂ) c, ← smul_sub, norm_smul, hc,
      inv_mul_le_iff₀ hv]
    exact hdef.trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hδ.le])
  have hae : (fun x ↦ -(1 / 2 : ℂ) * (Δ (⇑f)) x + (Q.potential x : ℂ) * f x -
      (E : ℂ) * f x) =ᵐ[volume]
      (d : Space (n * 3) → ℂ) := by
    filter_upwards [Lp.coeFn_sub (T (Q.schwartzDom _ hQ f)) ((E : ℂ) • schwartzIncl volume f),
      Lp.coeFn_smul (E : ℂ) (schwartzIncl volume f),
      Q.hamiltonian_schwartz_ae _ (molecule_m R Z n) hQ f,
      schwartzIncl_coe_ae f] with x h₁ h₂ h₃ h₄
    change _ = (T (Q.schwartzDom _ hQ f) - (E : ℂ) • schwartzIncl volume f : Q.HS) x
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp d).aestronglyMeasurable).mp (Lp.memLp d)
  refine ⟨f, hgc.comp_left (smul_zero c), hvf ▸ (fermionicSector n).smul_mem _ hgf, ?_, ?_, ?_⟩
  · rw [← norm_schwartzIncl_sq, hvf, norm_smul, hc, inv_mul_cancel₀ hv.ne', one_pow]
  · exact hi.congr (hae.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx.symm)
  · rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx),
      ← norm_sq_eq_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2

end QM.Schrodinger.HVZ
