/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.Generator
import QM.ManyBody.Pairing.Exchange

/-!
# Thermal generator on the one-particle space

## Main results

* `functional_calculus` recovers the generator in the natural basis.
* `soft_limit` makes the generator vanish on the defect in the cooling limit.
-/

namespace QM.ManyBody.Nambu
open Matrix QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

lemma diagonal_eq {G B : Mat} (hg : G.IsHermitian) (f : ℝ → ℝ)
    (hd : Diagonalizes B hg.eigenvectorUnitary (f ∘ hg.eigenvalues)) :
    B = cfc f G := by
  let V : Mat := hg.eigenvectorUnitary
  have hr : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hg.eigenvectorUnitary.property
  have he : B * V = V * diagonal (fun i => (f (hg.eigenvalues i) : ℂ)) := by
    ext k i
    rw [Matrix.mul_apply, hd, Matrix.mul_diagonal, mul_comm]
    rfl
  rw [hg.cfc_eq]
  change B = V * diagonal (fun i => (f (hg.eigenvalues i) : ℂ)) * Vᴴ
  rw [← he, Matrix.mul_assoc, hr, Matrix.mul_one]

variable {H : FockOp M} (hH : H.IsHermitian) (hq : QuadraticFermion H)
  {β : ℝ} (hb : 0 < β)

include hH hq hb in
theorem functional_calculus :
    generator H = cfc (level β) (generalizedRDM (gibbs H β)) := by
  let G := generalizedRDM (gibbs H β)
  have hc : Compatible G := compatible (trace_gibbs hH β)
  have hp : G.PosDef := strict_lower (gibbs_posDef hH β)
  let V : Mat := hp.isHermitian.eigenvectorUnitary
  have hu : V ∈ unitaryGroup (I) ℂ := hp.isHermitian.eigenvectorUnitary.property
  have hd := eigenbasis hp.isHermitian
  have he := inverse hu hc hd (occupations hp hc) hb
  obtain ⟨c, h⟩ := (thermal_unique (hermitian _ _ _) hH (quadratic _ _ _) hq hb he).2
  have hm := congrArg generator h
  rw [map_sub, map_smul, generator_one, smul_zero, sub_eq_zero] at hm
  rw [← hm]
  exact diagonal_eq hp.isHermitian _ (generator_basis
    (mode_commutator hu hc hd (occupations hp hc) β))

include hH hq hb in
lemma hermitian_commute :
    (generator H).IsHermitian ∧ Commute (generator H) (generalizedRDM (gibbs H β)) := by
  rw [functional_calculus hH hq hb]
  exact ⟨IsSelfAdjoint.isHermitian (cfc_predicate _ _), (Commute.refl _).cfc_real _⟩

private def soft (p : ℝ) :=
  p * ((1 - p) * Real.log (1 - p)) - (1 - p) * (p * Real.log p)

private lemma continuous_soft : Continuous soft := by
  have hc := Real.continuous_mul_log
  exact (continuous_id.mul (hc.comp (continuous_const.sub continuous_id))).sub
    ((continuous_const.sub continuous_id).mul hc)

include hH hq hb in
private lemma product :
    let G := generalizedRDM (gibbs H β)
    generator H * (G - G * G) = β⁻¹ • cfc soft G := by
  intro G
  have hp : G.PosDef := strict_lower (gibbs_posDef hH β)
  have hc : Compatible G := compatible (trace_gibbs hH β)
  have hf : (spectrum ℝ G).Finite := by
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hid : cfc (fun x : ℝ => x - x * x) G = G - G * G := by
    change cfc (fun x : ℝ => id x - id x * id x) G = _
    rw [cfc_sub, cfc_mul, cfc_id ℝ G hp.isHermitian.isSelfAdjoint]
  rw [functional_calculus hH hq hb, ← hid]
  rw [← cfc_mul (level β) (fun x : ℝ => x - x * x) G (hf.continuousOn _)
      (hf.continuousOn _),
    ← cfc_smul _ _ G continuous_soft.continuousOn]
  apply cfc_congr
  intro x hx
  rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨h0, h1⟩ := occupations hp hc i
  dsimp only
  rw [level, Real.log_div (sub_pos.mpr h1).ne' h0.ne', smul_eq_mul, soft]
  ring

/-- Uniform in the fitted fields, even when individual occupations approach the boundary. -/
theorem soft_limit {K : ℝ → FockOp M} (hh : ∀ β, (K β).IsHermitian)
    (hk : ∀ β, QuadraticFermion (K β)) :
    let G := fun β => generalizedRDM (gibbs (K β) β)
    Tendsto (fun β => generator (K β) * (G β - G β * G β)) atTop (𝓝 0) := by
  intro G
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_soft.continuousOn (s := Set.Icc 0 1))
  have hn := (norm_nonneg _).trans (hc 0 (Set.left_mem_Icc.mpr zero_le_one))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun β : ℝ => β⁻¹ * C) _ (by simpa using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const C)
  filter_upwards [eventually_gt_atTop 0] with β hb
  have hp : (G β).PosDef := strict_lower (gibbs_posDef (hh β) β)
  have he : Compatible (G β) := compatible (trace_gibbs (hh β) β)
  rw [product (hh β) (hk β) hb, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hb).le
  apply norm_cfc_le hn
  intro x hx
  change x ∈ spectrum ℝ (G β) at hx
  rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨h0, h1⟩ := occupations hp he i
  exact hc _ ⟨h0.le, h1.le⟩

end
end QM.ManyBody.Nambu
