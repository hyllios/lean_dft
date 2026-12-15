/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Screening
import QM.Dispersion.CoulombShell

/-!
# Shell averages of Coulomb fields

Inside a unit sphere the shell theorem follows from its exterior
version by interchanging the two lengths in the cosine law.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

open ForMathlib

variable {ρ σ : X → ℝ} {x : X} {r : ℝ} {K : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}

/-- Unit directions in physical space. -/
abbrev Dir := sphere (0 : X) 1

theorem unit_norm (ω : Dir) : ‖(ω : X)‖ = 1 := by simp

theorem exterior (hr : 0 < r) (hx : r < ‖x‖) : sphericalAvg point x r = point x :=
  QM.Dispersion.exterior_coulomb_shell (by simp) x hr.le hx

theorem interior (hx : 0 < ‖x‖) (hr : ‖x‖ < r) : sphericalAvg point x r = r⁻¹ := by
  let z := (r / ‖x‖) • x
  have hp := hx.trans hr
  have hz : ‖z‖ = r := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']
  have he (ω : Dir) : point (x + r • (ω : X)) = point (z + ‖x‖ • (ω : X)) := by
    unfold point
    apply congrArg Inv.inv
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, norm_add_sq_real, hz, real_inner_smul_right,
      real_inner_smul_right, norm_smul, norm_smul, unit_norm,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hx.le]
    unfold z
    rw [real_inner_smul_left]
    field_simp
    ring
  calc
    _ = sphericalAvg point z ‖x‖ := integral_congr_ae (.of_forall he)
    _ = point z := exterior hx (hr.trans_eq hz.symm)
    _ = _ := congrArg Inv.inv hz

private theorem field_repr (ρ : X → ℝ) (x : X) :
    field ρ x = ∫ y, point (x - y) * ρ y := by
  unfold field point
  exact integral_congr_ae (.of_forall fun y => by simp only [norm_sub_rev x])

private theorem field_fubini (h : Trial ρ) (x : X) (r : ℝ) :
    Integrable (fun p : Dir × X => point (x + r • (p.1 : X) - p.2) * ρ p.2)
      ((sphereMeasure X).prod volume) := by
  have hm := h.meas
  apply (integrable_prod_iff (by unfold point; fun_prop)).mpr
  constructor
  · refine .of_forall fun ω => ?_
    dsimp only [point]
    simp_rw [norm_sub_rev (x + r • (ω : X))]
    exact (unit_charge _).attraction h
  · have hn (ω : Dir) (y : X) : 0 ≤ point (x + r • (ω : X) - y) * ρ y :=
      mul_nonneg (by unfold point; positivity) (h.nn y)
    simp_rw [fun ω y => Real.norm_of_nonneg (hn ω y), ← field_repr]
    obtain ⟨C, hC⟩ := h.field_bdd
    have hc := h.field_cont
    exact (integrable_const C).mono_nonneg (by fun_prop)
      (.of_forall fun ω => h.field_nn _) (.of_forall fun ω => hC _)

theorem field_shell (h : Trial ρ) (x : X) (r : ℝ) :
    Integrable (fun y => (point (x - y) - sphericalAvg point (x - y) r) * ρ y) ∧
    field ρ x - sphericalAvg (field ρ) x r =
      ∫ y, (point (x - y) - sphericalAvg point (x - y) r) * ρ y := by
  let f (ω : Dir) (y : X) := point (x + r • (ω : X) - y) * ρ y
  have hf : Integrable (Function.uncurry f) ((sphereMeasure X).prod volume) :=
    field_fubini h x r
  have he (y : X) : (∫ ω, f ω y ∂sphereMeasure X) = sphericalAvg point (x - y) r * ρ y := by
    unfold f
    rw [integral_mul_const]
    simp only [sphericalAvg, add_sub_right_comm x _ y]
  have hi : Integrable fun y => sphericalAvg point (x - y) r * ρ y :=
    hf.integral_prod_right.congr (.of_forall he)
  have hj : Integrable fun y => point (x - y) * ρ y := by
    simp only [point, norm_sub_rev x]
    exact (unit_charge x).attraction h
  have hh : sphericalAvg (field ρ) x r = ∫ y, sphericalAvg point (x - y) r * ρ y := by
    calc
      _ = ∫ ω, ∫ y, f ω y ∂volume ∂sphereMeasure X :=
        integral_congr_ae (.of_forall fun _ => field_repr ρ _)
      _ = _ := (integral_integral_swap (f := f) hf).trans (integral_congr_ae (.of_forall he))
  simp only [hh, sub_mul, integral_sub hj hi, field_repr]
  exact ⟨hj.sub hi, trivial⟩

theorem field_compare (h : Trial ρ) (k : Trial σ) (hr : 0 < r)
    (hl : ∀ᵐ y ∂volume, ‖x - y‖ < r → ρ y ≤ σ y) :
    field ρ x - sphericalAvg (field ρ) x r ≤ field σ x - sphericalAvg (field σ) x r := by
  rw [(field_shell h x r).2, (field_shell k x r).2]
  refine integral_mono_ae (field_shell h x r).1 (field_shell k x r).1 ?_
  have hs : ∀ᵐ y ∂volume, y ∉ sphere x r := by
    simp only [ae_iff, not_not, ofPred_mem_eq, Measure.addHaar_sphere]
  filter_upwards [hl, hs, Measure.ae_ne volume x] with y hy hs' hne
  have hu : ‖x - y‖ ≠ r := by simpa [mem_sphere, dist_eq_norm, norm_sub_rev y] using hs'
  rcases hu.lt_or_gt with hlt | hgt
  · have hp := norm_sub_pos_iff.mpr hne.symm
    rw [interior hp hlt]
    exact mul_le_mul_of_nonneg_left (hy hlt) (sub_nonneg.mpr (inv_anti₀ hp hlt.le))
  · rw [exterior hr hgt, sub_self, zero_mul, zero_mul]

end
end DFT.Continuum.ThomasFermi
