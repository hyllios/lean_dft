/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Shell

/-!
# A minimum principle by antipodal averaging

A negative minimum would have a farthest minimizer. Equality in the
spherical average then gives two antipodal minimizers around it.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

open ForMathlib

private theorem antipodes {F : X → ℝ} (hc : Continuous F) {x : X} {r : ℝ}
    (hm : ∀ y, F x ≤ F y) (ha : sphericalAvg F x r ≤ F x) :
    ∃ ω : Dir, F (x + r • (ω : X)) = F x ∧ F (x - r • (ω : X)) = F x := by
  let G (ω : Dir) := F (x + r • (ω : X))
  have hi : Integrable G (sphereMeasure X) := integrable_of_continuous_sphere (by
    unfold G; fun_prop)
  have he : (∫ ω, G ω - F x ∂sphereMeasure X) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun ω => sub_nonneg.mpr (hm _))
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_nonpos.mpr ha
  have hh : ∀ᵐ ω ∂sphereMeasure X, G ω = F x := by
    have hu := (integral_eq_zero_iff_of_nonneg
      (f := fun ω => G ω - F x) (fun _ => sub_nonneg.mpr (hm _))
      (hi.sub (integrable_const _))).mp he
    exact hu.mono fun _ he' => sub_eq_zero.mp he'
  have hn : ∀ᵐ ω ∂sphereMeasure X, G (sphereMap (LinearIsometryEquiv.neg ℝ) ω) = F x :=
    (measurePreserving_sphereEquiv (LinearIsometryEquiv.neg ℝ)).quasiMeasurePreserving.ae hh
  obtain ⟨ω, h₁, h₂⟩ := (hh.and hn).exists
  exact ⟨ω, h₁, by simpa [G, sub_eq_add_neg] using h₂⟩

theorem minimum_principle {F : X → ℝ} (hc : Continuous F)
    (hz : Tendsto F (cocompact X) (𝓝 0))
    (ha : ∀ x, F x < 0 → ∃ r : ℝ, 0 < r ∧ sphericalAvg F x r ≤ F x) :
    ∀ x, 0 ≤ F x := by
  intro z
  by_contra! hneg
  have hcompact {a : ℝ} (h : a < 0) : IsCompact {y | F y ≤ a} := by
    obtain ⟨s, hs, hs'⟩ := mem_cocompact.mp (hz (lt_mem_nhds h))
    exact hs.of_isClosed_subset (isClosed_le hc continuous_const)
      fun y hy => by_contra fun hn => (show F y ≤ a from hy).not_gt (hs' hn)
  obtain ⟨y, hy, hmin⟩ := (hcompact hneg).exists_isMinOn ⟨z, le_refl (F z)⟩ hc.continuousOn
  change F y ≤ F z at hy
  have hyt : F y < 0 := lt_of_le_of_lt hy hneg
  have hm (u : X) : F y ≤ F u := by
    rcases le_total (F u) (F z) with hu | hu
    · exact hmin hu
    · exact le_trans hy hu
  obtain ⟨x, hx, hmax⟩ := (hcompact hyt).exists_isMaxOn ⟨y, le_refl (F y)⟩
    continuous_norm.continuousOn
  change F x ≤ F y at hx
  obtain ⟨r, hr, hav⟩ := ha x (lt_of_le_of_lt hx hyt)
  obtain ⟨ω, h₁, h₂⟩ := antipodes hc (fun u => le_trans hx (hm u)) hav
  have hl (u : X) (hu : F u = F x) : ‖u‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmax (show F u ≤ F y from hu.trans_le hx)) _
  have hp := hl _ h₁
  have hq := hl _ h₂
  rw [norm_add_sq_real, norm_smul, unit_norm, Real.norm_of_nonneg hr.le] at hp
  rw [norm_sub_sq_real, norm_smul, unit_norm, Real.norm_of_nonneg hr.le] at hq
  linarith only [hp, hq, sq_pos_of_pos hr]

end
end DFT.Continuum.ThomasFermi
