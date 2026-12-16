/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Intensity
import DFT.Lattice.Bridge.Ensemble.Pole

/-!
# Disappearance of the kernel pole at site symmetry

For the positive-interaction dimer the second line is present at all
sufficiently small nonzero biases. The shift of the zero relative to
the moving upper line and the residue of the kernel are both quadratic.

## Main results

* `Dimer.active` guarantees the two-line regime in a punctured neighbourhood.
* `Dimer.collision` computes both second-order coefficients.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real HubbardDimer Filter Topology

variable {t U : ℝ}

abbrev Family (t U : ℝ) := ∀ i, Branch t U i

def excitation (B : Family t U) (i : Fin 3) (v : ℝ) := (B i).e v - (B 0).e v
def single (t U : ℝ) := (U+cH t U)/2
def lowerStrength (t U : ℝ) := 2 * single t U * ionicAmp t U ^ 2
def upperCoeff (t U : ℝ) := U^2 / (2*t^2*cH t U)

def lines (B : Family t U) (v : ℝ) : TwoLines where
  A := excitation B 1 v ^ 2
  B := excitation B 2 v ^ 2
  S := 2 * excitation B 1 v * weight (B 0) (B 1) v
  T := 2 * excitation B 2 v * weight (B 0) (B 2) v

lemma strength_pos (ht : 0 < t) (U : ℝ) : 0 < lowerStrength t U := by
  have hc := abs_lt.mp (abs_lt_cH (U := U) ht.ne')
  have hs : 0 < single t U := by unfold single; linarith
  have ha : 0 < ionicAmp t U := div_pos (cH_sub_pos ht.ne') (length_pos ht U)
  unfold lowerStrength
  positivity

theorem limits (ht : 0 < t) (B : Family t U) :
    Tendsto (fun v => (lines B v).S) (𝓝[≠] 0) (𝓝 (lowerStrength t U)) ∧
    Tendsto (fun v => (lines B v).T / v ^ 2) (𝓝[≠] 0) (𝓝 (upperCoeff t U)) ∧
    Tendsto (fun v => (lines B v).A) (𝓝[≠] 0) (𝓝 (single t U ^ 2)) ∧
    Tendsto (fun v => (lines B v).B) (𝓝[≠] 0) (𝓝 (cH t U ^ 2)) := by
  have he (i) : Tendsto (excitation B i) (𝓝[≠] 0) (𝓝 (symE t U i - symE t U 0)) := by
    have hc := ((B i).energy.tendsto.sub (B 0).energy.tendsto)
    rw [Branch.base, Branch.base] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h₁ := he 1
  have h₂ := he 2
  rw [show symE t U 1 - symE t U 0 = single t U by simp [symE,E0,single]; ring] at h₁
  rw [show symE t U 2 - symE t U 0 = cH t U by simp [symE,E0]; ring] at h₂
  refine ⟨(h₁.const_mul 2).mul ((bright_weight (B 0) (B 1)).mono_left nhdsWithin_le_nhds),
    ?_, h₁.pow 2, h₂.pow 2⟩
  have hc : 0 < cH t U := (abs_nonneg U).trans_lt (abs_lt_cH ht.ne')
  have hd := (h₂.const_mul 2).mul (dark_weight ht (B 0) (B 2))
  rw [show 2*cH t U * (U^2 / (4*t^2*cH t U^2)) = upperCoeff t U by
    unfold upperCoeff; field_simp; ring] at hd
  apply hd.congr'
  filter_upwards with v
  exact (mul_div_assoc _ _ _).symm

theorem active (ht : 0 < t) (hU : 0 < U) (B : Family t U) :
    ∀ᶠ v in 𝓝[≠] (0 : ℝ), (lines B v).Active := by
  obtain ⟨hs,hu,ha,hb⟩ := limits ht B
  have hc := abs_lt_cH (U := U) ht.ne'
  have hg : 0 < cH t U := (abs_nonneg U).trans_lt hc
  have h : single t U ^ 2 < cH t U ^ 2 := by
    rw [abs_of_pos hU] at hc
    unfold single
    nlinarith
  have hr : 0 < upperCoeff t U := by unfold upperCoeff; positivity
  filter_upwards [ha.eventually_lt hb h, hs.eventually (lt_mem_nhds (strength_pos ht U)),
    hu.eventually (lt_mem_nhds hr), self_mem_nhdsWithin] with v h₁ h₂ h₃ hv
  change v ≠ 0 at hv
  exact ⟨h₁,h₂,(div_pos_iff_of_pos_right (sq_pos_of_ne_zero hv)).mp h₃⟩

theorem collision (ht : 0 < t) (B : Family t U) :
    Tendsto (fun v => ((lines B v).B - (lines B v).zero) / v^2)
      (𝓝[≠] 0) (𝓝 ((cH t U^2 - single t U^2)*upperCoeff t U/lowerStrength t U)) ∧
    Tendsto (fun v => (lines B v).residue / v^2)
      (𝓝[≠] 0) (𝓝 ((cH t U^2 - single t U^2)^2*upperCoeff t U/lowerStrength t U^2)) := by
  obtain ⟨hs,hu,ha,hb⟩ := limits ht B
  exact TwoLines.collision (lines B) _ _ _ _ (strength_pos ht U) hs hu ha hb

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
