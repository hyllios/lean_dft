/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Product

/-!
# Energy lost to incomplete electronic coherence

At fixed imbalance the lower electronic energy allows perfect coherence
and simultaneous cancellation of the two oscillator terms. Comparison
with a common coherent trial bounds the combined error.

## Main results

* `edge_excluded` gives strictly interior ground-state occupations.
* `defect_bound` bounds all three losses by the same quadratic scale.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

def leftCost (g : ℝ) (s : State) := ‖s.1.lower + g • s.1.amp‖ ^ 2 / mass s
def rightCost (g : ℝ) (s : State) := ‖s.2.lower + (-g) • s.2.amp‖ ^ 2 / mass s
def hopping (t : ℝ) (s : State) := 2*t*⟪s.1.amp,s.2.amp⟫_ℝ / mass s

variable {t g w : ℝ} {s : State}

lemma charge_range (h : 0 < mass s) : (densities s).1 ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [densities,Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
  unfold imbalance mass
  constructor <;> nlinarith [sq_nonneg ‖s.1.amp‖,sq_nonneg ‖s.2.amp‖]

lemma radius (h : 0 < mass s) :
    √(1-(densities s).1^2) = 2*‖s.1.amp‖*‖s.2.amp‖ / mass s := by
  have hp : 0 ≤ 2*‖s.1.amp‖*‖s.2.amp‖ / mass s := by positivity
  rw [← Real.sqrt_sq hp]
  congr 1
  simp only [densities]
  field_simp
  unfold mass imbalance
  ring

lemma lower_terms (ht : 0 < t) (h : 0 < mass s) (g : ℝ) :
    0 ≤ leftCost g s ∧ 0 ≤ rightCost g s ∧ hopping t s ≤ t*√(1-(densities s).1^2) := by
  refine ⟨div_nonneg (sq_nonneg _) h.le,div_nonneg (sq_nonneg _) h.le,?_⟩
  rw [radius h,hopping,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.le
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm s.1.amp s.2.amp)
  linarith [mul_le_mul_of_nonneg_left hi ht.le]

lemma decomposition (h : Minimizes t g w 0 s) :
    groundEnergy t g w 0 =
      w*(densities s).1 - hopping t s + leftCost g s + rightCost g s := by
  rw [← h.2]
  simp only [rayleigh,energy,internal,densities,hopping,leftCost,rightCost]
  ring

theorem edge_excluded (ht : 0 < t) (h : Minimizes t g w 0 s) :
    (densities s).1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hl,hr,hc⟩ := lower_terms ht h.1 g
  have he := decomposition h
  obtain ⟨hm,hp⟩ := charge_range h.1
  obtain ⟨ha,hb⟩ := below_edges ht g w
  constructor
  · apply lt_of_le_of_ne hm
    intro hz
    rw [← hz] at he hc
    norm_num at he hc
    linarith
  apply lt_of_le_of_ne hp
  intro hz
  rw [hz] at he hc
  norm_num at he hc
  linarith

theorem defect_bound (h : Minimizes t g w 0 s) :
    leftCost g s + rightCost g s + (t*√(1-(densities s).1^2) - hopping t s) ≤
      g^2*(1-(densities s).1^2) := by
  linarith [decomposition h,coherent_bound t g w (charge_range h.1)]

end
end DFT.Scope.Photon
