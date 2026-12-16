/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Variation

/-!
# Uniqueness and divergence of the reduced electronic field

Electronic rescaling recovers the bias from a common minimizing state.
The departure from the bare electronic inverse is bounded uniformly in
the charge imbalance.

## Main results

* `edge_bound` bounds the difference from the bare inverse by twice the self-energy.
* `unique_fields` fixes both external fields whenever a ground fit exists.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

variable {t g w v j : ℝ} {s : State}

lemma room (ht : 0 < t) (h : Minimizes t g w 0 s) :
    0 < 1 - (densities s).1^2 := by
  obtain ⟨hl,hr⟩ := edge_excluded ht h
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]

theorem reduced_bound (ht : 0 < t) (h : Minimizes t g w 0 s) :
    |w + t*(densities s).1 / √(1-(densities s).1^2)| ≤ 2*g^2 := by
  let z := (densities s).1
  let r := √(1-z^2)
  let d := leftCost g s + rightCost g s + (t*r - hopping t s)
  have hr : r^2 = 1-z^2 := Real.sq_sqrt (room ht h).le
  have hp : 0 < r := Real.sqrt_pos.mpr (room ht h)
  obtain ⟨ha,hb,hc⟩ := lower_terms ht h.1 g
  have hd : leftCost g s + rightCost g s ≤ d :=
    le_add_of_nonneg_right (sub_nonneg.mpr hc)
  have hd0 := (add_nonneg ha hb).trans hd
  have hd1 : d ≤ g^2*(1-z^2) := defect_bound h
  have hz : |z| ≤ 1 := abs_le.mpr (charge_range h.1)
  have he : (w + t*z/r) * r^2 = z*d - leftCost g s + rightCost g s := by
    rw [add_mul,show t*z/r*r^2 = t*z*r by field_simp,hr]
    unfold d
    have hs := stationary ht h
    change w*(1-z^2) = z*_ - _ + _ at hs
    linarith only [hs]
  change |w+t*z/r| ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [← abs_of_pos (pow_pos hp 2),← abs_mul,he,abs_of_pos (pow_pos hp 2),hr]
  have hu : |z*d| ≤ d := by
    rw [abs_mul,abs_of_nonneg hd0]
    simpa using mul_le_mul_of_nonneg_right hz hd0
  rw [abs_le] at hu ⊢
  constructor <;> linarith

theorem edge_bound (ht : 0 < t) (h : Minimizes t g v j s) :
    (densities s).1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
    |v-2*g*j + t*(densities s).1 / √(1-(densities s).1^2)| ≤ 2*g^2 := by
  have hm : Minimizes t g (v-2*g*j) 0 (translate j s) := by
    refine ⟨by rw [translated_mass]; exact h.1,?_⟩
    rw [remove _ _ _ _ h.1,h.2,eliminate t g v j,sub_add_cancel]
  simpa only [translated_densities _ h.1] using
    And.intro (edge_excluded ht hm) (reduced_bound ht hm)

lemma reduced_unique {w' : ℝ} {s' : State} (ht : 0 < t)
    (h : Minimizes t g w 0 s) (h' : Minimizes t g w' 0 s')
    (hd : (densities s).1 = (densities s').1) : w = w' := by
  have hu : Minimizes t g w' 0 s := by
    refine ⟨h.1,le_antisymm ?_ (groundEnergy_le _ _ _ _ h.1)⟩
    have hl := groundEnergy_le t g w 0 h'.1
    rw [← h.2,affine t g w 0 s,affine t g w 0 s',hd] at hl
    rw [← h'.2,affine t g w' 0 s,affine t g w' 0 s',hd]
    linarith
  exact mul_right_cancel₀ (room ht h).ne' ((stationary ht h).trans (stationary ht hu).symm)

theorem unique_fields {v' j' : ℝ} {s' : State} (ht : 0 < t)
    (h : Minimizes t g v j s) (h' : Minimizes t g v' j' s')
    (hd : densities s = densities s') : v = v' ∧ j = j' := by
  obtain ⟨hj,u,hu,hz⟩ := (inverse t g v j (densities s').1 (densities s').2).mp ⟨s,h,hd⟩
  obtain ⟨hj',u',hu',hz'⟩ := (inverse t g v' j' (densities s').1 (densities s').2).mp
    ⟨s',h',rfl⟩
  have he := reduced_unique ht hu hu' (hz.trans hz'.symm)
  rw [hj,hj'] at he
  exact ⟨by linarith,hj.trans hj'.symm⟩

end
end DFT.Scope.Photon
