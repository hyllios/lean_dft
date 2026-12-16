/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Layers

/-!
# Uniform bulk control for the open SSH chain

Read the periodic gap from the equation at the strong partner
of a largest component. The open problem needs only an upper
bound on the spectrum.

## Main results

* `ring_gap` gives the size-independent exclusion interval.
* `bulk` controls the density change at any cell.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}

lemma maximum {v : Site N → ℂ} (hv : v ≠ 0) :
    ∃ x, 0 < ‖v x‖ ∧ ∀ y, ‖v y‖ ≤ ‖v x‖ := by
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_max_image (fun x => ‖v x‖) Finset.univ_nonempty
  refine ⟨x,?_,fun y => hx y (Finset.mem_univ y)⟩
  by_contra! h
  exact hv (funext fun y => norm_le_zero_iff.mp ((hx y (Finset.mem_univ y)).trans h))

lemma equation (N : ℕ) (r w h : ℝ) (i : Site N) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ ∀ x,
      (r : ℂ)*v (weak x) + (seam w x : ℂ)*v (strong x) + (field h x : ℂ)*v x =
        ((hermitian N r w h).eigenvalues i : ℂ)*v x := by
  let hH := hermitian N r w h
  refine ⟨(hH.eigenvectorBasis i).ofLp,?_,fun x => ?_⟩
  · intro hz
    exact hH.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun k => congrFun hz k)
  · rw [← action]
    exact congrFun (hH.mulVec_eigenvectorBasis i) x

theorem window (hr : |r| ≤ 1) (hw : |w| ≤ 1) (hh : |h| ≤ 1) (i : Site N) :
    |(hermitian N r w h).eigenvalues i - 0| ≤ 3 := by
  obtain ⟨v,hv,he⟩ := equation N r w h i
  obtain ⟨x,hx,hm⟩ := maximum hv
  have hs : |seam w x| ≤ 1 := by unfold seam; split <;> simp [hw]
  have hf : |field h x| ≤ 1 := by unfold field; split <;> simp [hh]
  have aux (c : ℝ) (hc : |c| ≤ 1) (y : Site N) :
      ‖(c : ℂ)*v y‖ ≤ ‖v x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hm y)
  rw [sub_zero]
  apply le_of_mul_le_mul_right _ hx
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,← he x]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (aux r hr _) (aux _ hs _))) (aux _ hf _)).trans
      (by linarith))

theorem ring_gap (hr : 0 ≤ r) (i : Site N) :
    1-r ≤ |(hermitian N r 1 0).eigenvalues i - 0| := by
  obtain ⟨v,hv,he⟩ := equation N r 1 0 i
  obtain ⟨x,hx,hm⟩ := maximum hv
  have ht : (r : ℂ)*v (weak (strong x)) + v x =
      ((hermitian N r 1 0).eigenvalues i : ℂ)*v (strong x) := by
    simpa [seam,field,(pairs (w := 1) x).1] using he (strong x)
  have hu := norm_sub_le (((hermitian N r 1 0).eigenvalues i : ℂ)*v (strong x))
    ((r : ℂ)*v (weak (strong x)))
  rw [← ht,add_sub_cancel_left,ht] at hu
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at hu
  rw [sub_zero]
  apply le_of_mul_le_mul_right _ hx
  linarith [mul_le_mul_of_nonneg_left (hm (strong x))
    (abs_nonneg ((hermitian N r 1 0).eigenvalues i)),
    mul_le_mul_of_nonneg_left (hm (weak (strong x))) hr]

theorem bulk (hr : 0 ≤ r) (hr' : r ≤ 1) (hh : |h| ≤ 1) (x : Site N) :
    ‖specProj (chain N r 1 0) 0 x x - specProj (chain N r 0 h) 0 x x‖ ≤
      2*(1-(1-r)^2/9)^depth x := by
  have ha := (abs_of_nonneg hr).trans_le hr'
  have hu := one_gap (local_change N r h) (hermitian N r 1 0) (hermitian N r 0 h)
    (by norm_num : (0 : ℝ) < 3) (sub_nonneg.mpr hr')
    (window ha (by norm_num) (by norm_num)) (window ha (by norm_num) hh)
    (ring_gap hr) (le_refl (depth x))
  norm_num at hu
  exact hu

end SSH

end

end QM.Finite.Bands.Boundary
