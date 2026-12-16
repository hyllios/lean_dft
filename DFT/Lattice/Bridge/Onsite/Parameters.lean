/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Balance

/-!
# Choosing real intersite coherences

The two off-diagonal projection equations are homogeneous in the
normal and anomalous intersite entries. Their determinant vanishes
precisely when the local defects match. Normalize a kernel vector to
the square root of the defect, including the zero-row cases.

## Main results

* `parameters` solves the completion equations for all real local data.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Real

structure Parameters (p q a b x y : ℝ) : Prop where
  left : p^2 + a^2 + x^2 + y^2 = p
  right : q^2 + b^2 + x^2 + y^2 = q
  sum : (p+q-1)*x + (a+b)*y = 0
  diff : (b-a)*x + (p-q)*y = 0

private lemma kernel {A B C D : ℝ} (h : A * D = B * C) :
    ∃ x y, 0 < x^2+y^2 ∧ A*x+B*y = 0 ∧ C*x+D*y = 0 := by
  by_cases hab : A = 0 ∧ B = 0
  · obtain ⟨rfl,rfl⟩ := hab
    by_cases hcd : C = 0 ∧ D = 0
    · obtain ⟨rfl,rfl⟩ := hcd
      exact ⟨1,0,by norm_num⟩
    refine ⟨D,-C,?_,by ring,by ring⟩
    by_contra! hle
    exact hcd ⟨by nlinarith [sq_nonneg D],by nlinarith [sq_nonneg C]⟩
  refine ⟨B,-A,?_,by ring,by linarith⟩
  by_contra! hle
  exact hab ⟨by nlinarith [sq_nonneg B],by nlinarith [sq_nonneg A]⟩

lemma defect_real (p a : ℝ) : defect p a = p * (1-p) - a^2 := by
  rw [defect, Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem parameters {p q a b : ℝ} (he : defect p a = defect q b)
    (hd : 0 ≤ defect p a) : ∃ x y : ℝ, Parameters p q a b x y := by
  rw [defect_real, defect_real] at he
  rw [defect_real] at hd
  obtain ⟨x,y,hp,hs,ht⟩ := kernel
    (show (p+q-1)*(p-q) = (a+b)*(b-a) by linarith)
  let r := √((p*(1-p)-a^2)/(x^2+y^2))
  have hr : r^2*(x^2+y^2) = p*(1-p)-a^2 := by
    rw [show r^2 = _ from sq_sqrt (div_nonneg hd hp.le), div_mul_cancel₀ _ hp.ne']
  refine ⟨r*x,r*y,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linear_combination r * hs
  · linear_combination r * ht

end

end DFT.Lattice.Bridge.Onsite
