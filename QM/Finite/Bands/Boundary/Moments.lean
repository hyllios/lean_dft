/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Depth

/-!
# A shared approximation and its local error bound

Use the degree 2n approximation to the Fermi step together
with the positive polynomial that bounds its pointwise error.
Both local averages agree before any spectral gap is used.

## Main results

* `approximation` compares the Bernstein approximants.
* `envelope` identifies the same error bound on both sides.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

variable {ι : Type*} {d : ι → ℕ} {H K : Matrix ι ι ℂ}
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma shift (h : Match d 1 H K) (μ W : ℝ) :
    Match d 1 (shiftScale H μ W) (shiftScale K μ W) :=
  (h.sub ((Match.one d 1).scale _)).scale _

theorem approximation (h : Match d 1 H K) (μ W : ℝ) {n : ℕ} {x : ι} (hx : n ≤ d x) :
    bernsteinMat H μ W n x x = bernsteinMat K μ W n x x := by
  have ht := shift h μ W
  have hs := (Match.one d 1).sub ht
  rw [bernsteinMat,bernsteinMat,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [Matrix.smul_apply,Matrix.smul_apply,
    ((ht.pow j).mul (hs.pow (2*n-j))).same x x (by omega)]

def weight (μ W : ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  (4 * shiftScaleR μ W e * (1-shiftScaleR μ W e))^n

open Polynomial in
lemma weight_matrix (hH : H.IsHermitian) (μ W : ℝ) (n : ℕ) :
    cfc (weight μ W n) H =
      ((4 : ℂ) • shiftScale H μ W * (1-shiftScale H μ W))^n := by
  let τ : ℝ[X] := C (2*W)⁻¹ * (X-C (μ-W))
  let p : ℝ[X] := (C 4 * τ * (1-τ))^n
  have hp : weight μ W n = fun e => p.eval e := by
    funext e
    simp [p,τ,weight,shiftScaleR,div_eq_inv_mul]
  have hHsa : IsSelfAdjoint H := hH
  have hτ : aeval H τ = shiftScale H μ W := by
    simp only [τ,shiftScale,map_mul,aeval_C,map_sub,aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_sub,sub_smul]
  rw [hp,cfc_polynomial p H]
  simp only [p,map_pow,map_mul,map_sub,map_one,hτ,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,← Complex.coe_smul,Complex.ofReal_ofNat]

theorem envelope (h : Match d 1 H K) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (μ W : ℝ) {n : ℕ} {x : ι} (hx : n ≤ d x) :
    cfc (weight μ W n) H x x = cfc (weight μ W n) K x x := by
  rw [weight_matrix hH,weight_matrix hK]
  have ht := shift h μ W
  have hs := (Match.one d 1).sub ht
  have hp := (ht.scale 4).mul hs
  generalize (4 : ℂ) • shiftScale H μ W * (1-shiftScale H μ W) = A at *
  generalize (4 : ℂ) • shiftScale K μ W * (1-shiftScale K μ W) = B at *
  have hm (j : ℕ) : Match d (2*j) (A^j) (B^j) := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; exact Match.one _ _
    | succ j ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul hp
  exact (hm n).same x x (by omega)

end

end QM.Finite.Bands.Boundary
