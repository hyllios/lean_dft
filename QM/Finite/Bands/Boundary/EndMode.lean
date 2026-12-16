/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Bulk

/-!
# A telescoping identity for the open chain

Test a mode against the geometric sequence on sublattice A.
The remaining hopping term comes from the opposite boundary.

## Main results

* `edge_identity` holds at every eigenvalue, including zero.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}

def energy (r h : ℝ) (i : Site N) := (hermitian N r 0 h).eigenvalues i
def mode (r h : ℝ) (i x : Site N) := (hermitian N r 0 h).eigenvectorUnitary.val x i

lemma site_equation (r h : ℝ) (i x : Site N) :
    (energy r h i : ℂ)*mode r h i x =
      (r : ℂ)*mode r h i (weak x) + (seam 0 x : ℂ)*mode r h i (strong x) +
        (field h x : ℂ)*mode r h i x := by
  rw [← action (v := mode r h i)]
  have he : mode r h i = ((hermitian N r 0 h).eigenvectorBasis i).ofLp :=
    rfl
  rw [he]
  exact (congrFun ((hermitian N r 0 h).mulVec_eigenvectorBasis i) x).symm

lemma first_site (r h : ℝ) (i : Site N) :
    ((energy r h i : ℂ)-h)*mode r h i (a 0) = (r : ℂ)*mode r h i (b 0) := by
  rw [sub_mul,site_equation]
  simp [weak,seam,field,a,b]

lemma interior (r h : ℝ) (i : Site N) (j : Fin N) :
    (energy r h i : ℂ)*mode r h i (a j.succ) =
      (r : ℂ)*mode r h i (b j.succ) + mode r h i (b j.castSucc) := by
  rw [site_equation]
  simp [weak,seam,field,a,b,strong,prev]

theorem edge_identity (r h : ℝ) (i : Site N) :
    ((energy r h i : ℂ)-h)*mode r h i (a 0) +
      (energy r h i : ℂ)*(∑ j : Fin N, (-(r : ℂ))^(j.val+1)*mode r h i (a j.succ)) =
      (-(r : ℂ))^N*r*mode r h i (b (Fin.last N)) := by
  let f (k : Fin (N + 1)) := (-(r : ℂ))^k.val*r*mode r h i (b k)
  have he : (∑ j : Fin N, f j.castSucc) + f (Fin.last N) =
      f 0 + ∑ j : Fin N, f j.succ :=
    (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have hj (j : Fin N) : (energy r h i : ℂ) * ((-(r : ℂ))^(j.val+1)*mode r h i (a j.succ)) =
      f j.succ - f j.castSucc := by
    rw [mul_left_comm,interior]
    simp only [f,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring
  rw [first_site,Finset.mul_sum]
  simp_rw [hj]
  rw [Finset.sum_sub_distrib]
  have h0 : (r : ℂ)*mode r h i (b 0) = f 0 := by simp [f]
  rw [h0]
  change _ = f (Fin.last N)
  linear_combination -he

end SSH

end

end QM.Finite.Bands.Boundary
