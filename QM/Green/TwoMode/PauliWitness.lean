/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.TwoMode.Complete

/-!
# The four-pole Pauli witness

## Main results

* `not_isNRepGreen_pauliWitness` excludes the rank-one residues of Eq. (9) in the draft.
-/

namespace QM.Green
open Matrix Complex QM.ManyBody

/-- The four terms with residues `(1 ± σz)/4` and `(1 ± σx)/4` at `±1` and `±2`. -/
noncomputable def pauliWitness (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (z-1)⁻¹ • !![1/2, 0; 0, 0] + (z+1)⁻¹ • !![0, 0; 0, 1/2] +
    (z-2)⁻¹ • !![1/4, 1/4; 1/4, 1/4] + (z+2)⁻¹ • !![1/4, -1/4; -1/4, 1/4]

/-- Every Green matrix of a representable one-particle ensemble on two modes is
diagonal in the same orbital basis at every frequency. In particular these matrices commute. -/
theorem commute_two_mode_green {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsNRepGreen 1 G)
    {z y : ℂ} (hz : 0 < z.im) (hy : 0 < y.im) : Commute (G z) (G y) := by
  obtain ⟨u,v,p,a,b,c,d,hu,hv,huv,-,-,-,hG⟩ := twoModeOneForm_of_isNRepGreen h
  let P := vecMulVec u (star u)
  let Q := vecMulVec v (star v)
  have hc : Commute P Q := by
    have H : P + Q = 1 := vecMulVec_add_vecMulVec_eq_one hu hv huv
    rw [show Q = 1-P by rw [← H]; abel]
    exact (Commute.one_right _).sub_right (Commute.refl _)
  have form (x : ℂ) (hx : 0 < x.im) : ∃ α β : ℂ, G x = α • P + β • Q := by
    refine ⟨(p : ℂ) * (x-a)⁻¹ + ((1-p : ℝ) : ℂ) * (x-d)⁻¹,
      ((1-p : ℝ) : ℂ) * (x-b)⁻¹ + (p : ℂ) * (x-c)⁻¹, ?_⟩
    rw [hG x hx]
    rw [show ∀ A B C D : Matrix (Fin 2) (Fin 2) ℂ, A+B+C+D = (A+D)+(B+C)
      from fun A B C D => by abel, ← add_smul, ← add_smul]
  obtain ⟨α,β,hz'⟩ := form z hz
  obtain ⟨γ,δ,hy'⟩ := form y hy
  rw [hz',hy']
  exact (((Commute.refl P).smul_left α).smul_right γ |>.add_right
    ((hc.smul_left α).smul_right δ)).add_left
    (((hc.symm.smul_left β).smul_right γ).add_right (((Commute.refl Q).smul_left β).smul_right δ))

/-- The Pauli witness fails one-particle representability on two modes. -/
theorem not_isNRepGreen_pauliWitness : ¬IsNRepGreen 1 pauliWitness := by
  intro h
  have hc := (commute_two_mode_green h (z := I) (y := 2*I) (by simp) (by norm_num)).eq
  have H := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 1).re) hc
  norm_num [pauliWitness, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
    Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at H

end QM.Green
