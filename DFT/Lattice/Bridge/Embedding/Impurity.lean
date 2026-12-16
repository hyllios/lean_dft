/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Duality

/-!
# A single interacting site in a free bath

The centered impurity energy reverses under partial particle–hole
conjugation. Strict Gibbs response fixes which sign is repulsive.

## Main results

* `local_difference` computes the signed perturbation.
* `response_strict` gives the strict ordering of centered energies.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open QM.ManyBody QM.ManyBody.Exchange

variable {M : ℕ} {t : Bonds M} {A : Finset (Fin M)}

def impurity (x : Fin M) (u : ℝ) (i : Fin M) := if i = x then u else 0

theorem local_difference (t : Bonds M) (x : Fin M) (u : ℝ) :
    hubbardHamPH t (impurity x u) - hubbardHamPH t (-impurity x u) =
      (2*(u : ℂ)) • centeredSite x := by
  simp [centered_form,impurity,ite_smul]
  module

lemma nonscalar (x : Fin M) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    (2*(u : ℂ)) • centeredSite x ≠ (c : ℂ) • (1 : Op M) := by
  intro he
  have hh (s : Finset (Fin (M+M))) :=
    congrArg (fun T : Op M => (T *ᵥ fun _ => 1) s) he
  simp only [centeredSite,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,
    Matrix.one_mulVec,Pi.smul_apply,Pi.sub_apply,num_mulVec,smul_eq_mul] at hh
  have h₀ := hh ∅
  have h₁ := hh {upM x}
  simp [(upM_ne_dnM x x).symm] at h₀ h₁
  apply Complex.ofReal_ne_zero.mpr hu.ne'
  linear_combination h₀ - h₁

theorem response_strict (ht : t.IsSymm) (x : Fin M) {u β : ℝ} (hu : 0 < u) (hb : 0 < β) :
    (thermal (hubbardHamPH t (impurity x u)) β (centeredSite x)).re <
      (thermal (hubbardHamPH t (-impurity x u)) β (centeredSite x)).re := by
  have hp := hubbardHamPH_isHermitian ht (impurity x u)
  have hn := hubbardHamPH_isHermitian ht (-impurity x u)
  have h := (gibbs_response_le hp hn hb).lt_of_ne (by
    intro he
    obtain ⟨c,hc⟩ := scalar_of_gibbs_eq hp hn hb (gibbs_eq_of_response_eq hp hn hb he)
    rw [local_difference] at hc
    exact nonscalar x hu c hc)
  rw [local_difference,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul] at h
  simp only [smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,add_zero,sub_zero] at h
  exact lt_of_mul_lt_mul_left h (by positivity : 0 ≤ 2*u)

end

end DFT.Lattice.Bridge.Embedding
