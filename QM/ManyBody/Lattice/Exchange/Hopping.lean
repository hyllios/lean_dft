/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Hubbard

/-!
# Charge changes of a spin-independent hop

The hopping matrix is real and may have either sign. Keep both
orientations in the sum and record the precise charge change
of every transfer. This permits orthogonality arguments without
choosing phases for the spin basis.

## Main results

* `split` separates the Hubbard matrix into hopping and doublon count.
* `transfer_charge` gives the local charge commutator.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

abbrev Op (M : ℕ) := FockOp (M+M)
abbrev State (M : ℕ) := Fock (M+M)
abbrev Bonds (M : ℕ) := Matrix (Fin M) (Fin M) ℝ

def charge (x : Fin M) : Op M := num (upM x) + num (dnM x)
def doublons : Op M := ∑ x : Fin M, num (upM x) * num (dnM x)

def transfer (i j : Fin M) : Op M :=
  cre (upM i) * ann (upM j) + cre (dnM i) * ann (dnM j)

def kinetic (t : Bonds M) : Op M :=
  ∑ i, ∑ j, (t i j : ℂ) • transfer i j

def Single (p : State M) : Prop := ∀ x : Fin M, toFockCLM (charge x) p = p

def Crosses (t : Bonds M) (A : Finset (Fin M)) : Prop :=
  ∀ i j, t i j ≠ 0 → (i ∈ A ↔ j ∉ A)

lemma Crosses.loopless {t : Bonds M} {A : Finset (Fin M)} (h : Crosses t A) (i : Fin M) :
    t i i = 0 := by
  by_contra hn
  have hh := h i i hn
  tauto

theorem split (t : Bonds M) (U : ℝ) :
    hubbardHam t (fun _ => U) = kinetic t + (U : ℂ) • doublons := by
  simp only [hubbardHam,spinOneBody,Matrix.map_apply,kinetic,transfer,smul_add,
    doublons,Finset.smul_sum]

lemma kinetic_hermitian {t : Bonds M} (ht : t.IsSymm) : (kinetic t).IsHermitian := by
  simpa only [split, Complex.ofReal_zero,zero_smul,add_zero] using
    hubbardHam_isHermitian ht (fun _ => 0)

lemma charge_hermitian (x : Fin M) : (charge x).IsHermitian :=
  (num_isHermitian _).add (num_isHermitian _)

lemma doublons_hermitian : (doublons : Op M).IsHermitian := by
  unfold Matrix.IsHermitian doublons
  rw [conjTranspose_sum]
  exact sum_congr rfl fun x _ => by rw [conjTranspose_mul,(num_isHermitian _).eq,
    (num_isHermitian _).eq,(commute_num _ _).eq]

lemma reverse (i j : Fin M) : (transfer i j)ᴴ = transfer j i := by
  simp only [transfer,conjTranspose_add,conjTranspose_mul,ann,conjTranspose_conjTranspose]

def gain (x i j : Fin M) : ℤ :=
  (if x = i then 1 else 0) - (if x = j then 1 else 0)

def Changes (X T : Op M) (d : ℤ) := X*T-T*X = (d : ℂ) • T

lemma Changes.product {X A B : Op M} {a b : ℤ} (ha : Changes X A a) (hb : Changes X B b) :
    Changes X (A*B) (a+b) := by
  unfold Changes at *
  rw [Int.cast_add,add_smul,← smul_mul_assoc,← mul_smul_comm,← ha,← hb]
  noncomm_ring

private lemma comm {K : ℕ} (x i j : Fin K) :
    num x * (cre i * ann j) - (cre i * ann j) * num x =
      (gain x i j : ℂ) • (cre i * ann j) := by
  rw [num,hop_commutator,gain]
  split_ifs with h k <;> simp_all

theorem transfer_charge (x i j : Fin M) :
    Changes (charge x) (transfer i j) (gain x i j) := by
  have hu : gain (upM x) (upM i) (upM j) = gain x i j := by
    simp [gain,upM_injective.eq_iff]
  have hd : gain (dnM x) (dnM i) (dnM j) = gain x i j := by
    simp [gain,dnM_injective.eq_iff]
  have hz : gain (upM x) (dnM i) (dnM j) = 0 := by simp [gain,upM_ne_dnM]
  have hw : gain (dnM x) (upM i) (upM j) = 0 := by
    simp [gain,(upM_ne_dnM i x).symm,(upM_ne_dnM j x).symm]
  unfold Changes charge transfer
  rw [show ∀ a b c d : Op M, (a+b)*(c+d)-(c+d)*(a+b) =
    (a*c-c*a)+(a*d-d*a)+(b*c-c*b)+(b*d-d*b) by intros; noncomm_ring]
  rw [comm,comm,comm,comm,hu,hd,hz,hw,Int.cast_zero,zero_smul,zero_smul,add_zero,add_zero,smul_add]

end

end QM.ManyBody.Exchange
