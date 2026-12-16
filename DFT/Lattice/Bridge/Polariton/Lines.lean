/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Moments

/-!
# Reduction of the full Lehmann sum

## Main results

* `two_lines` computes all response entries from two bilinear moments.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

def amplitudes (d g : ℝ) (x : Vector4) := (basis d g)ᵀ *ᵥ x

def entry (d g s : ℝ) (x y : Vector4) :=
  ∑ i, 2 * gaps d g i * (amplitudes d g x i * amplitudes d g y i) /
    (s - gaps d g i ^ 2)

def denom (d g s : ℝ) := (s-lo d g^2)*(s-hi d g^2)

def Odd (x : Vector4) := x 0 = 0 ∧ x 1 = 0

variable {d g s : ℝ} {x y : Vector4}

lemma only_odd (d g : ℝ) (h : Odd x) : Odd (amplitudes d g x) := by
  simp only [Odd,amplitudes,mulVec,dotProduct,transpose_apply,Fin.sum_univ_succ]
  simp [basis,h.1,h.2]

lemma odd_probes (d g : ℝ) : Odd (electronic d g) ∧ Odd (bosonic d g) := by
  rw [electronic,bosonic,(probes d g).1,(probes d g).2]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

lemma contractions (hg : 0 < g) (d : ℝ) (hx : Odd x) (y : Vector4) :
    let a := amplitudes d g x 2 * amplitudes d g y 2
    let b := amplitudes d g x 3 * amplitudes d g y 3
    x ⬝ᵥ y = a+b ∧ first d g x y = lo d g*a + hi d g*b := by
  have he (v : Vector4) : basis d g *ᵥ amplitudes d g v = v := by
    rw [amplitudes,mulVec_mulVec,(orthogonal hg d).2,one_mulVec]
  have hu (v : Vector4) :
      x ⬝ᵥ (basis d g *ᵥ v) = amplitudes d g x ⬝ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    rfl
  have hn : x ⬝ᵥ y = amplitudes d g x ⬝ᵥ amplitudes d g y := by rw [← hu,he]
  have ha := only_odd d g hx
  have hk : x ⬝ᵥ (vibration d g *ᵥ y) =
      amplitudes d g x ⬝ᵥ (diagonal (levels d g) *ᵥ amplitudes d g y) := by
    rw [← hu,mulVec_mulVec,← diagonalize hg,← mulVec_mulVec,he]
  simp only [first,hk,hn]
  simp only [dotProduct,mulVec_diagonal,Fin.sum_univ_succ,Fin.succ_zero_eq_one,
    ha.1,ha.2,levels,gaps]
  constructor <;> norm_num
  ring

lemma collect {l h a b : ℝ} (hl : s ≠ l ^ 2) (hh : s ≠ h ^ 2) :
    2*l*a/(s-l^2)+2*h*b/(s-h^2) =
    2*((s+l*h)*(l*a+h*b)-l*h*(l+h)*(a+b)) / ((s-l^2)*(s-h^2)) := by
  have hp := sub_ne_zero.mpr hl
  have hq := sub_ne_zero.mpr hh
  field_simp
  ring

theorem two_lines (hg : 0 < g) (hx : Odd x) (y : Vector4)
    (hl : s ≠ lo d g ^ 2) (hh : s ≠ hi d g ^ 2) :
    entry d g s x y =
      2*((s+d)*first d g x y - d*P d g*(x ⬝ᵥ y))/denom d g s := by
  obtain ⟨ha,hb⟩ := contractions hg d hx y
  have hu := only_odd d g hx
  simp only [entry,gaps,Fin.sum_univ_succ,Fin.isValue,cons_val_zero,mul_zero,zero_mul,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,zero_div,cons_val_succ,
    Fin.succ_zero_eq_one,hu.2,Fin.succ_one_eq_two,Finset.univ_unique,Fin.default_eq_zero,
    cons_val_fin_one,Finset.sum_singleton,Fin.reduceSucc,zero_add]
  rw [collect hl hh,gap_product,gap_sum,ha,hb]
  rfl

end
end DFT.Lattice.Bridge.Polariton
