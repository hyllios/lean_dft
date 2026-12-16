/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Endpoint

/-!
# Constraints on coherent endpoint superpositions

A balanced charge kills the real part of the overlap between
the even amplitudes. Reality of the pair kills its imaginary
part. Thus at most one even amplitude can survive.

## Main results

* `constraints` computes the occupations and rules out even interference.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

variable {Ψ : Fock 4} {r : ℝ}

private lemma product (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = star z * z := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private lemma two {e k u v : ℂ} (ha : ‖k + e‖ ^ 2 = ‖k - e‖ ^ 2)
    (hp : star e * (k + e) + star (k - e) * (-e) + (star u * u + star v * v) = r) :
    (e = 0 ∨ k = 0) ∧ r = 2*‖e‖^2 + ‖u‖^2 + ‖v‖^2 := by
  have hc := congrArg Complex.ofReal ha
  rw [product,product,star_sub,star_add] at hc
  rw [star_sub] at hp
  have hs := congrArg star hp
  simp only [star_add,star_sub,star_mul,star_neg,star_star,
    show star (r : ℂ) = r by simp] at hs
  have hz : star e*k = 0 := by linear_combination (hc+hp-hs)/4
  constructor
  · simpa using (mul_eq_zero.mp hz)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    product, product, product]
  linear_combination -(hp+hs)/2

theorem constraints (hu : ‖Ψ‖ = 1) (h : shifted 1 *ᵥ Ψ.ofLp = 0) (hd : Data Ψ r) :
    let e := Ψ.ofLp ∅
    let k := Ψ.ofLp {0,3}
    let u := Ψ.ofLp {0}
    let v := Ψ.ofLp {1}
    (e = 0 ∨ k = 0) ∧ r = 2*‖e‖^2 + ‖u‖^2 + ‖v‖^2 ∧
      ‖e‖^2 + ‖k‖^2 + ‖u‖^2 + ‖v‖^2 = 1/4 := by
  obtain ⟨hee,hoo,heo,hoe⟩ := tables h
  have ha := hd.1
  have hp := hd.2.2.1
  rw [charge_A _ hu,hee,heo,← Complex.ofReal_one, Complex.ofReal_inj] at ha
  simp only [Table.delta,norm_neg] at ha
  rw [pair_A,hee,heo] at hp
  unfold Table.pair at hp
  obtain ⟨hz,hr⟩ := two (by linarith) hp
  refine ⟨hz,hr,?_⟩
  have hm := total_mass Ψ hu
  rw [hee,hoo,heo,hoe] at hm
  simp only [Table.mass,norm_neg,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at hm
  have hl := parallelogram_law_with_norm ℂ (Ψ.ofLp {0,3}) (Ψ.ofLp ∅)
  linarith

end

end DFT.Lattice.Bridge.Staggered
