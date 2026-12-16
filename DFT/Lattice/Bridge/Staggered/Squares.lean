/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Rows

/-!
# Exact positive form of the shifted dimer

The even form couples opposite-spin configurations to the sum
of the two doublons. Each odd block is a square with two
hopping edges and two pair-source edges.

## Main results

* `form` is the decomposition into squares.
* `positive` holds on the full Fock space, including d equal to one.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

def evenForm (d : ℝ) (x : Vec) : ℝ :=
  d^2 * ‖x ∅ + x {0,1,2,3}‖^2 +
  ‖(d : ℂ)*(x ∅ - x {0,1,2,3}) - (x {0,1} - x {2,3})‖^2 +
  ‖x {0,1} + x {2,3} - (x {0,3} - x {1,2})‖^2 +
  ‖x {0,3} + x {1,2}‖^2 +
  (d^2-1)*(‖x {0,3}‖^2 + ‖x {1,2}‖^2) +
  (d^2+1)*(‖x {0,2}‖^2 + ‖x {1,3}‖^2)

def oddForm (d : ℝ) (a b c f : ℂ) : ℝ :=
  ‖a-b‖^2 + ‖c+f‖^2 + d*(‖a-c‖^2 + ‖b+f‖^2) +
  (d^2-d)*(‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖f‖^2)

def energy (d : ℝ) (x : Vec) : ℝ :=
  evenForm d x +
  oddForm d (x {2}) (x {0}) (x {0,1,2}) (x {0,2,3}) +
  oddForm d (x {3}) (x {1}) (x {0,1,3}) (x {1,2,3})

set_option maxHeartbeats 1600000 in -- heartbeats: collect terms from all sixteen rows.
theorem form (d : ℝ) (x : Vec) : star x ⬝ᵥ shifted d *ᵥ x = (energy d x : ℂ) := by
  obtain ⟨h0,h1,h2,h3⟩ := paired_rows d x
  obtain ⟨h4,h5,h6,h7⟩ := split_rows d x
  obtain ⟨h8,h9,h10,h11⟩ := single_rows d x
  obtain ⟨h12,h13,h14,h15⟩ := triple_rows d x
  have hn (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [dotProduct,all_configs]
  simp only [Pi.star_apply,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
    energy,evenForm,oddForm,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    hn,Complex.ofReal_one,star_add,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal]
  simp only [Complex.ofReal_pow]
  ring

lemma even_nonneg {d : ℝ} (hd : 1 ≤ d) (x : Vec) : 0 ≤ evenForm d x := by
  have h : 0 ≤ d^2-1 := by nlinarith
  unfold evenForm
  positivity

lemma odd_nonneg {d : ℝ} (hd : 1 ≤ d) (a b c f : ℂ) : 0 ≤ oddForm d a b c f := by
  have h : 0 ≤ d^2-d := by nlinarith
  have hp : 0 ≤ d := by linarith
  unfold oddForm
  positivity

theorem positive {d : ℝ} (hd : 1 ≤ d) : (shifted d).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (shifted_hermitian d) fun x => ?_
  rw [form,Complex.zero_le_real]
  exact add_nonneg (add_nonneg (even_nonneg hd _) (odd_nonneg hd _ _ _ _))
    (odd_nonneg hd _ _ _ _)

end

end DFT.Lattice.Bridge.Staggered
