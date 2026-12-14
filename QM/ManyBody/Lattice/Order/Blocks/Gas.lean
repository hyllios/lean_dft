/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Packet
import QM.ManyBody.Lattice.Order.Blocks.Thermal

/-!
# Entropy of independent mobile spin deviations

## Main results

* Summing over the occupied squares gives a lower bound on
  zero-field weights for every spin threshold at most 1/4.
* Squared cell width proportional to inverse temperature gives a
  pressure lower bound proportional to exp(-2βΔ)/β.
-/
namespace QM.ManyBody.XXZ.Blocks.Packet
open QM.ManyBody.Ising Finset Filter Real
noncomputable section

variable {N d m : ℕ} {β Δ r : ℝ}

private lemma sector_spin (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1)
    {S : Finset Point} (hs : S ⊆ cells m) {a : Basis N} (ha : a ∈ sector N d S) :
    1 / 4 * (Ising.box N).card ≤ totalZ a := by
  have he : 2 * m ≤ 2 * N + 1 := (Nat.mul_le_mul_right _ hd).trans hm
  have hc : 4 * a.val.card ≤ (Ising.box N).card := by
    rw [sites, (mem_filter.mp ha).2.2]
    have ht := card_le_card hs
    rw [cells_card] at ht
    nlinarith [Nat.pow_le_pow_left he 2]
  have hc' : 4 * (a.val.card : ℝ) ≤ (Ising.box N).card := by exact_mod_cast hc
  rw [totalZ_count]
  linarith

theorem magnetized_sum (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1)
    (hb : 0 < β) (hΔ : 0 ≤ Δ) (hr : r ≤ 1 / 4) :
    exp (sitePressure (energy β Δ d) * (m : ℝ) ^ 2) ≤
      ∑ a : Basis N with r * (Ising.box N).card ≤ totalZ a, Blocks.weight β Δ 0 a := by
  let E := energy β Δ d
  have he := prod_one_add (f := fun _ : Point => exp (-E)) (cells m)
  simp only [prod_const, cells_card] at he
  have hi : ((cells m).powerset : Set (Finset Point)).PairwiseDisjoint (sector N d) := by
    intro S _ T _ hST
    exact disjoint_left.mpr fun a ha hb =>
      hST ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)
  have hc : exp (sitePressure E * (m : ℝ) ^ 2) =
      ∑ S ∈ (cells m).powerset, exp (-E * S.card) := by
    rw [← Nat.cast_pow, mul_comm, exp_nat_mul, sitePressure, exp_log (by positivity), he]
    exact sum_congr rfl fun S _ => by rw [mul_comm, exp_nat_mul]
  rw [hc]
  refine le_trans (sum_le_sum (fun S hS => sector_trace hd hm (mem_powerset.mp hS) hb hΔ)) ?_
  rw [← sum_biUnion hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => weight_pos hb Δ 0 a)
  intro a ha
  obtain ⟨S,hS,ha⟩ := mem_biUnion.mp ha
  exact mem_filter.mpr ⟨mem_univ _, (mul_le_mul_of_nonneg_right hr (volume_pos N).le).trans
    (sector_spin hd hm (mem_powerset.mp hS) ha)⟩

private lemma packing (hd : 2 ≤ d) (hn : d ≤ 2 * N + 1) :
    ((Ising.box N).card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (((2 * N + 1) / d : ℕ) : ℝ) ^ 2 := by
  let L := 2 * N + 1
  have hm : 1 ≤ L / d := Nat.div_pos hn (by omega)
  have he := Nat.mod_add_div L d
  have hl : L ≤ 2 * d * (L / d) := by
    nlinarith [Nat.mod_lt L (show 0 < d by omega), Nat.mul_le_mul_left d hm]
  rw [sites]
  exact_mod_cast (show L ^ 2 ≤ 4 * d ^ 2 * (L / d) ^ 2 by
    nlinarith only [Nat.pow_le_pow_left hl 2])

def gain (β Δ : ℝ) (d : ℕ) := sitePressure (energy β Δ d) / (4 * (d : ℝ) ^ 2)

theorem pressure_gain (hd : 2 ≤ d) (hn : d ≤ 2 * N + 1) (hb : 0 < β)
    (hΔ : 0 ≤ Δ) (hr : r ≤ 1 / 4) :
    exp (gain β Δ d * (Ising.box N).card) ≤
      ∑ a : Basis N with r * (Ising.box N).card ≤ totalZ a, Blocks.weight β Δ 0 a := by
  refine le_trans (exp_le_exp.mpr ?_) (magnetized_sum hd (Nat.mul_div_le (2 * N + 1) d) hb hΔ hr)
  have hp : 0 ≤ sitePressure (energy β Δ d) := log_nonneg (by linarith [exp_pos (-energy β Δ d)])
  rw [gain, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (packing hd hn) hp]

theorem pressure_floor (hd : 2 ≤ d) (hn : d ≤ 2 * N + 1) (hb : 0 < β)
    (hΔ : 0 ≤ Δ) : exp (gain β Δ d * (Ising.box N).card) ≤ fieldZ N β Δ 0 := by
  refine (pressure_gain hd hn hb hΔ le_rfl).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => weight_pos hb Δ 0 a)

/-- A thermal cell is large enough that confinement costs at most one
in the dimensionless Gibbs exponent. -/
def width (β : ℝ) := ⌈Real.sqrt (12 * β)⌉₊

lemma width_bounds (hb : 1 ≤ β) :
    2 ≤ width β ∧ 12 * β ≤ (width β : ℝ) ^ 2 ∧ (width β : ℝ) ^ 2 ≤ 48 * β := by
  have hp := zero_lt_one.trans_le hb
  have hs : 2 ≤ Real.sqrt (12 * β) := Real.le_sqrt_of_sq_le (by linarith)
  have hl := Nat.le_ceil (Real.sqrt (12 * β))
  have hu := Nat.ceil_lt_add_one (Real.sqrt_nonneg (12 * β))
  unfold width
  refine ⟨by exact_mod_cast hs.trans hl, ?_, ?_⟩
  · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) ⌈Real.sqrt (12 * β)⌉₊)
    (show (⌈Real.sqrt (12 * β)⌉₊ : ℝ) ≤ 2 * Real.sqrt (12 * β) by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at ht
  linarith

theorem gain_lower (hb : 1 ≤ β) (hΔ : 0 ≤ Δ) :
    exp (-(2 * β * Δ)) / (1152 * β) ≤ gain β Δ (width β) := by
  obtain ⟨hd,hl,hu⟩ := width_bounds hb
  have hp := zero_lt_one.trans_le hb
  have hw : 0 < (width β : ℝ) := by exact_mod_cast (show 0 < width β by omega)
  have he : energy β Δ (width β) ≤ 2 * β * Δ + 1 := by
    have hh : β * (12 / (width β : ℝ) ^ 2) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by positivity)]
      linarith
    unfold energy
    linarith
  have hs : exp (-(2 * β * Δ)) / 6 ≤ sitePressure (energy β Δ (width β)) := by
    refine le_trans ?_ (site_bound (show 0 ≤ energy β Δ (width β) by unfold energy; positivity))
    have ht := exp_le_exp.mpr (show -(2 * β * Δ) ≤ -energy β Δ (width β) + 1 by linarith)
    rw [exp_add] at ht
    linarith only [ht, mul_le_mul_of_nonneg_left exp_one_lt_three.le
      (exp_pos (-energy β Δ (width β))).le]
  rw [gain, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (exp_pos (-(2 * β * Δ))).le,
    mul_le_mul_of_nonneg_right hs hp.le]

theorem thermal_floor (hb : 1 ≤ β) (hΔ : 0 ≤ Δ) (hn : width β ≤ 2 * N + 1) :
    exp (exp (-(2 * β * Δ)) / (1152 * β) * (Ising.box N).card) ≤ fieldZ N β Δ 0 := by
  refine le_trans (exp_le_exp.mpr ?_)
    (pressure_floor (width_bounds hb).1 hn (zero_lt_one.trans_le hb) hΔ)
  exact mul_le_mul_of_nonneg_right (gain_lower hb hΔ) (by positivity)

/-- At small anisotropy the deficit from saturation is at least of
order 1/(β log β) if βΔ remains bounded. -/
theorem thermal_lower (hb : 1 ≤ β) (hΔ : 0 ≤ Δ) :
    exp (-(2 * β * Δ)) / (2304 * β * (2 * β * Δ + log (2304 * β))) ≤
      1 / 2 - freeSpontaneous β Δ := by
  apply deficit_transfer hb hΔ
  filter_upwards [eventually_ge_atTop (width β)] with N hN
  exact thermal_floor hb hΔ (by omega)

end
end QM.ManyBody.XXZ.Blocks.Packet
