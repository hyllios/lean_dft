/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxWeight

/-!
# Static susceptibility of the uniform Bose gas

## Main results

* `susceptibility_bounds` gives two-sided estimates uniform in the momentum transfer.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

/-- Contribution of one ordered pair of plane waves. -/
def kernel (β c g : ℝ) (q p : Mom D) :=
  boseWeight β (energy c g p) (energy c g (p - q))

/-- Magnitude of the negative density response to a scalar field. -/
def susceptibility (β c g : ℝ) (q : Mom D) := ∑' p, kernel β c g q p

lemma susceptibility_neg (β c g : ℝ) (q : Mom D) :
    susceptibility β c g (-q) = susceptibility β c g q := by
  unfold susceptibility
  rw [← (Equiv.neg _).tsum_eq (kernel β c g (-q))]
  refine tsum_congr fun p ↦ ?_
  change kernel β c g (-q) (-p) = _
  simp only [kernel, energy, ← neg_sub', kSq_neg]

private def majorant (β c g x : ℝ) :=
  ((1 + 4 / c * x) * (β * (1 + depletion β g)) + 2 / c) * depletion β x

private lemma majorant_sum (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    Summable fun p : Mom D ↦ majorant β c g (energy c g p) := by
  have h := occupation_sum hD hb hc hg
  have k := energy_sum hD hb hc hg
  refine ((h.mul_left (β * (1 + depletion β g) + 2 / c)).add
    (k.mul_left (4 / c * (β * (1 + depletion β g))))).congr fun p ↦ ?_
  unfold majorant
  ring

private lemma ordered_bound (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    {x y : ℝ} (hx : g ≤ x) (h : x ≤ y) :
    (1 + 2 / c * (x + y)) * boseWeight β x y ≤
      majorant β c g x + majorant β c g y := by
  have xp := hg.trans_le hx
  have yp := xp.trans_le h
  have bp := occupation_pos hb xp
  have bq := occupation_pos hb yp
  have bg := occupation_pos hb hg
  have hu := (weight_bounds hb xp h).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (occupation_le hb hg hx) _) (by positivity))
  have hd : boseWeight β x y * (y - x) ≤ depletion β x := by
    rw [weight_gap]
    exact sub_le_self _ bq.le
  calc
    _ = (1 + 4 / c * x) * boseWeight β x y +
        2 / c * (boseWeight β x y * (y - x)) := by ring
    _ ≤ (1 + 4 / c * x) * (β * depletion β x * (1 + depletion β g)) +
        2 / c * depletion β x := by gcongr
    _ = majorant β c g x := by unfold majorant; ring
    _ ≤ _ := le_add_of_nonneg_right (by unfold majorant; positivity)

lemma kernel_pos (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (q p : Mom D) :
    0 < kernel β c g q p :=
  weight_pos hb (energy_pos hc hg _) (energy_pos hc hg _)

private lemma kernel_bound (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (q p : Mom D) :
    (1 + kSq q) * kernel β c g q p ≤
      majorant β c g (energy c g p) + majorant β c g (energy c g (p - q)) := by
  have h : kSq q ≤ 2 / c * (energy c g p + energy c g (p - q)) := by
    have hu := kSq_sub_le p (p - q)
    rw [sub_sub_cancel] at hu
    unfold energy
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu hc.le]
  refine (mul_le_mul_of_nonneg_right (add_le_add_right h 1)
    (kernel_pos hb hc hg q p).le).trans ?_
  unfold kernel
  rcases le_total (energy c g p) (energy c g (p - q)) with h | h
  · exact ordered_bound hb hc hg (energy_ge hc g _) h
  · rw [add_comm (energy ..), weight_symm, add_comm (majorant ..)]
    exact ordered_bound hb hc hg (energy_ge hc g _) h


lemma kernel_sum (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (q : Mom D) :
    Summable (kernel β c g q) := by
  have hm := majorant_sum hD hb hc hg
  refine (hm.add ((Equiv.subRight q).summable_iff.mpr hm)).of_nonneg_of_le
    (fun p ↦ (kernel_pos hb hc hg q p).le) fun p ↦ ?_
  exact (le_mul_of_one_le_left (kernel_pos hb hc hg q p).le
    (one_le_bracket q)).trans (kernel_bound hb hc hg q p)

lemma susceptibility_pos (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (q : Mom D) : 0 < susceptibility β c g q :=
  (kernel_sum hD hb hc hg q).tsum_pos (fun p ↦ (kernel_pos hb hc hg q p).le)
    0 (kernel_pos hb hc hg q 0)

private lemma lower (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (q : Mom D) :
    β * depletion β g / (1 + β * c) ≤ (1 + kSq q) * susceptibility β c g q := by
  have h := (kernel_sum hD hb hc hg q).le_tsum 0 fun p _ ↦ (kernel_pos hb hc hg q p).le
  have h0 := (weight_bounds hb hg (energy_ge hc g (-q))).1
  simp only [kernel, energy_zero, zero_sub] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h0.trans h) (bracket_pos q).le)
  rw [energy, kSq_neg, add_sub_cancel_left, ← mul_div_assoc]
  have hk := kSq_nonneg q
  have hp := occupation_pos hb hg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 1 + β * (c * kSq q) ≤ (1 + kSq q) * (1 + β * c) := by
    nlinarith [mul_pos hb hc]
  exact (mul_le_mul_of_nonneg_left he (mul_pos hb hp).le).trans (by ring_nf; exact le_rfl)

/-- The zero mode gives the lower bound. The upper bound charges each pair
to the thermal occupations and first energy moments of its two endpoints. -/
theorem susceptibility_bounds (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    ∃ a : ℝ, 0 < a ∧ ∃ A : ℝ, 0 < A ∧ ∀ q : Mom D,
      a ≤ (1 + kSq q) * susceptibility β c g q ∧
      (1 + kSq q) * susceptibility β c g q ≤ A := by
  let f := fun p : Mom D ↦ majorant β c g (energy c g p)
  have hm : Summable f := majorant_sum hD hb hc hg
  have up (q : Mom D) : (1 + kSq q) * susceptibility β c g q ≤
      (∑' p, f p) + ∑' p, f p := by
    have hs := (Equiv.subRight q).summable_iff.mpr hm
    have hu := ((kernel_sum hD hb hc hg q).mul_left (1 + kSq q)).tsum_le_tsum
      (kernel_bound hb hc hg q) (hm.add hs)
    rw [tsum_mul_left] at hu
    exact hu.trans_eq ((hm.tsum_add hs).trans
      (congrArg ((∑' p, f p) + ·) ((Equiv.subRight q).tsum_eq f)))
  have := occupation_pos hb hg
  exact ⟨_, by exact div_pos (mul_pos hb this) (show 0 < 1 + β * c by positivity),
    _, (mul_pos (bracket_pos 0) (susceptibility_pos hD hb hc hg 0)).trans_le (up 0),
    fun q ↦ ⟨lower hD hb hc hg q, up q⟩⟩

end DFT.Continuum.Torus.Bose.Box
