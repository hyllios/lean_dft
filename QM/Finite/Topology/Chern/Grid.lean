/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Chern.Quadrature

/-!
# Comparing the lattice integer with the continuum integral
-/

open Filter Set Matrix
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QM.Finite.Chern
noncomputable section

variable {ι : Type*} [Fintype ι]

variable {P : Plane → Orb ι} {n : ℕ} [NeZero n]

/-- Local flux estimate stated directly for arbitrary corner frames. -/
theorem Band.frame_plaquette (hp : Band P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ cell, ∀ u v w q : Column ι,
      proj u = P z → proj v = P (z + h • e₁) →
      proj w = P (z + h • (e₁ + e₂)) → proj q = P (z + h • e₂) →
      link u v ≠ 0 ∧ link v w ≠ 0 ∧ link q w ≠ 0 ∧ link u q ≠ 0 ∧
        |(ratio u v w q).arg - flux P z h| ≤ ε * h ^ 2 := by
  filter_upwards [hp.plaquette hε] with h hh
  intro z hz u v w q hu hv hw hq
  have he : square (proj u) (proj v) (proj w) (proj q) = loop P z h := by
    rw [hu, hv, hw, hq]
    rfl
  have hl := square_phase u v w q (by rw [he]; exact (hh z hz).1)
  rw [he] at hl
  obtain ⟨ha, hb, hc, hd, he'⟩ := hl
  exact ⟨ha, hb, hc, hd, by rw [he']; exact (hh z hz).2⟩

/-- Independently chosen normalized frames at the grid sites. -/
def Samples (P : Plane → Orb ι) {n : ℕ} (u : Grid n → Column ι) :=
  ∀ k, (u k)ᴴ * u k = 1 ∧ proj (u k) = P (base k)

/-- All links on the square grid are nonzero. -/
def Regular (u : Grid n → Column ι) :=
  (∀ k, overlapLink u (step₁ n) k ≠ 0) ∧ ∀ k, overlapLink u (step₂ n) k ≠ 0

/-- The projectors' total principal phase in Chern units. -/
def sampled (P : Plane → Orb ι) (n : ℕ) :=
  (∑ k : Grid n, (loop P (base k) (mesh n)).arg) / (2 * π)

theorem Band.samples (hp : Band P) (n : ℕ) : ∃ u : Grid n → Column ι, Samples P u := by
  choose u hu using fun k : Grid n => hp.frame (base k)
  exact ⟨u, hu⟩

private theorem plaquette_ratio (u : Grid n → Column ι) (k : Grid n) :
    chernPlaquette u (step₁ n) (step₂ n) k =
      ratio (u k) (u (k + step₁ n)) (u (k + step₁ n + step₂ n)) (u (k + step₂ n)) := by
  simp only [chernPlaquette, ratio, overlapLink, link, det_fin_one,
    add_right_comm k (step₂ n) (step₁ n)]

private theorem grid_phase (hp : Band P) {u : Grid n → Column ι} (hu : Samples P u)
    (k : Grid n) (hk : 0 < (loop P (base k) (mesh n)).re) :
    overlapLink u (step₁ n) k ≠ 0 ∧ overlapLink u (step₂ n) k ≠ 0 ∧
    (chernPlaquette u (step₁ n) (step₂ n) k).arg = (loop P (base k) (mesh n)).arg := by
  have he : loop P (base k) (mesh n) =
      square (proj (u k)) (proj (u (k + step₁ n))) (proj (u (k + step₁ n + step₂ n)))
        (proj (u (k + step₂ n))) := by
    have hr := hp.right k 0
    have ht := hp.up k 0
    simp only [add_zero] at hr ht
    simp only [loop, face, square, hp.diagonal, hr, ht, fun j => (hu j).2]
  rw [he] at hk ⊢
  obtain ⟨ha, _, _, hb, hc⟩ := square_phase _ _ _ _ hk
  rw [plaquette_ratio]
  simp only [overlapLink, det_fin_one]
  exact ⟨ha, hb, hc⟩

private theorem integer_flux (hp : Band P) {u : Grid n → Column ι} (hu : Samples P u)
    (hr : ∀ k : Grid n, 0 < (loop P (base k) (mesh n)).re) :
    Regular u ∧ ∃ m : ℤ, latticeChernNumber u (step₁ n) (step₂ n) = m ∧ sampled P n = m := by
  have he := fun k => grid_phase hp hu k (hr k)
  have hh : Regular u := ⟨fun k => (he k).1, fun k => (he k).2.1⟩
  obtain ⟨m, hm⟩ := latticeChernNumber_integral u _ _ hh.1 hh.2
  refine ⟨hh, m, hm, ?_⟩
  unfold latticeChernNumber at hm
  have hq := (div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)).mp hm
  have hi := congrArg Complex.im hq
  simp only [Complex.im_sum, Complex.log_im, fun k => (he k).2.2, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im] at hi
  unfold sampled
  rw [div_eq_iff (by positivity)]
  simpa using hi

theorem Band.fine (hp : Band P) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ u : Grid n → Column ι, Samples P u →
      Regular u ∧ ∃ m : ℤ, latticeChernNumber u (step₁ n) (step₂ n) = m ∧ sampled P n = m := by
  have ht : Tendsto mesh atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [ht.eventually (hp.plaquette zero_lt_one)] with n hn
  intro _ u hu
  exact integer_flux hp hu fun k => (hn _ (base_mem k)).1

theorem Band.converges (hp : Band P) :
    Tendsto (sampled P) atTop (𝓝 (continuum P)) := by
  unfold sampled continuum
  refine Tendsto.div_const ?_ (2 * π)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto mesh atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [ht.eventually (hp.plaquette (half_pos hε)), eventually_gt_atTop 0]
    with n hn hn'
  have : NeZero n := ⟨hn'.ne'⟩
  rw [Real.dist_eq, ← hp.sum_flux n, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ => ε / 2 * mesh n ^ 2)
      (fun k _ => (hn _ (base_mem k)).2))) ?_
  simp only [Finset.sum_const, Finset.card_univ, Grid, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mesh]
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private theorem same_integer {a b : ℤ} {x : ℝ} (ha : dist (a : ℝ) x < 1 / 2)
    (hb : dist (b : ℝ) x < 1 / 2) : a = b := by
  have he : dist (a : ℝ) b < 1 :=
    (dist_triangle _ x _).trans_lt (by rw [dist_comm x]; linarith)
  rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at he
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast he))

/-- The continuum curvature integral is quantized. Every sufficiently
fine periodic sample has nonzero links and precisely this Chern number. -/
theorem Band.quantization (hp : Band P) :
    ∃ m : ℤ, continuum P = m ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ u : Grid n → Column ι, Samples P u → Regular u ∧
        latticeChernNumber u (step₁ n) (step₂ n) = m := by
  have he := hp.fine.and (Metric.tendsto_nhds.mp hp.converges (1 / 2) (by norm_num))
  obtain ⟨n, ⟨hn, hd⟩, hn'⟩ := (he.and (eventually_gt_atTop 0)).exists
  have : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨u, hu⟩ := hp.samples n
  obtain ⟨_, m, _, hm⟩ := hn u hu
  rw [hm] at hd
  refine ⟨m, tendsto_nhds_unique_of_eventuallyEq hp.converges tendsto_const_nhds ?_, ?_⟩
  · filter_upwards [he, eventually_gt_atTop 0] with k hk hk'
    have : NeZero k := ⟨hk'.ne'⟩
    obtain ⟨v, hv⟩ := hp.samples k
    obtain ⟨_, j, _, hj⟩ := hk.1 v hv
    have hj' := same_integer hd (b := j) (hj ▸ hk.2)
    exact hj.trans (congrArg Int.cast hj'.symm)
  · filter_upwards [he] with k hk
    intro _ v hv
    obtain ⟨hr, j, hv', hj⟩ := hk.1 v hv
    have hj' := same_integer hd (b := j) (hj ▸ hk.2)
    exact ⟨hr, hv'.trans (congrArg Int.cast hj'.symm)⟩

end
end QM.Finite.Chern
