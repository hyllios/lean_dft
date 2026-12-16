/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxResponse
import ForMathlib.Analysis.Fourier.TorusSobolevRealExp

/-!
# Sobolev range of static thermal response on the torus

## Main results

* `response_inverse` identifies the exact range of real potential variations.
* `source_inverse` solves the uniform coherent equation with complex data.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped ComplexConjugate

/-- Fourier multiplier by a real symbol. -/
def scale (r : Mom D → ℝ) (V : Fn D) : Fn D := fun q ↦ (r q : ℂ) * V q

/-- A symbol with uniform upper and lower bounds after losing two derivatives. -/
def Comparable (r : Mom D → ℝ) :=
  ∃ a : ℝ, 0 < a ∧ ∃ A : ℝ, 0 < A ∧ ∀ q,
    a ≤ (1 + kSq q) * |r q| ∧ (1 + kSq q) * |r q| ≤ A

variable {s : ℝ} {r : Mom D → ℝ}

lemma scale_term (s : ℝ) (r : Mom D → ℝ) (V : Fn D) (q : Mom D) :
    (1 + kSq q) ^ (s + 2) * ‖scale r V q‖ ^ 2 =
      ((1 + kSq q) * |r q|) ^ 2 * ((1 + kSq q) ^ s * ‖V q‖ ^ 2) := by
  rw [scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_add (bracket_pos q),
    Real.rpow_two]
  ring

lemma scale_iff (hr : Comparable r) (V : Fn D) :
    MemHsB (s + 2) (scale r V) ↔ MemHsB s V := by
  obtain ⟨a, ha, A, _, h⟩ := hr
  unfold MemHsB
  simp_rw [scale_term]
  constructor
  · intro hm
    refine (hm.mul_left ((a ^ 2)⁻¹)).of_nonneg_of_le
      (fun q ↦ mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _)) fun q ↦ ?_
    rw [le_inv_mul_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (h q).1 _)
      (mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
  · intro hm
    refine (hm.mul_left (A ^ 2)).of_nonneg_of_le (fun q ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))) fun q ↦ ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans_le (h q).1).le (h q).2 _)
      (mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))

private lemma nonzero (hr : Comparable r) (q : Mom D) : (r q : ℂ) ≠ 0 := by
  obtain ⟨a, ha, _, _, h⟩ := hr
  apply Complex.ofReal_ne_zero.mpr
  intro he
  have hh := ha.trans_le (h q).1
  simp [he] at hh

lemma scale_inverse (hr : Comparable r) (u : Fn D) :
    MemHsB (s + 2) u ↔ ∃! V : Fn D, MemHsB s V ∧ scale r V = u := by
  constructor
  · intro hu
    let V := fun q ↦ u q / (r q : ℂ)
    have h : scale r V = u := funext fun q ↦ mul_div_cancel₀ _ (nonzero hr q)
    refine ⟨V, ⟨(scale_iff hr _).mp (h.symm ▸ hu), h⟩, fun W hw ↦ ?_⟩
    exact funext fun q ↦ mul_left_cancel₀ (nonzero hr q) (congrFun (hw.2.trans h.symm) q)
  · rintro ⟨V, ⟨hv, rfl⟩, _⟩
    exact (scale_iff hr _).mpr hv

lemma scale_real {V : Fn D} (hr : Comparable r) (he : ∀ q, r (-q) = r q) :
    IsReal (scale r V) ↔ IsReal V := by
  simp only [IsReal, scale, he, map_mul, Complex.conj_ofReal]
  exact forall_congr' fun q ↦ mul_right_inj' (nonzero hr q)

/-- Signed density variation. -/
def response (β c g : ℝ) (V : Fn D) := scale (fun q ↦ -susceptibility β c g q) V

lemma response_symbol (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    Comparable (fun q : Mom D ↦ -susceptibility β c g q) := by
  obtain ⟨a, ha, A, hA, h⟩ := susceptibility_bounds hD hb hc hg
  refine ⟨a, ha, A, hA, fun q ↦ ?_⟩
  rw [abs_neg, abs_of_pos (susceptibility_pos hD hb hc hg q)]
  exact h q

/-- Range on real Fourier data, for any real Sobolev index s. -/
theorem response_inverse (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (s : ℝ) (u : Fn D) :
    MemHsB (s + 2) u ∧ IsReal u ↔
      ∃! V : Fn D, (MemHsB s V ∧ IsReal V) ∧ response β c g V = u := by
  have hr := response_symbol hD hb hc hg
  have he (V : Fn D) : IsReal (response β c g V) ↔ IsReal V :=
    scale_real hr (fun q ↦ by rw [susceptibility_neg])
  constructor
  · rintro ⟨hu, hr'⟩
    obtain ⟨V, ⟨hv, hvu⟩, uniq⟩ := (scale_inverse hr u).mp hu
    change response β c g V = u at hvu
    exact ⟨V, ⟨⟨hv, (he V).mp (hvu.symm ▸ hr')⟩, hvu⟩, fun W hw ↦ uniq W ⟨hw.1.1, hw.2⟩⟩
  · rintro ⟨V, ⟨⟨hv, hv'⟩, rfl⟩, _⟩
    exact ⟨(scale_iff hr V).mpr hv, (he V).mpr hv'⟩


private lemma resolvent_symbol (hc : 0 < c) (hg : 0 < g) :
    Comparable (fun q : Mom D ↦ (energy c g q)⁻¹) := by
  refine ⟨1 / (g + c), by positivity, 1 / g + 1 / c, by positivity, fun q ↦ ?_⟩
  have hp := energy_pos hc hg q
  have hk := kSq_nonneg q
  rw [abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp,
    div_le_iff₀ hp]
  unfold energy
  constructor
  · nlinarith
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg c) hk, sq_nonneg g]

/-- At fixed scalar field the source includes the kinetic term. -/
def source (c g : ℝ) (Φ : Fn D) := scale (energy c g) Φ

private lemma source_eq (hc : 0 < c) (hg : 0 < g) (Φ η : Fn D) :
    source c g Φ = η ↔ scale (fun q ↦ (energy c g q)⁻¹) η = Φ := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun q ↦ ?_
  simp only [source, scale, Complex.ofReal_inv]
  rw [inv_mul_eq_div, div_eq_iff (Complex.ofReal_ne_zero.mpr (energy_pos hc hg q).ne'),
    mul_comm (Φ q), eq_comm]

/-- Any complex H¹ amplitude admits a weak source. -/
theorem source_mem (hc : 0 < c) (hg : 0 < g) {Φ : Fn D} (hΦ : MemHsB 1 Φ) :
    MemHsB (-1) (source c g Φ) := by
  rw [← scale_iff (resolvent_symbol hc hg), (source_eq hc hg _ _).mp rfl]
  norm_num
  exact hΦ

/-- Each complex weak source fixes one H¹ amplitude. -/
theorem source_inverse (hc : 0 < c) (hg : 0 < g) (η : Fn D) :
    MemHsB (-1) η ↔ ∃! Φ : Fn D, MemHsB 1 Φ ∧ source c g Φ = η := by
  have h := scale_iff (s := -1) (resolvent_symbol hc hg) η
  norm_num at h
  simp_rw [source_eq hc hg]
  constructor
  · intro hm
    exact ⟨_, ⟨h.mpr hm, rfl⟩, fun _ hw ↦ hw.2.symm⟩
  · rintro ⟨_, ⟨hm, rfl⟩, _⟩
    exact h.mp hm

end DFT.Continuum.Torus.Bose.Box
