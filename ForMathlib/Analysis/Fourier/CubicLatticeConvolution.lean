/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# The convolution of two powers on the cubic lattice

## Main results

* `cubic_lattice_convolution_bound` controls translates of power kernels on ℤ³ by summing
  geometric shells in the maximum norm. Statement pending approval.
-/

namespace ForMathlib

private abbrev Z3 := Fin 3 → ℤ
private noncomputable def rad (p : Z3) : ℝ := 1 + ‖p‖
private theorem rad_one (p : Z3) : 1 ≤ rad p := by simp [rad]
private theorem rad_pos (p : Z3) : 0 < rad p := zero_lt_one.trans_le (rad_one p)

private theorem box_card (F : Finset Z3) {r : ℝ} (hr : 0 ≤ r)
    (hF : ∀ q ∈ F, rad q ≤ r) : (F.card : ℝ) ≤ 27 * r ^ 3 := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [pow_nonneg hr]
  have h1 := (rad_one p).trans (hF p hp)
  let n := ⌊r⌋
  let box := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-n) n)
  have hsub : F ⊆ box := by
    intro q hq
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hai := norm_le_pi_norm q i
    rw [Int.norm_eq_abs] at hai
    have hqr := hF q hq
    dsimp [rad] at hqr
    have hle : |(q i : ℝ)| ≤ r := by linarith
    obtain ⟨hl, hu⟩ := abs_le.mp hle
    exact ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)), Int.le_floor.mpr hu⟩
  have hcard := Finset.card_le_card hsub
  have hn : 0 ≤ n := Int.floor_nonneg.mpr hr
  have hx : (0 : ℤ) ≤ n + 1 - -n := by omega
  simp only [box, Fintype.card_piFinset_const, Int.card_Icc] at hcard
  have hh : (F.card : ℝ) ≤ ((n : ℝ) + 1 - -n) ^ 3 := by
    have hncast : ((n + 1 - -n).toNat : ℤ) = n + 1 - -n := Int.toNat_of_nonneg hx
    have hi : (F.card : ℤ) ≤ ((n + 1 - -n).toNat : ℤ) ^ 3 := by exact_mod_cast hcard
    rw [hncast] at hi
    exact_mod_cast hi
  have hn' : (n : ℝ) ≤ r := Int.floor_le r
  calc (F.card : ℝ) ≤ _ := hh
    _ ≤ (3 * r) ^ 3 := pow_le_pow_left₀ (by exact_mod_cast hx) (by linarith) _
    _ = _ := by ring

private theorem shell_sum {a R u : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hu : 0 < u)
    (hgeom : u ^ (3 - a) < 1)
    (F : Finset Z3) (bucket : Z3 → ℕ) (hb : ∀ q ∈ F,
      R * u ^ bucket q ≤ rad q ∧ rad q ≤ 2 * (R * u ^ bucket q)) :
    (∑ q ∈ F, (rad q) ^ (-a)) ≤ 216 * R ^ (3 - a) * (1 - u ^ (3 - a))⁻¹ := by
  classical
  let J := F.image bucket
  have hsplit := Finset.sum_fiberwise_of_maps_to (s := F) (t := J) (g := bucket)
    (fun q hq => Finset.mem_image_of_mem _ hq) (fun q => (rad q) ^ (-a))
  rw [← hsplit]
  have hpow (j : ℕ) : (u ^ j) ^ (3 - a) = (u ^ (3 - a)) ^ j := by
    rw [← Real.rpow_natCast_mul hu.le, mul_comm, Real.rpow_mul_natCast hu.le]
  have hseries := hasSum_geometric_of_lt_one (Real.rpow_nonneg hu.le (3 - a)) hgeom
  calc _ ≤ ∑ j ∈ J, (216 * R ^ (3 - a)) * (u ^ (3 - a)) ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          let r := R * u ^ j
          let G := F.filter fun q => bucket q = j
          have hr : 0 < r := by dsimp [r]; positivity
          have hb' (q) (hq : q ∈ G) : r ≤ rad q ∧ rad q ≤ 2 * r := by
            obtain ⟨hqF, he⟩ := Finset.mem_filter.mp hq
            simpa [r, he] using hb q hqF
          have hcard := box_card G (mul_nonneg (by norm_num) hr.le) (fun q hq => (hb' q hq).2)
          calc ∑ q ∈ G, (rad q) ^ (-a) ≤ ∑ _q ∈ G, r ^ (-a) :=
                 Finset.sum_le_sum fun q hq => Real.rpow_le_rpow_of_nonpos hr (hb' q hq).1 (by linarith)
            _ = (G.card : ℝ) * r ^ (-a) := by simp
            _ ≤ (27 * (2 * r) ^ 3) * r ^ (-a) := by gcongr
            _ = 216 * r ^ (3 - a) := by
              rw [sub_eq_add_neg, Real.rpow_add hr, show r ^ (3 : ℝ) = r ^ (3 : ℕ) from Real.rpow_natCast r 3]; ring
            _ = _ := by rw [show r = R * u ^ j from rfl, Real.mul_rpow hR.le (by positivity), hpow]; ring
    _ = (216 * R ^ (3 - a)) * ∑ j ∈ J, (u ^ (3 - a)) ^ j := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hseries.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq hseries.tsum_eq)
      (by positivity)

private theorem inside_power {a : ℝ} (ha : 0 ≤ a) (ha' : a < 3) :
    ∃ C ≥ (0 : ℝ), ∀ R > (0 : ℝ), ∀ F : Finset Z3, (∀ q ∈ F, rad q ≤ R) →
      (∑ q ∈ F, (rad q) ^ (-a)) ≤ C * R ^ (3 - a) := by
  classical
  let u : ℝ := 1 / 2
  have hu : 0 < u := by norm_num [u]
  have hg := Real.rpow_lt_one hu.le (by norm_num [u] : u < 1) (sub_pos.mpr ha')
  refine ⟨216 * u ^ (3 - a) * (1 - u ^ (3 - a))⁻¹, by positivity, ?_⟩
  intro R hR F hF
  have hb (q : Z3) (hq : q ∈ F) := exists_nat_pow_near_of_lt_one
    (div_pos (rad_pos q) hR) ((div_le_one hR).mpr (hF q hq)) hu (by norm_num [u] : u < 1)
  let bucket (q : Z3) := if h : q ∈ F then (hb q h).choose else 0
  have h := shell_sum ha (mul_pos hR hu) hu hg F bucket (by
    intro q hq
    obtain ⟨h₁,h₂⟩ := (hb q hq).choose_spec
    have h₃ := (lt_div_iff₀ hR).mp h₁
    have h₄ := (div_le_iff₀ hR).mp h₂
    simp only [bucket, dite_eq_left hq]
    rw [pow_succ] at h₃
    constructor
    · linarith only [show R * u * u ^ (hb q hq).choose = u ^ (hb q hq).choose * u * R by ring, h₃]
    · convert h₄ using 1
      dsimp [u]
      ring)
  refine h.trans_eq ?_
  rw [Real.mul_rpow hR.le hu.le]
  ring

private theorem outside_power {a : ℝ} (ha : 3 < a) :
    ∃ C ≥ (0 : ℝ), ∀ R > (0 : ℝ), ∀ F : Finset Z3, (∀ q ∈ F, R ≤ rad q) →
      (∑ q ∈ F, (rad q) ^ (-a)) ≤ C * R ^ (3 - a) := by
  classical
  have hg : (2 : ℝ) ^ (3 - a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr ha)
  refine ⟨216 * (1 - (2 : ℝ) ^ (3 - a))⁻¹, by positivity, ?_⟩
  intro R hR F hF
  have hb (q : Z3) (hq : q ∈ F) := exists_nat_pow_near
    ((one_le_div hR).mpr (hF q hq)) (by norm_num : (1 : ℝ) < 2)
  let bucket (q : Z3) := if h : q ∈ F then (hb q h).choose else 0
  have h := shell_sum (by linarith : 0 ≤ a) hR zero_lt_two hg F bucket (by
    intro q hq
    obtain ⟨h₁,h₂⟩ := (hb q hq).choose_spec
    have h₃ := (le_div_iff₀ hR).mp h₁
    have h₄ := (div_lt_iff₀ hR).mp h₂
    simp only [bucket, dite_eq_left hq]
    rw [pow_succ] at h₄
    constructor
    · rwa [mul_comm]
    · linarith only [show 2 * (R * 2 ^ (hb q hq).choose) = 2 ^ (hb q hq).choose * 2 * R by ring, h₄])
  exact h.trans_eq (by ring)

-- The four real-power estimates elaborate together over nested finite sums.
set_option maxHeartbeats 800000 in
private theorem oriented {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < 3)
    (hab : 3 < a + b) : ∃ C ≥ (0 : ℝ), ∀ p : Z3, ∀ F : Finset Z3,
      (∀ q ∈ F, rad q ≤ rad (p - q)) →
      (∑ q ∈ F, rad (p - q) ^ (-a) * rad q ^ (-b)) ≤ C * rad p ^ (3 - a - b) := by
  classical
  obtain ⟨A, hA, hIn⟩ := inside_power hb hb'
  obtain ⟨B, hB, hOut⟩ := outside_power hab
  refine ⟨(1 / 2 : ℝ) ^ (-a) * A + B, by positivity, ?_⟩
  intro p F hF
  let R := rad p
  have hR : 0 < R := rad_pos p
  let U := F.filter fun q => rad q ≤ R
  let V := F.filter fun q => ¬rad q ≤ R
  have hlt (q : Z3) (hq : q ∈ F) : R * (1 / 2) ≤ rad (p - q) := by
    have h₁ := norm_add_le (p-q) q
    rw [sub_add_cancel] at h₁
    have h₂ := hF q hq
    dsimp [R, rad] at *
    linarith
  have h₁ : (∑ q ∈ U, rad (p - q) ^ (-a) * rad q ^ (-b)) ≤
      (1/2 : ℝ)^(-a) * A * R ^ (3-a-b) := by
    calc _ ≤ ∑ q ∈ U, (R*(1/2)) ^ (-a) * rad q ^ (-b) := by
            refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (by positivity [rad_pos q])
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (hlt q (Finset.mem_filter.mp hq).1) (by linarith)
      _ = (R*(1/2))^(-a) * ∑ q ∈ U, rad q ^ (-b) := (Finset.mul_sum ..).symm
      _ ≤ (R*(1/2))^(-a) * (A * R^(3-b)) :=
        mul_le_mul_of_nonneg_left (hIn R hR U (fun q hq => (Finset.mem_filter.mp hq).2)) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hR.le (by norm_num),
          show 3-a-b = -a+(3-b) by ring, Real.rpow_add hR]
        ring
  have h₂ : (∑ q ∈ V, rad (p - q) ^ (-a) * rad q ^ (-b)) ≤ B * R ^ (3-a-b) := by
    calc _ ≤ ∑ q ∈ V, rad q ^ (-(a+b)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [show -(a+b) = -a + -b by ring, Real.rpow_add (rad_pos q)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (rad_pos q) (hF q (Finset.mem_filter.mp hq).1) (by linarith))
              (Real.rpow_nonneg (rad_pos q).le _)
      _ ≤ B * R ^ (3-(a+b)) := hOut R hR V (fun q hq => (lt_of_not_ge (Finset.mem_filter.mp hq).2).le)
      _ = _ := by ring_nf
  rw [← Finset.sum_filter_add_sum_filter_not F (fun q => rad q ≤ R)]
  exact (add_le_add h₁ h₂).trans_eq (by dsimp [R]; ring)

/-- Convolution of the inverse-square lattice kernel with a power of order `1 < s < 3`.
The range handles both weighted Schur sums for the three-dimensional Coulomb multiplier. -/
theorem cubic_lattice_convolution_bound {s : ℝ} (hs : 1 < s) (hs' : s < 3) :
    ∃ C ≥ (0 : ℝ), ∀ p : Fin 3 → ℤ,
      Summable (fun q : Fin 3 → ℤ => (1 + ‖p - q‖) ^ (-2 : ℝ) * (1 + ‖q‖) ^ (-s)) ∧
      (∑' q : Fin 3 → ℤ, (1 + ‖p - q‖) ^ (-2 : ℝ) * (1 + ‖q‖) ^ (-s)) ≤
        C * (1 + ‖p‖) ^ (1 - s) := by
  classical
  obtain ⟨A, hA, h₁⟩ := oriented (a := (2 : ℝ)) (b := s) (by norm_num) (by linarith) hs' (by linarith)
  obtain ⟨B, hB, h₂⟩ := oriented (a := s) (b := (2 : ℝ)) (by linarith) (by norm_num) (by norm_num) (by linarith)
  refine ⟨A+B, add_nonneg hA hB, fun p => ?_⟩
  let w := fun q : Z3 => rad (p-q) ^ (-2 : ℝ) * rad q ^ (-s)
  have hw (q) : 0 ≤ w q := mul_nonneg (Real.rpow_nonneg (rad_pos _).le _) (Real.rpow_nonneg (rad_pos _).le _)
  have hfinite (F : Finset Z3) : (∑ q ∈ F, w q) ≤ (A+B) * rad p ^ (1-s) := by
    let U := F.filter fun q => rad q ≤ rad (p-q)
    let V := F.filter fun q => ¬rad q ≤ rad (p-q)
    have hu := h₁ p U (fun q hq => (Finset.mem_filter.mp hq).2)
    let G := V.image fun q => p-q
    have hv := h₂ p G (by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      rw [sub_sub_cancel]
      exact (lt_of_not_ge (Finset.mem_filter.mp hq).2).le)
    rw [Finset.sum_image (fun x _ y _ h => sub_right_injective h)] at hv
    simp only [sub_sub_cancel, mul_comm (rad _ ^ (-s))] at hv
    rw [← Finset.sum_filter_add_sum_filter_not F (fun q => rad q ≤ rad (p-q))]
    calc _ ≤ A * rad p ^ (3-2-s) + B * rad p ^ (3-s-2) := add_le_add hu hv
      _ = _ := by rw [show 3-2-s = 1-s by ring, show 3-s-2 = 1-s by ring]; ring
  exact ⟨summable_of_sum_le hw hfinite, Real.tsum_le_of_sum_le hw hfinite⟩

end ForMathlib
