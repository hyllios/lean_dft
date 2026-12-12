/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZThermal

/-!
# Equal-time and imaginary-time contours for the pinned XXZ magnet

## Main results

* `partial_decay` allows a positive fraction of the prescribed bonds to be missing.
* `perimeter_decay` gives a strictly positive equal-time decay rate for every
  positive anisotropy and inverse temperature.
* `ordered_of_flux` reduces order to a bound on exchanges leaving the contour event.
* A diagonal penalty for missing contour bonds gives exponential suppression
  in the perimeter at every positive anisotropy.
* The remaining equal-time contribution measures the loss from that penalty.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.Ising Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator symmDiff Classical
noncomputable section

variable {N : ℕ} {β Δ : ℝ}

/-- The full generator with a penalty for each unbroken bond of t.
The potential acts throughout the exponential. -/
def monitored (N : ℕ) (β Δ : ℝ) (t : Finset Edge) :=
  generator N β Δ - diagonal (fun a : Basis N =>
    2 * tension β Δ * ((t.card : ℝ) - (walls a.val ∩ t).card))

private def cutMoves (C : Basis N) : Matrix (Basis N) (Basis N) ℝ :=
  fun a b => ∑ e ∈ walls C.val, if exchange e a.val = b.val then 1 else 0

private lemma cut_symm (C : Basis N) : (cutMoves C).IsSymm := by
  ext a b
  apply sum_congr rfl
  intro e _
  have he : exchange e b.val = a.val ↔ exchange e a.val = b.val := by
    constructor <;> intro h <;> rw [← h,exchange_twice]
  simp only [he]

private lemma cut_rows (C a : Basis N) :
    ∑ b, cutMoves C a b ≤ ((walls C.val).card : ℝ) := by
  unfold cutMoves
  rw [sum_comm]
  apply le_trans _ (show (∑ _ ∈ walls C.val, (1 : ℝ)) ≤ _ by simp)
  apply sum_le_sum
  intro e _
  by_cases h : exchange e a.val ∈ configs N
  · let b : Basis N := ⟨_,h⟩
    rw [sum_eq_single b]
    · simp [b]
    · intro c _ hc
      exact ite_eq_right fun he => hc (Subtype.ext he.symm)
    · simp
  · have hn (b : Basis N) : exchange e a.val ≠ b.val := fun he => h (he.symm ▸ b.property)
    simp [hn]

private lemma cut_hop (C a b : Basis N) :
    hopping N a b ≤ hopping N (flip C a) (flip C b) + cutMoves C a b := by
  let W := walls a.val
  let T := walls C.val
  let f (e : Edge) : ℝ := if exchange e a.val = b.val then 1 else 0
  let g (e : Edge) : ℝ := if exchange e (flip C a).val = (flip C b).val then 1 else 0
  have far : W \ T ⊆ walls (flip C a).val := by
    change W \ T ⊆ walls (a.val ∆ C.val)
    rw [walls_flip]
    exact fun _ h => mem_symmDiff.mpr (.inl (mem_sdiff.mp h))
  have he : ∑ e ∈ W \ T, f e = ∑ e ∈ W \ T, g e := by
    refine sum_congr rfl fun e h => ?_
    have hf := flip_exchange C a e (mem_sdiff.mp h).2
    unfold f g
    rw [hf]
    change _ = if exchange e a.val ∆ C.val = b.val ∆ C.val then 1 else 0
    have hh : exchange e a.val ∆ C.val = b.val ∆ C.val ↔ exchange e a.val = b.val := by
      constructor
      · intro hh
        simpa using congrArg (fun s => s ∆ C.val) hh
      · exact fun h => by rw [h]
    simp only [hh]
  change ∑ e ∈ W, f e ≤ _
  rw [← sum_sdiff (show W ∩ T ⊆ W from inter_subset_left),
    show W \ (W ∩ T) = W \ T by ext; simp, he]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg far fun _ _ _ => by unfold g; split <;> simp)
    (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by unfold f; split <;> simp)

private lemma monitored_off (N : ℕ) (hb : 0 ≤ β) (Δ : ℝ) (t : Finset Edge) :
    positiveOff (monitored N β Δ t) := by
  intro a b h
  simpa [monitored,h] using gen_off hb N Δ a b h

/-- Suppression of the monitored contour in the partition function. -/
theorem monitored_trace (C : Basis N) (hb : 0 ≤ β) (Δ : ℝ) :
    trace (exp (monitored N β Δ (walls C.val))) ≤
      Real.exp (-(β * Δ / 2)) ^ (walls C.val).card * Z N β Δ := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let G := generator N β Δ
  let A := monitored N β Δ (walls C.val)
  let B := permute C G
  let H := (β / 2) • cutMoves C
  let n : ℝ := (walls C.val).card
  let r := tension β Δ
  have hk : 0 ≤ β/2 := by positivity
  have ha : A.IsSymm := (gen_symm N β Δ).sub (isSymm_diagonal _)
  have hs : B.IsSymm := permuted_symm C G (gen_symm N β Δ)
  have ht : H.IsSymm := (cut_symm C).smul _
  have hp (i j : Basis N) : 0 ≤ H i j :=
    mul_nonneg hk (sum_nonneg fun _ _ => by split <;> simp)
  have ho : positiveOff (B+H) := fun i j h =>
    add_nonneg (gen_off hb N Δ _ _ ((flip C).injective.ne h)) (hp i j)
  have hc (i j : Basis N) : A i j + (if i = j then r*n else 0) ≤ (B+H) i j := by
    simp only [A,monitored,B,G,H,Matrix.sub_apply,diagonal_apply,permute_apply,gen_entry,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,r,n]
    have hh := mul_le_mul_of_nonneg_left (cut_hop C i j) hk
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte]
      have he := loss C i
      unfold count at he
      linear_combination hh - tension β Δ * he
    · simp only [h,(flip C).injective.ne h,↓reduceIte]
      linarith
  have hh (i : Basis N) : Real.exp (r*n) * exp A i i ≤ exp (B+H) i i := by
    apply diagonal_compare A (B+H) ha (hs.add ht) (monitored_off N hb Δ _) ho (fun _ => r*n)
    intro t _ a b
    simpa only [mul_add,mul_ite,mul_zero,mul_comm (Real.exp (t*(r*n))) ((B+H) a b)] using
      mul_le_mul_of_nonneg_left (hc a b) (Real.exp_pos (t*(r*n))).le
  have hu : Real.exp (r*n) * trace (exp A) ≤ trace (exp (B+H)) := by
    rw [Matrix.trace,Matrix.trace,Finset.mul_sum]
    exact sum_le_sum fun i _ => hh i
  have hr (i : Basis N) : ∑ j, H i j ≤ β/2*n := by
    simp only [H,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cut_rows C i) hk
  have hv := hu.trans (trace_bound B H hs ht hp hr)
  rw [show trace (exp B) = Z N β Δ from trace_permute C G] at hv
  apply le_of_mul_le_mul_left _ (Real.exp_pos (r*n))
  rw [← Real.exp_nat_mul,← mul_assoc,← Real.exp_add,
    show r*n + (walls C.val).card * -(β*Δ/2) = β/2*n by unfold r n tension; ring]
  exact hv

/-- Monitored diagonal weight with a tolerance α per bond. -/
def monitoredWeight (N : ℕ) (β Δ α : ℝ) (t : Finset Edge) (A : Finset Point) : ℝ :=
  if h : A ∈ event N t then
    let a : Basis N := ⟨A,(mem_filter.mp h).1⟩
    Real.exp α ^ t.card * exp (monitored N β Δ t) a a
  else 0

private lemma mw_nonneg (N : ℕ) (hb : 0 ≤ β) (Δ α : ℝ) (t : Finset Edge) (A : Finset Point) :
    0 ≤ monitoredWeight N β Δ α t A := by
  unfold monitoredWeight
  split
  · apply mul_nonneg (by positivity)
    rename_i h
    let a : Basis N := ⟨A,(mem_filter.mp h).1⟩
    simpa using heat_nonneg _ (monitored_off N hb Δ t) (t := 1) zero_le_one a a
  · exact le_rfl

private lemma monitored_event (N : ℕ) (hb : 0 ≤ β) (Δ α : ℝ) (t : Finset Edge) (ht : Closed t) :
    ∑ A ∈ configs N, monitoredWeight N β Δ α t A ≤
      Real.exp (α - β*Δ/2) ^ t.card * Z N β Δ := by
  by_cases hn : (event N t).Nonempty
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨hac,hta⟩ := mem_filter.mp ha
    let C : Basis N := ⟨inside N t,mem_powerset.mpr (filter_subset _ _)⟩
    have hc : walls C.val = t := walls_inside ht
      (hta.trans (walls_subset (mem_powerset.mp hac)))
    have hh := monitored_trace C hb Δ
    rw [hc] at hh
    rw [sub_eq_add_neg,Real.exp_add,mul_pow,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [Matrix.trace, Finset.mul_sum, sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
    apply sum_le_sum
    intro a _
    by_cases h : a.val ∈ event N t
    · simp [monitoredWeight,h]
    · rw [monitoredWeight,dite_eq_right h]
      exact mul_nonneg (by positivity) (by
        simpa using heat_nonneg _ (monitored_off N hb Δ t) (t := 1) zero_le_one a a)
  · have he (A : Finset Point) : A ∉ event N t := fun h => hn ⟨A,h⟩
    simp only [monitoredWeight,he,↓reduceDIte,sum_const_zero]
    exact mul_nonneg (by positivity) (Z_pos N β Δ).le

/-- Total monitored weight of the candidate contours at p for one configuration. -/
def monitoredSum (N : ℕ) (p : Point) (β Δ α : ℝ) (A : Finset Point) :=
  ∑ i ∈ range (frame (box N)).card, ∑ t ∈ loops p i, monitoredWeight N β Δ α t A

/-- A volume-independent Peierls sum for softened contours. The tolerance can
grow up to half the difference between βΔ and log 15. -/
theorem monitored_peierls (N : ℕ) (p : Point) (hb : 0 ≤ β) {α : ℝ}
    (hc : Real.log 15 + 2*α ≤ β*Δ) :
    ∑ A ∈ configs N, monitoredSum N p β Δ α A ≤ 1/4 * Z N β Δ := by
  let q := Real.exp (α - β*Δ/2)
  have hq : 0 < q := Real.exp_pos _
  have hz := (Z_pos N β Δ).le
  have hu : 15*q^2 ≤ 1 := activity (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (geometric (frame (box N)).card hu) hz)
  unfold monitoredSum
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ loops p i, q^(2*i+4) * Z N β Δ := by
      apply sum_le_sum
      intro t ht
      obtain ⟨_,hcl,he⟩ := mem_filter.mp ht
      simpa only [he,q] using monitored_event N hb Δ α t hcl
    _ = ((loops p i).card : ℝ) * (q^(2*i+4) * Z N β Δ) := by simp
    _ ≤ (((i : ℝ)+1) * 3^(2*i+2)) * (q^(2*i+4) * Z N β Δ) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hq.le _) hz)
      exact_mod_cast (card_filter_le _ _).trans (candidate_count p i)
    _ = _ := by simp only [layer, mul_assoc]

/-- Uncovered fraction of the down-spin weight. Each configuration contributes
at most once, even when it contains many contours. -/
def deficit (N : ℕ) (p : Point) (β Δ α : ℝ) :=
  (∑ A ∈ bad N p, max 0 (gibbsWeight N β Δ A - monitoredSum N p β Δ α A)) / Z N β Δ

/-- Reduction of equal-time order to controlling the uncovered weight. -/
theorem moment_of_monitoring (N : ℕ) (p : Point) (hb : 0 ≤ β) {α : ℝ}
    (hc : Real.log 15 + 2*α ≤ β*Δ) :
    1/4 - deficit N p β Δ α ≤ pinnedMoment N p β Δ := by
  let W := monitoredSum N p β Δ α
  have hw (A : Finset Point) : 0 ≤ W A :=
    sum_nonneg fun _ _ => sum_nonneg fun t _ => mw_nonneg N hb Δ α t A
  have hu : ∑ A ∈ bad N p, W A ≤ 1/4 * Z N β Δ :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _ => hw A)).trans
      (monitored_peierls N p hb hc)
  have he : ∑ A ∈ bad N p, gibbsWeight N β Δ A ≤
      1/4 * Z N β Δ + ∑ A ∈ bad N p, max 0 (gibbsWeight N β Δ A - W A) := by
    refine le_trans ?_ (add_le_add_left hu _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro A _
    linarith [le_max_right (0 : ℝ) (gibbsWeight N β Δ A - W A)]
  have hh := div_le_div_of_nonneg_right he (Z_pos N β Δ).le
  rw [add_div,mul_div_cancel_right₀ _ (Z_pos N β Δ).ne'] at hh
  unfold pinnedMoment deficit
  unfold W at hh
  linarith

open QM.Finite.HeatTrace

/-- All configurations containing the specified contour. -/
def contourStates (N : ℕ) (t : Finset Edge) :=
  (event N t).subtype (· ∈ configs N)

/-- Equal-time contour weight, before dividing by Z. -/
def contourMass (N : ℕ) (β Δ : ℝ) (t : Finset Edge) :=
  ∑ A ∈ event N t, gibbsWeight N β Δ A

/-- Total outward exchange flux, in units of the full inverse-temperature
interval. Only moves destroying at least one bond of t contribute. -/
def contourFlux (N : ℕ) (β Δ : ℝ) (t : Finset Edge) :=
  exitFlux (generator N β Δ) (contourStates N t)

private lemma mass_diag (N : ℕ) (β Δ : ℝ) (t : Finset Edge) :
    contourMass N β Δ t =
      ∑ i ∈ contourStates N t, exp (generator N β Δ) i i := by
  unfold contourMass contourStates
  rw [← sum_subtype_of_mem (s := event N t) (p := (· ∈ configs N)) _ (fun x hx => (mem_filter.mp hx).1)]
  apply sum_congr rfl
  intro i _
  simp [gibbsWeight]

/-- At equal time, a contour pays the bare perimeter cost up to the
exchange flux per unit contour weight. This does not assume persistence. -/
theorem equal_time_contour (N : ℕ) (hb : 0 ≤ β) (Δ : ℝ) (t : Finset Edge)
    (ht : Closed t) {c : ℝ} (hf : contourFlux N β Δ t ≤ c * contourMass N β Δ t) :
    contourMass N β Δ t ≤ Real.exp (c - β*Δ/2 * t.card) * Z N β Δ := by
  by_cases hn : (event N t).Nonempty
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨hac,hta⟩ := mem_filter.mp ha
    let C : Basis N := ⟨inside N t,mem_powerset.mpr (filter_subset _ _)⟩
    have hc : walls C.val = t := walls_inside ht
      (hta.trans (walls_subset (mem_powerset.mp hac)))
    let K := monitored N β Δ t
    let E := contourStates N t
    have hs : K.IsSymm := (gen_symm N β Δ).sub (isSymm_diagonal _)
    have he (i : Basis N) (hi : i ∈ E) (j : Basis N) (_ : j ∈ E) :
        K i j = generator N β Δ i j := by
      have hh : t ⊆ walls i.val := (mem_filter.mp (mem_subtype.mp hi)).2
      simp [K,monitored,diagonal_apply,inter_eq_right.mpr hh]
    have hh := exit_tangent _ _ (gen_symm N β Δ) hs E he c
    have hu : ∑ i ∈ E, exp K i i ≤ trace (exp K) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ E) fun i _ _ => by
        simpa [K] using heat_nonneg _ (monitored_off N hb Δ t) (t := 1) zero_le_one i i
    have hm := monitored_trace C hb Δ
    rw [hc] at hm
    rw [mass_diag] at hf ⊢
    unfold contourFlux at hf
    unfold E at hh
    refine le_trans (by linarith only [hf] :
      (∑ i ∈ contourStates N t, exp (generator N β Δ) i i) ≤
        (1+c) * (∑ i ∈ contourStates N t, exp (generator N β Δ) i i) -
          exitFlux (generator N β Δ) (contourStates N t)) (hh.trans ?_)
    rw [sub_eq_add_neg,Real.exp_add,mul_assoc,← neg_mul,
      mul_comm (-(β*Δ/2)),Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (hu.trans hm) (Real.exp_pos _).le
  · rw [contourMass,not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact mul_nonneg (Real.exp_pos _).le (Z_pos _ _ _).le

/-- A sufficient criterion involving only the instantaneous Gibbs matrix and
the exchange terms which leave each contour event. -/
theorem ordered_of_flux (N : ℕ) (p : Point) (hb : 0 ≤ β)
    (hf : ∀ t, Closed t → contourFlux N β Δ t ≤
      ((β*Δ - Real.log 15)/2 * t.card) * contourMass N β Δ t) :
    1/4 ≤ pinnedMoment N p β Δ := by
  let q := Real.exp (-(Real.log 15)/2)
  have hq : 0 < q := Real.exp_pos _
  have hu : 15*q^2 ≤ 1 := activity (by linarith)
  have hz := Z_pos N β Δ
  have hc (t : Finset Edge) (ht : Closed t) :
      ∑ A ∈ event N t, gibbsWeight N β Δ A ≤ q ^ t.card * Z N β Δ := by
    unfold q
    rw [← Real.exp_nat_mul,show (t.card : ℝ) * (-(Real.log 15)/2) =
      (β*Δ - Real.log 15)/2 * t.card - β*Δ/2 * t.card by ring]
    exact equal_time_contour N hb Δ t ht (hf t ht)
  have he := peierls_of_contours N p hq _ (nonnegative_weight N hb Δ) hz.le hc
  have hh : (∑ A ∈ bad N p, gibbsWeight N β Δ A) / Z N β Δ ≤ 1/4 :=
    (div_le_iff₀ hz).mpr (he.trans (mul_le_mul_of_nonneg_right (geometric _ hu) hz.le))
  unfold pinnedMoment
  linarith

/-- Extra exchange cost beyond the ordinary hopping already present in the
flipped model. The row sum of boost contributes another factor of 1/6. -/
private def extra (r : ℝ) := 7 * (Real.exp (6*r) - 1)

private lemma extra_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ extra r := by
  unfold extra
  linarith [Real.add_one_le_exp (6*r)]

private lemma tilt_fee (C : Basis N) (e : Edge) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp ((changes (walls C.val) e : ℝ)*r) ≤ 1 + extra r * fee C e := by
  let m : ℝ := changes (walls C.val) e
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hu : m ≤ 6 := by unfold m changes; exact_mod_cast min_le_left _ _
  have hv : m ≤ (degree (walls C.val) e : ℝ) := by
    unfold m changes; exact_mod_cast min_le_right _ _
  have hh := convexOn_exp.2 (Set.mem_univ (6*r)) (Set.mem_univ (0 : ℝ))
    (show 0 ≤ m/6 by positivity) (show 0 ≤ 1-m/6 by linarith) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,
    show m/6*(6*r) = m*r by ring] at hh
  have he := mul_le_mul_of_nonneg_left hv (extra_nonneg hr)
  unfold extra at he
  change Real.exp (m*r) ≤ _
  unfold extra fee
  linarith

private lemma tilt_hopping (C a b : Basis N) {r t : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    Real.exp (t*shift C r a) * hopping N a b ≤
      (hopping N (flip C a) (flip C b) + (cutMoves C a b + extra r * boost C a b)) *
        Real.exp (t*shift C r b) := by
  let W := walls a.val
  let F := fringe (walls C.val)
  let f (e : Edge) : ℝ := if exchange e a.val = b.val then 1 else 0
  let g (e : Edge) := if exchange e a.val = b.val then fee C e else 0
  let x := Real.exp (t*shift C r a)
  let y := Real.exp (t*shift C r b)
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hh (e : Edge) (_ : e ∈ W) :
      x * f e ≤ (f e + extra r * (if e ∈ F then g e else 0)) * y := by
    by_cases h : exchange e a.val = b.val
    · by_cases hf : e ∈ F
      · have hv := variation C a e
        rw [h] at hv
        let m : ℝ := changes (walls C.val) e
        have hm : 0 ≤ m := Nat.cast_nonneg _
        have hw : t*shift C r a ≤ m*r + t*shift C r b := by
          unfold shift
          have h1 := mul_le_mul_of_nonneg_left hv (mul_nonneg ht.1 hr)
          change t*r*count C a.val ≤ t*r*(count C b.val + m) at h1
          nlinarith only [h1,mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hm hr)]
        have hx : x ≤ Real.exp (m*r)*y := by
          unfold x y; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hw
        simpa [f,g,h,hf] using hx.trans (mul_le_mul_of_nonneg_right (tilt_fee C e hr) hy)
      · have heq : x = y := by unfold x y shift; rw [distant C a e hf,h]
        simp [hf,heq,mul_comm]
    · simp [f,g,h]
  have hu := sum_le_sum hh
  rw [← Finset.mul_sum,← Finset.sum_mul,sum_add_distrib,← Finset.mul_sum,← sum_filter (fun e => e ∈ F) g] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ hy)
  rw [← add_assoc]
  apply add_le_add (cut_hop C a b)
  apply mul_le_mul_of_nonneg_left _ (extra_nonneg hr)
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => ite_nonneg (fee_nonneg _ _) le_rfl)

/-- Rate for a short observation interval of length β. -/
def contourRate (β Δ : ℝ) :=
  β/2 * (Δ - 7/6 * (Real.exp (3*β*(1+Δ)) - 1))

private lemma short_bound (C : Basis N) (hb : 0 < β) (hd : 0 ≤ Δ)
    {γ : ℝ} (hg : β ≤ γ) (E : Finset (Basis N)) (d : ℝ)
    (he : ∀ a ∈ E, ((walls C.val).card : ℝ) - count C a.val ≤ d) :
    ∑ a ∈ E, exp (generator N γ Δ) a a ≤
      Real.exp (-(contourRate β Δ) * (walls C.val).card + 2*tension β Δ*d) * Z N γ Δ := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let M := generator N β Δ
  let r := tension β Δ
  let n : ℝ := (walls C.val).card
  let U := (β/2) • (cutMoves C + extra r • boost C)
  let B := permute C M + U
  let b := γ/β
  let c := β/2 * (n + extra r * (n/6))
  have hr : 0 ≤ r := by unfold r tension; positivity
  have hk : 0 ≤ β/2 := by positivity
  have h₁ : 1 ≤ b := (one_le_div hb).mpr hg
  have h₀ : 0 ≤ b := zero_le_one.trans h₁
  have ha : M.IsSymm := gen_symm N β Δ
  have hs : U.IsSymm := ((cut_symm C).add ((boost_symm C).smul _)).smul _
  have ht : B.IsSymm := (permuted_symm C M ha).add hs
  have hp (i j : Basis N) : 0 ≤ U i j := by
    simp only [U,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact mul_nonneg hk (add_nonneg (sum_nonneg fun _ _ => by split <;> simp)
      (mul_nonneg (extra_nonneg hr) (boost_nonneg C i j)))
  have off := gen_off hb.le N Δ
  have ho : positiveOff B := fun i j h =>
    add_nonneg (off _ _ ((flip C).injective.ne h)) (hp i j)
  have hz : trace (heat B b) ≤ Real.exp (b*c) * trace (heat M b) := by
    have hu (i : Basis N) : ∑ j, (b • U) i j ≤ b*c := by
      simp only [U,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,← Finset.mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (cut_rows C i)
        (mul_le_mul_of_nonneg_left (boost_row C i) (extra_nonneg hr))) hk) h₀
    unfold heat B
    rw [smul_add, ← map_smul, ← trace_permute C (b • M)]
    exact trace_bound _ _ (permuted_symm C _ (ha.smul b)) (hs.smul b)
      (fun i j => mul_nonneg h₀ (hp i j)) hu
  have hx (i : Basis N) (hi : i ∈ E) (j : Basis N) :
      Real.exp ((r*n-2*r*d)/2) * heat M (1/2) i j ≤ heat B (1/2) i j := by
    have hshift : (r*n-2*r*d)/2 ≤ 1/2 * shift C r i := by
      unfold shift n
      linarith only [mul_le_mul_of_nonneg_left (he i hi) hr]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hshift)
      (heat_nonneg M off (by norm_num : (0 : ℝ) ≤ 1/2) i j)) ?_
    apply heat_compare M B off ho (shift C r)
    intro t htime a z
    have hh := mul_le_mul_of_nonneg_left (tilt_hopping C a z hr htime) hk
    simp only [B,M,U,Matrix.add_apply,permute_apply,gen_entry,Matrix.smul_apply,smul_eq_mul]
    by_cases h : a = z
    · subst z
      simp only [↓reduceIte]
      have hq : shift C r a = tension β Δ *
          (((walls a.val).card : ℝ) - (walls (flip C a).val).card) := by rw [loss]; rfl
      linear_combination hh + Real.exp (t * shift C r a) * hq
    · simp only [h,(flip C).injective.ne h,↓reduceIte,sub_zero,add_zero]
      linear_combination hh
  have hu := localize M B ha ht h₁ (fun _ => heat_nonneg M off)
    (heat_nonneg B ho (by norm_num : (0 : ℝ) ≤ 1/2)) hz E hx
  have heq : heat M b = exp (generator N γ Δ) := by
    unfold heat M b generator
    rw [smul_smul,mul_neg,div_mul_cancel₀ _ hb.ne']
  rw [heq] at hu
  rw [show -contourRate β Δ * (walls C.val).card + 2*tension β Δ*d = c - (r*n-2*r*d) by
    unfold c r n extra tension contourRate
    rw [show 6*(β*(1+Δ)/2) = 3*β*(1+Δ) by ring]
    ring]
  exact hu

/-- Short-window estimate on the unmodified equal-time Gibbs state. -/
theorem short_contour (N : ℕ) (hb : 0 < β) (hd : 0 ≤ Δ) {γ : ℝ} (hg : β ≤ γ)
    (t : Finset Edge) (ht : Closed t) :
    contourMass N γ Δ t ≤ Real.exp (-contourRate β Δ) ^ t.card * Z N γ Δ := by
  by_cases hn : (event N t).Nonempty
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨hac,hta⟩ := mem_filter.mp ha
    let C : Basis N := ⟨inside N t,mem_powerset.mpr (filter_subset _ _)⟩
    have hc : walls C.val = t := walls_inside ht
      (hta.trans (walls_subset (mem_powerset.mp hac)))
    have hh := short_bound C hb hd hg (contourStates N t) 0 (fun a ha => by
      unfold count
      rw [hc,inter_eq_right.mpr (mem_filter.mp (mem_subtype.mp ha)).2,sub_self])
    rw [hc] at hh
    rw [mass_diag,← Real.exp_nat_mul,mul_comm _ (-contourRate β Δ)]
    simpa only [mul_zero,add_zero] using hh
  · rw [contourMass,not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact mul_nonneg (by positivity) (Z_pos _ _ _).le

/-- A positive window length for any positive inverse temperature and anisotropy. -/
def observationTime (β Δ : ℝ) :=
  min β (Real.log (1 + 3*Δ/7) / (3*(1+Δ)))

private lemma window_rate (hb : 0 < β) (hd : 0 < Δ) :
    0 < observationTime β Δ ∧ observationTime β Δ * Δ / 4 ≤ contourRate (observationTime β Δ) Δ := by
  let s := observationTime β Δ
  have hs : 0 < s := lt_min hb (div_pos (Real.log_pos (by linarith)) (by positivity))
  have h₂ : s * (3*(1+Δ)) ≤ Real.log (1 + 3*Δ/7) :=
    (le_div_iff₀ (by positivity : 0 < 3*(1+Δ))).mp (min_le_right _ _)
  have he : Real.exp (3*s*(1+Δ)) ≤ 1 + 3*Δ/7 :=
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
  have hr : s*Δ/4 ≤ contourRate s Δ := by
    unfold contourRate
    linarith [mul_le_mul_of_nonneg_left he hs.le]
  exact ⟨hs,hr⟩

/-- All configurations matching at least a fraction 1-η of a prescribed
loop in the box. Extra broken bonds are unrestricted. -/
def partialEvent (N : ℕ) (η : ℝ) (t : Finset Edge) :=
  (configs N).filter fun A => t ⊆ frame (box N) ∧
    (t.card : ℝ) - (walls A ∩ t).card ≤ η * t.card

/-- Equal-time suppression of approximate contours, including all choices
of missing edges in a single estimate. -/
theorem partial_decay (N : ℕ) (hb : 0 < β) (hd : 0 < Δ) (η : ℝ)
    (t : Finset Edge) (ht : Closed t) :
    (∑ A ∈ partialEvent N η t, gibbsWeight N β Δ A) ≤
      Real.exp (-(observationTime β Δ * (Δ/4 - (1+Δ)*η)) * t.card) * Z N β Δ := by
  by_cases hf : t ⊆ frame (box N)
  · let C : Basis N := ⟨inside N t,mem_powerset.mpr (filter_subset _ _)⟩
    have hc : walls C.val = t := walls_inside ht hf
    let E := (partialEvent N η t).subtype (· ∈ configs N)
    obtain ⟨hs,hr⟩ := window_rate hb hd
    have hh := short_bound C hs hd.le (min_le_left β _) E (η * t.card) (fun a ha => by
      unfold count
      rw [hc]
      exact (mem_filter.mp (mem_subtype.mp ha)).2.2)
    rw [hc] at hh
    rw [← sum_subtype_of_mem (s := partialEvent N η t) (p := (· ∈ configs N)) _
      (fun x hx => (mem_filter.mp hx).1)]
    refine le_trans (le_of_eq ?_) (hh.trans ?_)
    · exact sum_congr rfl fun i _ => by simp [gibbsWeight]
    · apply mul_le_mul_of_nonneg_right _ (Z_pos _ _ _).le
      apply Real.exp_le_exp.mpr
      unfold tension
      linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg t.card)]
  · have he : partialEvent N η t = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hf (mem_filter.mp h).2.1
    rw [he,sum_empty]
    exact mul_nonneg (Real.exp_pos _).le (Z_pos _ _ _).le

/-- Every specified closed contour is exponentially suppressed at equal
time, with a strictly positive rate independent of the box and contour. -/
theorem perimeter_decay (hb : 0 < β) (hd : 0 < Δ) :
    0 < observationTime β Δ * Δ / 4 ∧
    ∀ (N : ℕ) (t : Finset Edge), Closed t →
      contourMass N β Δ t ≤ Real.exp (-(observationTime β Δ * Δ / 4) * t.card) * Z N β Δ := by
  let s := observationTime β Δ
  obtain ⟨hs,hr⟩ := window_rate hb hd
  have h₁ : s ≤ β := min_le_left _ _
  refine ⟨div_pos (mul_pos hs hd) (by norm_num),?_⟩
  intro N t ht
  apply (short_contour N hs hd.le h₁ t ht).trans
  rw [← Real.exp_nat_mul,mul_comm (-(observationTime β Δ * Δ / 4))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (neg_le_neg hr) (by positivity))) (Z_pos N β Δ).le

end
end QM.ManyBody.XXZ
