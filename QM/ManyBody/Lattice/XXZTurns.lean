/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZContour

/-!
# Counting contours by turns and repeated direction blocks

## Main results

* `partial_rare` also covers rough walls that approximate low-turn loops.
* `block_tail` controls all block descriptions, even with arbitrarily many turns.
* Count nonbacktracking square-lattice walks with a budget for changes of axis.
* Sum the equal-time probability of long contours with few turns around a site.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.Ising Finset
open scoped Classical
noncomputable section

/-- Edges through v on a single axis. -/
private def axis (v : Point) (b : Bool) : Finset Edge :=
  {(b,v), if b then (true,v.1,v.2-1) else (false,v.1-1,v.2)}

private lemma axis_card (v : Point) (b : Bool) : (axis v b).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

private lemma axis_incident (v : Point) (b : Bool) (e : Edge) :
    e ∈ axis v b ↔ e ∈ incident v ∧ e.1 = b := by
  rcases e with ⟨c,x,y⟩
  cases b <;> cases c <;> simp [axis,incident]

private lemma arrival (v : Point) (e : Edge) (_h : e ∈ incident v) :
    e ∈ incident (Ising.next v e) := by
  rw [mem_incident] at _h ⊢
  unfold Ising.next
  split <;> simp

/-- Start at v after traversing d. Each change of axis costs one unit of k.
At the final vertex w the turn back onto the initial edge is free. -/
def turnWalk : ℕ → ℝ → Point → Point → Edge → Finset (Finset Edge)
  | 0, k, v, w, _ => if v = w ∧ 0 ≤ k then {∅} else ∅
  | n+1, k, v, w, d =>
    (((axis v d.1).erase d).biUnion fun e =>
      (turnWalk n k (Ising.next v e) w e).image (insert e)) ∪
    ((axis v (!d.1)).biUnion fun e =>
      (turnWalk n (k-1) (Ising.next v e) w e).image (insert e))

/-- The factor per step can be arbitrarily close to one by increasing the
price λ of a turn, at the expense of the factor exp(λk). -/
theorem turn_count {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (k : ℝ) (v w : Point) (d : Edge)
    (hd : d ∈ incident v) :
    ((turnWalk n k v w d).card : ℝ) ≤ Real.exp (l*k) * (1+2*Real.exp (-l))^n := by
  induction n generalizing k v d with
  | zero =>
    rw [turnWalk,pow_zero,mul_one]
    split
    · rename_i h
      simpa using Real.one_le_exp_iff.mpr (mul_nonneg hl h.2)
    · simp [le_of_lt (Real.exp_pos _)]
  | succ n ih =>
    let q := 1 + 2 * Real.exp (-l)
    have bound (S : Finset Edge) (hs : S ⊆ incident v) (a : ℝ) :
        (((S.biUnion fun e => (turnWalk n a (Ising.next v e) w e).image (insert e)).card) : ℝ) ≤
          S.card * (Real.exp (l*a) * q^n) := by
      refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
      rw [Nat.cast_sum]
      apply le_trans _ (show (∑ _ ∈ S, Real.exp (l*a)*q^n) ≤ _ by simp)
      exact sum_le_sum fun e he => (Nat.cast_le.mpr card_image_le).trans
        (ih _ _ _ (arrival v e (hs he)))
    have ha : d ∈ axis v d.1 := (axis_incident _ _ _).mpr ⟨hd,rfl⟩
    have hc : (((axis v d.1).erase d).card : ℝ) ≤ 1 := by
      rw [card_erase_of_mem ha]
      have := axis_card v d.1
      exact_mod_cast (show (axis v d.1).card - 1 ≤ 1 by omega)
    have ht : ((axis v (!d.1)).card : ℝ) ≤ 2 := by exact_mod_cast axis_card v (!d.1)
    have hs (b : Bool) : axis v b ⊆ incident v := fun e he => ((axis_incident _ _ _).mp he).1
    rw [turnWalk]
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine le_trans (add_le_add (bound _ ((erase_subset _ _).trans (hs d.1)) k)
      (bound _ (hs (!d.1)) (k-1))) ?_
    have hq : 0 < q := by unfold q; positivity
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
      (mul_le_mul_of_nonneg_right ht (by positivity))) ?_
    rw [show l*(k-1) = l*k + -l by ring,Real.exp_add,pow_succ]
    unfold q
    exact le_of_eq (by ring)

/-- Affordable fraction of turns at perimeter decay rate c. -/
def turnDensity (c : ℝ) := c / (4 * Real.log (1 + 8/c))

lemma turnDensity_pos {c : ℝ} (hc : 0 < c) : 0 < turnDensity c :=
  div_pos hc (mul_pos (by norm_num) (Real.log_pos (by
    linarith [show 0 < 8/c by positivity])))

/-- Root the contour on a leftward crossing of the observation ray.
The cardinality check excludes trails using repeated edges. -/
def sparseLoops (p : Point) (i : ℕ) (ρ : ℝ) :=
  ((Icc (p.1 - (i : ℤ)) p.1).biUnion fun x =>
    let e : Edge := (true,x,p.2)
    (turnWalk (2*i+3) (ρ * (2*i+4 : ℕ)) (tip e) e.2 e).image (insert e)).filter
      fun t => Closed t ∧ spin t p ≠ 0 ∧ t.card = 2*i+4

theorem sparse_count {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ≤ turnDensity c) (p : Point) (i : ℕ) :
    ((sparseLoops p i ρ).card : ℝ) ≤
      (i+1 : ℝ) * Real.exp (c/2 * (2*i+4 : ℕ)) := by
  let l := Real.log (1 + 8/c)
  have hl : 0 < l := Real.log_pos (by linarith [show 0 < 8/c by positivity])
  have he : 1 + 2 * Real.exp (-l) ≤ Real.exp (c/4) := by
    rw [Real.exp_neg,show Real.exp l = 1+8/c from Real.exp_log (by positivity)]
    have hh : 2 * (1+8/c)⁻¹ ≤ c/4 := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      field_simp
      linarith
    linarith [Real.add_one_le_exp (c/4)]
  let n := 2*i+4
  have hw (x : ℤ) :
      let e : Edge := (true,x,p.2)
      ((turnWalk (2*i+3) (ρ * n) (tip e) e.2 e).card : ℝ) ≤
        Real.exp (c/2 * n) := by
    intro e
    refine (turn_count hl.le _ _ _ _ _ ((mem_incident _ _).mpr (.inr rfl))).trans ?_
    have hpow : (1+2*Real.exp (-l))^(2*i+3) ≤ Real.exp (c/4)^n :=
      (pow_le_pow_left₀ (by positivity) he _).trans
        (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) (by unfold n; omega))
    apply le_trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg n)) hl.le) _) ?_
    change l * (c/(4*l) * n) + _ ≤ _
    exact le_of_eq (by field_simp; ring)
  unfold sparseLoops
  refine le_trans (Nat.cast_le.mpr ((card_filter_le _ _).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  let S := Icc (p.1 - (i : ℤ)) p.1
  have hs : S.card = i+1 := by unfold S; rw [Int.card_Icc]; omega
  apply le_trans _ (show (∑ _ ∈ S, Real.exp (c/2 * n)) ≤ _ by simp [hs,n])
  exact sum_le_sum fun x _ => (Nat.cast_le.mpr card_image_le).trans (hw x)

private lemma no_budget (n : ℕ) {k : ℝ} (hk : k < 0) (v w : Point) (d : Edge) :
    turnWalk n k v w d = ∅ := by
  induction n generalizing k v d with
  | zero => simp [turnWalk,hk.not_ge]
  | succ n ih => ext; simp [turnWalk,ih hk,ih (show k-1 < 0 by linarith)]

private lemma no_return (n : ℕ) {k : ℝ} (hk : k < 1) (x y z : ℤ) (hz : z ≤ y) :
    turnWalk n k (x,y+1) (x,z) (true,x,y) = ∅ := by
  induction n generalizing y with
  | zero => simp [turnWalk,show y+1 ≠ z by omega]
  | succ n ih =>
    rw [turnWalk]
    have hs : (axis (x,y+1) true).erase (true,x,y) = {(true,x,y+1)} := by
      ext e
      simp [axis]
      grind
    simp only [hs,no_budget n (show k-1 < 0 by linarith),image_empty,singleton_biUnion]
    simpa [Ising.next,tip] using ih (y+1) (by omega)

private lemma sparse_empty (p : Point) (i : ℕ) (ρ : ℝ)
    (h : ρ * (2*i+4 : ℕ) < 1) : sparseLoops p i ρ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp (mem_filter.mp ht).1
  simp only [tip,no_return (2*i+3) h x p.2 p.2 le_rfl,image_empty,notMem_empty] at hx

lemma union_weight {α ι : Type} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (S : Finset ι) (T : ι → Finset α) :
    ∑ a ∈ S.biUnion T, w a ≤ ∑ i ∈ S, ∑ a ∈ T i, w a := by
  exact sum_biUnion_le_of_nonneg hw S T

/-- Some surrounding closed trail with perimeter at least 2L+4 and
turn fraction at most ρ is present at the observation time. -/
def sparseEvent (N : ℕ) (p : Point) (ρ : ℝ) (L : ℕ) :=
  (Ico L (frame (box N)).card).biUnion fun i =>
    (sparseLoops p i ρ).biUnion (event N)

private def familyEvent (N : ℕ) (F : Finset Edge → Finset (Finset Point))
    (p : Point) (ρ : ℝ) (L : ℕ) :=
  (Ico L (frame (box N)).card).biUnion fun i => (sparseLoops p i ρ).biUnion F

private lemma layer_bound (F : Finset Edge → Finset (Finset Point)) {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ≤ turnDensity c)
    (p : Point) (i : ℕ) (N : ℕ) (β Δ : ℝ)
    (h : ∀ t, Closed t → (∑ A ∈ F t, gibbsWeight N β Δ A) ≤ Real.exp (-c * t.card) * Z N β Δ) :
    ∑ t ∈ sparseLoops p i ρ, (∑ A ∈ F t, gibbsWeight N β Δ A) ≤
      ((i+1 : ℝ) * Real.exp (-c * i)) * Z N β Δ := by
  let n := 2*i+4
  have hz := (Z_pos N β Δ).le
  calc
    _ ≤ ∑ _ ∈ sparseLoops p i ρ, Real.exp (-c * n) * Z N β Δ := by
      apply sum_le_sum
      intro t ht
      obtain ⟨_,hcl,_,he⟩ := mem_filter.mp ht
      simpa only [he,n] using h t hcl
    _ = ((sparseLoops p i ρ).card : ℝ) * (Real.exp (-c * n) * Z N β Δ) := by simp
    _ ≤ ((i+1 : ℝ) * Real.exp (c/2*n)) * (Real.exp (-c*n) * Z N β Δ) :=
      mul_le_mul_of_nonneg_right (sparse_count hc hρ p i) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, mul_assoc (i+1 : ℝ), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ hz
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      unfold n
      push_cast
      linarith

private lemma family_tail (F : Finset Edge → Finset (Finset Point)) {β Δ c ρ : ℝ} (hb : 0 ≤ β) (hc : 0 < c) (hρ : ρ ≤ turnDensity c)
    (N : ℕ) (p : Point) (L : ℕ)
    (h : ∀ t, Closed t → (∑ A ∈ F t, gibbsWeight N β Δ A) ≤ Real.exp (-c * t.card) * Z N β Δ) :
    (∑ A ∈ familyEvent N F p ρ L, gibbsWeight N β Δ A) / Z N β Δ ≤
      (1+4/c) * Real.exp (-c/4)^L * (1-Real.exp (-c/2))⁻¹ := by
  let S := Ico L (frame (box N)).card
  let W := gibbsWeight N β Δ
  let r := Real.exp (-c/2)
  let D := (1+4/c) * Real.exp (-c/4)^L
  have hw := nonnegative_weight N hb Δ
  have hz := Z_pos N β Δ
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg : ∑ i ∈ S, r^i ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.le hr']
    exact (summable_geometric_of_lt_one hr.le hr').sum_le_tsum S (fun _ _ => by positivity)
  have he (i : ℕ) (hi : i ∈ S) : (i+1 : ℝ) * Real.exp (-c*i) ≤ D * r^i := by
    have hu : (i+1 : ℝ) ≤ (1+4/c) * Real.exp (c/4*i) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
      field_simp
      nlinarith [show 0 ≤ c * i by positivity]
    refine le_trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le) ?_
    unfold D r
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hil : (L : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    nlinarith
  apply (div_le_iff₀ hz).mpr
  refine (union_weight W hw S (fun i => (sparseLoops p i ρ).biUnion F)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ D by unfold D; positivity)) hz.le)
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  exact (union_weight W hw (sparseLoops p i ρ) F).trans
    ((layer_bound F hc hρ p i N β Δ h).trans (mul_le_mul_of_nonneg_right (he i hi) hz.le))

/-- Uniform tail estimate for all low-turn contours above a length cutoff. -/
theorem sparse_tail {β Δ c ρ : ℝ} (hb : 0 ≤ β) (hc : 0 < c) (hρ : ρ ≤ turnDensity c)
    (N : ℕ) (p : Point) (L : ℕ)
    (h : ∀ t, Closed t → contourMass N β Δ t ≤ Real.exp (-c * t.card) * Z N β Δ) :
    (∑ A ∈ sparseEvent N p ρ L, gibbsWeight N β Δ A) / Z N β Δ ≤
      (1+4/c) * Real.exp (-c/4)^L * (1-Real.exp (-c/2))⁻¹ := by
  exact family_tail (event N) hb hc hρ N p L h

open Filter Topology

private lemma family_rare {β Δ ε c : ℝ} (hb : 0 < β) (hc : 0 < c) (hε : 0 < ε)
    (F : ℕ → Finset Edge → Finset (Finset Point))
    (hh : ∀ N t, Closed t → (∑ A ∈ F N t, gibbsWeight N β Δ A) ≤
      Real.exp (-c * t.card) * Z N β Δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N : ℕ) (p : Point),
      (∑ A ∈ familyEvent N (F N) p ρ 0, gibbsWeight N β Δ A) / Z N β Δ < ε := by
  have ht : Tendsto (fun L : ℕ => (1+4/c) * Real.exp (-c/4)^L * (1-Real.exp (-c/2))⁻¹)
      atTop (𝓝 0) := by
    have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c/4)).le
      (Real.exp_lt_one_iff.mpr (by linarith))
    simpa using (hu.const_mul (1+4/c)).mul_const (1-Real.exp (-c/2))⁻¹
  obtain ⟨L,hL⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let ρ := min (turnDensity c) (1 / (2*(L : ℝ)+4))
  have hp : 0 < ρ := lt_min (turnDensity_pos hc) (by positivity)
  refine ⟨ρ,hp,?_⟩
  intro N p
  have he : familyEvent N (F N) p ρ 0 ⊆ familyEvent N (F N) p ρ L := by
    intro A ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    refine mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨?_,(mem_Ico.mp hi).2⟩,h⟩
    by_contra! hlt
    have hu : ρ * (2*i+4 : ℕ) < 1 := by
      have hh' : ρ * (2*(L : ℝ)+4) ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 2*(L : ℝ)+4)).mp (min_le_right _ _)
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hp) hh'
      push_cast
      linarith [show (i : ℝ) < L by exact_mod_cast hlt]
    rw [sparse_empty p i ρ hu] at h
    simp at h
  refine lt_of_le_of_lt ?_ hL
  refine le_trans ?_ (family_tail (F N) hb.le hc (show ρ ≤ turnDensity c from min_le_left _ _)
    N p L (hh N))
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg he
    (fun A _ _ => nonnegative_weight N hb.le Δ A)) (Z_pos N β Δ).le

/-- At fixed positive temperature and anisotropy the total probability of
surrounding contours with sufficiently few turns is arbitrarily small.
The same positive turn fraction works for all sites, lengths and volumes. -/
theorem sparse_rare {β Δ ε : ℝ} (hb : 0 < β) (hd : 0 < Δ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N : ℕ) (p : Point),
      (∑ A ∈ sparseEvent N p ρ 0, gibbsWeight N β Δ A) / Z N β Δ < ε := by
  obtain ⟨hc,hh⟩ := perimeter_decay hb hd
  exact family_rare hb hc hε event hh

/-- Some surrounding low-turn loop in the frame is present up to a
fraction η of missing bonds, with no constraint on the actual wall turns. -/
def nearSparse (N : ℕ) (p : Point) (ρ η : ℝ) :=
  (Ico 0 (frame (box N)).card).biUnion fun i =>
    (sparseLoops p i ρ).biUnion (partialEvent N η)

/-- A positive mismatch tolerance independent of volume and temperature
can be fixed before asking for arbitrarily small probability. -/
theorem partial_rare {β Δ ε η : ℝ} (hb : 0 < β) (hd : 0 < Δ) (hε : 0 < ε)
    (hη : (1+Δ)*η < Δ/4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N : ℕ) (p : Point),
      (∑ A ∈ nearSparse N p ρ η, gibbsWeight N β Δ A) / Z N β Δ < ε := by
  have hs : 0 < observationTime β Δ := pos_of_mul_pos_left
    (by linarith [(perimeter_decay hb hd).1] : 0 < observationTime β Δ * Δ) hd.le
  exact family_rare hb (mul_pos hs (sub_pos.mpr hη)) hε (fun N => partialEvent N η)
    (fun N => partial_decay N hb hd η)

/-- A surrounding candidate for which no rooted traversal fits the turn budget. -/
def roughEvent (N : ℕ) (p : Point) (ρ : ℝ) :=
  (range (frame (box N)).card).biUnion fun i =>
    ((loops p i).filter fun t => spin t p ≠ 0 ∧ t ∉ sparseLoops p i ρ).biUnion (event N)

private lemma split_contours (N : ℕ) (p : Point) (ρ : ℝ) :
    bad N p ⊆ sparseEvent N p ρ 0 ∪ roughEvent N p ρ := by
  intro A ha
  obtain ⟨i,hi,t,hl,hs,he⟩ := surrounding_loop N p ha
  by_cases h : t ∈ sparseLoops p i ρ
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp hi⟩,
      mem_biUnion.mpr ⟨t,h,he⟩⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,
      mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨hl,hs,h⟩,he⟩⟩)

/-- Only contours with a positive density of turns can contribute more than
ε to the loss of magnetization, uniformly in the observation site and box. -/
theorem moment_of_rough {β Δ ε : ℝ} (hb : 0 < β) (hd : 0 < Δ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N : ℕ) (p : Point),
      1/2 - ε - (∑ A ∈ roughEvent N p ρ, gibbsWeight N β Δ A) / Z N β Δ <
        pinnedMoment N p β Δ := by
  obtain ⟨ρ,hρ,hh⟩ := sparse_rare hb hd hε
  refine ⟨ρ,hρ,?_⟩
  intro N p
  let w := gibbsWeight N β Δ
  let S := sparseEvent N p ρ 0
  let R := roughEvent N p ρ
  have hw : ∀ A, 0 ≤ w A := nonnegative_weight N hb.le Δ
  have hu : ∑ A ∈ bad N p, w A ≤ (∑ A ∈ S, w A) + ∑ A ∈ R, w A := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (split_contours N p ρ)
      (fun A _ _ => hw A)) ?_
    exact sum_union_le_of_nonneg hw S R
  have he := div_le_div_of_nonneg_right hu (Z_pos N β Δ).le
  rw [add_div] at he
  unfold pinnedMoment
  unfold w S R at he
  linarith [hh N p]
/-- A list of d direction blocks of width k and the indices of successive
blocks. The last block may be truncated when tracing n steps. -/
abbrev BlockCode (n k d : ℕ) :=
  (Fin d → Fin k → Fin 4) × (Fin (n/k+1) → Fin d)

/-- Number of descriptions, including the dictionary itself. -/
def codeCount (n k d : ℕ) := (4^k)^d * d^(n/k+1)

private lemma codes_card (n k d : ℕ) :
    Fintype.card (BlockCode n k d) = codeCount n k d := by
  simp [BlockCode,codeCount]

private def readCode {n k d : ℕ} (a : BlockCode n k d) (j : ℕ) : Fin 4 :=
  if h : j/k < n/k+1 ∧ j%k < k then
    a.1 (a.2 ⟨j/k,h.1⟩) ⟨j%k,h.2⟩
  else 0

private def stepEdge (v : Point) (b : Fin 4) : Edge :=
  if b = 0 then (true,v) else if b = 1 then (false,v)
  else if b = 2 then (true,v.1,v.2-1) else (false,v.1-1,v.2)

private def follow (f : ℕ → Fin 4) (v : Point) : ℕ → Point × Finset Edge
  | 0 => (v,∅)
  | j+1 =>
    let z := follow f v j
    let e := stepEdge z.1 (f j)
    (Ising.next z.1 e,insert e z.2)

/-- Trace a direction word from a vertex on the observation ray.
Directions 0,1,2,3 mean up, right, down, left in the dual lattice. -/
def decodeLoop {n k d : ℕ} (v : Point) (a : BlockCode n k d) :=
  (follow (readCode a) v n).2

/-- All surrounding closed sets of perimeter 2i+4 representable with
the specified block width and dictionary size. -/
def blockLoops (p : Point) (i k d : ℕ) :=
  let n := 2*i+4
  ((Icc (p.1 - (i : ℤ)) p.1).biUnion fun x =>
    (univ : Finset (BlockCode n k d)).image (decodeLoop (x,p.2))).filter
      fun t => Closed t ∧ spin t p ≠ 0 ∧ t.card = n

theorem block_count (p : Point) (i k d : ℕ) :
    (blockLoops p i k d).card ≤ (i+1) * codeCount (2*i+4) k d := by
  let S := Icc (p.1 - (i : ℤ)) p.1
  have hs : S.card = i+1 := by unfold S; rw [Int.card_Icc]; omega
  unfold blockLoops
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  refine le_trans ?_ (show (∑ _ ∈ S, codeCount (2*i+4) k d) ≤ _ by simp [hs])
  exact sum_le_sum fun _ _ => card_image_le.trans (by rw [card_univ,codes_card])

/-- Description count with overhead for the starting vertex, two
adaptive parameters and the summable allocation over perimeters. -/
def blockCost (i k d : ℕ) : ℝ :=
  let n := 2*i+4
  Real.log (((i+1) * codeCount n k d : ℕ) * (n : ℝ)^2 * (i+1 : ℝ) * (i+2 : ℝ))

/-- The measured walls cover a fraction 1-η of a loop whose description
saves at least s natural units against the perimeter exponent c. Both
block width and number of words may be selected after observation. -/
def blockEvent (N : ℕ) (p : Point) (η c s : ℝ) :=
  (range (frame (box N)).card).biUnion fun i =>
    let n := 2*i+4
    (range n).biUnion fun a =>
      (range n).biUnion fun b =>
        if blockCost i (a+1) (b+1) + s ≤ c * n then
          (blockLoops p i (a+1) (b+1)).biUnion (partialEvent N η)
        else ∅

private lemma block_layer (N : ℕ) (p : Point) {β Δ η c s : ℝ} (hb : 0 < β)
    (h : ∀ t, Closed t → (∑ A ∈ partialEvent N η t, gibbsWeight N β Δ A) ≤
      Real.exp (-c * t.card) * Z N β Δ) (i a b : ℕ) :
    let n := 2*i+4
    let E := if blockCost i (a+1) (b+1) + s ≤ c * n then
        (blockLoops p i (a+1) (b+1)).biUnion (partialEvent N η) else ∅
    (∑ A ∈ E, gibbsWeight N β Δ A) ≤
      Real.exp (-s) * Z N β Δ / ((n : ℝ)^2 * (i+1 : ℝ) * (i+2 : ℝ)) := by
  intro n E
  have hz := Z_pos N β Δ
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  unfold E
  split
  · rename_i ht
    let B := blockLoops p i (a+1) (b+1)
    let m : ℝ := ((i+1) * codeCount n (a+1) (b+1) : ℕ)
    let u := (n : ℝ)^2 * (i+1 : ℝ) * (i+2 : ℝ)
    have hm : 0 < m := by unfold m codeCount; positivity
    have hu : 0 < u := by unfold u; positivity
    have he : m * u * Real.exp (-c*n) ≤ Real.exp (-s) := by
      have hh : Real.log (m*u) + s ≤ c*n := by
        simpa only [blockCost,m,u,n,mul_assoc] using ht
      rw [← Real.exp_log (mul_pos hm hu),← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine (union_weight _ (nonnegative_weight N hb.le Δ) B (partialEvent N η)).trans ?_
    calc
      _ ≤ ∑ _ ∈ B, Real.exp (-c*n) * Z N β Δ := by
        refine sum_le_sum fun t ht' => ?_
        obtain ⟨_,hcl,_,heq⟩ := mem_filter.mp ht'
        simpa only [heq,n] using h t hcl
      _ ≤ m * (Real.exp (-c*n) * Z N β Δ) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (block_count _ _ _ _)) (by positivity)
      _ ≤ _ := by
        apply (le_div_iff₀ hu).mpr
        linarith only [mul_le_mul_of_nonneg_right he hz.le]
  · rw [sum_empty]
    positivity

/-- Rate after allowing a fraction η of the prescribed bonds to be absent. -/
def overlapRate (β Δ η : ℝ) := observationTime β Δ * (Δ/4 - (1+Δ)*η)

/-- Simultaneous bound over all lengths, starting vertices, block widths,
dictionary sizes, dictionaries and concatenations. -/
theorem block_tail (N : ℕ) (p : Point) {β Δ : ℝ} (hb : 0 < β) (hd : 0 < Δ)
    (η s : ℝ) :
    (∑ A ∈ blockEvent N p η (overlapRate β Δ η) s, gibbsWeight N β Δ A) / Z N β Δ ≤
      Real.exp (-s) := by
  let w := gibbsWeight N β Δ
  let M := (frame (box N)).card
  let z := Real.exp (-s) * Z N β Δ
  let f (i : ℕ) := z / (i+1 : ℝ)
  have hz : 0 < z := mul_pos (Real.exp_pos _) (Z_pos _ _ _)
  have hw : ∀ A, 0 ≤ w A := nonnegative_weight N hb.le Δ
  have hh : ∑ i ∈ range M, (f i - f (i+1)) ≤ z := by
    rw [sum_range_sub',show f 0 = z by simp [f]]
    exact sub_le_self _ (by unfold f; positivity)
  apply (div_le_iff₀ (Z_pos N β Δ)).mpr
  unfold blockEvent
  refine (union_weight w hw _ _).trans (le_trans ?_ hh)
  apply sum_le_sum
  intro i _
  let n := 2*i+4
  let y := z / ((n : ℝ)^2 * (i+1 : ℝ) * (i+2 : ℝ))
  have he : (∑ _ ∈ range n, ∑ _ ∈ range n, y) = f i - f (i+1) := by
    have hn : 0 < (n : ℝ) := by unfold n; positivity
    simp only [sum_const,card_range,nsmul_eq_mul,y,f,Nat.cast_add,Nat.cast_one]
    rw [show (i : ℝ)+1+1 = i+2 by ring]
    field_simp
    ring
  refine (union_weight w hw _ _).trans (le_of_le_of_eq ?_ he)
  refine sum_le_sum fun a _ => (union_weight w hw _ _).trans ?_
  exact sum_le_sum fun b _ => block_layer (s := s) N p hb (partial_decay N hb hd η) i a b

private lemma cost_upper (i k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    let n : ℕ := 2*i+4
    blockCost i k d ≤ 5 * Real.log n + (d : ℝ)*k*Real.log 4 + Real.log d +
      (Real.log d / k) * n := by
  intro n
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have h₁ : Real.log (i+1 : ℝ) ≤ Real.log n := Real.log_le_log (by positivity)
    (by unfold n; push_cast; linarith)
  have h₂ : Real.log (i+2 : ℝ) ≤ Real.log n := Real.log_le_log (by positivity)
    (by unfold n; push_cast; linarith)
  have hq : (↑(n/k) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  have h₃ : (↑(n/k) : ℝ) * Real.log d ≤ Real.log d / k * n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (k : ℝ))]
    have hh : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    linarith only [mul_le_mul_of_nonneg_left hq hh]
  change Real.log (((i+1) * codeCount n k d : ℕ) * (n : ℝ)^2 * (i+1 : ℝ) * (i+2 : ℝ)) ≤ _
  unfold codeCount
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  push_cast
  linarith only [h₁,h₂,h₃]

/-- Every fixed width k and dictionary size d with log d < ck
qualifies at all sufficiently large perimeters, for any target saving s. -/
theorem block_eventually {k d : ℕ} (hk : 0 < k) (hd : 0 < d) {c : ℝ}
    (hc : Real.log d / k < c) (s : ℝ) :
    ∀ᶠ i : ℕ in atTop, blockCost i k d + s ≤ c * (2*i+4 : ℕ) := by
  let a := (c - Real.log d / k) / 10
  have ha : 0 < a := by unfold a; linarith
  let B := (d : ℝ)*k*Real.log 4 + Real.log d + s - 5 * Real.log a
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B/a))] with i hi
  let n := 2*i+4
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have h₁ := Real.log_le_sub_one_of_pos (mul_pos ha hn)
  rw [Real.log_mul ha.ne' hn.ne'] at h₁
  have h₂ : B ≤ a * n := by
    have hh : B / a ≤ (n : ℝ) := hi.trans (by unfold n; push_cast; linarith)
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hh
  have h₃ := mul_pos ha hn
  have hu := cost_upper i k d hk hd
  change blockCost i k d + s ≤ c * n
  unfold B at h₂
  dsimp only at hu
  unfold a at h₁ h₂ h₃
  linarith only [hu,h₁,h₂,h₃]

/-- For each fixed dictionary budget below the rate, all sufficiently
long representable loops are simultaneously rare, uniformly in volume. -/
theorem long_blocks {β Δ η : ℝ} (hb : 0 < β) (hd : 0 < Δ)
    {k d : ℕ} (hk : 0 < k) (hm : 0 < d)
    (hc : Real.log d / k < overlapRate β Δ η) (s : ℝ) :
    ∃ L : ℕ, ∀ (N : ℕ) (p : Point),
      (∑ A ∈ (Ico L (frame (box N)).card).biUnion (fun i =>
        (blockLoops p i k d).biUnion (partialEvent N η)), gibbsWeight N β Δ A) /
          Z N β Δ ≤ Real.exp (-s) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (block_eventually hk hm hc s)
  refine ⟨L+k+d,fun N p => le_trans ?_ (block_tail N p hb hd η s)⟩
  apply div_le_div_of_nonneg_right _ (Z_pos N β Δ).le
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ => nonnegative_weight N hb.le Δ A)
  intro A h
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  refine mem_biUnion.mpr ⟨i,mem_range.mpr h₂,mem_biUnion.mpr
    ⟨k-1,mem_range.mpr (by omega),mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩⟩⟩
  simpa only [Nat.sub_add_cancel hk,Nat.sub_add_cancel hm,ite_eq_left (hL i (by omega))] using ha

end
end QM.ManyBody.XXZ
