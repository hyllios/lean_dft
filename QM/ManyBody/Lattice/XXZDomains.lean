/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZTurns

/-!
# Closed walls and short domains of the pinned XXZ magnet

## Main results

* Counting closed walls in the classical comparison gives the gap exponent
  in an upper bound on the density of broken bonds.
* Short contours of arbitrary shape are controlled after averaging over sites.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.Ising Finset
open scoped Classical
noncomputable section

private def pool (N : ℕ) :=
  (box N).biUnion fun p => (range (frame (box N)).card).biUnion (loops p)

/-- Peel closed trails until no edges remain. The sum of lengths is exact. -/
private lemma peel (N : ℕ) (s : Finset Edge) (hs : Closed s) (hf : s ⊆ frame (box N)) :
    ∃ F ⊆ pool N, F.biUnion id = s ∧ ∑ t ∈ F, t.card = s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = ∅
    · exact ⟨∅,empty_subset _,by simp [h]⟩
    have hn : (inside N s).Nonempty := by
      by_contra! hz
      have hh := walls_inside hs hf
      rw [hz] at hh
      exact h (by simpa [walls,frame] using hh.symm)
    obtain ⟨p,hp⟩ := hn
    obtain ⟨hb,hp⟩ := mem_filter.mp hp
    obtain ⟨t,ht,hcl,_,i,hi,hw⟩ := contour hs hp
    have hm : t ∈ pool N := by
      have := card_le_card (ht.trans hf)
      exact mem_biUnion.mpr ⟨p,hb,mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
        mem_filter.mpr ⟨hw,hcl,hi⟩⟩⟩
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < t.card by omega)
    have hlt : s \ t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (ht he))).2 he⟩
    obtain ⟨F,hF,hu,hc⟩ := ih _ hlt (closed_sdiff hs hcl ht) (sdiff_subset.trans hf)
    have hn : t ∉ F := by
      intro hx
      have hh : e ∈ F.biUnion id := mem_biUnion.mpr ⟨t,hx,he⟩
      rw [hu] at hh
      exact (mem_sdiff.mp hh).2 he
    refine ⟨insert t F,insert_subset hm hF,?_,?_⟩
    · rw [biUnion_insert,hu,id_eq,union_sdiff_of_subset ht]
    · rw [sum_insert hn,hc,card_sdiff_of_subset ht]
      have := card_le_card ht
      omega

private lemma gas_product (N : ℕ) (q : ℝ) (hq : 0 < q) :
    ∑ a : Basis N, q ^ (walls a.val).card ≤ ∏ t ∈ pool N, (1 + q ^ t.card) := by
  choose F hF hu hc using fun a : Basis N =>
    peel N (walls a.val) (walls_closed _) (walls_subset (mem_powerset.mp a.property))
  have hi : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    rw [← inside_walls (mem_powerset.mp a.property),← inside_walls (mem_powerset.mp b.property),
      ← hu a,hab,hu]
  have hs : univ.image F ⊆ (pool N).powerset := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (hF a)
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    prod_nonneg fun _ _ => by positivity))
  rw [sum_image hi.injOn]
  exact sum_le_sum fun a _ => by rw [prod_pow_eq_pow_sum,hc]

private lemma pool_weight (N : ℕ) {q : ℝ} (hq : 0 < q) (hu : q ≤ 1/6) :
    ∑ t ∈ pool N, q ^ t.card ≤ (box N).card * (18 * q^4) := by
  let w (t : Finset Edge) := q ^ t.card
  have hw (t : Finset Edge) : 0 ≤ w t := by unfold w; positivity
  let R := range (frame (box N)).card
  apply (union_weight w hw (box N) (fun p => R.biUnion (loops p))).trans
  apply le_trans _ (show (∑ _ ∈ box N, 18*q^4) ≤ _ by simp)
  apply sum_le_sum
  intro p _
  apply (union_weight w hw R (loops p)).trans
  calc
    _ ≤ ∑ i ∈ R, 9*q^4 * (1/2 : ℝ)^i := by
      apply sum_le_sum
      intro i _hi
      have hi : ((loops p i).card : ℝ) ≤ ((i : ℝ)+1) * 3^(2*i+2) := by
        exact_mod_cast (card_filter_le _ _).trans (candidate_count p i)
      have hd : (i : ℝ)+1 ≤ (2 : ℝ)^i := by
        clear _hi hi
        induction i with
        | zero => norm_num
        | succ j ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) j]
      calc
        _ = ∑ _ ∈ loops p i, q^(2*i+4) := by
          apply sum_congr rfl
          intro t ht
          unfold w
          rw [(mem_filter.mp ht).2.2]
        _ ≤ (2^i * 3^(2*i+2)) * q^(2*i+4) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (hi.trans (mul_le_mul_of_nonneg_right hd (by positivity))) (by positivity)
        _ = 9*q^4 * (18*q^2)^i := by
          rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow,show (18 : ℝ) = 2*3^2 by norm_num,mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (sum_geometric_two_le (frame (box N)).card)
        (show 0 ≤ 9*q^4 by positivity)
      unfold R
      linarith

/-- Classical closed-wall partition estimate on a square. -/
lemma gas_bound (N : ℕ) {x : ℝ} (hu : Real.exp x ≤ 1/6) :
    ∑ S ∈ configs N, Real.exp (x * (walls S).card) ≤
      Real.exp ((box N).card * (18 * Real.exp x ^ 4)) := by
  let q := Real.exp x
  have hq : 0 < q := Real.exp_pos _
  have he : ∑ a : Basis N, Real.exp (x * (walls a.val).card) ≤
      Real.exp ((box N).card * (18*q^4)) := by
    simp_rw [mul_comm x,Real.exp_nat_mul x]
    refine (gas_product N q hq).trans ?_
    apply le_trans _ (Real.exp_le_exp.mpr (pool_weight N hq hu))
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun t _ => by
      rw [add_comm]; exact Real.add_one_le_exp _
  rw [sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
  exact he

/-- The expected number of broken bonds per site has an upper bound with
the energy scale 2Δ of the pinned gap estimate. -/
theorem gap_density (N : ℕ) {β Δ : ℝ} (hb : 0 ≤ β)
    (hc : 1/4 + Real.log 6 ≤ β * Δ / 2) :
    meanWalls N β Δ ≤ (box N).card * (72 * Real.exp (1 - 2*β*Δ)) := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let x := 1/4 - β*Δ/2
  let q := Real.exp x
  have hq : 0 < q := Real.exp_pos _
  have hu : q ≤ 1/6 := by
    rw [show (1:ℝ)/6 = Real.exp (-Real.log 6) by
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 6),one_div]]
    apply Real.exp_le_exp.mpr
    unfold x
    linarith
  have he := gas_bound N (x := x) hu
  rw [sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)] at he
  change _ ≤ Real.exp ((box N).card * (18*q^4)) at he
  have hh := (wall_pressure N hb Δ (1/4)).trans (Real.log_le_log (by positivity) he)
  rw [Real.log_exp,show q^4 = Real.exp (1 - 2*β*Δ) by
    unfold q x
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring] at hh
  linarith

/-- The box may contain exponentially many sites in β at fixed positive Δ. -/
theorem gap_cooling (N : ℕ) (p : Point) {β Δ : ℝ} (hb : 0 ≤ β)
    (hc : 1/4 + Real.log 6 ≤ β * Δ / 2)
    (hv : (box N).card * (72 : ℝ) ≤ Real.exp (2*β*Δ - 1)) :
    1/4 ≤ pinnedMoment N p β Δ := by
  apply moment_of_mean N p hb
  refine (gap_density N hb hc).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans (by
    rw [← Real.exp_add,show 2*β*Δ-1+(1-2*β*Δ) = 0 by ring,Real.exp_zero])

/-- The next L sites to the right of each bond, including its initial site. -/
private def shadow (L : ℕ) (A : Finset Point) :=
  (walls A).biUnion fun e => (range L).image fun j : ℕ => (e.2.1 + (j : ℤ), e.2.2)

private lemma shadow_card (L : ℕ) (A : Finset Point) :
    (shadow L A).card ≤ (walls A).card * L := by
  apply card_biUnion_le.trans
  apply le_trans _ (show (∑ _ ∈ walls A, L) ≤ _ by simp)
  exact sum_le_sum fun _ _ => card_image_le.trans (card_range _).le

private def contact (N L : ℕ) (p : Point) :=
  (configs N).filter fun A => p ∈ shadow L A

private lemma contact_sum (N L : ℕ) {β Δ : ℝ} (hb : 0 ≤ β) :
    ∑ p ∈ box N, ((∑ A ∈ contact N L p, gibbsWeight N β Δ A) / Z N β Δ) ≤
      L * meanWalls N β Δ := by
  unfold contact meanWalls
  simp only [← Finset.sum_div,← mul_div_assoc,sum_filter]
  refine div_le_div_of_nonneg_right ?_ (Z_pos N β Δ).le
  rw [sum_comm, sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl),Finset.mul_sum]
  apply sum_le_sum
  intro a _
  have hn := nonnegative_weight N hb Δ a.val
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  have hc : (((box N).filter (· ∈ shadow L a.val)).card : ℝ) ≤
      (L : ℝ) * (walls a.val).card := by
    rw [mul_comm]
    exact_mod_cast (card_le_card (show (box N).filter (· ∈ shadow L a.val) ⊆ shadow L a.val from
      fun _ h => (mem_filter.mp h).2)).trans (shadow_card L a.val)
  simpa [gibbsWeight] using mul_le_mul_of_nonneg_right hc hn

/-- A surrounding contour with at least 2L+4 edges and no traversal
within the prescribed turn budget. -/
def longRough (N L : ℕ) (p : Point) (ρ : ℝ) :=
  (Ico L (frame (box N)).card).biUnion fun i =>
    ((loops p i).filter fun t => spin t p ≠ 0 ∧ t ∉ sparseLoops p i ρ).biUnion (event N)

private lemma split_domains (N L : ℕ) (p : Point) (ρ : ℝ) :
    bad N p ⊆ contact N L p ∪ sparseEvent N p ρ L ∪ longRough N L p ρ := by
  intro A ha
  obtain ⟨i,hi,t,hl,hs,he⟩ := surrounding_loop N p ha
  by_cases h : i < L
  · obtain ⟨hc,ht⟩ := mem_filter.mp he
    obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp (mem_filter.mp hl).1
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx'
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc,?_⟩))
    refine mem_biUnion.mpr ⟨(true,x,p.2),ht (mem_insert_self _ _),?_⟩
    refine mem_image.mpr ⟨(p.1-x).toNat,mem_range.mpr (by omega),?_⟩
    exact Prod.ext (by simp; omega) rfl
  have hI : i ∈ Ico L (frame (box N)).card := mem_Ico.mpr ⟨Nat.le_of_not_gt h,mem_range.mp hi⟩
  by_cases hsp : t ∈ sparseLoops p i ρ
  · exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,hI,mem_biUnion.mpr ⟨t,hsp,he⟩⟩))
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hI,
      mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨hl,hs,hsp⟩,he⟩⟩)

/-- Average loss of moment after allowing all long, rough contours.
The short-contour error is linear in the cutoff and exponentially small
in β. The low-turn tail decreases exponentially in the cutoff. -/
theorem domain_bound (N L : ℕ) {β Δ : ℝ} (hb : 0 < β) (hd : 0 < Δ)
    (hc : 1/4 + Real.log 6 ≤ β * Δ / 2) :
    let c := observationTime β Δ * Δ / 4
    ∑ p ∈ box N, (1/2 - pinnedMoment N p β Δ -
        (∑ A ∈ longRough N L p (turnDensity c), gibbsWeight N β Δ A) / Z N β Δ) ≤
      (box N).card * (L * (72 * Real.exp (1 - 2*β*Δ)) +
        (1+4/c) * Real.exp (-c/4)^L * (1-Real.exp (-c/2))⁻¹) := by
  intro c
  let ρ := turnDensity c
  let w := gibbsWeight N β Δ
  let z := Z N β Δ
  let D := (1+4/c) * Real.exp (-c/4)^L * (1-Real.exp (-c/2))⁻¹
  have hw : ∀ A, 0 ≤ w A := nonnegative_weight N hb.le Δ
  have hz : 0 < z := Z_pos N β Δ
  obtain ⟨hp,hh⟩ := perimeter_decay hb hd
  calc
    _ ≤ ∑ p ∈ box N, ((∑ A ∈ contact N L p, w A) / z + D) := by
      apply sum_le_sum
      intro p _
      let S := sparseEvent N p ρ L
      let R := longRough N L p ρ
      have hs : (∑ A ∈ S, w A) / z ≤ D := sparse_tail hb.le hp le_rfl N p L (hh N)
      have hu : ∑ A ∈ bad N p, w A ≤
          ((∑ A ∈ contact N L p, w A) + ∑ A ∈ S, w A) + ∑ A ∈ R, w A := by
        refine (sum_le_sum_of_subset_of_nonneg (split_domains N L p ρ)
          (fun A _ _ => hw A)).trans ?_
        exact (sum_union_le_of_nonneg hw _ _).trans
          (add_le_add_left (sum_union_le_of_nonneg hw _ _) _)
      have he := div_le_div_of_nonneg_right hu hz.le
      rw [add_div,add_div] at he
      change 1/2 - (1/2 - (∑ A ∈ bad N p, w A) / z) - (∑ A ∈ R, w A) / z ≤ _
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul, mul_add ((box N).card : ℝ)]
      apply add_le_add_left
      refine (contact_sum N L (Δ := Δ) hb.le).trans ?_
      rw [mul_left_comm ((box N).card : ℝ)]
      exact mul_le_mul_of_nonneg_left (gap_density N hb.le hc) (Nat.cast_nonneg _)

/-- A measurement in the longitudinal basis gives at least two different
spins along the L bonds from p to the left, taking the exterior to be plus. -/
def rowBreak (N L : ℕ) (p : Point) :=
  (range (L+1)).biUnion fun j => (configs N).filter fun A => bit A p ≠ bit A (p.1-j,p.2)

private lemma row_contact (N L : ℕ) (p : Point) : rowBreak N L p ⊆ contact N L p := by
  intro A h
  obtain ⟨j,hj,hjA⟩ := mem_biUnion.mp h
  obtain ⟨ha,hne⟩ := mem_filter.mp hjA
  clear hjA
  refine mem_filter.mpr ⟨ha,?_⟩
  by_contra hn
  apply hne
  have hj' := mem_range.mp hj
  clear hj hne
  induction j with
  | zero => simp
  | succ j ih =>
    let e : Edge := (true,p.1-j,p.2)
    have he : e ∉ walls A := by
      intro h
      exact hn (mem_biUnion.mpr ⟨e,h,mem_image.mpr ⟨j,mem_range.mpr (by omega),
        Prod.ext (by simp [e]) rfl⟩⟩)
    have hh := walls_bit A e
    rw [bit,ite_eq_right he] at hh
    have hu : bit A e.2 = bit A (across e) :=
      add_left_cancel ((twice (bit A e.2)).trans hh)
    refine (ih (by omega)).trans ?_
    simpa [e,across,sub_add_eq_sub_sub] using hu

/-- Uniform in box size, the spatially averaged probability of any
disagreement on an entire horizontal segment is at most 72 L exp(1-2βΔ). -/
theorem row_stability (N L : ℕ) {β Δ : ℝ} (hb : 0 ≤ β)
    (hc : 1/4 + Real.log 6 ≤ β * Δ / 2) :
    ∑ p ∈ box N, ((∑ A ∈ rowBreak N L p, gibbsWeight N β Δ A) / Z N β Δ) ≤
      (box N).card * (L * (72 * Real.exp (1 - 2*β*Δ))) := by
  refine le_trans ?_ ((contact_sum N L (Δ := Δ) hb).trans ?_)
  · exact sum_le_sum fun p _ => div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (row_contact N L p) (fun A _ _ => nonnegative_weight N hb Δ A))
      (Z_pos N β Δ).le
  · rw [mul_left_comm ((box N).card : ℝ)]
    exact mul_le_mul_of_nonneg_left (gap_density N hb hc) (Nat.cast_nonneg _)

/-- The averaged moment stays positive up to a side length exponential in
2βΔ, by following a horizontal segment all the way into the plus exterior. -/
theorem average_order (N : ℕ) {β Δ : ℝ} (hb : 0 ≤ β)
    (hc : 1/4 + Real.log 6 ≤ β * Δ / 2)
    (hv : (2*(N : ℝ)+1) * 288 ≤ Real.exp (2*β*Δ - 1)) :
    (box N).card * (1/4 : ℝ) ≤ ∑ p ∈ box N, pinnedMoment N p β Δ := by
  let L := 2*N+1
  have hs (p : Point) (hp : p ∈ box N) : bad N p ⊆ rowBreak N L p := by
    intro A ha
    obtain ⟨h,hp'⟩ := mem_filter.mp ha
    have hn : (p.1-L,p.2) ∉ A := by
      intro hx
      have hh := mem_powerset.mp h hx
      simp [box,square,L] at hp hh
      omega
    exact mem_biUnion.mpr ⟨L,mem_range.mpr (by omega),mem_filter.mpr ⟨h,by simp [bit,hp',hn]⟩⟩
  have he : (L : ℝ) * (72 * Real.exp (1 - 2*β*Δ)) ≤ 1/4 := by
    have hu := mul_le_mul_of_nonneg_right hv (Real.exp_pos (1-2*β*Δ)).le
    rw [← Real.exp_add,show 2*β*Δ-1+(1-2*β*Δ) = 0 by ring,Real.exp_zero] at hu
    unfold L
    push_cast
    linarith
  have hu : ∑ p ∈ box N, ((∑ A ∈ bad N p, gibbsWeight N β Δ A) / Z N β Δ) ≤
      (box N).card * (1/4 : ℝ) := by
    refine le_trans ?_ ((row_stability N L hb hc).trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
    exact sum_le_sum fun p hp => div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (hs p hp) (fun A _ _ => nonnegative_weight N hb Δ A))
      (Z_pos N β Δ).le
  unfold pinnedMoment
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

end
end QM.ManyBody.XXZ
