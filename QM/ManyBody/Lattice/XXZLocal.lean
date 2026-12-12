/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZDomains

/-!
# Local wall estimates in a larger pinned XXZ magnet

## Main results

* `moment_separated` isolates reversed spins far from all low-turn loops.
* Resetting the spins in a subregion leaves exchanges in its exterior unchanged.
* The expected wall count in a window admits a bound independent of the ambient box.
* `crowded_tail` controls excess broken bonds exponentially, and `all_radii`
  gives a simultaneous linear bound over all radii in the surface-order regime.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.Ising QM.Finite.HeatTrace Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff
noncomputable section

variable {N : ℕ} {β Δ : ℝ}

/-- Broken bonds with at least one endpoint in R. -/
def touching (R : Finset Point) (a : Basis N) : ℝ :=
  (walls a.val ∩ frame R).card

private def pattern (R : Finset Point) (a : Basis N) : Basis N :=
  ⟨a.val ∩ R,mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp a.property))⟩

private lemma in_frame (R : Finset Point) (e : Edge) :
    e ∈ frame R ↔ e.2 ∈ R ∨ across e ∈ R := by
  simp only [frame,mem_biUnion,mem_shell]
  grind

private lemma in_wall (R : Finset Point) (e : Edge) :
    e ∈ walls R ↔ ¬ (e.2 ∈ R ↔ across e ∈ R) := by
  have hh := walls_bit R e
  by_cases h : e ∈ walls R <;> by_cases i : e.2 ∈ R <;> by_cases j : across e ∈ R <;>
    simp [bit,h,i,j,twice] at hh ⊢

private lemma reset_gain (R : Finset Point) (a : Basis N) :
    touching R a - (walls R).card ≤ ((walls a.val).card : ℝ) -
      (walls (flip (pattern R a) a).val).card := by
  have he : (flip (pattern R a) a).val = a.val \ R := by
    change a.val ∆ (a.val ∩ R) = _
    ext x; simp only [mem_symmDiff,mem_inter,mem_sdiff]; tauto
  have hs : walls (a.val \ R) ⊆ (walls a.val \ frame R) ∪ walls R := by
    intro e
    simp only [in_wall,mem_sdiff,mem_union,in_frame]
    tauto
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hc := card_sdiff_add_card_inter (walls a.val) (frame R)
  rw [he]
  unfold touching
  exact_mod_cast (show (((walls a.val ∩ frame R).card : ℤ) - (walls R).card) ≤
    ((walls a.val).card : ℤ) - (walls (a.val \ R)).card by omega)

private lemma pattern_size (R : Finset Point) (a : Basis N) :
    ((walls (pattern R a).val).card : ℝ) ≤ touching R a + (walls R).card := by
  have hs : walls (a.val ∩ R) ⊆ (walls a.val ∩ frame R) ∪ walls R := by
    intro e
    simp only [in_wall,mem_inter,mem_union,in_frame]
    tauto
  unfold pattern touching
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

private def localHop (R : Finset Point) : Matrix (Basis N) (Basis N) ℝ :=
  fun a b => ∑ e ∈ walls a.val ∩ frame R, if exchange e a.val = b.val then 1 else 0

private lemma local_symm (R : Finset Point) (a b : Basis N) :
    localHop R a b = localHop R b a := by
  unfold localHop
  rw [← sum_filter,← sum_filter]
  congr 1
  ext e
  have he : exchange e a.val = b.val ↔ exchange e b.val = a.val := by
    constructor <;> intro h <;> rw [← h,exchange_twice]
  simp only [mem_filter,mem_inter]
  by_cases h : exchange e a.val = b.val
  · rw [← he,← h,preserved]
  · simp [← he,h]

private lemma local_rows (R : Finset Point) (a : Basis N) :
    ∑ b, localHop R a b ≤ touching R a := by
  unfold localHop touching
  rw [sum_comm]
  apply le_trans _ (show (∑ _ ∈ walls a.val ∩ frame R, (1 : ℝ)) ≤ _ by simp)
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

private def fiber (R : Finset Point) (C : Basis N) :=
  univ.filter fun a => pattern R a = C

private lemma exterior_moves (R : Finset Point) (C a b : Basis N) (ha : a ∈ fiber R C) :
    hopping N a b - localHop R a b ≤
      if b ∈ fiber R C then hopping N (flip C a) (flip C b) else 0 := by
  let W := walls a.val
  let f (e : Edge) : ℝ := if exchange e a.val = b.val then 1 else 0
  have far : W \ frame R ⊆ walls (flip C a).val := by
    change W \ frame R ⊆ walls (a.val ∆ C.val)
    rw [walls_flip]
    have hs : C.val ⊆ R := by rw [← (mem_filter.mp ha).2]; exact inter_subset_right
    exact fun e h => mem_symmDiff.mpr (.inl ⟨(mem_sdiff.mp h).1,
      fun he => (mem_sdiff.mp h).2 (walls_subset hs he)⟩)
  have he (e : Edge) (h : e ∈ W \ frame R) (hm : exchange e a.val = b.val) :
      b ∈ fiber R C ∧ exchange e (flip C a).val = (flip C b).val := by
    have hf := (mem_sdiff.mp h).2
    have hs : C.val ⊆ R := by rw [← (mem_filter.mp ha).2]; exact inter_subset_right
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [← (mem_filter.mp ha).2]
      apply Subtype.ext
      change b.val ∩ R = a.val ∩ R
      rw [← hm]
      ext x
      by_cases hx : x ∈ R
      · have h₁ : x ≠ e.2 := fun h => hf ((in_frame _ _).mpr (.inl (h ▸ hx)))
        have h₂ : x ≠ across e := fun h => hf ((in_frame _ _).mpr (.inr (h ▸ hx)))
        simp [hx,fixed_bit e a.val x h₁ h₂]
      · simp [hx]
    · rw [flip_exchange C a e (fun h => hf (walls_subset hs h)),hm]; rfl
  change (∑ e ∈ W, f e) - (∑ e ∈ W ∩ frame R, f e) ≤ _
  rw [← sum_sdiff (show W ∩ frame R ⊆ W from inter_subset_left), add_sub_cancel_right,
    show W \ (W ∩ frame R) = W \ frame R by ext; simp]
  split
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg far
      (fun _ _ _ => by split <;> simp) : _ ≤ hopping N (flip C a) (flip C b))
    refine sum_le_sum fun e h => ?_
    by_cases hm : exchange e a.val = b.val
    · simp [f,hm,(he e h hm).2]
    · simp [f,hm]; split <;> simp
  · rename_i hn
    exact le_of_eq (sum_eq_zero fun e h => ite_eq_right fun hm => hn (he e h hm).1)

private lemma kinetic_bound (T : Matrix (Basis N) (Basis N) ℝ) (u : Basis N → ℝ)
    (ht : ∀ i j, T i j = T j i) (hn : ∀ i j, 0 ≤ T i j) (hu : ∀ i, ∑ j, T i j ≤ u i)
    (M : Matrix (Basis N) (Basis N) ℝ)
    (hs : M.IsSymm) (hp : ∀ i, 0 ≤ exp M i i) :
    ∑ i, ∑ j, T i j * exp M j i ≤ ∑ i, u i * exp M i i := by
  have hh : ∑ i, ∑ j, T i j * exp M i i ≤ ∑ i, u i * exp M i i := by
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hu i) (hp i)
  have he : ∑ i, ∑ j, T i j * exp M j j = ∑ i, ∑ j, T i j * exp M i i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ht j i]
  have hu : 2 * (∑ i, ∑ j, T i j * exp M j i) ≤
      (∑ i, ∑ j, T i j * exp M j j) + ∑ i, ∑ j, T i j * exp M i i := by
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (heat_cauchy M hs j i)
      (hn i j)
  linarith

private lemma reset_row (R : Finset Point) (C i : Basis N) (hi : i ∈ fiber R C)
    (hb : 0 ≤ β) (hd : 0 ≤ Δ) :
    let M := generator N β Δ
    let B := permute C M
    let E := fiber R C
    tension β Δ * (touching R i - (walls R).card) * exp M i i -
        β/2 * ∑ j, localHop R i j * exp M j i ≤
      (∑ j ∈ E, (B i j - M i j) * exp M j i) -
        ∑ j ∈ univ \ E, M i j * exp M j i := by
  intro M B E
  let d := tension β Δ * (touching R i - (walls R).card)
  have he (j : Basis N) :
      (if i = j then d else 0) - β/2 * localHop R i j ≤
        (if j ∈ E then B i j else 0) - M i j := by
    have hh := mul_le_mul_of_nonneg_left (exterior_moves R C i j hi)
      (show 0 ≤ β/2 by positivity)
    have hu := mul_le_mul_of_nonneg_left (reset_gain R i)
      (show 0 ≤ tension β Δ by unfold tension; positivity)
    rw [show pattern R i = C from (mem_filter.mp hi).2] at hu
    unfold E B M d
    rw [permute_apply,gen_entry,gen_entry]
    by_cases h : i = j
    · subst j
      simp only [hi,↓reduceIte] at hh ⊢
      linarith
    · simp only [h,(flip C).injective.ne h,↓reduceIte,sub_zero]
      split <;> rename_i hm <;> simp only [hm,↓reduceIte] at hh <;> linarith
  have hp (j : Basis N) : 0 ≤ exp M j i := by
    simpa [M] using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one j i
  have hu := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right (he j) (hp j)
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    ← sum_filter] at hu
  rw [show univ.filter (· ∈ E) = E by ext; simp, ← sum_sdiff (subset_univ E)
    (f := fun j => M i j * exp M j i)] at hu
  simp only [sub_mul,sum_sub_distrib]
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  unfold d at hu
  linarith

private def score (R : Finset Point) (β Δ x y : ℝ) (i : Basis N) :=
  (1 + x * (walls (pattern R i).val).card - y +
      tension β Δ * (touching R i - (walls R).card)) * exp (generator N β Δ) i i -
    β/2 * ∑ j, localHop R i j * exp (generator N β Δ) j i

private lemma reset_fiber (R : Finset Point) (C : Basis N) (hb : 0 ≤ β) (hd : 0 ≤ Δ)
    (x y : ℝ) :
    ∑ i ∈ fiber R C, score R β Δ x y i ≤
      Real.exp (x * (walls C.val).card - y) * Z N β Δ := by
  let M := generator N β Δ
  let B := permute C M
  let E := fiber R C
  let c := x * (walls C.val).card - y
  have hs : B.IsSymm := permuted_symm C M (gen_symm N β Δ)
  have he := restricted_tangent M B (gen_symm N β Δ) hs E c
  have hu : ∑ i ∈ E, exp B i i ≤ Z N β Δ := by
    rw [show Z N β Δ = trace (exp B) from (trace_permute C M).symm]
    have ho : positiveOff B := fun i j h => gen_off hb N Δ _ _ ((flip C).injective.ne h)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ E) fun i _ _ => by
      simpa using heat_nonneg B ho (t := 1) zero_le_one i i
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le))
  rw [exitFlux,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have hh := reset_row R C i hi hb hd
  unfold score
  rw [show pattern R i = C from (mem_filter.mp hi).2]
  unfold M B E c
  dsimp only at hh
  linarith only [hh]

private def perimeterIn (R : Finset Point) (i : Basis N) : ℝ :=
  (walls (pattern R i).val).card

private def tilt (R : Finset Point) (l : ℝ) (i : Basis N) :=
  Real.exp (l * perimeterIn R i)

private lemma weighted_reset (N : ℕ) (R : Finset Point) (hb : 0 ≤ β) (hd : 0 ≤ Δ)
    {l x y : ℝ} (hy : ∑ S ∈ R.powerset, Real.exp ((l+x) * (walls S).card) ≤ Real.exp y) :
    ∑ i : Basis N, tilt R l i * score R β Δ x y i ≤ Z N β Δ := by
  let F := (univ : Finset (Basis N)).image (pattern R)
  have hs : F.image Subtype.val ⊆ R.powerset := by
    intro S h
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hC
    exact mem_powerset.mpr inter_subset_right
  have hsum : ∑ C ∈ F, Real.exp ((l+x) * (walls C.val).card - y) ≤ 1 := by
    have hu := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Real.exp_pos _).le)).trans hy
    rw [sum_image Subtype.val_injective.injOn] at hu
    simp_rw [Real.exp_sub]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.exp_pos _)).mpr hu
  have hm (i : Basis N) (_ : i ∈ univ) : pattern R i ∈ F := mem_image_of_mem _ (mem_univ i)
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_of_le_one_left (Z_pos N β Δ).le hsum)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro C _
  have hh := mul_le_mul_of_nonneg_left (reset_fiber R C hb hd x y)
    (Real.exp_pos (l * (walls C.val).card)).le
  rw [← mul_assoc,← Real.exp_add,show l * (walls C.val).card + (x * (walls C.val).card - y) =
      (l+x) * (walls C.val).card - y by ring,Finset.mul_sum] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro i hi
  unfold tilt perimeterIn
  rw [(mem_filter.mp hi).2]

/-- Expected number of broken bonds touching R under the full Gibbs state. -/
def localWalls (N : ℕ) (R : Finset Point) (β Δ : ℝ) :=
  (∑ i : Basis N, touching R i * exp (generator N β Δ) i i) / Z N β Δ

/-- A classical partition bound on R gives a local estimate in every
ambient box. No boundary condition is imposed at the edge of R. -/
theorem local_pressure (N : ℕ) (R : Finset Point) (hb : 0 ≤ β) (hd : 0 ≤ Δ)
    {x y : ℝ} (hx : x ≤ 0)
    (hy : ∑ S ∈ R.powerset, Real.exp (x * (walls S).card) ≤ Real.exp y) :
    (β*Δ/2 + x) * localWalls N R β Δ ≤ y + (tension β Δ - x) * (walls R).card := by
  have hv : ∑ i : Basis N, score R β Δ x y i ≤ Z N β Δ := by
    simpa [tilt] using weighted_reset N R hb hd (l := 0) (x := x) (y := y) (by simpa using hy)
  let M := generator N β Δ
  let r := tension β Δ
  let b : ℝ := (walls R).card
  have hp (i : Basis N) : 0 ≤ exp M i i := by
    simpa [M] using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one i i
  have he : (1-y-(r-x)*b) * Z N β Δ +
      (r+x) * (∑ i, touching R i * exp M i i) -
      β/2 * (∑ i, ∑ j, localHop R i j * exp M j i) ≤ Z N β Δ := by
    apply le_trans _ hv
    rw [show Z N β Δ = ∑ i, exp M i i from rfl,Finset.mul_sum,Finset.mul_sum,
      Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left (pattern_size R i) hx) (hp i)
    unfold score M r b
    unfold M at ht
    linarith only [ht]
  have hk := mul_le_mul_of_nonneg_left (kinetic_bound (localHop R) (touching R) (local_symm R)
      (fun _ _ => sum_nonneg fun _ _ => by split <;> simp) (local_rows R) M (gen_symm N β Δ) hp)
    (show 0 ≤ β/2 by positivity)
  unfold localWalls
  rw [← mul_div_assoc,div_le_iff₀ (Z_pos N β Δ)]
  unfold M r b at he
  unfold M at hk
  unfold tension at he ⊢
  linarith only [he,hk]

private def move (p : Point) := Equiv.subRight p

private lemma translate_wall (p : Point) (A : Finset Point) :
    (walls (A.image (move p))).card = (walls A).card := by
  let f : Edge ≃ Edge := Equiv.prodCongr (Equiv.refl Bool) (move p)
  have he (e : Edge) : across (f e) = move p (across e) := by
    rcases e with ⟨b,x,y⟩
    cases b <;> apply Prod.ext <;> simp [f,move,across,Equiv.subRight] <;> omega
  have hh : walls (A.image (move p)) = (walls A).image f := by
    ext d
    obtain ⟨e,rfl⟩ := f.surjective d
    rw [f.injective.mem_finset_image,in_wall,in_wall,he,
      show (f e).2 = move p e.2 from rfl,(move p).injective.mem_finset_image,
      (move p).injective.mem_finset_image]
  rw [hh,card_image_of_injective _ f.injective]

private lemma square_gas (p : Point) (m : ℕ) {x : ℝ} (hx : Real.exp x ≤ 1/6) :
    ∑ S ∈ (square p m).powerset, Real.exp (x * (walls S).card) ≤
      Real.exp ((box m).card * (18 * Real.exp x ^ 4)) := by
  let g (S : Finset Point) := S.image (move p)
  have hi : Function.Injective g := by
    intro S T h
    ext a
    have hh := congrArg (fun U : Finset Point => move p a ∈ U) h
    simpa [g,(move p).injective.mem_finset_image] using (Iff.of_eq hh)
  have hs : (square p m).powerset.image g ⊆ configs m := by
    intro T ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    apply mem_powerset.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have hu := mem_powerset.mp hS hb
    simp [box,square,move,Equiv.subRight] at hu ⊢
    omega
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => (Real.exp_pos _).le)).trans (gas_bound m hx))
  rw [sum_image hi.injOn]
  simp only [g,translate_wall,le_refl]

private lemma square_surface (p : Point) (m : ℕ) :
    (walls (square p m)).card ≤ 4 * (2*m+1) := by
  let X := Icc (p.1 - (m : ℤ)) (p.1 + m)
  let Y := Icc (p.2 - (m : ℤ)) (p.2 + m)
  let left := Y.image fun y => (true,p.1-m,y)
  let right := Y.image fun y => (true,p.1+m+1,y)
  let bot := X.image fun x => (false,x,p.2-m)
  let top := X.image fun x => (false,x,p.2+m+1)
  have hs : walls (square p m) ⊆ (left ∪ right) ∪ (bot ∪ top) := by
    rintro ⟨b,x,y⟩
    rw [in_wall]
    cases b <;> simp [square,across,left,right,bot,top,X,Y] <;> omega
  have hx : X.card = 2*m+1 := by unfold X; rw [Int.card_Icc]; omega
  have hy : Y.card = 2*m+1 := by unfold Y; rw [Int.card_Icc]; omega
  have hl : left.card ≤ Y.card := card_image_le
  have hr : right.card ≤ Y.card := card_image_le
  have hb : bot.card ≤ X.card := card_image_le
  have ht : top.card ≤ X.card := card_image_le
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have := card_union_le left right
  have := card_union_le bot top
  omega

lemma sites (m : ℕ) : (box m).card = (2*m+1)^2 := by
  simp only [box,square,card_product,Int.card_Icc]
  rw [show ((0 : ℤ) + m + 1 - (0 - m)).toNat = 2*m+1 by omega,pow_two]

/-- A bulk and boundary estimate for every square, even if it meets the
pinned exterior. The right side does not depend on the ambient volume. -/
theorem square_walls (N m : ℕ) (p : Point) (hb : 0 < β) (hd : 0 < Δ)
    (hc : Real.log 6 ≤ β*Δ/4) :
    let L : ℝ := 2*(m : ℝ)+1
    β*Δ/4 * localWalls N (square p m) β Δ ≤
      18 * L^2 * Real.exp (-(β*Δ)) + β*(2+3*Δ)*L := by
  intro L
  have he : Real.exp (-(β*Δ/4)) ≤ 1/6 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6)).mpr ((Real.log_le_iff_le_exp (by norm_num)).mp hc)
  have hh := local_pressure N (square p m) hb.le hd.le (by linarith [mul_pos hb hd] : -(β*Δ/4) ≤ 0)
    (square_gas p m he)
  rw [show β*Δ/2 + -(β*Δ/4) = β*Δ/4 by ring,sites,← Real.exp_nat_mul] at hh
  push_cast at hh
  rw [show (4 : ℝ) * -(β*Δ/4) = -(β*Δ) by ring] at hh
  apply hh.trans
  have hu : ((walls (square p m)).card : ℝ) ≤ 4 * L := by
    unfold L
    exact_mod_cast square_surface p m
  have ht := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ tension β Δ - -(β*Δ/4) by unfold tension; linarith [mul_pos hb hd])
  unfold tension at ht ⊢
  unfold L at ht ⊢
  linarith only [ht]

/-- At scales up to βΔ exp(βΔ)/18 the expected number of broken bonds
is bounded by a constant times the side length alone. -/
theorem surface_order (N m : ℕ) (p : Point) (hb : 0 < β) (hd : 0 < Δ)
    (hc : Real.log 6 ≤ β*Δ/4)
    (hm : 18 * (2*(m : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ)) :
    localWalls N (square p m) β Δ ≤ (16+8/Δ) * (2*(m : ℝ)+1) := by
  let L : ℝ := 2*(m : ℝ)+1
  have hl : 0 < L := by unfold L; positivity
  have hu : 18 * L * Real.exp (-(β*Δ)) ≤ β*Δ := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr hm
  apply le_of_mul_le_mul_left _ (show 0 < β*Δ/4 by positivity)
  refine (square_walls N m p hb hd hc).trans ?_
  change 18 * L^2 * _ + _ * L ≤ _ * (_ * L)
  rw [show β*Δ/4 * ((16+8/Δ)*L) = (4*β*Δ+2*β)*L by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right hu hl.le]

/-- Configurations with at least u broken bonds touching the given square. -/
def crowded (N m : ℕ) (p : Point) (u : ℝ) :=
  (configs N).filter fun A => u ≤ ((walls A ∩ frame (square p m)).card : ℝ)

private lemma markov_local (N m : ℕ) (p : Point) (hb : 0 ≤ β) (Δ u : ℝ) :
    u * ((∑ A ∈ crowded N m p u, gibbsWeight N β Δ A) / Z N β Δ) ≤
      localWalls N (square p m) β Δ := by
  unfold crowded localWalls
  rw [← mul_div_assoc,sum_filter]
  refine div_le_div_of_nonneg_right ?_ (Z_pos N β Δ).le
  have he : ∑ A ∈ configs N,
      (if u ≤ ((walls A ∩ frame (square p m)).card : ℝ) then gibbsWeight N β Δ A else 0) =
      ∑ i : Basis N, if u ≤ touching (square p m) i then gibbsWeight N β Δ i.val else 0 := by
    rw [sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
    rfl
  rw [he,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hn : 0 ≤ exp (generator N β Δ) i i := by
    simpa using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one i i
  split
  · rename_i h
    rw [gibbsWeight,dite_eq_left i.property]
    exact mul_le_mul_of_nonneg_right h hn
  · rw [mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hn

/-- At scale i allocate the fraction 1/((i+1)(i+2)) of the error probability. -/
def wallLimit (m i : ℕ) (Δ ε : ℝ) :=
  (16+8/Δ) * (2*(m : ℝ)+1) * ((i : ℝ)+1) * ((i : ℝ)+2) / ε

/-- Simultaneous control at one fixed center over any finite sequence of
radii in the surface-order regime. Taking radius 2^i costs a quadratic
factor in the logarithm of the radius, without counting contour shapes. -/
theorem multiscale_walls (N k : ℕ) (p : Point) (r : ℕ → ℕ)
    (hb : 0 < β) (hd : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hc : Real.log 6 ≤ β*Δ/4)
    (hm : ∀ i ∈ range k, 18 * (2*(r i : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ)) :
    (∑ A ∈ (range k).biUnion (fun i => crowded N (r i) p (wallLimit (r i) i Δ ε)),
      gibbsWeight N β Δ A) / Z N β Δ ≤ ε := by
  let S (i : ℕ) := crowded N (r i) p (wallLimit (r i) i Δ ε)
  let f (i : ℕ) := ε / ((i : ℝ)+1)
  have he (i : ℕ) (hi : i ∈ range k) :
      (∑ A ∈ S i, gibbsWeight N β Δ A) / Z N β Δ ≤ f i - f (i+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < wallLimit (r i) i Δ ε by unfold wallLimit; positivity)
    refine ((markov_local N (r i) p hb.le Δ _).trans
      (surface_order N (r i) p hb hd hc (hm i hi))).trans ?_
    unfold wallLimit f
    rw [Nat.cast_succ,show (i : ℝ)+1+1 = i+2 by ring]
    exact le_of_eq (by field_simp; ring)
  refine (div_le_div_of_nonneg_right
    (union_weight _ (nonnegative_weight N hb.le Δ) (range k) S) (Z_pos N β Δ).le).trans ?_
  rw [Finset.sum_div]
  refine (sum_le_sum he).trans ?_
  rw [sum_range_sub']
  have hk : 0 ≤ f k := by unfold f; positivity
  simpa [f] using (sub_le_self (f 0) hk)

/-- A surrounding contour with many turns which stays below the wall
budget in every tested window, even if it leaves and reenters the window. -/
def underLimits (N k : ℕ) (p : Point) (r : ℕ → ℕ) (ρ : ℝ) (limit : ℕ → ℝ) :=
  (range (frame (box N)).card).biUnion fun j =>
    ((loops p j).filter fun t => spin t p ≠ 0 ∧ t ∉ sparseLoops p j ρ ∧
      ∀ i ∈ range k, ((t ∩ frame (square p (r i))).card : ℝ) < limit i).biUnion
        (event N)

private lemma rough_split (N k : ℕ) (p : Point) (r : ℕ → ℕ) (ρ : ℝ) (limit : ℕ → ℝ)
    (hb : 0 ≤ β) (Δ : ℝ) :
    (∑ A ∈ roughEvent N p ρ, gibbsWeight N β Δ A) / Z N β Δ ≤
      (∑ A ∈ (range k).biUnion (fun i => crowded N (r i) p (limit i)),
        gibbsWeight N β Δ A) / Z N β Δ +
      (∑ A ∈ underLimits N k p r ρ limit, gibbsWeight N β Δ A) / Z N β Δ := by
  let S := (range k).biUnion fun i => crowded N (r i) p (limit i)
  let D := underLimits N k p r ρ limit
  have hs : roughEvent N p ρ ⊆ S ∪ D := by
    intro A ha
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp ha
    obtain ⟨t,ht,he⟩ := mem_biUnion.mp h
    obtain ⟨hl,hn,hb'⟩ := mem_filter.mp ht
    by_cases hA : A ∈ S
    · exact mem_union_left _ hA
    refine mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr
      ⟨t,mem_filter.mpr ⟨hl,hn,hb',?_⟩,he⟩⟩)
    intro i hi
    by_contra! hge
    obtain ⟨ha',ht'⟩ := mem_filter.mp he
    exact hA (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha',hge.trans (Nat.cast_le.mpr
      (card_le_card (inter_subset_inter ht' (Subset.refl _))))⟩⟩)
  let w := gibbsWeight N β Δ
  have hw : ∀ A, 0 ≤ w A := nonnegative_weight N hb Δ
  have hu : ∑ A ∈ roughEvent N p ρ, w A ≤ (∑ A ∈ S, w A) + ∑ A ∈ D, w A := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun A _ _ => hw A)).trans ?_
    exact sum_union_le_of_nonneg hw S D
  have he := div_le_div_of_nonneg_right hu (Z_pos N β Δ).le
  rw [add_div] at he
  unfold w S D at he
  exact he

/-- The contour event for the quadratic sequence of probability allowances. -/
def dispersed (N k : ℕ) (p : Point) (r : ℕ → ℕ) (ρ Δ ε : ℝ) :=
  underLimits N k p r ρ (fun i => wallLimit (r i) i Δ ε)

/-- Fixed-site reduction. Neither the turn fraction nor the probability
allowance depends on the ambient box, site or number of scales. -/
theorem moment_of_dispersed (hb : 0 < β) (hd : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hc : Real.log 6 ≤ β*Δ/4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N k : ℕ) (p : Point) (r : ℕ → ℕ),
      (∀ i ∈ range k, 18 * (2*(r i : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ)) →
      1/2 - 2*ε - (∑ A ∈ dispersed N k p r ρ Δ ε, gibbsWeight N β Δ A) / Z N β Δ <
        pinnedMoment N p β Δ := by
  obtain ⟨ρ,hρ,hh⟩ := moment_of_rough hb hd hε
  refine ⟨ρ,hρ,?_⟩
  intro N k p r hm
  have he := rough_split N k p r ρ (fun i => wallLimit (r i) i Δ ε) hb.le Δ
  unfold dispersed
  linarith only [hh N p,he,multiscale_walls N k p r hb hd hε hc hm]

private lemma touching_le (R : Finset Point) (i : Basis N) :
    touching R i ≤ perimeterIn R i + (walls R).card := by
  have hs : walls i.val ∩ frame R ⊆ walls (i.val ∩ R) ∪ walls R := by
    intro e
    simp only [in_wall,mem_inter,mem_union,in_frame]
    tauto
  unfold touching perimeterIn pattern
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

private lemma exchange_change (R : Finset Point) (i j : Basis N) (e : Edge)
    (h : exchange e i.val = j.val) :
    perimeterIn R j ≤ perimeterIn R i + 7 := by
  have hs : walls (j.val ∩ R) ⊆ walls (i.val ∩ R) ∪ near e := by
    intro d hd
    by_cases hn : d ∈ near e
    · exact mem_union_right _ hn
    simp only [near,mem_union,mem_shell,not_or] at hn
    apply mem_union_left
    rw [← h] at hd
    simp only [in_wall,mem_inter,fixed_bit e i.val _ hn.1.1 hn.2.1,
      fixed_bit e i.val _ hn.1.2 hn.2.2] at hd ⊢
    exact hd
  unfold perimeterIn pattern
  exact_mod_cast (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (near_card e) _))

private lemma tilted_kinetic (R : Finset Point) (M : Matrix (Basis N) (Basis N) ℝ)
    (hs : M.IsSymm) (hp : ∀ i j, 0 ≤ exp M i j) {l : ℝ} (hl : 0 ≤ l) :
    ∑ i, tilt R l i * (∑ j, localHop R i j * exp M j i) ≤
      Real.exp (7*l) * ∑ i, tilt R l i * (touching R i * exp M i i) := by
  let f : Basis N → ℝ := tilt R l
  let T (i j : Basis N) := max (f i) (f j) * localHop R i j
  have hf (i : Basis N) : 0 ≤ f i := (Real.exp_pos _).le
  have hn (i j : Basis N) : 0 ≤ localHop R i j :=
    sum_nonneg fun _ _ => by split <;> simp
  have hr (i : Basis N) : ∑ j, T i j ≤ Real.exp (7*l) * f i * touching R i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (local_rows R i)
      (mul_nonneg (Real.exp_pos _).le (hf i)))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    by_cases h : ∃ e, exchange e i.val = j.val
    · obtain ⟨e,he⟩ := h
      apply mul_le_mul_of_nonneg_right _ (hn i j)
      apply max_le
      · exact le_mul_of_one_le_left (hf i) (Real.one_le_exp_iff.mpr (by positivity))
      · unfold f tilt
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (exchange_change R i j e he) hl]
    · push Not at h
      simp [T,localHop,h]
  have ht : ∀ i j, T i j = T j i := fun i j => by
    unfold T
    rw [max_comm,local_symm R i j]
  have hu := kinetic_bound T _ ht (fun i j => mul_nonneg (le_max_of_le_left (hf i)) (hn i j))
    hr M hs (fun i => hp i i)
  refine le_trans ?_ (hu.trans (le_of_eq ?_))
  · refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn i j)) (hp j i)
  · simp only [f,Finset.mul_sum,mul_assoc]

private lemma weighted_wall (N : ℕ) (R : Finset Point) (hb : 0 ≤ β) (hd : 0 ≤ Δ)
    {l x y a u : ℝ} (hl : 0 ≤ l)
    (hy : ∑ S ∈ R.powerset, Real.exp ((l+x) * (walls S).card) ≤ Real.exp y)
    (hr : 0 ≤ tension β Δ - β/2 * Real.exp (7*l))
    (ha : a ≤ tension β Δ - β/2 * Real.exp (7*l) + x)
    (hu : y + 2 * tension β Δ * (walls R).card ≤ a*u) :
    ∑ i : Basis N, (1+a*(perimeterIn R i-u)) * tilt R l i * exp (generator N β Δ) i i ≤
      Z N β Δ := by
  let M := generator N β Δ
  let r := tension β Δ
  let k := β/2
  let b : ℝ := (walls R).card
  let e := Real.exp (7*l)
  let f : Basis N → ℝ := tilt R l
  have hp (i j : Basis N) : 0 ≤ exp M i j := by
    simpa [M] using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one i j
  have hk := mul_le_mul_of_nonneg_left (tilted_kinetic R M (gen_symm N β Δ) hp hl)
    (show 0 ≤ β/2 by positivity)
  have hw := weighted_reset N R hb hd hy
  have hrow (i : Basis N) :
      1+a*(perimeterIn R i-u) ≤
        1+x*perimeterIn R i-y+r*(touching R i-b) - k*e*touching R i := by
    have h₁ := mul_le_mul_of_nonneg_left (pattern_size R i) hr
    have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ perimeterIn R i from Nat.cast_nonneg _)
    change (r-k*e)*perimeterIn R i ≤ (r-k*e)*(touching R i+b) at h₁
    change a * _ ≤ (r-k*e+x) * _ at h₂
    change y+2*r*b ≤ a*u at hu
    have h₃ : 0 ≤ k*e*b := by unfold k e b; positivity
    linarith only [h₁,h₂,hu,h₃]
  have he : (∑ i : Basis N, (1+a*(perimeterIn R i-u)) * f i * exp M i i) +
      k * (e * ∑ i, f i * (touching R i * exp M i i)) -
      k * (∑ i, f i * ∑ j, localHop R i j * exp M j i) ≤ Z N β Δ := by
    refine le_trans ?_ hw
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow i)
      (show 0 ≤ f i from (Real.exp_pos _).le)) (hp i i)
    unfold score f M k e
    unfold f M k r e b at ht
    unfold perimeterIn at ht ⊢
    linarith only [ht]
  unfold M f k e at he
  unfold M at hk
  linarith only [he,hk]

private lemma tilt_lower {l a u v : ℝ} (hl : 0 < l) (ha : 0 < a) :
    (1 + a/l) * Real.exp (l*v) - a/l * Real.exp (l*u) ≤
      (1+a*(v-u)) * Real.exp (l*v) := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (l*u-l*v))
    (Real.exp_pos (l*v)).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  have ht := mul_le_mul_of_nonneg_left hh ha.le
  field_simp
  linarith only [ht]

private lemma exponential_wall (N : ℕ) (R : Finset Point) (hb : 0 ≤ β) (hd : 0 ≤ Δ)
    {l x y a u : ℝ} (hl : 0 < l) (ha : 0 < a) (hu : 0 ≤ u)
    (hy : ∑ S ∈ R.powerset, Real.exp ((l+x) * (walls S).card) ≤ Real.exp y)
    (hr : 0 ≤ tension β Δ - β/2 * Real.exp (7*l))
    (ha' : a ≤ tension β Δ - β/2 * Real.exp (7*l) + x)
    (hu' : y + 2 * tension β Δ * (walls R).card ≤ a*u) :
    ∑ i : Basis N, tilt R l i * exp (generator N β Δ) i i ≤ Real.exp (l*u) * Z N β Δ := by
  let M := generator N β Δ
  have hw := weighted_wall N R hb hd hl.le hy hr ha' hu'
  have he : (1+a/l) * (∑ i : Basis N, tilt R l i * exp M i i) -
      a/l * Real.exp (l*u) * Z N β Δ ≤ Z N β Δ := by
    refine le_trans ?_ hw
    rw [show Z N β Δ = ∑ i, exp M i i from rfl,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have hp : 0 ≤ exp M i i := by
      simpa [M] using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one i i
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_right (tilt_lower hl ha) hp
  have hh := le_mul_of_one_le_left (Z_pos N β Δ).le (Real.one_le_exp_iff.mpr (mul_nonneg hl.le hu))
  apply le_of_mul_le_mul_left _ (show 0 < 1+a/l by positivity)
  unfold M at he
  linarith only [he,hh]

/-- A positive exponential rate for the excess wall count. -/
def excessRate (Δ : ℝ) := Real.log (1+Δ/8) / 7

lemma excessRate_pos (hd : 0 < Δ) : 0 < excessRate Δ :=
  div_pos (Real.log_pos (by linarith)) (by norm_num)

private lemma square_exp (N m : ℕ) (p : Point) (hb : 1 ≤ β) (hd : 0 < Δ)
    (hc : Real.log 6 ≤ β*Δ/4)
    (hm : 18 * (2*(m : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ)) :
    let l := excessRate Δ
    let L : ℝ := 2*(m : ℝ)+1
    ∑ i : Basis N, tilt (square p m) l i * exp (generator N β Δ) i i ≤
      Real.exp (l * ((40+32/Δ)*L)) * Z N β Δ := by
  intro l L
  let x := -(β*Δ/4)-l
  let y := 18 * L^2 * Real.exp (-(β*Δ))
  have hb' : 0 < β := by linarith
  have hl : 0 < l := excessRate_pos hd
  have hL : 0 < L := by unfold L; positivity
  have he : Real.exp (7*l) = 1+Δ/8 := by
    unfold l excessRate
    rw [show 7*(Real.log (1+Δ/8)/7) = Real.log (1+Δ/8) by ring,Real.exp_log (by positivity)]
  have hu : l ≤ β*Δ/16 := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+Δ/8)
    unfold l excessRate
    nlinarith [mul_le_mul_of_nonneg_right hb hd.le]
  have hx : l+x = -(β*Δ/4) := by unfold x; ring
  have hg : Real.exp (l+x) ≤ 1/6 := by
    rw [hx,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 6)).mpr
      ((Real.log_le_iff_le_exp (by norm_num)).mp hc)
  have hy : ∑ S ∈ (square p m).powerset, Real.exp ((l+x) * (walls S).card) ≤ Real.exp y := by
    have hh := square_gas p m hg
    rw [sites,← Real.exp_nat_mul] at hh
    push_cast at hh
    rw [show (4 : ℝ)*(l+x) = -(β*Δ) by rw [hx]; ring] at hh
    unfold y L
    convert hh using 2; ring
  refine exponential_wall N _ hb'.le hd.le hl (show 0 < β*Δ/8 by positivity)
    (by positivity) hy ?_ ?_ ?_
  · rw [he]; unfold tension; nlinarith
  · rw [he]; unfold tension x; nlinarith
  · have h₁ : y ≤ β*Δ*L := by
      have hh : 18*L*Real.exp (-(β*Δ)) ≤ β*Δ := by
        rw [Real.exp_neg,← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.exp_pos _)).mpr hm
      unfold y
      linarith only [mul_le_mul_of_nonneg_right hh hL.le]
    have h₂ : ((walls (square p m)).card : ℝ) ≤ 4 * L := by
      unfold L
      exact_mod_cast square_surface p m
    unfold tension
    rw [show β*Δ/8 * ((40+32/Δ)*L) = (5*β*Δ+4*β)*L by field_simp; ring]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ β*(1+Δ) by positivity)]

/-- Uniform exponential tail above a linear wall budget in a square
of side L. No restriction on the geometry of the broken bonds is needed. -/
theorem crowded_tail (N m : ℕ) (p : Point) (hb : 1 ≤ β) (hd : 0 < Δ)
    (hc : Real.log 6 ≤ β*Δ/4)
    (hm : 18 * (2*(m : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ)) (s : ℝ) :
    let L : ℝ := 2*(m : ℝ)+1
    (∑ A ∈ crowded N m p ((44+32/Δ)*L + s), gibbsWeight N β Δ A) / Z N β Δ ≤
      Real.exp (-(excessRate Δ * s)) := by
  intro L
  let l := excessRate Δ
  let u := (40+32/Δ)*L
  let v := (44+32/Δ)*L + s
  let R := square p m
  have hh : Real.exp (l*(u+s)) * (∑ A ∈ crowded N m p v, gibbsWeight N β Δ A) ≤
      Real.exp (l*u) * Z N β Δ := by
    refine le_trans ?_ (square_exp N m p hb hd hc hm)
    have he : ∑ A ∈ crowded N m p v, gibbsWeight N β Δ A =
        ∑ i : Basis N, if v ≤ touching R i then gibbsWeight N β Δ i.val else 0 := by
      unfold crowded
      rw [sum_filter,sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
      rfl
    rw [he,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have hn : 0 ≤ exp (generator N β Δ) i i := by
      simpa using heat_nonneg _ (gen_off (zero_le_one.trans hb) N Δ) (t := 1) zero_le_one i i
    split
    · rename_i h
      rw [gibbsWeight,dite_eq_left i.property]
      apply mul_le_mul_of_nonneg_right _ hn
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (excessRate_pos hd).le
      have hR : ((walls R).card : ℝ) ≤ 4 * L := by
        unfold L R
        exact_mod_cast square_surface p m
      unfold v at h
      unfold u
      change _ ≤ perimeterIn R i
      linarith only [h,hR,touching_le R i]
    · rw [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le hn
  apply (div_le_iff₀ (Z_pos N β Δ)).mpr
  apply le_of_mul_le_mul_left _ (Real.exp_pos (l*(u+s)))
  rw [← mul_assoc,← Real.exp_add,show l*(u+s) + -(excessRate Δ*s) = l*u by unfold l; ring]
  exact hh

/-- A common slope for every length scale, plus an additive allowance s. -/
def linearLimit (m : ℕ) (Δ s : ℝ) :=
  (44 + 32/Δ) * (2*(m : ℝ)+1) + (s + m / excessRate Δ)

/-- At a fixed site, the same linear budget holds simultaneously at all
integer radii up to the cutoff. The failure probability is independent of
the number of radii and the ambient box size. -/
theorem all_radii (N k : ℕ) (p : Point) (hb : 1 ≤ β) (hd : 0 < Δ)
    (hc : Real.log 6 ≤ β*Δ/4)
    (hm : 18 * (2*(k : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ)) (s : ℝ) :
    (∑ A ∈ (range (k+1)).biUnion (fun m => crowded N m p (linearLimit m Δ s)),
      gibbsWeight N β Δ A) / Z N β Δ ≤ 2 * Real.exp (-(excessRate Δ * s)) := by
  let l := excessRate Δ
  let S (m : ℕ) := crowded N m p (linearLimit m Δ s)
  have hl : 0 < l := excessRate_pos hd
  have he (m : ℕ) (hi : m ∈ range (k+1)) :
      (∑ A ∈ S m, gibbsWeight N β Δ A) / Z N β Δ ≤
        (1/2 : ℝ)^m * Real.exp (-(l*s)) := by
    have hu : (m : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    refine (crowded_tail N m p hb hd hc (by linarith) (s + m/l)).trans ?_
    have ht : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)).mpr
        (by linarith [Real.add_one_le_exp 1])
    rw [show -(excessRate Δ * (s + m/l)) = (m : ℝ)*(-1) + -(l*s) by
      change -(l*(s + m/l)) = _
      field_simp
      ring,Real.exp_add,Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ht m)
      (Real.exp_pos _).le
  refine (div_le_div_of_nonneg_right
    (union_weight _ (nonnegative_weight N (zero_le_one.trans hb) Δ) (range (k+1)) S)
    (Z_pos N β Δ).le).trans ?_
  rw [Finset.sum_div]
  refine (sum_le_sum he).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (Real.exp_pos _).le


/-- For every admissible radius at once, only surrounding contours with
many turns and at most linear wall growth are left in the error term. -/
theorem moment_linear (hb : 1 ≤ β) (hd : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hc : Real.log 6 ≤ β*Δ/4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N k : ℕ) (p : Point) (s : ℝ),
      18 * (2*(k : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ) →
      1/2 - ε - 2*Real.exp (-(excessRate Δ*s)) -
        (∑ A ∈ underLimits N (k+1) p id ρ (fun i => linearLimit i Δ s),
          gibbsWeight N β Δ A) / Z N β Δ < pinnedMoment N p β Δ := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨ρ,hρ,hh⟩ := moment_of_rough hb' hd hε
  refine ⟨ρ,hρ,?_⟩
  intro N k p s hm
  have he := rough_split N (k+1) p id ρ (fun i => linearLimit i Δ s) hb'.le Δ
  simp only [id_eq] at he
  linarith only [hh N p,he,all_radii N k p hb hd hc hm s]

/-- Reversed spins with no nearly complete low-turn loop and no excess of
broken bonds in any of the concentric squares. -/
def separated (N k : ℕ) (p : Point) (ρ η Δ s : ℝ) :=
  bad N p \ (nearSparse N p ρ η ∪
    (range (k+1)).biUnion fun m => crowded N m p (linearLimit m Δ s))

/-- The remaining configurations miss a positive fraction of every
low-turn loop, even when comparing just one of their contours to the loop. -/
theorem separated_misses {k i : ℕ} {p : Point} {ρ η s : ℝ} {A : Finset Point}
    (ha : A ∈ separated N k p ρ η Δ s) {t u : Finset Edge}
    (ht : t ∈ sparseLoops p i ρ) (hf : t ⊆ frame (box N)) (hu : u ⊆ walls A) :
    η * t.card < (t.card : ℝ) - (u ∩ t).card := by
  classical
  obtain ⟨hb,hn⟩ := mem_sdiff.mp ha
  have hc := (mem_filter.mp hb).1
  have hi : i ∈ Ico 0 (frame (box N)).card := by
    have hh := (mem_filter.mp ht).2.2.2
    have he := card_le_card hf
    exact mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩
  by_contra! h
  have he : ((u ∩ t).card : ℝ) ≤ (walls A ∩ t).card :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter hu (Subset.refl _)))
  exact hn (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨t,ht,mem_filter.mpr ⟨hc,hf,by linarith only [h,he]⟩⟩⟩))

/-- Uniform reduction to reversed spins separated from all low-turn loops.
The mismatch tolerance can be chosen independently of the error ε. -/
theorem moment_separated (hb : 1 ≤ β) (hd : 0 < Δ) {ε η : ℝ} (hε : 0 < ε)
    (hη : (1+Δ)*η < Δ/4) (hc : Real.log 6 ≤ β*Δ/4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N k : ℕ) (p : Point) (s : ℝ),
      18 * (2*(k : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ) →
      1/2 - ε - 2*Real.exp (-(excessRate Δ*s)) -
        (∑ A ∈ separated N k p ρ η Δ s, gibbsWeight N β Δ A) / Z N β Δ <
          pinnedMoment N p β Δ := by
  obtain ⟨ρ,hρ,hh⟩ := partial_rare (zero_lt_one.trans_le hb) hd hε hη
  refine ⟨ρ,hρ,?_⟩
  intro N k p s hm
  let S := nearSparse N p ρ η
  let T := (range (k+1)).biUnion fun m => crowded N m p (linearLimit m Δ s)
  let w := gibbsWeight N β Δ
  have hw : ∀ A, 0 ≤ w A := nonnegative_weight N (zero_le_one.trans hb) Δ
  have hu : ∑ A ∈ bad N p, w A ≤ (∑ A ∈ separated N k p ρ η Δ s, w A) +
      ((∑ A ∈ S, w A) + ∑ A ∈ T, w A) := by
    rw [← sdiff_union_inter (bad N p) (S ∪ T),
      sum_union (disjoint_sdiff_inter _ _)]
    apply add_le_add le_rfl
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun A _ _ => hw A)).trans
      (sum_union_le_of_nonneg hw S T)
  have he := div_le_div_of_nonneg_right hu (Z_pos N β Δ).le
  rw [add_div,add_div] at he
  unfold pinnedMoment
  unfold w S T at he
  linarith only [he,hh N p,all_radii N k p hb hd hc hm s]

/-- Even after excluding all loops with short block descriptions, the
moment estimate loses at most exp(-u), independently of the volume. -/
theorem moment_blocks (hb : 1 ≤ β) (hd : 0 < Δ) {ε η : ℝ} (hε : 0 < ε)
    (hη : (1+Δ)*η < Δ/4) (hc : Real.log 6 ≤ β*Δ/4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (N k : ℕ) (p : Point) (s u : ℝ),
      18 * (2*(k : ℝ)+1) ≤ β*Δ * Real.exp (β*Δ) →
      1/2 - ε - 2*Real.exp (-(excessRate Δ*s)) - Real.exp (-u) -
        (∑ A ∈ separated N k p ρ η Δ s \ blockEvent N p η (overlapRate β Δ η) u,
          gibbsWeight N β Δ A) / Z N β Δ < pinnedMoment N p β Δ := by
  obtain ⟨ρ,hρ,hh⟩ := moment_separated hb hd hε hη hc
  refine ⟨ρ,hρ,?_⟩
  intro N k p s u hm
  let S := separated N k p ρ η Δ s
  let T := blockEvent N p η (overlapRate β Δ η) u
  let w := gibbsWeight N β Δ
  have he : ∑ A ∈ S, w A ≤ (∑ A ∈ S \ T, w A) + ∑ A ∈ T, w A := by
    conv_lhs => rw [← sdiff_union_inter S T,sum_union (disjoint_sdiff_inter _ _)]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun A _ _ => nonnegative_weight N (zero_le_one.trans hb) Δ A))
  have hu := div_le_div_of_nonneg_right he (Z_pos N β Δ).le
  rw [add_div] at hu
  unfold w S T at hu
  linarith only [hu,hh N k p s hm,block_tail N p (zero_lt_one.trans_le hb) hd η u]

end
end QM.ManyBody.XXZ
