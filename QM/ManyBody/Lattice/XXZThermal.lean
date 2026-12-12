/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZGap
import QM.Finite.GibbsVariational
import QM.Finite.HeatTrace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Thermal comparison for the pinned XXZ magnet

## Main results

* `heat_compare` compares diagonal heat kernels by a time-dependent diagonal weight.
* `contour_weight` bounds the probability of a fixed contour in the quantum Gibbs state.
* `dilute_walls` bounds the broken-bond density at every positive anisotropy.
* `logarithmic_cooling` gives finite-box order under a logarithmic cooling schedule.
* `low_temperature` gives positive magnetization at all sufficiently low positive
  temperatures for strong easy-axis anisotropy, uniformly in volume and site.

The generator is the full spin-half matrix with plus exterior. The proof leaves the
transverse exchange intact away from the contour and pays a local trace penalty
for amplifying exchange on its fringe.
-/

namespace QM.ManyBody.XXZ
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ)

private def entry (i j : ι) := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

/-- Nonnegative off-diagonal entries in the chosen basis. -/
def positiveOff (A : Matrix ι ι ℝ) := ∀ i j, i ≠ j → 0 ≤ A i j

private lemma exp_positive (ha : ∀ i j, 0 ≤ A i j) (i j : ι) : 0 ≤ exp A i j := by
  have hp (n : ℕ) (k l : ι) : 0 ≤ (A ^ n) k l := by
    induction n generalizing l with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun x _ => mul_nonneg (ih x) (ha _ _)
  have hh := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A).mapL (entry i j)
  change 0 ≤ entry i j (exp A)
  refine le_trans ?_ hh.tsum_eq.le
  apply tsum_nonneg
  intro n
  rw [expSeries_apply_eq]
  exact mul_nonneg (by positivity : 0 ≤ (↑n.factorial : ℝ)⁻¹) (hp n _ _)

lemma heat_nonneg (ha : positiveOff A) {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    0 ≤ exp (t • A) i j := by
  let c := ∑ k, |t * A k k|
  have hn : ∀ k l, 0 ≤ (t • A + c • (1 : Matrix ι ι ℝ)) k l := by
    intro k l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · subst l
      rw [mul_one]
      have h : |t * A k k| ≤ c := single_le_sum (f := fun x => |t * A x x|)
        (fun _ _ => abs_nonneg _) (mem_univ k)
      linarith [neg_le_abs (t * A k k)]
    · rename_i h
      simpa using mul_nonneg ht (ha _ _ h)
  have he := exp_positive _ hn i j
  have hc : (algebraMap ℝ (Matrix ι ι ℝ)) (exp c) = exp ((algebraMap ℝ (Matrix ι ι ℝ)) c) :=
    NormedSpace.map_exp _ (continuous_algebraMap ℝ (Matrix ι ι ℝ)) c
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right c),
    ← Algebra.algebraMap_eq_smul_one, ← hc, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ] at he
  exact nonneg_of_mul_nonneg_right he (Real.exp_pos _)

private lemma sandwich (l r w d : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ i j, w i * A i j + (if i = j then w i * d i else 0) ≤ B i j * w j) :
    ∑ j, ((-(∑ k, l k * B k j) * w j + l j * (w j * d j)) * r j +
      l j * w j * ∑ k, A j k * r k) ≤ 0 := by
  have hh (i : ι) :
      l i * (w i * d i) * r i + l i * w i * (∑ j, A i j * r j) ≤
        ∑ j, l i * B i j * w j * r j := by
    have hu := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc i j) (hl i)) (hr j))
    simp only [mul_add,add_mul,mul_ite,ite_mul,mul_zero,zero_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,↓reduceIte] at hu
    simpa only [Finset.mul_sum,mul_assoc,add_comm] using hu
  have hu := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_comm (f := fun i j => l i * B i j * w j * r j)] at hu
  simp only [← Finset.sum_mul] at hu
  simp only [add_mul, neg_mul, sum_add_distrib, sum_neg_distrib] at hu ⊢
  linarith

/-- Compare individual entries at the endpoints of
exp((1/2-t)B) diag(exp(t d)) exp(t A). The assumed entrywise bound makes
the derivative nonpositive because both heat kernels preserve positivity. -/
theorem heat_compare (ha : positiveOff A) (hb : positiveOff B) (d : ι → ℝ)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) (1/2), ∀ i j,
      Real.exp (t*d i) * A i j + (if i = j then Real.exp (t*d i) * d i else 0) ≤
        B i j * Real.exp (t*d j)) (i z : ι) :
    Real.exp (1/2*d i) * exp ((1/2 : ℝ) • A) i z ≤ exp ((1/2 : ℝ) • B) i z := by
  let l := fun (t : ℝ) j => exp ((1/2-t) • B) i j
  let r := fun (t : ℝ) j => exp (t • A) j z
  let w := fun (t : ℝ) j => Real.exp (t*d j)
  let F := fun t => ∑ j, l t j * w t j * r t j
  let G := fun t => ∑ j, ((-(∑ k, l t k * B k j) * w t j + l t j * (w t j * d j)) *
    r t j + l t j * w t j * ∑ k, A j k * r t k)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    apply HasDerivAt.fun_sum
    intro j _
    have hl : HasDerivAt (fun x => l x j) (-(∑ k, l t k * B k j)) t := by
      have hh := (entry i j).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_exp_smul_const B (1/2-t)).scomp t ((hasDerivAt_id' t).const_sub (1/2)))
      simp only [neg_smul, one_smul] at hh
      exact hh
    have hr : HasDerivAt (fun x => r x j) (∑ k, A j k * r t k) t :=
      (entry j z).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
    have hw : HasDerivAt (fun x => w x j) (w t j * d j) t := by
      simpa [w] using ((hasDerivAt_id' t).mul_const (d j)).exp
    exact (hl.mul hw).mul hr
  have hm : AntitoneOn F (Set.Icc 0 (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have h := interior_subset hx
    exact sandwich A B _ _ _ _ (heat_nonneg B hb (sub_nonneg.mpr h.2) i)
      (fun j => heat_nonneg A ha h.1 j z) (hc x h)
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  have := hm (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  simpa [F,l,w,r, Matrix.one_apply,ite_mul,mul_ite] using this

private lemma heat_square (h : A.IsSymm) (i j : ι) :
    exp A i j = ∑ k, exp ((1/2 : ℝ) • A) i k * exp ((1/2 : ℝ) • A) j k := by
  let T := (1/2 : ℝ) • A
  have ht : (exp T)ᵀ = exp T := by rw [← Matrix.exp_transpose]; simp [T,h.eq]
  have he : exp A = exp T * exp T := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl T)]
    congr 1
    unfold T
    rw [← add_smul,show (1/2 : ℝ)+1/2 = 1 by norm_num, one_smul]
  rw [he,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by
    rw [show exp T k j = exp T j k from congrArg (fun M => M j k) ht]

/-- Squaring half-time kernels needs the comparison only up to time 1/2. -/
theorem diagonal_compare (sa : A.IsSymm) (sb : B.IsSymm)
    (ha : positiveOff A) (hb : positiveOff B) (d : ι → ℝ)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) (1/2), ∀ i j,
      Real.exp (t*d i) * A i j + (if i = j then Real.exp (t*d i) * d i else 0) ≤
        B i j * Real.exp (t*d j)) (i : ι) :
    Real.exp (d i) * exp A i i ≤ exp B i i := by
  rw [heat_square A sa, heat_square B sb, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have hh := heat_compare A B ha hb d hc i j
  have hp := mul_self_le_mul_self (mul_nonneg (Real.exp_pos _).le
    (heat_nonneg A ha (by norm_num : (0 : ℝ) ≤ 1/2) i j)) hh
  rw [mul_mul_mul_comm, ← Real.exp_add,show 1/2*d i+1/2*d i = d i by ring] at hp
  exact hp

private def liftC : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix

private lemma exp_lift : liftC (exp A) = exp (liftC A) := by
  apply NormedSpace.map_exp
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp (entry i j).continuous

private lemma lift_herm (h : A.IsSymm) : (liftC A).IsHermitian := by
  ext i j
  change star ((A j i : ℝ) : ℂ) = (A i j : ℂ)
  rw [h.apply]
  simp

private lemma tr_lift : (trace (liftC A)).re = trace A := by
  change (∑ i, (A i i : ℂ)).re = ∑ i, A i i
  simp

lemma trace_positive [Nonempty ι] (h : A.IsSymm) : 0 < trace (exp A) := by
  have hh := (lift_herm A h).neg
  have hp := QM.Finite.partitionFn_pos hh 1
  rw [QM.Finite.partitionFn, QM.Finite.boltzmann_eq_exp hh] at hp
  simpa [← exp_lift, tr_lift] using hp

lemma heat_cauchy (h : A.IsSymm) (i j : ι) :
    2 * exp A i j ≤ exp A i i + exp A j j := by
  rw [heat_square A h,heat_square A h,heat_square A h,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  nlinarith [sq_nonneg (exp ((1/2 : ℝ) • A) i k - exp ((1/2 : ℝ) • A) j k)]

private lemma log_rows [Nonempty ι] (ha : A.IsSymm) (hb : B.IsSymm)
    (hp : positiveOff B) (c : ι → ℝ) (hc : ∀ i, ∑ j, B i j ≤ c i) :
    Real.log (trace (exp (A+B))) - (∑ i, c i * exp (A+B) i i) / trace (exp (A+B)) ≤
      Real.log (trace (exp A)) := by
  let E := exp (A+B)
  have he : trace (B * E) ≤ ∑ i, c i * E i i := by
    have hh : ∑ i, ∑ j, B i j * E i i ≤ ∑ i, c i * E i i := by
      apply sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      have hn : 0 ≤ E i i := by
        unfold E
        rw [heat_square _ (ha.add hb)]
        exact sum_nonneg fun _ _ => mul_self_nonneg _
      exact mul_le_mul_of_nonneg_right (hc i) hn
    have hs : ∑ i, ∑ j, B i j * E j j = ∑ i, ∑ j, B i j * E i i := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hb.apply]
    have hu : 2 * trace (B * E) ≤ (∑ i, ∑ j, B i j * E j j) + ∑ i, ∑ j, B i j * E i i := by
      simp only [Matrix.trace, diag_apply,Matrix.mul_apply,Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [mul_left_comm, ← mul_add]
      by_cases h : i = j
      · subst j; exact le_of_eq (by ring)
      exact mul_le_mul_of_nonneg_left (heat_cauchy _ (ha.add hb) j i) (hp i j h)
    linarith
  have hv := QM.Finite.log_trace_exp_add_ge (lift_herm _ (ha.add hb)) (lift_herm _ hb).neg
  rw [← map_neg, ← map_add, add_neg_cancel_right, ← exp_lift, ← exp_lift,
    ← map_mul, tr_lift,tr_lift,tr_lift,neg_mul,trace_neg] at hv
  have ht := trace_positive _ (ha.add hb)
  rw [neg_div, ← sub_eq_add_neg] at hv
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right he ht.le) _) hv

/-- A symmetric nonnegative perturbation with row sums bounded by c increases
the log partition function by at most c. -/
theorem trace_bound [Nonempty ι] (ha : A.IsSymm) (hb : B.IsSymm)
    (hp : ∀ i j, 0 ≤ B i j) {c : ℝ} (hc : ∀ i, ∑ j, B i j ≤ c) :
    trace (exp (A+B)) ≤ Real.exp c * trace (exp A) := by
  have hv := log_rows A B ha hb (fun i j _ => hp i j) (fun _ => c) hc
  have ht := trace_positive _ (ha.add hb)
  have hu := trace_positive _ ha
  apply (Real.log_le_log_iff ht (mul_pos (Real.exp_pos _) hu)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  rw [← Finset.mul_sum, show ∑ i, exp (A+B) i i = trace (exp (A+B)) from rfl,
    mul_div_cancel_right₀ _ ht.ne'] at hv
  linarith

section Geometry
open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ}

private lemma bit_flip {α : Type} [DecidableEq α] (s t : Finset α) (a : α) :
    bit (s ∆ t) a = bit s a + bit t a := by
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [bit,mem_symmDiff,hs,ht,twice]

lemma walls_flip (s t : Finset Point) : walls (s ∆ t) = walls s ∆ walls t := by
  ext e
  have hh : bit (walls (s ∆ t)) e = bit (walls s ∆ walls t) e := by
    simp only [walls_bit,bit_flip]
    abel
  by_cases h : e ∈ walls (s ∆ t) <;> by_cases k : e ∈ walls s ∆ walls t <;>
    simp [bit,h,k] at hh ⊢

def flip (C : Basis N) : Basis N ≃ Basis N := by
  let f : Basis N → Basis N := fun A => ⟨A.val ∆ C.val, mem_powerset.mpr (by
    intro x hx
    rcases mem_symmDiff.mp hx with h|h
    · exact mem_powerset.mp A.property h.1
    · exact mem_powerset.mp C.property h.1)⟩
  have hi : Function.Involutive f := fun A => Subtype.ext (symmDiff_symmDiff_cancel_right _ _)
  exact ⟨f,f,hi,hi⟩

def near (e : Edge) := shell e.2 ∪ shell (across e)
def fringe (t : Finset Edge) := t.biUnion near

lemma near_card (e : Edge) : (near e).card ≤ 7 := by
  have h (x : Point) : (shell x).card ≤ 4 := by
    unfold shell
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  have hm : e ∈ shell e.2 ∩ shell (across e) :=
    mem_inter.mpr ⟨(mem_shell _ _).mpr (.inl rfl), (mem_shell _ _).mpr (.inr rfl)⟩
  have hp := card_pos.mpr (show (shell e.2 ∩ shell (across e)).Nonempty from ⟨e,hm⟩)
  have := card_union_add_card_inter (shell e.2) (shell (across e))
  unfold near
  have h₁ := h e.2
  have h₂ := h (across e)
  omega

private lemma nearby (e d : Edge) : e ∈ near d ↔ d ∈ near e := by
  simp only [near, mem_union,mem_shell]
  grind

lemma fixed_bit (e : Edge) (A : Finset Point) (x : Point)
    (hx : x ≠ e.2) (hy : x ≠ across e) : x ∈ exchange e A ↔ x ∈ A := by
  let g := Equiv.swap e.2 (across e)
  have he : g x = x := Equiv.swap_apply_of_ne_of_ne hx hy
  constructor
  · intro h
    obtain ⟨y,hy',h'⟩ := mem_image.mp h
    exact (g.injective (h'.trans he.symm)) ▸ hy'
  · exact fun h => mem_image.mpr ⟨x,h,he⟩

lemma untouched (e d : Edge) (A : Finset Point) (h : d ∉ near e) :
    d ∈ walls (exchange e A) ↔ d ∈ walls A := by
  simp only [near,mem_union,mem_shell,not_or] at h
  have hh : bit (walls (exchange e A)) d = bit (walls A) d := by
    rw [walls_bit,walls_bit]
    simp only [bit, fixed_bit e A _ h.1.1 h.2.1, fixed_bit e A _ h.1.2 h.2.2]
  by_cases h1 : d ∈ walls (exchange e A) <;> by_cases h2 : d ∈ walls A <;>
    simp [bit,h1,h2] at hh ⊢

lemma flip_exchange (C A : Basis N) (e : Edge) (h : e ∉ walls C.val) :
    exchange e (flip C A).val = exchange e A.val ∆ C.val := by
  have he : e.2 ∈ C.val ↔ across e ∈ C.val := by
    have hh := walls_bit C.val e
    by_cases h1 : e.2 ∈ C.val <;> by_cases h2 : across e ∈ C.val <;>
      simp [bit,h,h1,h2] at hh ⊢
  have hf : exchange e C.val = C.val := by
    ext x
    by_cases h1 : x = e.2
    · subst x
      rw [he]
      simp [exchange,mem_image,← Equiv.eq_symm_apply]
    by_cases h2 : x = across e
    · subst x
      rw [← he]
      simp [exchange,mem_image,← Equiv.eq_symm_apply]
    exact fixed_bit e C.val x h1 h2
  change (A.val ∆ C.val).image _ = _
  rw [image_symmDiff _ _ (Equiv.swap _ _).injective]
  exact congrArg (fun s => exchange e A.val ∆ s) hf

def count (C : Basis N) (a : Finset Point) : ℝ := ((walls a ∩ walls C.val).card : ℝ)

lemma loss (C a : Basis N) : ((walls a.val).card : ℝ) -
    (walls (flip C a).val).card = 2 * count C a.val - (walls C.val).card := by
  change _ - ((walls (a.val ∆ C.val)).card : ℝ) = _
  rw [walls_flip]
  unfold count
  have hh (X Y : Finset Edge) :
      (X ∆ Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    have hd : Disjoint (X \ Y) (Y \ X) := by
      simp only [disjoint_left,mem_sdiff]; grind
    rw [Finset.symmDiff_def,card_union_of_disjoint hd]
    have h₁ := card_sdiff_add_card_inter X Y
    have h₂ := card_sdiff_add_card_inter Y X
    rw [inter_comm Y X] at h₂
    omega
  have hr := congrArg (fun n : ℕ => (n : ℝ)) (hh (walls a.val) (walls C.val))
  push_cast at hr
  linarith

/-- Number of incidences of a proposed exchange with the contour, counting
the exchange bond itself when it lies on the contour. -/
def degree (T : Finset Edge) (e : Edge) := (near e ∩ T).card

private lemma total_degree (T : Finset Edge) :
    ∑ e ∈ fringe T, degree T e ≤ 7 * T.card := by
  have he (e : Edge) : degree T e = ∑ d ∈ T, if e ∈ near d then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    unfold degree
    congr 1
    ext d
    simp only [mem_inter,mem_filter,nearby e d,and_comm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ T, 7 := by
      apply sum_le_sum
      intro d _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact (card_le_card (fun e he => (mem_filter.mp he).2)).trans (near_card d)
    _ = _ := by simp [mul_comm]

def changes (T : Finset Edge) (e : Edge) := min 6 (degree T e)

lemma variation (C a : Basis N) (e : Edge) :
    count C a.val ≤ count C (exchange e a.val) + changes (walls C.val) e := by
  have h : walls a.val ∩ walls C.val ⊆ (walls (exchange e a.val) ∩ walls C.val) ∪ ((near e).erase e ∩ walls C.val) := by
    intro d hd
    by_cases hde : d = e
    · subst d
      exact mem_union_left _ (mem_inter.mpr ⟨(preserved _ _).mpr (mem_inter.mp hd).1,
        (mem_inter.mp hd).2⟩)
    by_cases he : d ∈ near e
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_erase.mpr ⟨hde,he⟩,(mem_inter.mp hd).2⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨(untouched e d _ he).mpr (mem_inter.mp hd).1,
      (mem_inter.mp hd).2⟩)
  have hc : ((near e).erase e).card ≤ 6 := by
    rw [card_erase_of_mem (show e ∈ near e from mem_union_left _ ((mem_shell _ _).mpr (.inl rfl)))]
    have := near_card e
    omega
  have hh : ((near e).erase e ∩ walls C.val).card ≤ changes (walls C.val) e :=
    le_min ((card_le_card inter_subset_left).trans hc)
      (card_le_card (inter_subset_inter (erase_subset _ _) (Subset.refl _)))
  unfold count
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hh _))

lemma distant (C a : Basis N) (e : Edge) (h : e ∉ fringe (walls C.val)) :
    count C a.val = count C (exchange e a.val) := by
  unfold count
  have he : walls a.val ∩ walls C.val = walls (exchange e a.val) ∩ walls C.val := by
    ext d
    by_cases hd : d ∈ walls C.val
    · have hn : d ∉ near e := fun g => h (mem_biUnion.mpr ⟨d,hd,(nearby e d).mpr g⟩)
      simp [hd,untouched _ _ _ hn]
    simp [hd]
  rw [he]

def fee (C : Basis N) (e : Edge) : ℝ := degree (walls C.val) e / (42 : ℝ)

lemma fee_nonneg (C : Basis N) (e : Edge) : 0 ≤ fee C e := by
  unfold fee
  positivity

/-- Allow either orientation of every exchange on the fringe. Even a
diagonal contribution here is harmless for the trace bound. -/
def boost (C : Basis N) : Matrix (Basis N) (Basis N) ℝ :=
  fun a b => ∑ e ∈ fringe (walls C.val), if exchange e a.val = b.val then fee C e else 0

lemma boost_nonneg (C a b : Basis N) : 0 ≤ boost C a b :=
  sum_nonneg fun _ _ => ite_nonneg (fee_nonneg _ _) le_rfl

lemma boost_symm (C : Basis N) : (boost C).IsSymm := by
  ext a b
  apply sum_congr rfl
  intro e _
  have he : exchange e b.val = a.val ↔ exchange e a.val = b.val := by
    constructor <;> intro h <;> rw [← h,exchange_twice]
  simp only [he]

lemma boost_row (C a : Basis N) :
    ∑ b, boost C a b ≤ ((walls C.val).card : ℝ) / 6 := by
  unfold boost
  rw [sum_comm]
  calc
    _ ≤ ∑ e ∈ fringe (walls C.val), (fee C e : ℝ) := by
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
        simpa [hn] using fee_nonneg C e
    _ ≤ _ := by
      have h : (∑ e ∈ fringe (walls C.val), (degree (walls C.val) e : ℝ)) ≤
          7 * (walls C.val).card := by exact_mod_cast total_degree _
      simp only [fee,div_eq_mul_inv,← Finset.sum_mul]
      linarith

/-- At each step the exponential grows at least twice as fast as the
linear incidence allowance. At degree six the allowance reaches 1/7. -/
private lemma fee_bound (C : Basis N) (e : Edge) (he : e ∈ fringe (walls C.val))
    {r k : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ k) (hs : k * Real.exp (6*r) ≤ 1/7) :
    k * Real.exp ((changes (walls C.val) e : ℝ)*r) ≤ fee C e := by
  have hp : 0 < degree (walls C.val) e := by
    obtain ⟨d,hd,hed⟩ := mem_biUnion.mp he
    exact card_pos.mpr ⟨d,mem_inter.mpr ⟨(nearby e d).mp hed,hd⟩⟩
  have hstep (i : ℕ) (hi : 0 < i)
      (hu : k * Real.exp (((i+1 : ℕ) : ℝ)*r) ≤ ((i+1 : ℕ) : ℝ)/42) :
      k * Real.exp ((i : ℝ)*r) ≤ (i : ℝ)/42 := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,← mul_assoc] at hu
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp r by linarith [Real.add_one_le_exp r])
      (mul_nonneg hk (Real.exp_pos ((i : ℝ)*r)).le)
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hu (i : ℕ) (hi : 0 < i) (hi' : i ≤ 6) :
      k * Real.exp ((i : ℝ)*r) ≤ (i : ℝ)/42 := by
    induction hi' using Nat.decreasingInduction with
    | self => norm_num; linarith
    | of_succ j _ ih => exact hstep j hi (ih (by omega))
  unfold changes fee
  exact (hu _ (by omega) (min_le_left _ _)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right 6 (degree (walls C.val) e)) (by norm_num))

/-- Longitudinal energy saved by flipping C, in units of temperature. -/
def shift (C : Basis N) (r : ℝ) (a : Basis N) :=
  r * (2 * count C a.val - (walls C.val).card)

lemma hop_nonneg (a b : Basis N) : 0 ≤ hopping N a b :=
  sum_nonneg fun _ _ => by split <;> simp

/-- Far exchanges commute with the spin flip. A near exchange can alter
at most six other contour indicators, hence the half-time factor exp(6r). -/
private lemma hop_compare (C a b : Basis N) {r k t : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ k)
    (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) (hs : k * Real.exp (6*r) ≤ 1/7) :
    Real.exp (t * shift C r a) * (k * hopping N a b) ≤
      (k * hopping N (flip C a) (flip C b) + boost C a b) * Real.exp (t * shift C r b) := by
  let F := fringe (walls C.val)
  let W := walls a.val
  let f := fun e => if exchange e a.val = b.val then (1 : ℝ) else 0
  let g := fun e => if exchange e (flip C a).val = (flip C b).val then (1 : ℝ) else 0
  let x := Real.exp (t * shift C r a)
  let y := Real.exp (t * shift C r b)
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have far : W \ F ⊆ walls (flip C a).val := by
    intro e he
    obtain ⟨hw,hf⟩ := mem_sdiff.mp he
    have hn : e ∉ walls C.val := fun h =>
      hf (mem_biUnion.mpr ⟨e,h,mem_union_left _ ((mem_shell _ _).mpr (.inl rfl))⟩)
    change e ∈ walls (a.val ∆ C.val)
    rw [walls_flip]
    exact mem_symmDiff.mpr (.inl ⟨hw,hn⟩)
  have hfar : x * (k * ∑ e ∈ W \ F, f e) ≤ k * hopping N (flip C a) (flip C b) * y := by
    have hg : ∑ e ∈ W \ F, g e ≤ hopping N (flip C a) (flip C b) :=
      sum_le_sum_of_subset_of_nonneg far fun _ _ _ => by unfold g; split <;> simp
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hk) hy)
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply sum_le_sum
    intro e he
    have hf := (mem_sdiff.mp he).2
    by_cases h : exchange e a.val = b.val
    · have hn : e ∉ walls C.val := fun hh =>
        hf (mem_biUnion.mpr ⟨e,hh,mem_union_left _ ((mem_shell _ _).mpr (.inl rfl))⟩)
      have heq : x = y := by unfold x y shift; rw [distant C a e hf,h]
      have hflip : exchange e (flip C a).val = (flip C b).val := by
        rw [flip_exchange C a e hn,h]; rfl
      simp [f,g,h,hflip,heq,mul_comm]
    · simp [f,h]
      exact mul_nonneg (mul_nonneg hk (by unfold g; split <;> simp)) hy
  have hnear : x * (k * ∑ e ∈ W ∩ F, f e) ≤ boost C a b * y := by
    have hg : (∑ e ∈ W ∩ F, if exchange e a.val = b.val then fee C e else 0) ≤ boost C a b :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => ite_nonneg (fee_nonneg _ _) le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_right hg hy)
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply sum_le_sum
    intro e he
    by_cases h : exchange e a.val = b.val
    · have hv := variation C a e
      have hfee := fee_bound C e (mem_inter.mp he).2 hr hk hs
      let m : ℝ := changes (walls C.val) e
      have hm : 0 ≤ m := Nat.cast_nonneg _
      have hr₀ : 0 ≤ r := by linarith
      rw [h] at hv
      have hw : t * shift C r a ≤ m*r + t * shift C r b := by
        unfold shift
        have h1 := mul_le_mul_of_nonneg_left hv (mul_nonneg ht.1 hr₀)
        change t*r*count C a.val ≤ t*r*(count C b.val + m) at h1
        nlinarith only [h1, mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hm hr₀)]
      have hx : x ≤ Real.exp (m*r) * y := by unfold x y; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hw
      simp only [f,h,↓reduceIte,mul_one]
      calc
        x * k ≤ (Real.exp (m*r) * y) * k := mul_le_mul_of_nonneg_right hx hk
        _ = k * Real.exp (m*r) * y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfee hy
    · simp [f,h]
  change x * (k * ∑ e ∈ W, f e) ≤ _ * y
  have hh : W \ (W ∩ F) = W \ F := by ext; simp
  rw [← sum_sdiff (show W ∩ F ⊆ W from inter_subset_left), hh, mul_add, mul_add, add_mul]
  exact add_le_add hfar hnear

/-- Dimensionless cost of an antiparallel pair in the longitudinal part. -/
def tension (β Δ : ℝ) := β * (1+Δ) / 2

def generator (N : ℕ) (β Δ : ℝ) := (-β) • pinned N Δ

lemma gen_entry (β Δ : ℝ) (a b : Basis N) :
    generator N β Δ a b = β / 2 * hopping N a b -
      (if a = b then tension β Δ * (walls a.val).card else 0) := by
  simp only [generator,pinned,Matrix.smul_apply,Matrix.sub_apply,diagonal_apply,
    smul_eq_mul,tension]
  split <;> ring

lemma gen_symm (N : ℕ) (β Δ : ℝ) : (generator N β Δ).IsSymm := by
  unfold generator
  exact (pinned_symm N Δ).smul _

lemma gen_off {β : ℝ} (hb : 0 ≤ β) (N : ℕ) (Δ : ℝ) : positiveOff (generator N β Δ) := by
  intro a b hab
  rw [gen_entry,ite_eq_right hab,sub_zero]
  exact mul_nonneg (by positivity) (hop_nonneg a b)

def permute (C : Basis N) := Matrix.reindexAlgEquiv ℝ ℝ (flip C).symm

lemma permute_apply (C : Basis N) (M : Matrix (Basis N) (Basis N) ℝ) (a b : Basis N) :
    permute C M a b = M (flip C a) (flip C b) := rfl

/-- Sufficient regime for a contour penalty. The second inequality bounds
the amplified transverse exchange on bonds touching the contour. -/
structure Regime (β Δ : ℝ) : Prop where
  positive : 0 < β
  cold : Real.log 15 ≤ 2 * (tension β Δ - 1/6)
  transverse : β / 2 * Real.exp (6 * tension β Δ) ≤ 1/7

variable {β Δ : ℝ}

lemma Regime.one_le (h : Regime β Δ) : 1 ≤ tension β Δ := by
  have he : Real.exp 2 ≤ 15 := by
    rw [show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  linarith [h.cold, (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 15)).mpr he]

private lemma tilted (C : Basis N) (h : Regime β Δ) (a z : Basis N) :
    Real.exp (1/2 * shift C (tension β Δ) a) * exp ((1/2 : ℝ) • generator N β Δ) a z ≤
      exp ((1/2 : ℝ) • (permute C (generator N β Δ) + boost C)) a z := by
  have hoff := gen_off h.positive.le N Δ
  apply heat_compare _ _ hoff
  · intro i j hj
    exact add_nonneg (hoff _ _ ((flip C).injective.ne hj)) (boost_nonneg C i j)
  intro t ht i j
  have hh := hop_compare C i j h.one_le (half_pos h.positive).le ht h.transverse
  rw [Matrix.add_apply, permute_apply, gen_entry, gen_entry]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
    have heq : shift C (tension β Δ) i = tension β Δ *
        (((walls i.val).card : ℝ) - (walls (flip C i).val).card) := by rw [loss]; rfl
    linear_combination hh + Real.exp (t * shift C (tension β Δ) i) * heq
  · simpa only [he, (flip C).injective.ne he, ↓reduceIte,sub_zero,add_zero] using hh

lemma trace_permute (C : Basis N) (M : Matrix (Basis N) (Basis N) ℝ) :
    trace (exp (permute C M)) = trace (exp M) := by
  have he := NormedSpace.map_exp (permute C)
    (permute C).toLinearMap.continuous_of_finiteDimensional M
  exact (congrArg Matrix.trace he.symm).trans (Matrix.trace_map (permute C) _)

open QM.Finite.HeatTrace

lemma permuted_symm (C : Basis N) (M : Matrix (Basis N) (Basis N) ℝ)
    (h : M.IsSymm) : (permute C M).IsSymm := by
  ext i j
  exact h.apply (flip C i) (flip C j)

/-- The endpoint trace estimate grows linearly in b on the logarithmic scale.
Interpolation will use only a single unit of this cost. -/
private lemma boosted_endpoint (C : Basis N) (M : Matrix (Basis N) (Basis N) ℝ)
    (hs : M.IsSymm) (b : ℝ) (hb : 0 ≤ b) :
    trace (heat (permute C M + boost C) b) ≤
      Real.exp (b * (((walls C.val).card : ℝ) / 6)) * trace (heat M b) := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  have hp : ∀ i j, 0 ≤ (b • boost C) i j :=
    fun i j => mul_nonneg hb (boost_nonneg C i j)
  have hc (i : Basis N) : ∑ j, (b • boost C) i j ≤ b * (((walls C.val).card : ℝ) / 6) := by
    simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (boost_row C i) hb
  unfold heat
  rw [smul_add, ← map_smul, ← trace_permute C (b • M)]
  exact trace_bound _ _ (permuted_symm C _ (hs.smul b)) ((boost_symm C).smul b) hp hc

/-- A fixed contour costs the same exponential factor at every colder
temperature. The comparison uses the reference inverse temperature β
on the two half steps around the measurement. -/
theorem colder_contour_weight (h : Regime β Δ) {γ : ℝ} (hg : β ≤ γ)
    (C : Basis N) (E : Finset (Basis N)) (he : ∀ a ∈ E, walls C.val ⊆ walls a.val) :
    ∑ a ∈ E, exp (generator N γ Δ) a a ≤
      Real.exp (1/6 - tension β Δ) ^ (walls C.val).card * trace (exp (generator N γ Δ)) := by
  let M := generator N β Δ
  let B := permute C M + boost C
  let b := γ / β
  let n : ℝ := (walls C.val).card
  have hb : 1 ≤ b := (one_le_div h.positive).mpr hg
  have ha : M.IsSymm := gen_symm N β Δ
  have hs : B.IsSymm := (permuted_symm C M ha).add (boost_symm C)
  have hn : positiveOff B := fun i j hij =>
    add_nonneg (gen_off h.positive.le N Δ _ _ ((flip C).injective.ne hij)) (boost_nonneg C i j)
  have hx : heat M b = exp (generator N γ Δ) := by
    unfold heat M b generator
    rw [smul_smul,mul_neg,div_mul_cancel₀ _ h.positive.ne']
  have hu (i : Basis N) (hi : i ∈ E) (j : Basis N) :
      Real.exp (tension β Δ * n / 2) * heat M (1/2) i j ≤ heat B (1/2) i j := by
    have hd : shift C (tension β Δ) i = tension β Δ * n := by
      unfold shift count n
      rw [inter_eq_right.mpr (he i hi)]
      ring
    rw [← hd,div_eq_inv_mul,show (2 : ℝ)⁻¹ = 1/2 by ring]
    exact tilted C h i j
  have hh := localize M B ha hs hb (fun _ => heat_nonneg M (gen_off h.positive.le N Δ))
    (heat_nonneg B hn (by norm_num : (0 : ℝ) ≤ 1/2))
    (boosted_endpoint C M ha b (zero_le_one.trans hb)) E hu
  rw [hx] at hh
  rw [← Real.exp_nat_mul,show ((walls C.val).card : ℝ) * (1/6 - tension β Δ) =
    n / 6 - tension β Δ * n by unfold n; ring]
  exact hh

/-- The unnormalized Gibbs weight of a fixed contour, including all
quantum exchanges in its interior and exterior. -/
theorem contour_weight (h : Regime β Δ) (C : Basis N) (E : Finset (Basis N))
    (he : ∀ a ∈ E, walls C.val ⊆ walls a.val) :
    ∑ a ∈ E, exp (generator N β Δ) a a ≤
      Real.exp (1/6 - tension β Δ) ^ (walls C.val).card * trace (exp (generator N β Δ)) := by
  exact colder_contour_weight h le_rfl C E he

/-- The diagonal of the full quantum Boltzmann operator, extended by zero
outside the box configuration space. -/
def gibbsWeight (N : ℕ) (β Δ : ℝ) (A : Finset Point) : ℝ :=
  if ha : A ∈ configs N then exp (generator N β Δ) ⟨A,ha⟩ ⟨A,ha⟩ else 0

def Z (N : ℕ) (β Δ : ℝ) := trace (exp (generator N β Δ))

lemma Z_pos (N : ℕ) (β Δ : ℝ) : 0 < Z N β Δ := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  exact trace_positive _ (gen_symm N β Δ)

lemma nonnegative_weight (N : ℕ) (h : 0 ≤ β) (Δ : ℝ) (A : Finset Point) :
    0 ≤ gibbsWeight N β Δ A := by
  unfold gibbsWeight
  split
  · rename_i ha
    simpa using heat_nonneg _ (gen_off h N Δ) (t := 1) zero_le_one
      ⟨A,ha⟩ ⟨A,ha⟩
  · exact le_rfl

lemma weight_nonneg (N : ℕ) (h : Regime β Δ) (A : Finset Point) :
    0 ≤ gibbsWeight N β Δ A :=
  nonnegative_weight N h.positive.le Δ A

theorem colder_deletion (N : ℕ) (h : Regime β Δ) {γ : ℝ} (hg : β ≤ γ) (t : Finset Edge) (ht : Closed t) :
    ∑ A ∈ event N t, gibbsWeight N γ Δ A ≤
      Real.exp (1/6-tension β Δ) ^ t.card * Z N γ Δ := by
  by_cases hn : (event N t).Nonempty
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨hac,hta⟩ := mem_filter.mp ha
    let C : Basis N := ⟨inside N t,mem_powerset.mpr (filter_subset _ _)⟩
    have hc : walls C.val = t := walls_inside ht
      (hta.trans (walls_subset (mem_powerset.mp hac)))
    let E := (event N t).subtype (· ∈ configs N)
    have he (a : Basis N) (ha : a ∈ E) : walls C.val ⊆ walls a.val := by
      rw [hc]
      exact (mem_filter.mp (mem_subtype.mp ha)).2
    have hh := colder_contour_weight h hg C E he
    rw [hc] at hh
    rw [← sum_subtype_of_mem (s := event N t) (p := (· ∈ configs N)) _ (fun x hx => (mem_filter.mp hx).1)]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
    intro a _
    simp [gibbsWeight]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact mul_nonneg (by positivity) (Z_pos _ _ _).le

theorem quantum_deletion (N : ℕ) (h : Regime β Δ) (t : Finset Edge) (ht : Closed t) :
    ∑ A ∈ event N t, gibbsWeight N β Δ A ≤
      Real.exp (1/6-tension β Δ) ^ t.card * Z N β Δ :=
  colder_deletion N h le_rfl t ht

/-- Expected longitudinal spin in units with eigenvalues ±1/2. -/
def pinnedMoment (N : ℕ) (p : Point) (β Δ : ℝ) :=
  1/2 - (∑ A ∈ bad N p, gibbsWeight N β Δ A) / Z N β Δ

/-- The same finite-volume bound holds for every colder Gibbs state. -/
theorem colder_ordered (N : ℕ) (p : Point) (h : Regime β Δ) {γ : ℝ} (hg : β ≤ γ) :
    1/4 ≤ pinnedMoment N p γ Δ := by
  let q := Real.exp (1/6-tension β Δ)
  have hq : 0 < q := Real.exp_pos _
  have hu : 15*q^2 ≤ 1 := activity (by linarith [h.cold])
  have hz := Z_pos N γ Δ
  have he := peierls_of_contours N p hq _ (nonnegative_weight N (h.positive.le.trans hg) Δ) hz.le (colder_deletion N h hg)
  have hh : (∑ A ∈ bad N p, gibbsWeight N γ Δ A) / Z N γ Δ ≤ 1/4 :=
    (div_le_iff₀ hz).mpr (he.trans
      (mul_le_mul_of_nonneg_right (geometric _ hu) hz.le))
  unfold pinnedMoment
  linarith

theorem ordered (N : ℕ) (p : Point) (h : Regime β Δ) :
    1/4 ≤ pinnedMoment N p β Δ :=
  colder_ordered N p h le_rfl

open Filter

/-- Longitudinal order in the thermodynamic liminf at fixed positive temperature. -/
theorem colder_spontaneous (p : Point) (h : Regime β Δ) {γ : ℝ} (hg : β ≤ γ) :
    1/4 ≤ liminf (fun N => pinnedMoment N p γ Δ) atTop := by
  apply le_liminf_of_le _ (Eventually.of_forall fun N => colder_ordered N p h hg)
  apply IsBoundedUnder.isCoboundedUnder_ge
  apply isBoundedUnder_of_eventually_le (a := 1/2)
  apply Eventually.of_forall
  intro N
  exact sub_le_self _ (div_nonneg (sum_nonneg fun A _ => nonnegative_weight N (h.positive.le.trans hg) Δ A)
    (Z_pos N γ Δ).le)

/-- Longitudinal order in the thermodynamic liminf at fixed positive temperature. -/
theorem spontaneous (p : Point) (h : Regime β Δ) :
    1/4 ≤ liminf (fun N => pinnedMoment N p β Δ) atTop :=
  colder_spontaneous p h le_rfl

/-- The window is specified in units of longitudinal exchange. -/
def lowerScale : ℝ := Real.log 15 + 1/3

private lemma lowerScale_pos : 0 < lowerScale := by
  unfold lowerScale
  have := Real.log_pos (by norm_num : (1 : ℝ) < 15)
  positivity

private lemma lowerScale_upper : lowerScale + 1/300 ≤ 306/100 := by
  have he : (15 : ℝ) ≤ Real.exp (2 + 72/100) := by
    have hh := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (24/1000)) 30
    rw [← Real.exp_nat_mul] at hh
    have hu := mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2)
      hh (by positivity) (by positivity)
    rw [← Real.exp_nat_mul,← Real.exp_add] at hu
    norm_num at hu ⊢
    linarith
  unfold lowerScale
  linarith [(Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 15)).mpr he]

private lemma exp_bound {r : ℝ} (h : 2*r ≤ lowerScale + 1/300) :
    Real.exp (6*r) ≤ 9300 := by
  have he := Real.exp_le_exp.mpr (show 6*r ≤ 3 * Real.log 15 + (1+1/100) by
    unfold lowerScale at h; linarith)
  rw [Real.exp_add,Real.exp_add,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 15)] at he
  have hh := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1/100) (by norm_num)
  have hu := mul_le_mul Real.exp_one_lt_d9.le hh (Real.exp_pos _).le (by norm_num)
  linarith

/-- A concrete nonempty interval of inverse temperatures for every sufficiently
strong easy-axis anisotropy. -/
theorem strong_axis (hd : 100000 ≤ 1 + Δ)
    (hl : lowerScale / (1 + Δ) ≤ β) (hu : β ≤ (lowerScale + 1/300) / (1 + Δ)) :
    Regime β Δ := by
  have hp : 0 < 1 + Δ := lt_of_lt_of_le (by norm_num) hd
  have hb : 0 < β := lt_of_lt_of_le (div_pos lowerScale_pos hp) hl
  have hr : 2 * tension β Δ ≤ lowerScale + 1/300 := by
    unfold tension; linarith [(le_div_iff₀ hp).mp hu]
  refine ⟨hb, ?_, ?_⟩
  · rw [div_le_iff₀ hp] at hl
    unfold tension
    unfold lowerScale at hl
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_left (exp_bound hr) (half_pos hb).le)
    nlinarith only [(le_div_iff₀ hp).mp hu,mul_le_mul_of_nonneg_left hd hb.le,lowerScale_upper]

/-- The diagonal spin operator in the pinned spin-half basis. -/
def longitudinalSpin (N : ℕ) (p : Point) : Matrix (Basis N) (Basis N) ℝ :=
  diagonal fun a => (1/2 : ℝ) - if p ∈ a.val then 1 else 0

theorem pinnedMoment_eq_trace (N : ℕ) (p : Point) (β Δ : ℝ) :
    pinnedMoment N p β Δ =
      trace (longitudinalSpin N p * exp ((-β) • pinned N Δ)) /
        trace (exp ((-β) • pinned N Δ)) := by
  let M := exp (generator N β Δ)
  have he : ∑ A ∈ bad N p, gibbsWeight N β Δ A =
      ∑ a : Basis N, if p ∈ a.val then M a a else 0 := by
    unfold bad
    rw [sum_filter, sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro a _
    simp [gibbsWeight,M]
  have ht : trace (longitudinalSpin N p * M) = (1/2 : ℝ) * trace M -
      ∑ a : Basis N, if p ∈ a.val then M a a else 0 := by
    simp only [Matrix.trace, diag_apply, longitudinalSpin, diagonal_mul, sub_mul,ite_mul,
      zero_mul,one_mul,sum_sub_distrib, Finset.mul_sum]
  unfold pinnedMoment
  change _ = trace (longitudinalSpin N p * M) / Z N β Δ
  rw [ht, he, sub_div, show Z N β Δ = trace M from rfl, mul_div_cancel_right₀ _ (show trace M ≠ 0 from (Z_pos N β Δ).ne')]

/-- The entire low-temperature half-line at fixed easy-axis anisotropy.
The cutoff is independent of the volume and the observation site. -/
theorem low_temperature (hd : 100000 ≤ 1 + Δ) (hl : lowerScale ≤ β * (1 + Δ))
    (p : Point) :
    (∀ N, 1/4 ≤ pinnedMoment N p β Δ) ∧
      1/4 ≤ liminf (fun N => pinnedMoment N p β Δ) atTop := by
  have hp : 0 < 1 + Δ := lt_of_lt_of_le (by norm_num) hd
  have href : Regime (lowerScale / (1 + Δ)) Δ :=
    strong_axis hd le_rfl (div_le_div_of_nonneg_right (by linarith) hp.le)
  have hg := (div_le_iff₀ hp).mpr hl
  exact ⟨fun N => colder_ordered N p href hg, colder_spontaneous p href hg⟩

/-- At every sufficiently strong fixed anisotropy there is a nonempty interval
of positive inverse temperatures exhibiting order. -/
theorem strong_order {Δ : ℝ} (hd : 100000 ≤ 1 + Δ) :
    ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < b₂ ∧ ∀ β ∈ Set.Icc b₁ b₂, ∀ p : Point,
      1/4 ≤ liminf (fun N => pinnedMoment N p β Δ) atTop := by
  have hp : 0 < 1 + Δ := lt_of_lt_of_le (by norm_num) hd
  refine ⟨lowerScale/(1+Δ),(lowerScale+1/300)/(1+Δ),div_pos lowerScale_pos hp,
    div_lt_div_of_pos_right (by linarith) hp,?_⟩
  exact fun _ hh p => (low_temperature hd ((div_le_iff₀ hp).mp hh.1) p).2

/-- Expected number of antiparallel bonds, including bonds to the plus exterior. -/
def meanWalls (N : ℕ) (β Δ : ℝ) :=
  (∑ a : Basis N, ((walls a.val).card : ℝ) * exp (generator N β Δ) a a) / Z N β Δ

private lemma wall_sum (N : ℕ) (x : ℝ) :
    ∑ a : Basis N, Real.exp (x * (walls a.val).card) ≤
      (1 + Real.exp x) ^ (frame (box N)).card := by
  let f (a : Basis N) := walls a.val
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← inside_walls (mem_powerset.mp a.property), ← inside_walls (mem_powerset.mp b.property)]
    exact congrArg (inside N) h
  have hs : univ.image f ⊆ (frame (box N)).powerset := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (walls_subset (mem_powerset.mp a.property))
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun t : Finset Edge => Real.exp x ^ t.card)
    hs (fun _ _ _ => by positivity)
  rw [sum_image hf.injOn] at hh
  have he := prod_one_add (f := fun _ : Edge => Real.exp x) (frame (box N))
  simp only [prod_const] at he
  rw [he]
  simpa only [f, ← Real.exp_nat_mul, mul_comm x] using hh

private lemma one_le_Z (N : ℕ) (hb : 0 ≤ β) (Δ : ℝ) : 1 ≤ Z N β Δ := by
  let v (a : Basis N) := -(tension β Δ * (walls a.val).card)
  have he := diagonal_compare (diagonal v) (generator N β Δ) (isSymm_diagonal _)
    (gen_symm _ _ _) (by intro i j h; simp [h]) (gen_off hb _ _) (fun _ => 0)
    (by
      intro t _ i j
      rw [gen_entry]
      have hh := mul_nonneg (show 0 ≤ β/2 by positivity) (hop_nonneg i j)
      by_cases h : i = j <;> simp [h,v] <;> subst_vars <;> linarith) (plus N)
  rw [Matrix.exp_diagonal,diagonal_apply_eq,Pi.coe_exp,← Real.exp_eq_exp_ℝ] at he
  simp [v,plus,walls,frame] at he
  exact he.trans (single_le_sum (f := fun a => exp (generator N β Δ) a a)
    (fun a _ => by simpa using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one a a)
    (mem_univ _))

/-- Compare the expected wall count to a classical partition sum with
an adjustable reduction θ of the dimensionless wall cost. -/
lemma wall_pressure (N : ℕ) (hb : 0 ≤ β) (Δ θ : ℝ) :
    θ * meanWalls N β Δ ≤ Real.log (∑ a : Basis N,
      Real.exp ((θ - β*Δ/2) * (walls a.val).card)) := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let x := θ - β * Δ / 2
  let w (a : Basis N) : ℝ := (walls a.val).card
  let D := diagonal (fun a => x * w a)
  let G := generator N β Δ
  have hd : D.IsSymm := isSymm_diagonal _
  have ho : positiveOff (G - D) := by
    intro i j h
    simpa [D,G,diagonal_apply,h] using gen_off hb N Δ i j h
  have hr (a : Basis N) : ∑ b, (G - D) a b ≤ -(θ*w a) := by
    simp only [G,D,Matrix.sub_apply,gen_entry,diagonal_apply,sum_sub_distrib,
      ← Finset.mul_sum,sum_ite_eq,mem_univ,↓reduceIte]
    unfold tension x w
    linarith only [mul_le_mul_of_nonneg_left (hop_rows a) (show 0 ≤ β/2 by positivity)]
  have hv := log_rows D (G-D) hd ((gen_symm N β Δ).sub hd) ho (fun a => -(θ*w a)) hr
  rw [add_sub_cancel, show trace (exp D) = ∑ a, exp D a a from rfl] at hv
  simp only [neg_mul,sum_neg_distrib,neg_div,sub_neg_eq_add,D,Matrix.exp_diagonal,
    diagonal_apply_eq,Pi.coe_exp,← Real.exp_eq_exp_ℝ] at hv
  rw [show θ * meanWalls N β Δ =
      (∑ a : Basis N, θ*w a * exp G a a) / Z N β Δ by
        unfold meanWalls
        rw [← mul_div_assoc, Finset.mul_sum]
        simp only [w,G,mul_assoc]]
  exact (le_add_of_nonneg_left (Real.log_nonneg (one_le_Z N hb Δ))).trans hv

/-- Uniform exponential bound on the density of broken bonds. The transverse
exchange is included at full strength for every anisotropy. -/
theorem dilute_walls (N : ℕ) (hb : 0 ≤ β) (Δ : ℝ) :
    meanWalls N β Δ ≤ (frame (box N)).card * Real.exp (1 - β * Δ / 2) := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let x := 1 - β * Δ / 2
  have hu := wall_pressure N hb Δ 1
  rw [one_mul] at hu
  refine hu.trans ((Real.log_le_log (by positivity) (wall_sum N x)).trans ?_)
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp x by positivity)] :
      Real.log (1 + Real.exp x) ≤ Real.exp x) (by positivity)

lemma moment_of_mean (N : ℕ) (p : Point) (hb : 0 ≤ β) (he : meanWalls N β Δ ≤ 1) :
    1/4 ≤ pinnedMoment N p β Δ := by
  have hu : 4 * ((∑ A ∈ bad N p, gibbsWeight N β Δ A) / Z N β Δ) ≤ meanWalls N β Δ := by
    have hs : ∑ A ∈ bad N p, gibbsWeight N β Δ A =
        ∑ a : Basis N, if p ∈ a.val then gibbsWeight N β Δ a.val else 0 := by
      unfold bad
      rw [sum_filter,sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
    unfold meanWalls
    rw [hs, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ (Z_pos N β Δ).le
    apply sum_le_sum
    intro a _
    have hn : 0 ≤ exp (generator N β Δ) a a := by
      simpa using heat_nonneg _ (gen_off hb N Δ) (t := 1) zero_le_one a a
    by_cases h : p ∈ a.val
    · rw [ite_eq_left h, gibbsWeight, dite_eq_left a.property]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast perimeter ⟨p,h⟩) hn
    · rw [ite_eq_right h,mul_zero]
      exact mul_nonneg (by positivity) hn
  unfold pinnedMoment
  linarith

/-- For every positive anisotropy the inverse temperature needed to order a
finite box grows at most logarithmically in its number of bonds. -/
theorem logarithmic_cooling (N : ℕ) (p : Point) (hb : 0 ≤ β)
    (hc : 1 + Real.log (frame (box N)).card ≤ β * Δ / 2) :
    1/4 ≤ pinnedMoment N p β Δ := by
  have he : meanWalls N β Δ ≤ 1 := by
    refine (dilute_walls N hb Δ).trans ?_
    by_cases h : (frame (box N)).card = 0
    · simp [h]
    have hp : (0 : ℝ) < (frame (box N)).card := by positivity
    apply (Real.log_le_log_iff (mul_pos hp (Real.exp_pos _)) zero_lt_one).mp
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_one]
    linarith
  exact moment_of_mean N p hb he

end Geometry
end
end QM.ManyBody.XXZ
