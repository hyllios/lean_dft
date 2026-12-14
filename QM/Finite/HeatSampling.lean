/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/

import QM.Finite.HeatPartition

/-!
# Sampling a bounded observable without bias

## Main results

* `moments` gives a finite measurement with the requested mean and
  variance independent of the value being measured.
* `sampling_trace` bounds a symmetrized perturbation with a quadratic
  penalty by its constant-coefficient trials.
-/
namespace QM.Finite.HeatTrace.Sampling
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A J : Matrix ι ι ℝ}
  {m n j : ℕ} {x y a b r c : ℝ} {f : ι → ℝ}

def middle (x : ℝ) := min |x| (1/2)

def slope (x : ℝ) := max 0 (min 1 (3/2 - |x|))

def arc (x : ℝ) := Real.sqrt (3/4 - middle x ^ 2)

/-- Square root of a centered quadratic B-spline. -/
def spline (x : ℝ) := arc x * slope x

lemma middle_range (x : ℝ) : 0 ≤ middle x ∧ middle x ≤ 1/2 :=
  ⟨le_min (abs_nonneg _) (by norm_num),min_le_right ..⟩

lemma slope_range (x : ℝ) : 0 ≤ slope x ∧ slope x ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

lemma arc_sq (x : ℝ) : arc x ^ 2 = 3/4 - middle x ^ 2 := by
  apply Real.sq_sqrt
  nlinarith only [pow_le_pow_left₀ (middle_range x).1 (middle_range x).2 2]

lemma arc_range (x : ℝ) : 1/2 ≤ arc x ∧ arc x ≤ 1 := by
  have ha := arc_sq x
  have hb := pow_le_pow_left₀ (middle_range x).1 (middle_range x).2 2
  have hc : 0 ≤ arc x := Real.sqrt_nonneg _
  constructor <;> nlinarith only [ha,hb,hc,sq_nonneg (middle x)]

lemma arc_step (x y : ℝ) : |arc x - arc y| ≤ |x-y| := by
  have ht := le_mul_of_one_le_right (abs_nonneg (arc x - arc y))
    (show 1 ≤ arc x + arc y by linarith [(arc_range x).1,(arc_range y).1])
  have he : |middle x - middle y| ≤ |x-y| :=
    (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_abs_sub_abs_le ..) (by simp))
  refine ht.trans ?_
  rw [← abs_of_nonneg (by linarith [(arc_range x).1,(arc_range y).1] : 0 ≤ arc x + arc y),
    ← abs_mul,mul_comm (arc x - _),← sq_sub_sq,arc_sq,arc_sq,sub_sub_sub_cancel_left,
    sq_sub_sq,abs_mul,abs_sub_comm (middle y)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (by rw [abs_of_nonneg (add_nonneg (middle_range y).1 (middle_range x).1)]
        linarith [(middle_range x).2,(middle_range y).2]) |>.trans he

lemma slope_step (x y : ℝ) : |slope x - slope y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_abs_sub_abs_le ..

lemma spline_step (x y : ℝ) : |spline x - spline y| ≤ 2 * |x-y| := by
  rw [spline,spline,show arc x * slope x - arc y * slope y =
    arc x * (slope x - slope y) + (arc x - arc y) * slope y by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (slope_range y).1,abs_of_nonneg (show 0 ≤ arc x by
    linarith [(arc_range x).1]),two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (arc_range x).2).trans
    (slope_step ..)) ((mul_le_of_le_one_right (abs_nonneg _) (slope_range y).2).trans
      (arc_step ..))

lemma peak (hx : |x| ≤ 1 / 2) : spline x ^ 2 = 3/4 - x ^ 2 := by
  have he : slope x = 1 := by
    rw [slope,min_eq_left (by linarith : 1 ≤ 3/2-|x|),max_eq_right zero_le_one]
  rw [spline,he,mul_one,arc_sq,middle,min_eq_left hx,sq_abs]

lemma side (hx : 1 / 2 ≤ |x|) (hy : |x| ≤ 3 / 2) :
    spline x ^ 2 = (3/2 - |x|)^2 / 2 := by
  rw [spline,mul_pow,arc_sq,slope,middle,min_eq_right hx,
    min_eq_right (by linarith : 3/2-|x| ≤ 1),max_eq_right (by linarith : 0 ≤ 3/2-|x|)]
  ring

lemma outside (h : 3 / 2 ≤ |x|) : spline x = 0 := by
  have ht : min 1 (3/2-|x|) ≤ 0 := (min_le_right ..).trans (by linarith)
  rw [spline,slope,max_eq_left ht,mul_zero]


def node (j : ℕ) (x : ℝ) := spline (x + 1/2 - j)

def indices (n : ℕ) : Finset ℕ := {n,n+1,n+2}

lemma support (hx : (n : ℝ) ≤ x) (hy : x ≤ n + 1) (hj : j ∉ indices n) :
    node j x = 0 := by
  simp only [indices,mem_insert,mem_singleton,not_or] at hj
  apply outside
  rcases Nat.lt_or_ge j n with h|h
  · have hl : (j:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith only [hx,hl,le_abs_self (x + 1/2 - j)]
  have hu : (n:ℝ)+3 ≤ j := by exact_mod_cast (show n+3 ≤ j by omega)
  linarith only [hy,hu,neg_le_abs (x + 1/2 - j)]

lemma triple (hx : (n : ℝ) ≤ x) (hy : x ≤ n + 1) (hm : n ≤ m) (g : ℕ → ℝ) :
    (∑ j ∈ range (m+3), node j x ^ 2 * g j) =
      (1-(x-n))^2/2 * g n + ((3/4 - (x-n-1/2)^2) * g (n+1) +
        (x-n)^2/2 * g (n+2)) := by
  have hs : indices n ⊆ range (m+3) := by
    intro k hk
    simp only [indices,mem_insert,mem_singleton] at hk
    rw [mem_range]
    omega
  have ha : node n x ^ 2 = (1-(x-n))^2/2 := by
    have hu : |x + 1/2 - n| = x + 1/2 - n := abs_of_nonneg (by linarith)
    rw [node,side (by linarith) (by linarith),hu]
    ring
  have hb : node (n+1) x ^ 2 = 3/4 - (x-n-1/2)^2 := by
    rw [node,Nat.cast_succ,peak (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  have hc : node (n+2) x ^ 2 = (x-n)^2/2 := by
    have hu : |x + 1/2 - (n+2:ℝ)| = -(x + 1/2 - (n+2:ℝ)) := abs_of_nonpos (by linarith)
    rw [node,Nat.cast_add,Nat.cast_ofNat,side (by linarith) (by linarith),hu]
    ring
  rw [← sum_subset hs (fun j _ hj => by rw [support hx hy hj]; ring),indices,
    sum_insert (by simp),sum_insert (by simp),sum_singleton,ha,hb,hc]

lemma node_change (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    ∑ j ∈ range (m+3), (node j x - node j y)^2 ≤ 24 * (x-y)^2 := by
  let F := indices ⌊x⌋₊ ∪ indices ⌊y⌋₊
  have hc (n : ℕ) : (indices n).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have hh : (F.card:ℝ) ≤ 6 :=
    by exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add (hc _) (hc _))
  have hz (j : ℕ) (hj : j ∈ range (m+3)) (hu : j ∉ range (m+3) ∩ F) :
      (node j x - node j y)^2 = 0 := by
    have ht : j ∉ indices ⌊x⌋₊ ∪ indices ⌊y⌋₊ := fun hw => hu (mem_inter.mpr ⟨hj,hw⟩)
    rw [mem_union,not_or] at ht
    rw [support (Nat.floor_le hx) (Nat.lt_floor_add_one x).le ht.1,
      support (Nat.floor_le hy) (Nat.lt_floor_add_one y).le ht.2]
    norm_num
  rw [← sum_subset inter_subset_left hz]
  calc
    _ ≤ ∑ _j ∈ range (m+3) ∩ F, (2 * |x-y|)^2 := by
      apply sum_le_sum
      intro j _
      have ht := spline_step (x+1/2-j) (y+1/2-j)
      rw [show x+1/2-j-(y+1/2-j) = x-y by ring] at ht
      simpa only [sq_abs,node] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    _ ≤ 6 * (2 * |x-y|)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((show ((range (m+3) ∩ F).card:ℝ) ≤ F.card by
        gcongr; exact inter_subset_right).trans hh) (sq_nonneg _)
    _ = _ := by rw [mul_pow,sq_abs]; ring


def grid (m : ℕ) := range (2*m+3)

def value (m j : ℕ) := ((j:ℝ)-1/2)/m - 1

def noise (m : ℕ) := 1/(4*(m:ℝ)^2)

def amp (m : ℕ) (x : ℝ) (j : ℕ) := node j (m*(x+1))

lemma value_range (hm : 0 < m) (hj : j ∈ grid m) : |value m j| ≤ 3 := by
  have he : (j:ℝ) ≤ 2*m+2 := by
    rw [grid,mem_range] at hj
    exact_mod_cast (show j ≤ 2*m+2 by omega)
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [value,abs_le]
  constructor <;> field_simp <;> linarith only [he,hu,Nat.cast_nonneg (α := ℝ) j]

lemma ground (hx : |x| ≤ 1) (m : ℕ) : 0 ≤ (m:ℝ)*(x+1) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith only [(abs_le.mp hx).1])

theorem moments (hm : 0 < m) (hx : |x| ≤ 1) (a b c : ℝ) :
    (∑ j ∈ grid m, amp m x j ^ 2 * (a + value m j * b - value m j ^ 2 * c)) =
      a + x*b - (x^2 + noise m) * c := by
  have he := Nat.floor_le (ground hx m)
  have hh : ⌊(m:ℝ)*(x+1)⌋₊ ≤ 2*m := by
    have hu : (m:ℝ)*(x+1) ≤ ((2*m:ℕ):ℝ) := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast he.trans hu
  unfold amp grid
  rw [triple he (Nat.lt_floor_add_one _).le hh]
  unfold value noise
  push_cast
  generalize (⌊(m:ℝ)*(x+1)⌋₊:ℝ) = y
  field_simp
  ring

lemma normalized (hm : 0 < m) (hx : |x| ≤ 1) :
    ∑ j ∈ grid m, amp m x j ^ 2 = 1 := by simpa using moments hm hx 1 0 0

lemma changes (hx : |x| ≤ 1) (hy : |y| ≤ 1) (m : ℕ) :
    ∑ j ∈ grid m, (amp m x j - amp m y j)^2 ≤ 24 * (m:ℝ)^2 * (x-y)^2 :=
  (node_change (ground hx m) (ground hy m) (2*m)).trans_eq (by ring)


def frozen (A J : Matrix ι ι ℝ) (p : ι → ℝ) (v : ℝ) :=
  A + v • J - diagonal (fun i => v^2 * p i)

def measured (A J : Matrix ι ι ℝ) (p f : ι → ℝ) (m : ℕ) :=
  A + (1/2:ℝ) • (diagonal f * J + J * diagonal f) -
    diagonal (fun i => (f i ^ 2 + noise m) * p i)

omit [Fintype ι] in
lemma frozen_symm (ha : A.IsSymm) (hj : J.IsSymm) (p : ι → ℝ) (v : ℝ) :
    (frozen A J p v).IsSymm :=
  (ha.add (hj.smul _)).sub (isSymm_diagonal _)

lemma measured_symm (ha : A.IsSymm) (hj : J.IsSymm) (p f : ι → ℝ) (m : ℕ) :
    (measured A J p f m).IsSymm := by
  apply IsSymm.sub _ (isSymm_diagonal _)
  apply ha.add
  apply IsSymm.smul
  simp only [IsSymm,transpose_add,transpose_mul,(isSymm_diagonal f).eq,hj.eq,add_comm]

lemma measured_entry (hm : 0 < m) (hf : ∀ i, |f i| ≤ 1) (A J : Matrix ι ι ℝ)
    (p : ι → ℝ) (i j : ι) :
    measured A J p f m i j = ∑ k ∈ grid m,
      ((amp m (f i) k ^ 2 + amp m (f j) k ^ 2)/2) * frozen A J p (value m k) i j := by
  by_cases h : i = j
  · subst j
    simp only [frozen,measured,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,diagonal_mul,mul_diagonal,diagonal_apply_eq,add_self_div_two,moments hm (hf i)]
    ring
  have he (z : ι) :
      ∑ k ∈ grid m, amp m (f z) k ^ 2 * (A i j + value m k * J i j) =
        A i j + f z * J i j := by simpa using moments hm (hf z) (A i j) (J i j) 0
  simp only [frozen,measured,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,diagonal_mul,mul_diagonal,diagonal_apply_ne _ h,sub_zero,
    div_mul_eq_mul_div,add_mul,sum_add_distrib,← Finset.sum_div]
  linarith only [he i,he j]

omit [Fintype ι] in
lemma off_diag (A J : Matrix ι ι ℝ) (p : ι → ℝ) {i j : ι} (h : i ≠ j) (hx : |x| ≤ 3) :
    |frozen A J p x i j| ≤ |frozen A J p 3 i j| + |frozen A J p (-3) i j| := by
  simp only [frozen,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    diagonal_apply_ne _ h,sub_zero]
  have he : A i j + x * J i j =
      (3+x)/6 * (A i j + 3 * J i j) + (3-x)/6 * (A i j + -3 * J i j) := by ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [(abs_le.mp hx).1] :
    0 ≤ (3+x)/6),abs_of_nonneg (by linarith only [(abs_le.mp hx).2] : 0 ≤ (3-x)/6)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [(abs_le.mp hx).2]))
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [(abs_le.mp hx).1]))


lemma difference (hm : 0 < m) (hf : ∀ i, |f i| ≤ 1) (A J : Matrix ι ι ℝ)
    (p : ι → ℝ) (i j : ι) :
    (measured A J p f m - ∑ k ∈ grid m,
      sandwich (fun z => amp m (f z) k) (frozen A J p (value m k))) i j =
      ∑ k ∈ grid m, (amp m (f i) k - amp m (f j) k)^2 / 2 *
        frozen A J p (value m k) i j := by
  simp only [Matrix.sub_apply,Matrix.sum_apply,sandwich_apply,measured_entry hm hf,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma contribution (hm : 0 < m) (hf : ∀ i, |f i| ≤ 1) (A J : Matrix ι ι ℝ)
    (p : ι → ℝ) (i j : ι) :
    |(measured A J p f m - ∑ k ∈ grid m,
      sandwich (fun z => amp m (f z) k) (frozen A J p (value m k))) i j| ≤
      12 * (m:ℝ)^2 * ((f i - f j)^2 *
        (|frozen A J p 3 i j| + |frozen A J p (-3) i j|)) := by
  rw [difference hm hf]
  by_cases h : i = j
  · simp [h]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let u := |frozen A J p 3 i j| + |frozen A J p (-3) i j|
  have hu : 0 ≤ u := by unfold u; positivity
  have he (k : ℕ) (hk : k ∈ grid m) :
      |(amp m (f i) k - amp m (f j) k)^2 / 2 * frozen A J p (value m k) i j| ≤
        (amp m (f i) k - amp m (f j) k)^2 / 2 * u := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (amp m (f i) k - amp m (f j) k)^2 / 2)]
    exact mul_le_mul_of_nonneg_left (off_diag A J p h (value_range hm hk)) (by positivity)
  refine (sum_le_sum he).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_div]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (changes (hf i) (hf j) m)
    (by norm_num : (0:ℝ) ≤ 2)) hu).trans_eq (by unfold u; ring)

theorem sampling_trace (ha : A.IsSymm) (hj : J.IsSymm) (hm : 0 < m)
    (hf : ∀ i, |f i| ≤ 1) (p : ι → ℝ)
    (hr : ∀ v : ℝ, |v| ≤ 3 → ∀ i,
      ∑ j, (f i - f j)^2 * |frozen A J p v i j| ≤ r)
    (ht : ∀ v : ℝ, |v| ≤ 3 → trace (exp (frozen A J p v)) ≤ c) :
    trace (exp (measured A J p f m)) ≤
      Real.exp (24 * (m:ℝ)^2 * r) * ((2 * (m:ℝ) + 3) * c) := by
  have he (i : ι) :
      ∑ j, |(measured A J p f m - ∑ k ∈ grid m,
        sandwich (fun z => amp m (f z) k) (frozen A J p (value m k))) i j| ≤
          24 * (m:ℝ)^2 * r := by
    refine (sum_le_sum fun j _ => contribution hm hf A J p i j).trans ?_
    rw [← Finset.mul_sum]
    simp only [mul_add,sum_add_distrib]
    linarith only [mul_le_mul_of_nonneg_left (hr 3 (by norm_num) i) (sq_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_left (hr (-3) (by norm_num) i) (sq_nonneg (m:ℝ))]
  have hh := partition_trial (measured_symm ha hj p f m) (grid m)
    (fun k => frozen A J p (value m k)) (fun _ _ => frozen_symm ha hj _ _)
    (fun k z => amp m (f z) k) (fun i => normalized hm (hf i)) he
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (sum_le_sum fun k hk => ht _ (value_range hm hk)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,grid,card_range]
  push_cast
  rfl

end
end QM.Finite.HeatTrace.Sampling
