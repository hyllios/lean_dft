/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.SpinRotation
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.Interval

/-!
# Absence of spontaneous magnetization in one and two dimensions

A rotation with a harmonic radial profile gives a bound independent of volume.
The sites may be any finite subset of the square lattice, including a chain.
All estimates use the actual interaction in the finite set, with no periodic
identification of distant boundary sites.

## Main results

* A uniform finite-volume moment bound and its zero-field consequence.
-/

namespace QM.ManyBody.MerminWagner
open Finset Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev Site := ℤ × ℤ

/-- Square-lattice distance. -/
def radius (a b : Site) := max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

lemma radius_symm (a b : Site) : radius a b = radius b a := by
  unfold radius
  omega

private lemma tri (a b c : Site) : radius a c ≤ radius a b + radius b c := by
  unfold radius
  omega

private def box (c : Site) (r : ℕ) : Finset Site :=
  Icc (c.1 - r) (c.1 + r) ×ˢ Icc (c.2 - r) (c.2 + r)

private lemma box_mem (c x : Site) (r : ℕ) : x ∈ box c r ↔ radius c x ≤ r := by
  simp only [box, mem_product, mem_Icc, radius]
  omega

private lemma box_card (c : Site) (r : ℕ) : (box c r).card = (2*r+1)^2 := by
  simp only [box, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

variable {V : Type*} [Fintype V] {p : V → Site} (hp : Function.Injective p)
  (o : V)

include hp in
private lemma ball_count (r : ℕ) :
    #{x | radius (p o) (p x) ≤ r} ≤ (2*r+1)^2 := by
  rw [← box_card (p o)]
  exact card_le_card_of_injOn p (fun x hx =>
    (box_mem _ _ _).mpr (mem_filter.mp hx).2) hp.injOn

include hp in
private lemma shell_count (r : ℕ) :
    #{x | radius (p o) (p x) = r} ≤ 8*(r+1) := by
  cases r with
  | zero =>
    refine le_trans ?_ ((ball_count hp o 0).trans (show (2*0+1)^2 ≤ 8*(0+1) by decide))
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.le⟩
  | succ k =>
    have hsub : box (p o) k ⊆ box (p o) (k+1) := by
      intro x hx
      rw [box_mem] at hx ⊢
      omega
    calc
      _ ≤ #(box (p o) (k+1) \ box (p o) k) := by
        apply card_le_card_of_injOn p _ hp.injOn
        intro x hx
        have h := (mem_filter.mp hx).2
        simp only [mem_coe, Finset.mem_sdiff, box_mem, h]
        omega
      _ ≤ _ := by
        rw [card_sdiff_of_subset hsub, box_card, box_card, tsub_le_iff_right]
        nlinarith

/-- Divergent normalization of the radial profile. -/
def H (n : ℕ) : ℝ := ∑ k ∈ range n, 1 / ((k : ℝ) + 1)

private lemma Hmono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro i
  unfold H
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

private lemma Hnonneg (n : ℕ) : 0 ≤ H n := by simpa [H] using Hmono (Nat.zero_le n)

private lemma increment {x y : ℕ} (h : x ≤ y) :
    H y - H x ≤ ((y : ℝ) - x) * (1 / (x + 1 : ℝ)) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    have he : H (y+1) = H y + 1 / (y+1 : ℝ) := sum_range_succ _ _
    have hl := one_div_le_one_div_of_le (by positivity : 0 < (x : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr h) (1 : ℝ))
    rw [he, Nat.cast_succ]
    linarith

def profile (N r : ℕ) := H N - H (min N r)

private def weight (N r : ℕ) : ℝ := if r < N then (1 / (r+1 : ℝ))^2 else 0

private lemma wpos (N r) : 0 ≤ weight N r := by unfold weight; split <;> positivity

private lemma radial_le {x y L : ℕ} (N : ℕ) (h : x ≤ y) (hl : y ≤ x + L) :
    (profile N x - profile N y)^2 ≤ (L : ℝ)^2 * (weight N x + weight N y) := by
  by_cases hx : x < N
  · have hm : x ≤ min N y := le_min hx.le h
    have hu : (min N y : ℕ) ≤ L + x := by omega
    have ha : (↑(min N y) : ℝ) - x ≤ L := sub_le_iff_le_add.mpr (by exact_mod_cast hu)
    have h₁ := (increment hm).trans (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [profile, profile, min_eq_right hx.le, sub_sub_sub_cancel_left]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (Hmono hm)) h₁ 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_add_of_le_of_nonneg (by simp [weight, hx]) (wpos _ _)
  · have hy : N ≤ y := by omega
    rw [profile, profile, min_eq_left (le_of_not_gt hx), min_eq_left hy, sub_self]
    simpa using mul_nonneg (sq_nonneg (L : ℝ)) (add_nonneg (wpos N x) (wpos N y))
include hp in
private lemma weight_sum (N : ℕ) :
    ∑ x, weight N (radius (p o) (p x)) ≤ 8 * H N := by
  let r := fun x => radius (p o) (p x)
  let A := univ.filter (fun x => r x < N)
  have hm : ∀ i ∈ A, r i ∈ range N := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  change ∑ x, weight N (r x) ≤ _
  simp only [weight, ← sum_filter, H, Finset.mul_sum]
  rw [← sum_fiberwise_of_maps_to' hm (fun k => (1 / (k + 1 : ℝ))^2)]
  refine sum_le_sum fun k _ => ?_
  have hcard : (A.filter (fun i => r i = k)).card ≤ 8*(k+1) := by
    refine le_trans (card_le_card ?_) (shell_count hp o k)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  rw [sum_const, nsmul_eq_mul]
  have hc : (↑(A.filter (fun i => r i = k)).card : ℝ) ≤ 8*(k+1 : ℝ) := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by field_simp)

include hp in
private lemma profile_sum (N : ℕ) :
    ∑ x, (profile N (radius (p o) (p x)))^2 ≤ (2*(N : ℝ)+1)^2 * H N ^ 2 := by
  let r := fun x => radius (p o) (p x)
  calc
    _ ≤ ∑ x, if r x ≤ N then H N ^ 2 else 0 := by
      refine sum_le_sum fun x _ => ?_
      change profile N (r x) ^ 2 ≤ _
      split
      · exact pow_le_pow_left₀ (sub_nonneg.mpr (Hmono (min_le_left _ _)))
          (sub_le_self _ (Hnonneg _)) _
      · rename_i h
        simp [profile, min_eq_left (le_of_not_ge h)]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ball_count hp o N) (sq_nonneg _)

/-- Finite-range exchange with an absolute bound on each ordered weight. -/
structure Local (p : V → Site) (J : V → V → ℝ) (L : ℕ) (u : ℝ) : Prop where
  injective : Function.Injective p
  bound : ∀ x y, |J x y| ≤ u
  range_le : ∀ x y, J x y ≠ 0 → radius (p x) (p y) ≤ L

variable {J : V → V → ℝ} {L : ℕ} {u : ℝ}

lemma row_bound (loc : Local p J L u) (x : V) :
    ∑ y, |J x y| ≤ (2*(L : ℝ)+1)^2 * u := by
  calc
    _ ≤ ∑ y, if radius (p x) (p y) ≤ L then u else 0 := by
      refine sum_le_sum fun y _ => ?_
      split
      · exact loc.bound x y
      · rename_i hn
        simp [not_not.mp (mt (loc.range_le x y) hn)]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ball_count loc.injective x L)
        ((abs_nonneg _).trans (loc.bound x x))

omit [Fintype V] in
private lemma edge (loc : Local p J L u) (N : ℕ) (x y : V) :
    let r := fun z => radius (p o) (p z)
    |J x y| * (profile N (r x) - profile N (r y))^2 ≤
      |J x y| * ((L : ℝ)^2 * (weight N (r x) + weight N (r y))) := by
  intro r
  by_cases hj : J x y = 0
  · simp [hj]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hl := loc.range_le x y hj
  rcases le_total (r x) (r y) with h|h
  · exact radial_le N h ((tri _ _ _).trans (Nat.add_le_add_left hl _))
  · rw [sub_sq_comm, add_comm (weight _ _)]
    rw [radius_symm (p x) (p y)] at hl
    exact radial_le N h ((tri _ _ _).trans (Nat.add_le_add_left hl _))
private theorem dirichlet_le (loc : Local p J L u) (N : ℕ) :
    dirichlet J (fun x => profile N (radius (p o) (p x))) ≤
      (L : ℝ)^2 * (2 * ((2*(L : ℝ)+1)^2 * u) * (8 * H N)) := by
  let w := fun x => weight N (radius (p o) (p x))
  let D := (2*(L : ℝ)+1)^2 * u
  have hd : 0 ≤ D := mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (loc.bound o o))
  have hr (x : V) : ∑ y, |J y x| ≤ D :=
    row_bound (J := fun i j => J j i)
      ⟨loc.injective, fun i j => loc.bound j i,
        fun i j h => by rw [radius_symm]; exact loc.range_le j i h⟩ x
  have h₁ : ∑ x, ∑ y, |J x y| * w x ≤ D * ∑ x, w x := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row_bound loc x) (wpos _ _)
  have h₂ : ∑ x, ∑ y, |J x y| * w y ≤ D * ∑ x, w x := by
    rw [sum_comm, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (wpos _ _)
  calc
    _ ≤ ∑ x, ∑ y, |J x y| * ((L : ℝ)^2 * (w x + w y)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => edge o loc N x y
    _ = (L : ℝ)^2 * ((∑ x, ∑ y, |J x y| * w x) + ∑ x, ∑ y, |J x y| * w y) := by
        simp only [Finset.mul_sum, mul_add, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (add_le_add h₁ h₂).trans ?_
      rw [← two_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_sum loc.injective o N) (by positivity)

def exchangeCost (L : ℕ) (u s β : ℝ) :=
  (L : ℝ)^2 * (2 * ((2*(L : ℝ)+1)^2 * u) * 8) * (s*s+s*s) * (β * (s*s))

def fieldCost (N : ℕ) (s β : ℝ) :=
  (2*(N : ℝ)+1)^2 * H N ^ 2 * s * (β * (s*s))

/-- Apply the harmonic profile to a rotation estimate with effective field h. -/
theorem profile_bound {s β m : ℝ} (loc : Local p J L u) (hb : 0 < β) (hs : 0 ≤ s)
    (h : ℝ) (N : ℕ) (hr : ∀ f : V → ℝ, (f o)^2 * m^2 ≤
      (dirichlet J f * (s*s + s*s) + |h| * ((∑ x, f x ^ 2) * s)) * (β * (s*s))) :
    H N ^ 2 * m ^ 2 ≤ exchangeCost L u s β * H N + |h| * fieldCost N s β := by
  let f := fun x => profile N (radius (p o) (p x))
  have he : f o = H N := by simp [f, profile, radius, H]
  have h₁ := mul_le_mul_of_nonneg_right (dirichlet_le o loc N)
    (show 0 ≤ s*s+s*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (profile_sum loc.injective o N) hs) (abs_nonneg h)
  have h₃ := hr f
  rw [he] at h₃
  refine (h₃.trans (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (by positivity))).trans_eq ?_
  unfold exchangeCost fieldCost
  ring

/-- Uniform in the finite set of sites, the observation point and the spin
representation. The profile radius N can be chosen independently of volume. -/
theorem finite_bound {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {s β : ℝ} (S : Spins V d s) (loc : Local p J L u) (hb : 0 < β) (h : ℝ) (N : ℕ) :
    H N ^ 2 * moment S J h β o ^ 2 ≤
      exchangeCost L u s β * H N + |h| * fieldCost N s β := by
  exact profile_bound o loc hb ((norm_nonneg _).trans (S.nz o)) h N
    (fun f => rotation_bound S J h f hb o)

/-- For any tolerance, first fix a sufficiently large rotation radius and
then take the field small. Neither choice depends on the finite volume. -/
theorem small_field (L : ℕ) (u s β : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ N : ℕ, 0 < H N ∧
      exchangeCost L u s β * H N + |h| * fieldCost N s β < H N ^ 2 * δ ^ 2 := by
  let c := exchangeCost L u s β
  have ht : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N,hN⟩ := (ht.eventually (eventually_gt_atTop (max 0 (c / δ^2)))).exists
  obtain ⟨hn,hc⟩ := max_lt_iff.mp hN
  have hl : exchangeCost L u s β * H N < H N ^ 2 * δ ^ 2 := by
    have := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hc) hn
    unfold c at this
    linarith
  have hlim : Tendsto (fun h : ℝ => exchangeCost L u s β * H N + |h| * fieldCost N s β)
      (𝓝 0) (𝓝 (exchangeCost L u s β * H N)) := by
    simpa using (show ContinuousAt (fun h : ℝ =>
      exchangeCost L u s β * H N + |h| * fieldCost N s β) 0 by fun_prop).tendsto
  filter_upwards [hlim.eventually (gt_mem_nhds hl)] with h hh
  exact ⟨N,hn,hh⟩

/-- A uniform modulus for local magnetization. The quantifiers allow the
sites, exchange, representation and observation point to vary with the field. -/
theorem uniform_local (L : ℕ) (u s : ℝ) {β δ : ℝ} (hb : 0 < β) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝 0,
      ∀ {V d : Type*} [Fintype V] [Fintype d] [DecidableEq d] [Nonempty d]
        (S : Spins V d s) (p : V → Site) (J : V → V → ℝ),
        Local p J L u → ∀ o : V, moment S J h β o < δ := by
  filter_upwards [small_field L u s β hd] with h hh
  obtain ⟨N,hn,hN⟩ := hh
  intro V d _ _ _ _ S p J loc x
  have hlt := (finite_bound x S loc hb h N).trans_lt hN
  have hm := lt_of_mul_lt_mul_left hlt (sq_nonneg _)
  by_contra! hge
  exact hm.not_ge (pow_le_pow_left₀ hd.le hge 2)

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {s β : ℝ}

/-- Absolute value of the mean longitudinal magnetization per site. -/
def magnetization (S : Spins V d s) (J : V → V → ℝ) (β h : ℝ) :=
  ‖∑ x, QM.Finite.expect (QM.Finite.gibbs (magnet S J h) β) (S.Z x)‖ / Fintype.card V

omit [Nonempty d] in
private lemma mean_le [Nonempty V] (S : Spins V d s) (J : V → V → ℝ) (β h δ : ℝ)
    (hu : ∀ x, moment S J h β x < δ) :
    |magnetization S J β h| ≤ δ := by
  unfold magnetization
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card V : ℝ))).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => (hu x).le)).trans ?_)
  simp [mul_comm]
private lemma limsup_interval {a : ℕ → ℝ} {δ : ℝ} (h : ∀ i, |a i| ≤ δ) :
    |limsup a atTop| ≤ δ := by
  have hb (b : ℝ) (he : ∀ᶠ n in atTop, a n ≤ b) : -δ ≤ b := by
    obtain ⟨n,hn⟩ := he.exists
    exact (abs_le.mp (h n)).1.trans hn
  have hu : ∀ᶠ n in atTop, a n ≤ δ := Eventually.of_forall fun i => (abs_le.mp (h i)).2
  exact abs_le.mpr ⟨le_limsup_of_le ⟨δ,hu⟩ hb, limsup_le_of_le ⟨-δ,hb⟩ hu⟩

/-- Mermin–Wagner for finite-range isotropic quantum spins on arbitrary finite
subsets of the square lattice, including chains. First take the thermodynamic
limsup of the absolute mean magnetization, then send the field to zero.
Neither translation invariance nor existence of a thermodynamic limit is needed. -/
theorem mermin_wagner {sites states : ℕ → Type*}
    [∀ k, Fintype (sites k)] [∀ k, Nonempty (sites k)]
    [∀ k, Fintype (states k)] [∀ k, DecidableEq (states k)] [∀ k, Nonempty (states k)]
    (S : ∀ k, Spins (sites k) (states k) s)
    (pos : ∀ k, sites k → Site) (coupling : ∀ k, sites k → sites k → ℝ)
    (loc : ∀ k, Local (pos k) (coupling k) L u) (hb : 0 < β) :
    Tendsto (fun h => limsup (fun k => magnetization (S k) (coupling k) β h) atTop)
      (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [uniform_local L u s hb (half_pos hd)] with h hh
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (limsup_interval ?_) (half_lt_self hd)
  intro k
  exact mean_le (S k) (coupling k) β h _ (hh (S k) (pos k) (coupling k) (loc k))

end
end QM.ManyBody.MerminWagner
