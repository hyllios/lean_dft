/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ForMathlib.Analysis.SturmLiouville.Solve

/-!
# The Prüfer angle of `y'' = V y`

For a solution `(y, y')` of `y'' = V y` with `(y, y')(0) = (0, 1)`, the Prüfer angle `θ` is the
continuous angle with `y = r sin θ`, `y' = r cos θ` (`r > 0`), `θ(0) = 0`. It solves the
first-order equation `θ' = cos² θ - V sin² θ`, whose right-hand side is globally Lipschitz in `θ`.
We *define* `θ` as the solution of this equation and recover the polar form afterwards: the
function `y cos θ - y' sin θ` solves a linear first-order equation and vanishes at `0`, so it
vanishes identically, and `y = 0 ↔ sin θ = 0`.

At a multiple of `π` the right-hand side equals `1`, so `θ` crosses every multiple of `π` upwards
and never comes back. For a larger coefficient `V` the angle is smaller (comparison).

* `prufer`: the vector field; `lipschitzWith_prufer`.
* `exists_angle`: the solution with `θ(0) = 0` on `(-1, 2)`.
* `fst_eq_zero_iff`: the zeros of `y` are the times with `sin θ = 0`.
* `lt_of_le_of_sin_eq_zero`: once `θ ≥ kπ`, `θ > kπ` at all later times.
* `angle_lt_angle`: strict comparison for `V₂ < V₁` and ordered initial values.
* `abs_angle_sub_le`: continuous dependence on `V`.
-/

namespace SturmLiouville

open Set Filter Topology Real

/-- The Prüfer vector field `θ ↦ cos² θ - V t sin² θ`. -/
noncomputable def prufer (V : ℝ → ℝ) (t θ : ℝ) : ℝ := cos θ ^ 2 - V t * sin θ ^ 2

lemma prufer_eq (V : ℝ → ℝ) (t θ : ℝ) : prufer V t θ = 1 - (1 + V t) * sin θ ^ 2 := by
  simp only [prufer]
  linear_combination sin_sq_add_cos_sq θ

lemma sin_sq_sub_sin_sq (x y : ℝ) : sin x ^ 2 - sin y ^ 2 = sin (x + y) * sin (x - y) := by
  rw [sin_add, sin_sub]
  linear_combination (sin y ^ 2) * sin_sq_add_cos_sq x - (sin x ^ 2) * sin_sq_add_cos_sq y

lemma abs_sin_sq_sub_le (x y : ℝ) : |sin x ^ 2 - sin y ^ 2| ≤ |x - y| := by
  rw [sin_sq_sub_sin_sq, abs_mul]
  simpa using mul_le_mul (abs_sin_le_one (x + y)) abs_sin_le_abs (abs_nonneg _) zero_le_one

lemma abs_prufer_sub_le (V : ℝ → ℝ) (t x y : ℝ) :
    |prufer V t x - prufer V t y| ≤ |1 + V t| * |x - y| := by
  rw [prufer_eq, prufer_eq, show 1 - (1 + V t) * sin x ^ 2 - (1 - (1 + V t) * sin y ^ 2) =
    (1 + V t) * (sin y ^ 2 - sin x ^ 2) by ring, abs_mul, abs_sub_comm x y]
  exact mul_le_mul_of_nonneg_left (abs_sin_sq_sub_le y x) (abs_nonneg _)

lemma lipschitzWith_prufer {V : ℝ → ℝ} {B t : ℝ} (hB : |V t| ≤ B) :
    LipschitzWith (Real.toNNReal (1 + B)) (prufer V t) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
  refine (abs_prufer_sub_le V t x y).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)

lemma abs_prufer_le {V : ℝ → ℝ} {B t : ℝ} (hB : |V t| ≤ B) (x : ℝ) : |prufer V t x| ≤ 1 + B := by
  have h1 := sin_sq_add_cos_sq x
  have h2 := sq_nonneg (sin x)
  have h3 := sq_nonneg (cos x)
  obtain ⟨hl, hu⟩ := abs_le.mp hB
  simp only [prufer]
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_right hu h2,
    mul_le_mul_of_nonneg_right hl h2]

/-- At a multiple of `π` the Prüfer field equals `1`. -/
lemma prufer_of_sin_eq_zero (V : ℝ → ℝ) (t : ℝ) {c : ℝ} (hc : sin c = 0) : prufer V t c = 1 := by
  have h := sin_sq_add_cos_sq c
  rw [hc] at h
  simp only [prufer, hc]
  linear_combination h

lemma prufer_sub_int_mul_pi (V : ℝ → ℝ) (t x : ℝ) (k : ℤ) :
    prufer V t (x - k * π) = prufer V t x := by
  have h : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  simp only [prufer, sin_sub_int_mul_pi, cos_sub_int_mul_pi, mul_pow, h, one_mul]

/-- **Existence** of the Prüfer angle on `(-1, 2)` with `θ(0) = 0`. -/
theorem exists_angle {V : ℝ → ℝ} (hV : Continuous V) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_W hV
  set t₀ : Icc (-1 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩
  have hPL : IsPicardLindelof (prufer V) t₀ (0 : ℝ) (Real.toNNReal (2 * (1 + B))) 0
      (Real.toNNReal (1 + B)) (Real.toNNReal (1 + B)) := by
    refine ⟨fun t ht => (lipschitzWith_prufer (hB t ht)).lipschitzOnWith, fun x _ => ?_,
      fun t ht x _ => ?_, ?_⟩
    · simp only [prufer]
      exact (continuous_const.sub (hV.mul continuous_const)).continuousOn
    · rw [Real.coe_toNNReal _ (by linarith), Real.norm_eq_abs]
      exact abs_prufer_le (hB t ht) x
    · simp only [t₀, NNReal.coe_zero, sub_zero]
      rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
      norm_num
      linarith
  obtain ⟨θ, hθ0, hθd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨θ, hθ0, fun t ht => (hθd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

section angle

variable {V θ : ℝ → ℝ} {α : ℝ → ℝ × ℝ}

lemma continuousOn_angle (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t)
    {a b : ℝ} (ha : -1 < a) (hb : b < 2) : ContinuousOn θ (Icc a b) := fun t ht =>
  (hθ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt

/-- **Polar form.** For the solution with `(y, y')(0) = (0, 1)` and its Prüfer angle,
`y cos θ = y' sin θ` on `(-1, 2)`. -/
theorem fst_mul_cos_eq (hV : Continuous V) (h0 : α 0 = (0, 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (field V t (α t)) t) (hθ0 : θ 0 = 0)
    (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, (α t).1 * cos (θ t) = (α t).2 * sin (θ t) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_W hV
  set c : ℝ → ℝ := fun t => -((1 + V t) * sin (θ t) * cos (θ t))
  set ρ : ℝ → ℝ := fun t => (α t).1 * cos (θ t) - (α t).2 * sin (θ t)
  have hρ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt ρ (c t * ρ t) t := by
    intro t ht
    have e1 : HasDerivAt (fun s => (α s).1) (α t).2 t := (hd t ht).fst
    have e2 : HasDerivAt (fun s => (α s).2) (V t * (α t).1) t := (hd t ht).snd
    have ec := (hθ t ht).cos
    have es := (hθ t ht).sin
    convert (e1.mul ec).sub (e2.mul es) using 1
    simp only [c, ρ, prufer]
    linear_combination (-V t * sin (θ t) * (α t).1 + (α t).2 * cos (θ t)) * sin_sq_add_cos_sq (θ t)
  have hlip : ∀ t ∈ Ioo (-1 : ℝ) 2,
      LipschitzOnWith (Real.toNNReal (1 + B)) (fun x : ℝ => c t * x) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : |V t| ≤ B := hB t (Ioo_subset_Icc_self ht)
    simp only [c, abs_neg, abs_mul]
    have hs := abs_sin_le_one (θ t)
    have hc := abs_cos_le_one (θ t)
    have h1' : |1 + V t| ≤ 1 + B := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    calc |1 + V t| * |sin (θ t)| * |cos (θ t)| ≤ (1 + B) * 1 * 1 := by gcongr
      _ = 1 + B := by ring
  have h00 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have heq := ODE_solution_unique_of_mem_Ioo (v := fun t x => c t * x) (s := fun _ => univ)
    (f := ρ) (g := fun _ => 0) hlip h00 (fun t ht => ⟨hρ t ht, mem_univ _⟩)
    (fun t _ => ⟨by simpa using hasDerivAt_const t (0 : ℝ), mem_univ _⟩)
    (by simp [ρ, h0, hθ0])
  intro t ht
  have := heq ht
  simp only [ρ] at this
  linarith

/-- The solution vanishes nowhere together with its derivative. -/
lemma ne_zero_of_sol (hV : Continuous V) (h0 : α 0 = (0, 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (field V t (α t)) t) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 2) : α t ≠ 0 := by
  intro h
  have := sol_eq_zero_of_eq_zero hV hd ht h 0 ⟨by norm_num, by norm_num⟩
  rw [h0] at this
  simp [Prod.ext_iff] at this

/-- **Zeros.** The zeros of `y` on `(-1, 2)` are the times where `sin θ = 0`. -/
theorem fst_eq_zero_iff (hV : Continuous V) (h0 : α 0 = (0, 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (field V t (α t)) t) (hθ0 : θ 0 = 0)
    (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 2) : (α t).1 = 0 ↔ sin (θ t) = 0 := by
  have hpol := fst_mul_cos_eq hV h0 hd hθ0 hθ t ht
  have hne := ne_zero_of_sol hV h0 hd ht
  constructor
  · intro hy
    rw [hy, zero_mul] at hpol
    have h2 : (α t).2 ≠ 0 := fun h2 => hne (Prod.ext hy h2)
    exact (mul_eq_zero.mp hpol.symm).resolve_left h2
  · intro hs
    have hc : cos (θ t) ≠ 0 := by
      intro hc
      have := sin_sq_add_cos_sq (θ t)
      rw [hs, hc] at this
      norm_num at this
    rw [hs, mul_zero] at hpol
    exact (mul_eq_zero.mp hpol).resolve_right hc

/-- Near a time where `θ` meets a multiple of `π`, `θ - c` has the sign of `t - z`. -/
lemma eventually_sign_angle (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t)
    {z c : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 2) (hc : sin c = 0) (hzc : θ z = c) :
    ∃ η > 0, ∀ x, |x - z| < η → (z < x → c < θ x) ∧ (x < z → θ x < c) := by
  have hder : HasDerivAt (fun x => θ x - c) 1 z := by
    have := (hθ z hz).sub_const c
    rwa [hzc, prufer_of_sin_eq_zero V z hc] at this
  have hev := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun x => θ x - c)
    (by rw [hder.deriv]; norm_num) (by simp [hzc])
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, fun x hx => ⟨fun hzx => ?_, fun hxz => ?_⟩⟩
  · have := hball (show dist x z < η by rwa [Real.dist_eq])
    rw [sign_pos (by linarith : 0 < x - z), sign_eq_one_iff] at this
    linarith
  · have := hball (show dist x z < η by rwa [Real.dist_eq])
    rw [sign_neg (by linarith : x - z < 0), sign_eq_neg_one_iff] at this
    linarith

/-- An angle at or above a multiple `c` of `π` cannot drop below it later. -/
lemma not_lt_of_le_of_sin_eq_zero
    (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t)
    {c s r : ℝ} (hc : sin c = 0) (hs : -1 < s) (hr : r < 2) (hsr : s < r) (hθs : c ≤ θ s) :
    ¬ θ r < c := by
  intro hθr
  have hcont := continuousOn_angle hθ hs hr
  set Z := Icc s r ∩ θ ⁻¹' {c}
  have hcl : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hbdd : BddAbove Z := bddAbove_Icc.mono inter_subset_left
  obtain ⟨z₁, hz₁, hz₁c⟩ := intermediate_value_Icc' hsr.le hcont ⟨hθr.le, hθs⟩
  have hne : Z.Nonempty := ⟨z₁, hz₁, hz₁c⟩
  have hmem : sSup Z ∈ Z := hcl.csSup_mem hne hbdd
  set z := sSup Z
  have hzr : z < r := lt_of_le_of_ne hmem.1.2 fun h => by
    have : θ z = c := hmem.2
    rw [h] at this
    linarith
  obtain ⟨η, hη, hloc⟩ := eventually_sign_angle hθ ⟨by linarith [hmem.1.1], by linarith⟩ hc
    hmem.2
  set x := min (z + η / 2) ((z + r) / 2)
  have hzx : z < x := lt_min (by linarith) (by linarith)
  have hxr : x < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hθx : c < θ x := (hloc x (by
    rw [abs_of_pos (by linarith)]
    linarith [min_le_left (z + η / 2) ((z + r) / 2)])).1 hzx
  obtain ⟨y, hy, hyc⟩ := intermediate_value_Icc' hxr.le
    (hcont.mono (Icc_subset_Icc (by linarith [hmem.1.1]) le_rfl)) ⟨hθr.le, hθx.le⟩
  have hyZ : y ∈ Z := ⟨⟨by linarith [hy.1, hmem.1.1], hy.2⟩, hyc⟩
  linarith [le_csSup hbdd hyZ, hy.1]

/-- **Crossing.** Once the angle reaches a multiple `c` of `π`, it stays strictly above `c`. -/
theorem lt_of_le_of_sin_eq_zero
    (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t)
    {c s t : ℝ} (hc : sin c = 0) (hs : -1 < s) (ht : t < 2) (hst : s < t) (hθs : c ≤ θ s) :
    c < θ t := by
  rcases lt_trichotomy (θ t) c with h | h | h
  · exact absurd h (not_lt_of_le_of_sin_eq_zero hθ hc hs ht hst hθs)
  · obtain ⟨η, hη, hloc⟩ := eventually_sign_angle hθ ⟨by linarith, ht⟩ hc h
    set x := max (t - η / 2) ((s + t) / 2)
    have hxt : x < t := max_lt (by linarith) (by linarith)
    have hsx : s < x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hθx : θ x < c := (hloc x (by
      rw [abs_of_neg (by linarith)]
      linarith [le_max_left (t - η / 2) ((s + t) / 2)])).2 hxt
    exact absurd hθx (not_lt_of_le_of_sin_eq_zero hθ hc hs (by linarith) hsx hθs)
  · exact h

/-- `sin θ` cannot vanish on a whole open interval. -/
lemma exists_sin_ne_zero (hθ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ (prufer V t (θ t)) t)
    {a b : ℝ} (ha : -1 < a) (hb : b < 2) (hab : a < b) : ∃ s ∈ Ioo a b, sin (θ s) ≠ 0 := by
  by_contra hall
  push Not at hall
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hsm := hall m hm
  have hder := (hθ m ⟨by linarith [hm.1], by linarith [hm.2]⟩).sin
  rw [prufer_of_sin_eq_zero V m hsm, mul_one] at hder
  have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 m] fun s => sin (θ s) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx
    exact (hall x hx).symm
  have hc : cos (θ m) = 0 := (hder.congr_of_eventuallyEq hev).unique (hasDerivAt_const m 0)
  have := sin_sq_add_cos_sq (θ m)
  rw [hsm, hc] at this
  norm_num at this

/-- **Comparison.** If `V₂ < V₁` on `[a, b]` and `θ₁(a) ≤ θ₂(a)`, then `θ₁(b) < θ₂(b)`. -/
theorem angle_lt_angle {V₁ V₂ θ₁ θ₂ : ℝ → ℝ} (hV₁ : Continuous V₁)
    (h₁ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ₁ (prufer V₁ t (θ₁ t)) t)
    (h₂ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ₂ (prufer V₂ t (θ₂ t)) t)
    {a b : ℝ} (ha : -1 < a) (hb : b < 2) (hab : a < b)
    (hV : ∀ t ∈ Icc a b, V₂ t < V₁ t) (h0 : θ₁ a ≤ θ₂ a) : θ₁ b < θ₂ b := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_W hV₁
  set L := 1 + B
  have hL : 0 < L := by simp only [L]; linarith
  have hsub : ∀ t ∈ Icc a b, t ∈ Ioo (-1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set d : ℝ → ℝ := fun t => θ₂ t - θ₁ t
  set d' : ℝ → ℝ := fun t => prufer V₂ t (θ₂ t) - prufer V₁ t (θ₁ t)
  have hd : ∀ t ∈ Icc a b, HasDerivAt d (d' t) t := fun t ht =>
    (h₂ t (hsub t ht)).sub (h₁ t (hsub t ht))
  have hdc : ContinuousOn d (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hd'ge : ∀ t ∈ Icc a b, -(L * |d t|) + (V₁ t - V₂ t) * sin (θ₂ t) ^ 2 ≤ d' t := by
    intro t ht
    have hsplit : d' t = (prufer V₁ t (θ₂ t) - prufer V₁ t (θ₁ t)) +
        (V₁ t - V₂ t) * sin (θ₂ t) ^ 2 := by
      simp only [d', prufer]; ring
    have hVt : |1 + V₁ t| ≤ L := (abs_add_le _ _).trans (by
      rw [abs_one]; linarith [hB t ⟨by linarith [ht.1], by linarith [ht.2]⟩])
    have h3 : |prufer V₁ t (θ₂ t) - prufer V₁ t (θ₁ t)| ≤ L * |d t| :=
      (abs_prufer_sub_le V₁ t _ _).trans (mul_le_mul_of_nonneg_right hVt (abs_nonneg _))
    rw [hsplit]
    linarith [neg_abs_le (prufer V₁ t (θ₂ t) - prufer V₁ t (θ₁ t))]
  have hgap : ∀ t ∈ Icc a b, 0 ≤ (V₁ t - V₂ t) * sin (θ₂ t) ^ 2 := fun t ht =>
    mul_nonneg (sub_nonneg.2 (hV t ht).le) (sq_nonneg _)
  -- step 1: `d ≥ 0` (fence `-d ≤ ε e^{2L(t - a)}`)
  have hnonneg : ∀ t ∈ Icc a b, 0 ≤ d t := by
    intro t ht
    have key : ∀ ε > 0, -d t ≤ ε * exp (2 * L * (t - a)) := by
      intro ε hε
      refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -d s)
        (f' := fun s => -d' s) (B := fun s => ε * exp (2 * L * (s - a)))
        (B' := fun s => ε * exp (2 * L * (s - a)) * (2 * L)) hdc.neg
        (fun s hs => (hd s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt) ?_ (fun s => ?_)
        (fun s hs heq => ?_) ht
      · simp only [d, sub_self, mul_zero, exp_zero, mul_one]
        linarith
      · have := (((hasDerivAt_id' s).sub_const a).const_mul (2 * L)).exp.const_mul ε
        convert this using 1
        ring
      · have hs' := Ico_subset_Icc_self hs
        have hE := exp_pos (2 * L * (s - a))
        have hdn : d s < 0 := by nlinarith [mul_pos hε hE]
        have h1 := hd'ge s hs'
        rw [abs_of_neg hdn] at h1
        have h2 := hgap s hs'
        have h3 := mul_pos (mul_pos hε hE) hL
        show -d' s < ε * exp (2 * L * (s - a)) * (2 * L)
        nlinarith
    by_contra hneg
    push Not at hneg
    set M := exp (2 * L * (t - a))
    have hM : 0 < M := exp_pos _
    have := key (-d t / (2 * M)) (div_pos (by linarith) (by positivity))
    have e : -d t / (2 * M) * M = -d t / 2 := by field_simp
    linarith
  -- step 2: `e^{Lt} d` is monotone, and strictly increasing where `sin θ₂ ≠ 0`
  set h : ℝ → ℝ := fun s => exp (L * s) * d s
  have hh : ∀ t ∈ Icc a b, HasDerivAt h (exp (L * t) * (L * d t + d' t)) t := fun t ht => by
    have := (((hasDerivAt_id' t).const_mul L).exp).mul (hd t ht)
    convert this using 1
    ring
  have hh' : ∀ t ∈ Icc a b,
      exp (L * t) * ((V₁ t - V₂ t) * sin (θ₂ t) ^ 2) ≤ exp (L * t) * (L * d t + d' t) := by
    intro t ht
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have := hd'ge t ht
    rw [abs_of_nonneg (hnonneg t ht)] at this
    linarith
  have hhc : ContinuousOn h (Icc a b) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hmono : ∀ p q, a ≤ p → p ≤ q → q ≤ b → h p ≤ h q := by
    intro p q hp hpq hq
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hhc
      (fun x hx => (hh x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
      ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq
    have hx' := interior_subset hx
    exact (mul_nonneg (exp_pos _).le (hgap x hx')).trans (hh' x hx')
  obtain ⟨s, hs, hsin⟩ := exists_sin_ne_zero h₂ ha hb hab
  have hcs : ContinuousAt (fun x => sin (θ₂ x)) s :=
    continuous_sin.continuousAt.comp (h₂ s (hsub s (Ioo_subset_Icc_self hs))).continuousAt
  obtain ⟨η, hη, hloc⟩ := Metric.eventually_nhds_iff.mp (hcs.eventually_ne hsin)
  set p := max (s - η / 2) ((a + s) / 2)
  set q := min (s + η / 2) ((s + b) / 2)
  have hap : a < p := lt_of_lt_of_le (by linarith [hs.1]) (le_max_right _ _)
  have hps : p < s := max_lt (by linarith) (by linarith [hs.1])
  have hsq : s < q := lt_min (by linarith) (by linarith [hs.2])
  have hqb : q < b := lt_of_le_of_lt (min_le_right _ _) (by linarith [hs.2])
  have hstrict : h p < h q := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p q)
      (hhc.mono (Icc_subset_Icc hap.le hqb.le))
      (fun x hx => (hh x ?_).hasDerivWithinAt) (fun x hx => ?_)
      ⟨le_rfl, (hps.trans hsq).le⟩ ⟨(hps.trans hsq).le, le_rfl⟩ (hps.trans hsq)
    · rw [interior_Icc] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [interior_Icc] at hx
      have hx' : x ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxs : dist x s < η := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [hx.1, le_max_left (s - η / 2) ((a + s) / 2)]
        · linarith [hx.2, min_le_left (s + η / 2) ((s + b) / 2)]
      have hne : sin (θ₂ x) ≠ 0 := hloc hxs
      have hs2 : 0 < sin (θ₂ x) ^ 2 := by positivity
      have := mul_pos (exp_pos (L * x)) (mul_pos (sub_pos.2 (hV x hx')) hs2)
      exact this.trans_le (hh' x hx')
  have h1 := hmono a p le_rfl hap.le (hps.trans (hsq.trans hqb)).le
  have h2 := hmono q b (hap.trans (hps.trans hsq)).le hqb.le le_rfl
  have hha : 0 ≤ h a := mul_nonneg (exp_pos _).le (hnonneg a ⟨le_rfl, hab.le⟩)
  have hhb : 0 < h b := by linarith
  have := (mul_pos_iff_of_pos_left (exp_pos (L * b))).mp hhb
  simp only [d] at this
  linarith

/-- **Continuous dependence** of the angle on the coefficient. -/
theorem abs_angle_sub_le {V₁ V₂ θ₁ θ₂ : ℝ → ℝ}
    (h₁ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ₁ (prufer V₁ t (θ₁ t)) t)
    (h₂ : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt θ₂ (prufer V₂ t (θ₂ t)) t) (h0 : θ₁ 0 = θ₂ 0)
    {B ε : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, |V₁ t| ≤ B)
    (hε : ∀ t ∈ Icc (0 : ℝ) 1, |V₁ t - V₂ t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, |θ₁ t - θ₂ t| ≤ gronwallBound 0 (1 + B) ε t := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := prufer V₁) (s := fun _ => univ)
    (K := Real.toNNReal (1 + B)) (f := θ₁) (g := θ₂) (f' := fun t => prufer V₁ t (θ₁ t))
    (g' := fun t => prufer V₂ t (θ₂ t)) (εf := 0) (εg := ε) (δ := 0)
    (fun s hs => (lipschitzWith_prufer (hB s (Ico_subset_Icc_self hs))).lipschitzOnWith)
    (fun s hs => (h₁ s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (h₁ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (fun _ _ => by simp) (fun _ _ => mem_univ _)
    (fun s hs => (h₂ s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (h₂ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      rw [Real.dist_eq, show prufer V₂ s (θ₂ s) - prufer V₁ s (θ₂ s) =
        (V₁ s - V₂ s) * sin (θ₂ s) ^ 2 by simp only [prufer]; ring, abs_mul,
        abs_of_nonneg (sq_nonneg (sin (θ₂ s)))]
      have := sin_sq_le_one (θ₂ s)
      have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε s hs')
      nlinarith [hε s hs', abs_nonneg (V₁ s - V₂ s)])
    (fun _ _ => mem_univ _) (by simp [h0])
  intro t ht
  have := key t ht
  rwa [Real.dist_eq, Real.coe_toNNReal _ (by linarith), zero_add, sub_zero] at this

end angle

end SturmLiouville
