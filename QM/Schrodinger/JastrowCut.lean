/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.KatoCusp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cut-off Jastrow factor (K1)

Stage K1 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`). Every Coulomb term of the Jastrow factor
is `|y|` with `y = P x - v` (`P = pos i`, `v = R_k`, or `P = pos a - pos b`, `v = 0`). Replacing
`|y|` by the cut profile `c(|y|) = |y| χ(|y|)` (`χ = 1` on `[0, 1]`, `0` on `[2, ∞)`) gives the
cut-off factor `F_c`, which is bounded and Lipschitz, and `F_c - F` is smooth. Replacing it by
`c(√(|y|² + ε²))` gives a smooth regularisation `F_ε`.

## Main results

* `cutoff`, `cutProfile`, `regProfile`: the one-variable profiles and their bounds.
* `RTerm`, `termSum`: a sum of radial profiles of `‖P x - v‖`, with its gradient and Laplacian.
-/

open MeasureTheory Set Filter Topology Real Metric InnerProductSpace Laplacian

namespace QuantumMechanics.SpaceDQuantumSystem

/-! ### The cut-off and the profiles -/

/-- The cut-off `χ`: `1` on `(-∞, 1]`, `0` on `[2, ∞)`, smooth. -/
noncomputable def cutoff (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

lemma contDiff_cutoff {n : ℕ∞} : ContDiff ℝ n cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma cutoff_of_le_one {s : ℝ} (hs : s ≤ 1) : cutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutoff_of_two_le {s : ℝ} (hs : 2 ≤ s) : cutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoff_nonneg (s : ℝ) : 0 ≤ cutoff s := Real.smoothTransition.nonneg _
lemma cutoff_le_one (s : ℝ) : cutoff s ≤ 1 := Real.smoothTransition.le_one _

/-- The cut profile `c(s) = s χ(s)`. -/
noncomputable def cutProfile (s : ℝ) : ℝ := s * cutoff s

lemma contDiff_cutProfile {n : ℕ∞} : ContDiff ℝ n cutProfile :=
  contDiff_id.mul contDiff_cutoff

lemma cutProfile_of_le_one {s : ℝ} (hs : s ≤ 1) : cutProfile s = s := by
  simp [cutProfile, cutoff_of_le_one hs]

lemma cutProfile_of_two_le {s : ℝ} (hs : 2 ≤ s) : cutProfile s = 0 := by
  simp [cutProfile, cutoff_of_two_le hs]

lemma abs_cutProfile_le {s : ℝ} (hs : 0 ≤ s) : |cutProfile s| ≤ 2 := by
  rcases le_or_gt 2 s with h | h
  · simp [cutProfile_of_two_le h]
  · rw [cutProfile, abs_mul, abs_of_nonneg hs, abs_of_nonneg (cutoff_nonneg s)]
    nlinarith [cutoff_le_one s, cutoff_nonneg s]

/-- A continuous function that is bounded by `c` outside `[a, b]` is bounded. -/
lemma exists_abs_le_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hout : ∀ s, s ∉ Icc a b → |f s| ≤ c) : ∃ C, ∀ s, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C c, fun s => ?_⟩
  by_cases hs : s ∈ Icc a b
  · exact (Real.norm_eq_abs _ ▸ hC s hs).trans (le_max_left _ _)
  · exact (hout s hs).trans (le_max_right _ _)

lemma deriv_cutProfile_of_lt_one {s : ℝ} (hs : s < 1) : deriv cutProfile s = 1 := by
  have : cutProfile =ᶠ[𝓝 s] id :=
    (eventually_lt_nhds hs).mono fun t ht => cutProfile_of_le_one ht.le
  rw [this.deriv_eq, deriv_id]

lemma deriv_cutProfile_of_two_lt {s : ℝ} (hs : 2 < s) : deriv cutProfile s = 0 := by
  have : cutProfile =ᶠ[𝓝 s] fun _ => 0 :=
    (eventually_gt_nhds hs).mono fun t ht => cutProfile_of_two_le ht.le
  rw [this.deriv_eq, deriv_const]

lemma deriv2_cutProfile_of_lt_one {s : ℝ} (hs : s < 1) : deriv (deriv cutProfile) s = 0 := by
  have : deriv cutProfile =ᶠ[𝓝 s] fun _ => 1 :=
    (eventually_lt_nhds hs).mono fun t ht => deriv_cutProfile_of_lt_one ht
  rw [this.deriv_eq, deriv_const]

lemma deriv2_cutProfile_of_two_lt {s : ℝ} (hs : 2 < s) : deriv (deriv cutProfile) s = 0 := by
  have : deriv cutProfile =ᶠ[𝓝 s] fun _ => 0 :=
    (eventually_gt_nhds hs).mono fun t ht => deriv_cutProfile_of_two_lt ht
  rw [this.deriv_eq, deriv_const]

lemma continuous_deriv_cutProfile : Continuous (deriv cutProfile) :=
  (contDiff_cutProfile (n := 2)).continuous_deriv (by norm_num)

lemma continuous_deriv2_cutProfile : Continuous (deriv (deriv cutProfile)) := by
  have := ((contDiff_cutProfile (n := ⊤)).iterate_deriv 2).continuous
  simpa using this

/-- Uniform bounds on `c'` and `c''`. -/
lemma exists_bound_deriv_cutProfile :
    ∃ C, 0 ≤ C ∧ ∀ s, |deriv cutProfile s| ≤ C ∧ |deriv (deriv cutProfile) s| ≤ C := by
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous continuous_deriv_cutProfile (a := 1) (b := 2)
    (c := 1) fun s hs => by
      rcases not_and_or.mp hs with h | h
      · rw [deriv_cutProfile_of_lt_one (not_le.mp h)]; simp
      · rw [deriv_cutProfile_of_two_lt (not_le.mp h)]; simp
  obtain ⟨C2, hC2⟩ := exists_abs_le_of_continuous continuous_deriv2_cutProfile (a := 1) (b := 2)
    (c := 0) fun s hs => by
      rcases not_and_or.mp hs with h | h
      · rw [deriv2_cutProfile_of_lt_one (not_le.mp h)]; simp
      · rw [deriv2_cutProfile_of_two_lt (not_le.mp h)]; simp
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun s => ⟨?_, ?_⟩⟩
  · exact (hC1 s).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC2 s).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The cut profile is Lipschitz: `|c s - c t| ≤ C |s - t|`. -/
lemma exists_lipschitz_cutProfile :
    ∃ C, 0 ≤ C ∧ ∀ s t, |cutProfile s - cutProfile t| ≤ C * |s - t| := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_cutProfile
  refine ⟨C, hC0, fun s t => ?_⟩
  have hd : Differentiable ℝ cutProfile :=
    (contDiff_cutProfile (n := 1)).differentiable (by norm_num)
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := cutProfile) (C := C)
    (fun x _ => hd x) (fun x _ => by rw [Real.norm_eq_abs]; exact (hC x).1)
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

/-- The regularised profile `c(√(s² + ε²))`. -/
noncomputable def regProfile (ε s : ℝ) : ℝ := cutProfile (Real.sqrt (s ^ 2 + ε ^ 2))

lemma sqrt_sq_add_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < Real.sqrt (s ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma hasDerivAt_sqrt_sq_add {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun s => Real.sqrt (s ^ 2 + ε ^ 2)) (s / Real.sqrt (s ^ 2 + ε ^ 2)) s := by
  have h := ((hasDerivAt_pow 2 s).add_const (ε ^ 2)).sqrt (by positivity)
  convert h using 1
  field_simp
  ring

lemma contDiff_regProfile {ε : ℝ} (hε : 0 < ε) {n : ℕ∞} : ContDiff ℝ n (regProfile ε) := by
  unfold regProfile
  refine contDiff_cutProfile.comp ?_
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun s => by positivity

lemma hasDerivAt_regProfile {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (regProfile ε)
      (deriv cutProfile (Real.sqrt (s ^ 2 + ε ^ 2)) * (s / Real.sqrt (s ^ 2 + ε ^ 2))) s :=
  ((contDiff_cutProfile (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp s
    (hasDerivAt_sqrt_sq_add hε s)

lemma deriv_regProfile {ε : ℝ} (hε : 0 < ε) :
    deriv (regProfile ε) = fun s =>
      deriv cutProfile (Real.sqrt (s ^ 2 + ε ^ 2)) * (s / Real.sqrt (s ^ 2 + ε ^ 2)) :=
  funext fun s => (hasDerivAt_regProfile hε s).deriv

lemma deriv2_regProfile {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (deriv (regProfile ε)) s =
      deriv (deriv cutProfile) (Real.sqrt (s ^ 2 + ε ^ 2)) *
          (s / Real.sqrt (s ^ 2 + ε ^ 2)) ^ 2 +
        deriv cutProfile (Real.sqrt (s ^ 2 + ε ^ 2)) * (ε ^ 2 / Real.sqrt (s ^ 2 + ε ^ 2) ^ 3) := by
  rw [deriv_regProfile hε]
  set h := Real.sqrt (s ^ 2 + ε ^ 2)
  have hh : 0 < h := sqrt_sq_add_pos hε s
  have hd1 : HasDerivAt (fun s => deriv cutProfile (Real.sqrt (s ^ 2 + ε ^ 2)))
      (deriv (deriv cutProfile) h * (s / h)) s := by
    have hc : DifferentiableAt ℝ (deriv cutProfile) h := by
      have := ((contDiff_cutProfile (n := ⊤)).iterate_deriv 1).differentiable (by simp) h
      simpa using this
    exact hc.hasDerivAt.comp s (hasDerivAt_sqrt_sq_add hε s)
  have hd2 : HasDerivAt (fun s => s / Real.sqrt (s ^ 2 + ε ^ 2)) (ε ^ 2 / h ^ 3) s := by
    have := (hasDerivAt_id (x := s)).div (hasDerivAt_sqrt_sq_add hε s) hh.ne'
    convert this using 1
    · rfl
    have hsq : h ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    change ε ^ 2 / h ^ 3 = (1 * h - s * (s / h)) / h ^ 2
    have : 1 * h - s * (s / h) = ε ^ 2 / h := by
      field_simp; linarith [hsq]
    rw [this]; field_simp
  refine ((hd1.mul hd2).deriv).trans ?_
  ring

lemma tendsto_sqrt_sq_add (s : ℝ) :
    Tendsto (fun ε : ℝ => Real.sqrt (s ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 |s|) := by
  have h : Continuous fun ε : ℝ => Real.sqrt (s ^ 2 + ε ^ 2) := by fun_prop
  have := h.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs] at this
  exact tendsto_nhdsWithin_of_tendsto_nhds this

/-- `regProfile ε s → c(s)` as `ε → 0⁺`, for `s ≥ 0`. -/
lemma tendsto_regProfile {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun ε => regProfile ε s) (𝓝[>] 0) (𝓝 (cutProfile s)) := by
  have := ((contDiff_cutProfile (n := 0)).continuous.tendsto |s|).comp (tendsto_sqrt_sq_add s)
  rwa [abs_of_nonneg hs] at this

/-- `(regProfile ε)'(s) → c'(s)` as `ε → 0⁺`, for `s > 0`. -/
lemma tendsto_deriv_regProfile {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε => deriv (regProfile ε) s) (𝓝[>] 0) (𝓝 (deriv cutProfile s)) := by
  have hT := tendsto_sqrt_sq_add s
  rw [abs_of_pos hs] at hT
  have h := ((continuous_deriv_cutProfile.tendsto s).comp hT).mul
    (tendsto_const_nhds (x := s) |>.div hT hs.ne')
  rw [div_self hs.ne', mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [deriv_regProfile hε]; rfl

/-- `(regProfile ε)''(s) → c''(s)` as `ε → 0⁺`, for `s > 0`. -/
lemma tendsto_deriv2_regProfile {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε => deriv (deriv (regProfile ε)) s) (𝓝[>] 0)
      (𝓝 (deriv (deriv cutProfile) s)) := by
  have hT := tendsto_sqrt_sq_add s
  rw [abs_of_pos hs] at hT
  have hε2 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)); simp at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have h := (((continuous_deriv2_cutProfile.tendsto s).comp hT).mul
      (((tendsto_const_nhds (x := s)).div hT hs.ne').pow 2)).add
    (((continuous_deriv_cutProfile.tendsto s).comp hT).mul (hε2.div (hT.pow 3) (by positivity)))
  rw [div_self hs.ne', one_pow, mul_one, zero_div, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [deriv2_regProfile hε]; rfl

/-- Uniform bounds: `|(regProfile ε)'| ≤ C` and `|(regProfile ε)''(s)| ≤ C (1 + 1/|s|)`. -/
lemma exists_bound_deriv_regProfile :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ s, |deriv (regProfile ε) s| ≤ C ∧
      (s ≠ 0 → |deriv (deriv (regProfile ε)) s| ≤ C * (1 + 1 / |s|)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_cutProfile
  refine ⟨C, hC0, fun ε hε s => ?_⟩
  set h := Real.sqrt (s ^ 2 + ε ^ 2)
  have hh : 0 < h := sqrt_sq_add_pos hε s
  have hsh : |s| ≤ h := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hεh : ε ≤ h := by
    rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hq : |s / h| ≤ 1 := by rw [abs_div, abs_of_pos hh]; exact div_le_one_of_le₀ hsh hh.le
  refine ⟨?_, fun hs => ?_⟩
  · rw [deriv_regProfile hε, abs_mul]
    calc _ ≤ C * 1 := mul_le_mul (hC _).1 hq (abs_nonneg _) hC0
      _ = C := mul_one C
  · have hs' : 0 < |s| := abs_pos.mpr hs
    rw [deriv2_regProfile hε]
    have h1 : |deriv (deriv cutProfile) h * (s / h) ^ 2| ≤ C := by
      rw [abs_mul, abs_pow]
      calc _ ≤ C * 1 := mul_le_mul (hC _).2 (pow_le_one₀ (abs_nonneg _) hq) (by positivity) hC0
        _ = C := mul_one C
    have h2 : |deriv cutProfile h * (ε ^ 2 / h ^ 3)| ≤ C * (1 / |s|) := by
      rw [abs_mul]
      refine mul_le_mul (hC _).1 ?_ (abs_nonneg _) hC0
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hs']
      nlinarith [mul_le_mul hεh hεh hε.le hh.le, hsh, mul_pos hh hh]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ C + C * (1 / |s|) := add_le_add h1 h2
      _ = C * (1 + 1 / |s|) := by ring

/-- `|regProfile ε s - c(s)| ≤ C ε` for `s ≥ 0`, and `regProfile ε` is `C`-Lipschitz. -/
lemma exists_lipschitz_regProfile :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → (∀ s, 0 ≤ s → |regProfile ε s - cutProfile s| ≤ C * ε) ∧
      ∀ s t, |regProfile ε s - regProfile ε t| ≤ C * |s - t| := by
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_cutProfile
  refine ⟨C, hC0, fun ε hε => ⟨fun s hs => ?_, fun s t => ?_⟩⟩
  · refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have h1 : s ≤ Real.sqrt (s ^ 2 + ε ^ 2) :=
      calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : Real.sqrt (s ^ 2 + ε ^ 2) ≤ s + ε := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith
  · refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    -- `s ↦ √(s² + ε²)` is 1-Lipschitz
    set u := Real.sqrt (s ^ 2 + ε ^ 2)
    set w := Real.sqrt (t ^ 2 + ε ^ 2)
    have hu2 : u ^ 2 = s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have hw2 : w ^ 2 = t ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have huw : s * t + ε ^ 2 ≤ u * w := by
      rw [← Real.sqrt_mul (by positivity)]
      calc s * t + ε ^ 2 ≤ |s * t + ε ^ 2| := le_abs_self _
        _ = Real.sqrt ((s * t + ε ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s * ε - t * ε)])
    exact sq_le_sq.mp (by nlinarith [hu2, hw2, huw])

/-! ### Sums of radial terms -/

/-- Three-dimensional space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A radial Coulomb-type term `a g(‖P x - v‖)` on `Space n`, with `‖P† w‖² = λ ‖w‖²`. -/
structure RTerm (n : ℕ) where
  P : Space n →L[ℝ] R3
  v : R3
  coef : ℝ
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  adj : ∀ w, ‖ContinuousLinearMap.adjoint P w‖ ^ 2 = lam * ‖w‖ ^ 2

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The distance `r = ‖P x - v‖` of a term. -/
noncomputable def RTerm.dist (t : RTerm n) (x : Space n) : ℝ := ‖t.P x - t.v‖

/-- `Σ_q a_q g(‖P_q x - v_q‖)`. -/
noncomputable def termSum (T : ι → RTerm n) (g : ℝ → ℝ) (x : Space n) : ℝ :=
  ∑ q, (T q).coef * g ((T q).dist x)

/-- `x` is off the singular set: no term vanishes. -/
def RegPt (T : ι → RTerm n) (x : Space n) : Prop := ∀ q, (T q).P x ≠ (T q).v

/-- `Σ_q 1/‖P_q x - v_q‖`, which dominates the Coulomb potential. -/
noncomputable def coulombSize (T : ι → RTerm n) (x : Space n) : ℝ := ∑ q, 1 / (T q).dist x

lemma RTerm.norm_adjoint_apply (t : RTerm n) (w : R3) :
    ‖ContinuousLinearMap.adjoint t.P w‖ = Real.sqrt t.lam * ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), t.adj, Real.sqrt_mul t.lam_nonneg,
    Real.sqrt_sq (norm_nonneg _)]

lemma RTerm.norm_P_le (t : RTerm n) : ‖t.P‖ ≤ Real.sqrt t.lam := by
  rw [← ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w =>
    (t.norm_adjoint_apply w).le

lemma RTerm.dist_pos (t : RTerm n) {x : Space n} (h : t.P x ≠ t.v) : 0 < t.dist x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h)

lemma RTerm.abs_dist_sub_le (t : RTerm n) (x y : Space n) :
    |t.dist x - t.dist y| ≤ Real.sqrt t.lam * ‖x - y‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← map_sub]
  exact (t.P.le_opNorm _).trans (mul_le_mul_of_nonneg_right t.norm_P_le (norm_nonneg _))

/-- **Lipschitz bound**: if `g` is `L`-Lipschitz, `termSum T g` is Lipschitz, so its gradient is
bounded. -/
lemma norm_gradient_termSum_le (T : ι → RTerm n) {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ s t, |g s - g t| ≤ L * |s - t|) (x : Space n) :
    ‖gradient (termSum T g) x‖ ≤ ∑ q, |(T q).coef| * L * Real.sqrt (T q).lam := by
  have hC : 0 ≤ ∑ q, |(T q).coef| * L * Real.sqrt (T q).lam := by positivity
  have hlip : ∀ y, ‖termSum T g y - termSum T g x‖ ≤
      (∑ q, |(T q).coef| * L * Real.sqrt (T q).lam) * ‖y - x‖ := by
    intro y
    rw [Real.norm_eq_abs, termSum, termSum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (hg _ _).trans ?_
    rw [← mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((RTerm.abs_dist_sub_le _ y x).trans (le_of_eq (by ring))) hL
  have h := norm_fderiv_le_of_lip' (𝕜 := ℝ) hC (Eventually.of_forall hlip)
  simpa [gradient] using h

/-- Smoothness of `termSum` off the singular set. -/
lemma contDiffAt_termSum (T : ι → RTerm n) {g : ℝ → ℝ} {x : Space n} (hx : RegPt T x)
    (hg : ∀ q, ContDiffAt ℝ 2 g ((T q).dist x)) : ContDiffAt ℝ 2 (termSum T g) x := by
  unfold termSum
  refine ContDiffAt.sum fun q _ => contDiffAt_const.mul ?_
  exact (hg q).comp x ((contDiffAt_norm ℝ (sub_ne_zero.mpr (hx q))).comp x
    (((T q).P.contDiff.sub contDiff_const).contDiffAt))

/-- **The Laplacian of `termSum`** off the singular set:
`Δ = Σ_q a_q λ_q (g''(r_q) + 2 g'(r_q)/r_q)`. -/
lemma laplacian_termSum (T : ι → RTerm n) {g : ℝ → ℝ} {x : Space n} (hx : RegPt T x)
    (hg : ∀ q, ContDiffAt ℝ 2 g ((T q).dist x)) :
    (Δ (termSum T g) : Space n → ℝ) x = ∑ q, (T q).coef * ((T q).lam *
      (deriv (deriv g) ((T q).dist x) + 2 / (T q).dist x * deriv g ((T q).dist x))) := by
  have hterm : ∀ q, ContDiffAt ℝ 2 (fun y => g ‖(T q).P y - (T q).v‖) x := fun q =>
    (hg q).comp x ((contDiffAt_norm ℝ (sub_ne_zero.mpr (hx q))).comp x
      (((T q).P.contDiff.sub contDiff_const).contDiffAt))
  unfold termSum RTerm.dist
  rw [ForMathlib.laplacian_finset_sum _ fun q _ => contDiffAt_const.mul (hterm q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ForMathlib.laplacian_const_mul _ (hterm q),
    ForMathlib.laplacian_comp_norm_clm_sub (T q).P (T q).adj (T q).v (hx q) (hg q)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- **The gradient of `termSum`** off the singular set. -/
lemma gradient_termSum (T : ι → RTerm n) {g : ℝ → ℝ} {x : Space n} (hx : RegPt T x)
    (hg : ∀ q, DifferentiableAt ℝ g ((T q).dist x)) :
    gradient (termSum T g) x = ∑ q, ((T q).coef * (deriv g ((T q).dist x) / (T q).dist x)) •
      ContinuousLinearMap.adjoint (T q).P ((T q).P x - (T q).v) := by
  have hF : ∀ q, HasFDerivAt (fun y => (T q).coef * g ‖(T q).P y - (T q).v‖)
      ((T q).coef • ((deriv g ((T q).dist x) / (T q).dist x) •
        (innerSL ℝ ((T q).P x - (T q).v)).comp (T q).P)) x := fun q =>
    (ForMathlib.hasFDerivAt_comp_norm_clm_sub (T q).P (T q).v (hx q) (hg q).hasDerivAt).const_mul _
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => hF q
  refine ext_inner_right ℝ fun z => ?_
  have hsum' : HasFDerivAt (termSum T g) _ x := hsum
  simp only [gradient, RTerm.dist] at hsum' ⊢
  rw [hsum'.fderiv, toDual_symm_apply, sum_inner]
  simp only [sum_apply, inner_smul_left, ContinuousLinearMap.adjoint_inner_left, conj_trivial]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [smul_eq_mul, mul_assoc, inner_sub_left]

/-! ### The molecular terms -/

variable {N K : ℕ}

lemma norm_adjoint_posCLM_sq (j : Fin N) (w : R3) :
    ‖ContinuousLinearMap.adjoint (posCLM j) w‖ ^ 2 = 1 * ‖w‖ ^ 2 := by
  rw [adjoint_posCLM, ← real_inner_self_eq_norm_sq, inner_posAdj]; simp

lemma norm_adjoint_posCLM_pair_sq {a b : Fin N} (hab : a ≠ b) (w : R3) :
    ‖ContinuousLinearMap.adjoint (posCLM a - posCLM b) w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
  have hn : ∀ c : Fin N, ‖posAdj c w‖ ^ 2 = ‖w‖ ^ 2 := fun c => by
    rw [← real_inner_self_eq_norm_sq, inner_posAdj]; simp
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, adjoint_posCLM, adjoint_posCLM,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_posAdj, hab, Ne.symm hab, ↓reduceIte,
    real_inner_self_eq_norm_sq]
  rw [hn, hn]; ring

/-- The Coulomb terms of the Jastrow factor: electron–nucleus `-Z_k |x_i - R_k|` and
electron–electron `½ |x_a - x_b|`. -/
noncomputable def molTerms (R : Fin K → R3) (Z : Fin K → ℝ) :
    (Fin N × Fin K) ⊕ ElecPair N → RTerm (N * 3)
  | .inl q => ⟨posCLM q.1, R q.2, -Z q.2, 1, zero_le_one, norm_adjoint_posCLM_sq q.1⟩
  | .inr p => ⟨posCLM p.1.1 - posCLM p.1.2, 0, 1 / 2, 2, zero_le_two,
      norm_adjoint_posCLM_pair_sq p.2.ne⟩

lemma molTerms_dist_inl (R : Fin K → R3) (Z : Fin K → ℝ) (q : Fin N × Fin K) (x : Space (N * 3)) :
    (molTerms R Z (.inl q)).dist x = ‖pos q.1 x - R q.2‖ := rfl

lemma molTerms_dist_inr (R : Fin K → R3) (Z : Fin K → ℝ) (p : ElecPair N) (x : Space (N * 3)) :
    (molTerms R Z (.inr p)).dist x = ‖pos p.1.1 x - pos p.1.2 x‖ := by
  simp [RTerm.dist, molTerms]

lemma regPt_molTerms_iff (R : Fin K → R3) (Z : Fin K → ℝ) (x : Space (N * 3)) :
    RegPt (molTerms R Z) x ↔
      (∀ j k, pos j x ≠ R k) ∧ ∀ p : ElecPair N, pos p.1.1 x ≠ pos p.1.2 x := by
  constructor
  · intro h
    exact ⟨fun j k => h (.inl (j, k)), fun p => by
      have := h (.inr p); simpa [molTerms, sub_eq_zero] using this⟩
  · rintro ⟨hN, hE⟩ (q | p)
    · exact hN q.1 q.2
    · simpa [molTerms, sub_eq_zero] using hE p

lemma termSum_molTerms (R : Fin K → R3) (Z : Fin K → ℝ) (g : ℝ → ℝ) (x : Space (N * 3)) :
    termSum (molTerms R Z) g x =
      -(∑ i, ∑ k, Z k * g ‖pos i x - R k‖) +
        (1 / 2) * ∑ p : ElecPair N, g ‖pos p.1.1 x - pos p.1.2 x‖ := by
  simp only [termSum, Fintype.sum_sum_type, Fintype.sum_prod_type, molTerms_dist_inr,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp [molTerms, RTerm.dist]

lemma termSum_molTerms_id (R : Fin K → R3) (Z : Fin K → ℝ) :
    termSum (molTerms (N := N) R Z) id = jastrow R Z := by
  funext x; rw [termSum_molTerms]; rfl

/-- The cut-off Jastrow factor `F_c` (blueprint and proposal K1.0). -/
noncomputable def jastrowCut (R : Fin K → R3) (Z : Fin K → ℝ) : Space (N * 3) → ℝ :=
  termSum (molTerms R Z) cutProfile

/-- The regularised cut-off Jastrow factor `F_ε` (smooth for `ε > 0`). -/
noncomputable def jastrowReg (R : Fin K → R3) (Z : Fin K → ℝ) (ε : ℝ) : Space (N * 3) → ℝ :=
  termSum (molTerms R Z) (regProfile ε)

/-! ### K1: properties of `F_c` and `F_ε` -/

/-- A smooth profile that vanishes on `(-∞, 1]` gives a smooth function of `‖y‖`. -/
lemma contDiff_comp_norm_of_eq_zero {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (h0 : ∀ s, s ≤ 1 → h s = 0) : ContDiff ℝ (⊤ : ℕ∞) fun y : R3 => h ‖y‖ := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : ‖y‖ < 1
  · have hev : (fun z : R3 => h ‖z‖) =ᶠ[𝓝 y] fun _ => 0 := by
      have : ∀ᶠ z in 𝓝 y, ‖z‖ < 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds hy)
      filter_upwards [this] with z hz using h0 _ hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy0 : y ≠ 0 := fun h => hy (by simp [h])
    exact hh.contDiffAt.comp y (contDiffAt_norm ℝ hy0)

lemma contDiff_termSum_of_eq_zero (T : ι → RTerm n) {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (h0 : ∀ s, s ≤ 1 → h s = 0) : ContDiff ℝ (⊤ : ℕ∞) (termSum T h) := by
  unfold termSum RTerm.dist
  refine ContDiff.sum fun q _ => contDiff_const.mul ?_
  exact (contDiff_comp_norm_of_eq_zero hh h0).comp ((T q).P.contDiff.sub contDiff_const)

/-- **K1.1: `F_c - F` is smooth.** -/
theorem contDiff_jastrowCut_sub (R : Fin K → R3) (Z : Fin K → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Space (N * 3) => jastrowCut R Z x - jastrow R Z x := by
  have : (fun x : Space (N * 3) => jastrowCut R Z x - jastrow R Z x) =
      termSum (molTerms R Z) fun s => cutProfile s - s := by
    funext x
    rw [← termSum_molTerms_id, jastrowCut]
    unfold termSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [mul_sub]
  rw [this]
  exact contDiff_termSum_of_eq_zero _ (contDiff_cutProfile.sub contDiff_id)
    fun s hs => by rw [cutProfile_of_le_one hs, sub_self]

/-- **K1.1: `F_c` is bounded.** -/
theorem abs_jastrowCut_le (R : Fin K → R3) (Z : Fin K → ℝ) (x : Space (N * 3)) :
    |jastrowCut R Z x| ≤ 2 * ∑ q, |(molTerms (N := N) R Z q).coef| := by
  unfold jastrowCut termSum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cutProfile_le (norm_nonneg _)) (abs_nonneg _)

/-- **K1.1: `|∇F_c|` and `|∇F_ε|` are bounded, uniformly in `ε`.** -/
theorem exists_bound_gradient_jastrowCut (R : Fin K → R3) (Z : Fin K → ℝ) :
    ∃ C, ∀ x : Space (N * 3), ‖gradient (jastrowCut R Z) x‖ ≤ C ∧
      ∀ ε, 0 < ε → ‖gradient (jastrowReg R Z ε) x‖ ≤ C := by
  obtain ⟨C1, hC1, hl1⟩ := exists_lipschitz_cutProfile
  obtain ⟨C2, hC2, hl2⟩ := exists_lipschitz_regProfile
  refine ⟨∑ q, |(molTerms (N := N) R Z q).coef| * max C1 C2 * Real.sqrt (molTerms R Z q).lam,
    fun x => ⟨?_, fun ε hε => ?_⟩⟩
  · exact norm_gradient_termSum_le _ (le_max_of_le_left hC1)
      (fun s t => (hl1 s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) x
  · exact norm_gradient_termSum_le _ (le_max_of_le_left hC1)
      (fun s t => ((hl2 ε hε).2 s t).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))) x

/-- `F_ε` is smooth for `ε > 0`. -/
theorem contDiff_jastrowReg (R : Fin K → R3) (Z : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (jastrowReg (N := N) R Z ε) := by
  unfold jastrowReg termSum RTerm.dist regProfile
  refine ContDiff.sum fun q _ => contDiff_const.mul (contDiff_cutProfile.comp ?_)
  refine ContDiff.sqrt ?_ fun x => by positivity
  exact (contDiff_norm_sq ℝ |>.comp ((molTerms R Z q).P.contDiff.sub contDiff_const)).add
    contDiff_const

/-- `|F_ε - F_c| ≤ C ε`. -/
theorem exists_abs_jastrowReg_sub_le (R : Fin K → R3) (Z : Fin K → ℝ) :
    ∃ C, ∀ ε, 0 < ε → ∀ x : Space (N * 3), |jastrowReg R Z ε x - jastrowCut R Z x| ≤ C * ε := by
  obtain ⟨C, hC0, hl⟩ := exists_lipschitz_regProfile
  refine ⟨(∑ q, |(molTerms (N := N) R Z q).coef|) * C, fun ε hε x => ?_⟩
  unfold jastrowReg jastrowCut termSum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hl ε hε).1 _ (norm_nonneg _)) (abs_nonneg _)

omit [Fintype ι] in
lemma regPt_dist_pos {T : ι → RTerm n} {x : Space n} (hx : RegPt T x) (q : ι) :
    0 < (T q).dist x := (T q).dist_pos (hx q)

/-- Off the coalescence set, `∇F_ε → ∇F_c` as `ε → 0⁺`. -/
theorem tendsto_gradient_jastrowReg (R : Fin K → R3) (Z : Fin K → ℝ) {x : Space (N * 3)}
    (hx : RegPt (molTerms R Z) x) :
    Tendsto (fun ε => gradient (jastrowReg R Z ε) x) (𝓝[>] 0)
      (𝓝 (gradient (jastrowCut R Z) x)) := by
  have hcut : ∀ q, DifferentiableAt ℝ cutProfile ((molTerms R Z q).dist x) := fun q =>
    (contDiff_cutProfile (n := 1)).differentiable (by norm_num) _
  rw [jastrowCut, gradient_termSum _ hx hcut]
  have hlim : Tendsto (fun ε => ∑ q, ((molTerms R Z q).coef *
      (deriv (regProfile ε) ((molTerms R Z q).dist x) / (molTerms R Z q).dist x)) •
        ContinuousLinearMap.adjoint (molTerms R Z q).P ((molTerms R Z q).P x - (molTerms R Z q).v))
      (𝓝[>] 0) (𝓝 _) :=
    tendsto_finsetSum _ fun q _ => (((tendsto_deriv_regProfile (regPt_dist_pos hx q)).div_const
      _).const_mul _).smul_const _
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [jastrowReg, gradient_termSum _ hx fun q =>
    (contDiff_regProfile hε (n := 1)).differentiable (by norm_num) _]

/-- Off the coalescence set, `ΔF_ε → ΔF_c` as `ε → 0⁺`. -/
theorem tendsto_laplacian_jastrowReg (R : Fin K → R3) (Z : Fin K → ℝ) {x : Space (N * 3)}
    (hx : RegPt (molTerms R Z) x) :
    Tendsto (fun ε => (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x) (𝓝[>] 0)
      (𝓝 ((Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x)) := by
  rw [jastrowCut, laplacian_termSum _ hx fun q => contDiff_cutProfile.contDiffAt]
  have hlim := tendsto_finsetSum (Finset.univ : Finset ((Fin N × Fin K) ⊕ ElecPair N))
    fun q _ => (((tendsto_deriv2_regProfile (regPt_dist_pos hx q)).add
      ((tendsto_deriv_regProfile (regPt_dist_pos hx q)).const_mul
        (2 / (molTerms R Z q).dist x))).const_mul ((molTerms R Z q).lam)).const_mul
      ((molTerms R Z q).coef)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [jastrowReg, laplacian_termSum _ hx fun q => (contDiff_regProfile hε).contDiffAt]

/-- **Uniform bound on `ΔF_ε`** off the coalescence set: `|ΔF_ε| ≤ C (1 + Σ_q 1/r_q)`. -/
theorem exists_abs_laplacian_jastrowReg_le (R : Fin K → R3) (Z : Fin K → ℝ) :
    ∃ C, ∀ ε, 0 < ε → ∀ x : Space (N * 3), RegPt (molTerms R Z) x →
      |(Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x| ≤ C * (1 + coulombSize (molTerms R Z) x) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_regProfile
  set A := ∑ q, |(molTerms (N := N) R Z q).coef| * (molTerms R Z q).lam
  refine ⟨3 * C * A, fun ε hε x hx => ?_⟩
  rw [jastrowReg, laplacian_termSum _ hx fun q => (contDiff_regProfile hε).contDiffAt]
  have hS : ∀ q, 1 / (molTerms R Z q).dist x ≤ coulombSize (molTerms R Z) x := fun q =>
    Finset.single_le_sum (f := fun q => 1 / (molTerms R Z q).dist x)
      (fun q _ => (one_div_pos.mpr (regPt_dist_pos hx q)).le) (Finset.mem_univ q)
  have hterm : ∀ q, |(molTerms R Z q).coef * ((molTerms R Z q).lam *
      (deriv (deriv (regProfile ε)) ((molTerms R Z q).dist x) +
        2 / (molTerms R Z q).dist x * deriv (regProfile ε) ((molTerms R Z q).dist x)))| ≤
      |(molTerms R Z q).coef| * (molTerms R Z q).lam *
        (3 * C * (1 + coulombSize (molTerms R Z) x)) := fun q => by
    have hr := regPt_dist_pos hx q
    obtain ⟨h1, h2⟩ := hC ε hε ((molTerms R Z q).dist x)
    have h2 := h2 hr.ne'
    rw [abs_of_pos hr] at h2
    rw [abs_mul, abs_mul, abs_of_nonneg (molTerms R Z q).lam_nonneg, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (molTerms R Z q).lam_nonneg) (abs_nonneg _)
    have hq := hS q
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ C * (1 + 1 / (molTerms R Z q).dist x) + 2 / (molTerms R Z q).dist x * C := by
          refine add_le_add h2 ?_
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 3 * C * (1 + coulombSize (molTerms R Z) x) := by
          have : 2 / (molTerms R Z q).dist x = 2 * (1 / (molTerms R Z q).dist x) := by ring
          rw [this]; nlinarith [hq, (one_div_pos.mpr hr).le]
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun q _ => hterm q
    _ = 3 * C * A * (1 + coulombSize (molTerms R Z) x) := by
        rw [← Finset.sum_mul]; simp only [A]; ring

/-- **K1.2 (pointwise form): `½ΔF_c - V` is bounded** off the coalescence set. -/
theorem exists_abs_half_laplacian_jastrowCut_sub_le (R : Fin K → R3) (Z : Fin K → ℝ) :
    ∃ C, ∀ x : Space (N * 3), RegPt (molTerms R Z) x →
      |(1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x -
        molecularPotential R (fun _ k => -Z k) (fun _ _ => 1) x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_cutProfile
  refine ⟨∑ q, |(molTerms (N := N) R Z q).coef| * (molTerms R Z q).lam * (C + 2 * (C + 1)),
    fun x hx => ?_⟩
  obtain ⟨hN, hE⟩ := (regPt_molTerms_iff R Z x).mp hx
  rw [← laplacian_jastrow R Z hN hE, ← termSum_molTerms_id, ← mul_sub, jastrowCut,
    laplacian_termSum _ hx fun q => contDiff_cutProfile.contDiffAt,
    laplacian_termSum _ hx fun q => contDiffAt_id, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have hr := regPt_dist_pos hx q
  have hid1 : deriv (id : ℝ → ℝ) ((molTerms R Z q).dist x) = 1 := deriv_id _
  have hid2 : deriv (deriv (id : ℝ → ℝ)) ((molTerms R Z q).dist x) = 0 := by
    rw [show deriv (id : ℝ → ℝ) = fun _ => 1 from funext deriv_id, deriv_const]
  rw [hid1, hid2, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), abs_mul, abs_of_nonneg (molTerms R Z q).lam_nonneg]
  have hb : |deriv (deriv cutProfile) ((molTerms R Z q).dist x) +
      2 / (molTerms R Z q).dist x * deriv cutProfile ((molTerms R Z q).dist x) -
      (0 + 2 / (molTerms R Z q).dist x * 1)| ≤ C + 2 * (C + 1) := by
    rw [show deriv (deriv cutProfile) ((molTerms R Z q).dist x) +
        2 / (molTerms R Z q).dist x * deriv cutProfile ((molTerms R Z q).dist x) -
        (0 + 2 / (molTerms R Z q).dist x * 1) = deriv (deriv cutProfile) ((molTerms R Z q).dist x) +
        2 / (molTerms R Z q).dist x * (deriv cutProfile ((molTerms R Z q).dist x) - 1) by ring]
    refine (abs_add_le _ _).trans (add_le_add (hC _).2 ?_)
    rcases lt_or_ge ((molTerms R Z q).dist x) 1 with h1 | h1
    · rw [deriv_cutProfile_of_lt_one h1]; simp; positivity
    · rw [abs_mul, abs_of_pos (by positivity)]
      calc 2 / (molTerms R Z q).dist x * |deriv cutProfile ((molTerms R Z q).dist x) - 1|
          ≤ 2 * (C + 1) := by
            refine mul_le_mul ?_ ((abs_sub _ _).trans (by simp [(hC _).1])) (abs_nonneg _)
              (by norm_num)
            rw [div_le_iff₀ hr]; linarith
        _ = 2 * (C + 1) := rfl
  calc 1 / 2 * (|(molTerms R Z q).coef| * ((molTerms R Z q).lam * |_|)) ≤
      1 / 2 * (|(molTerms R Z q).coef| * ((molTerms R Z q).lam * (C + 2 * (C + 1)))) := by
        gcongr; exact (molTerms R Z q).lam_nonneg
    _ ≤ _ := by
        have := mul_nonneg (abs_nonneg (molTerms R Z q).coef) (molTerms R Z q).lam_nonneg
        nlinarith [hC0]

end QuantumMechanics.SpaceDQuantumSystem
