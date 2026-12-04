/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.UCP.LogEst

/-!
# Restricting `H¹₀` functions to a half-space

* `HalfL`, `cutL`, `dk_cutL`, `tendsto_cutL`, **`isWDT_halfL`**: for any test class, the
  restriction of `F` to a half-space `{c ⬝ᵥ x < t₀}` has weak derivatives `1_{c ⬝ᵥ x < t₀} ∂ₖF`,
  provided `(1/δ) ∫_{t₀ - δ < c ⬝ᵥ x < t₀} |F| → 0`; proof with the cutoffs `θ((t₀ - c ⬝ᵥ x)/δ)`
  (`θ` the smooth step). `slab_of_bound`: a linear bound `|F| ≤ L |c ⬝ᵥ x - t₀|` gives this condition.
* `Hij`, `Hij_eq_HalfL`, `cutH`, `dk_cutH`: the half-spaces `xᵢ < xⱼ`.
* `abs_le_of_plane`, `abs_le_of_plane'`: a `C¹` function vanishing on the plane `xᵢ = xⱼ` is
  `O(|xⱼ - xᵢ|)` on the cube (mean value theorem).
* `logTest_le_plane`: Moser's test function vanishes linearly where the cutoff does.
* `isWD_half_of_bound`: the restriction to `xᵢ < xⱼ` for a weakly differentiable `F` with
  `|F| ≤ L |xⱼ - xᵢ|`; `isWD_half_C1`: the same for a `C¹` function vanishing on the walls and on
  the plane.
-/

open DFT.Continuum.General

open QM.Finite

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set SturmLiouville Real Filter Topology

variable {n : ℕ}

/-! ### The smooth step -/

lemma deriv_smoothTransition_of_nonpos {s : ℝ} (hs : s ≤ 0) : deriv smoothTransition s = 0 := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hneg : ∀ t < 0, deriv smoothTransition t = 0 := fun t ht => by
    have : smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      exact smoothTransition.zero_of_nonpos (le_of_lt hr)
    rw [this.deriv_eq]; simp
  rcases hs.lt_or_eq with h | h
  · exact hneg s h
  · subst h
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hneg t ht).symm

lemma deriv_smoothTransition_of_one_le {s : ℝ} (hs : 1 ≤ s) : deriv smoothTransition s = 0 := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hgt : ∀ t > 1, deriv smoothTransition t = 0 := fun t ht => by
    have : smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact smoothTransition.one_of_one_le (le_of_lt hr)
    rw [this.deriv_eq]; simp
  rcases hs.lt_or_eq with h | h
  · exact hgt s h
  · subst h
    have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hgt t ht).symm

lemma deriv_smoothTransition_bound : ∃ M, ∀ s, |deriv smoothTransition s| ≤ M := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
  refine ⟨max M 0, fun s => ?_⟩
  by_cases h0 : s ≤ 0
  · rw [deriv_smoothTransition_of_nonpos h0, abs_zero]; exact le_max_right _ _
  by_cases h1 : 1 ≤ s
  · rw [deriv_smoothTransition_of_one_le h1, abs_zero]; exact le_max_right _ _
  push Not at h0 h1
  exact (Real.norm_eq_abs _ ▸ hM s ⟨h0.le, h1.le⟩).trans (le_max_left _ _)

/-! ### Restriction to a half-space `{c ⬝ᵥ x < t₀}` -/

/-- The half-space `{c ⬝ᵥ x < t₀}`. -/
def HalfL (c : Cfg n) (t0 : ℝ) : Set (Cfg n) := {x | c ⬝ᵥ x < t0}

/-- The cutoff `θ((t₀ - c ⬝ᵥ x)/δ)`. -/
noncomputable def cutL (c : Cfg n) (t0 δ : ℝ) (x : Cfg n) : ℝ :=
  smoothTransition ((t0 - c ⬝ᵥ x) / δ)

lemma contDiff_cutL (c : Cfg n) (t0 δ : ℝ) : ContDiff ℝ 1 (cutL c t0 δ) :=
  (smoothTransition.contDiff (n := 1)).comp
    (by unfold dotProduct; fun_prop : ContDiff ℝ 1 fun x : Cfg n => (t0 - c ⬝ᵥ x) / δ)

lemma dk_cutL (c : Cfg n) (t0 δ : ℝ) (k : Fin (n + 1)) (x : Cfg n) :
    dk k (cutL c t0 δ) x = deriv smoothTransition ((t0 - c ⬝ᵥ x) / δ) * (-c k / δ) := by
  set A : Cfg n →L[ℝ] ℝ := ∑ i, c i • (ContinuousLinearMap.proj i : Cfg n →L[ℝ] ℝ)
  have hs : HasFDerivAt (fun y : Cfg n => c ⬝ᵥ y) A x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun i (y : Cfg n) => c i * y i)
      (A' := fun i => c i • (ContinuousLinearMap.proj i : Cfg n →L[ℝ] ℝ))
      fun i _ => (hasFDerivAt_apply i x).const_mul (c i)
  have hin : HasFDerivAt (fun y : Cfg n => (t0 - c ⬝ᵥ y) / δ) (δ⁻¹ • -A) x := by
    have := ((hasFDerivAt_const t0 x).sub hs).const_mul δ⁻¹
    convert this using 1
    · funext y; rw [div_eq_inv_mul]; rfl
    · rw [zero_sub]
  have hd : HasDerivAt smoothTransition (deriv smoothTransition ((t0 - c ⬝ᵥ x) / δ))
      ((t0 - c ⬝ᵥ x) / δ) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h := HasDerivAt.comp_hasFDerivAt (f := fun y : Cfg n => (t0 - c ⬝ᵥ y) / δ) x hd hin
  have hAv : ∀ v, A v = c ⬝ᵥ v := fun v => by
    simp only [A, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  change fderiv ℝ (smoothTransition ∘ fun y : Cfg n => (t0 - c ⬝ᵥ y) / δ) x (Pi.single k 1) = _
  rw [h.fderiv, smul_apply, smul_apply, neg_apply, hAv, dotProduct_single, mul_one, smul_eq_mul,
    smul_eq_mul]
  ring

lemma tendsto_cutL (c : Cfg n) (t0 : ℝ) (x : Cfg n) :
    Tendsto (fun m : ℕ => cutL c t0 (1 / ((m : ℝ) + 1)) x) atTop
      (𝓝 ((HalfL c t0).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : c ⬝ᵥ x < t0
  · rw [indicator_of_mem (show x ∈ HalfL c t0 from hx)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / (t0 - c ⬝ᵥ x))
    filter_upwards [eventually_ge_atTop m0] with m hm
    have hd : 0 < t0 - c ⬝ᵥ x := by linarith
    refine (smoothTransition.one_of_one_le ?_).symm
    have h1 : (1 : ℝ) / (t0 - c ⬝ᵥ x) < m + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 hm; linarith
    rw [div_lt_iff₀ hd] at h1
    rw [div_div_eq_mul_div, div_one]
    linarith
  · rw [indicator_of_notMem (show x ∉ HalfL c t0 from hx)]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
    refine (smoothTransition.zero_of_nonpos ?_).symm
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hx]) (by positivity)

lemma measurable_dotProduct_const (c : Cfg n) : Measurable fun x : Cfg n => c ⬝ᵥ x := by
  unfold dotProduct; fun_prop

/-- **Restriction to a half-space** `{c ⬝ᵥ x < t₀}`, for any test class, for `F` small near the
plane on average: `(1/δ) ∫_{t₀ - δ < c ⬝ᵥ x < t₀} |F| → 0`. -/
theorem isWDT_halfL {𝒯 : TestFam n} {F G : Cfg n → ℝ} {k : Fin (n + 1)}
    (hF : MemLp F 2 (μN n)) (hG : IsWDT 𝒯 k F G) (c : Cfg n) (t0 : ℝ)
    (hslab : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ∫ x,
      (Ioo (t0 - 1 / ((m : ℝ) + 1)) t0).indicator 1 (c ⬝ᵥ x) * |F x| ∂μN n) atTop (𝓝 0)) :
    IsWDT 𝒯 k ((HalfL c t0).indicator F) ((HalfL c t0).indicator G) := by
  set H := HalfL c t0
  have hcm := measurable_dotProduct_const c
  refine ⟨hG.1.indicator (measurableSet_lt hcm measurable_const).nullMeasurableSet,
    fun φ hφ => ?_⟩
  have hφ1 := 𝒯.c1 hφ
  have hdφ := continuous_dk_of_C1 hφ1 k
  set δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδ : ∀ m, 0 < δ m := fun m => by positivity
  set θ : ℕ → Cfg n → ℝ := fun m => cutL c t0 (δ m)
  have hθc : ∀ m, ContDiff ℝ 1 (θ m) := fun m => contDiff_cutL c t0 _
  have hdθc : ∀ m, Continuous (dk k (θ m)) := fun m => continuous_dk_of_C1 (hθc m) k
  have hθ01 : ∀ m x, 0 ≤ θ m x ∧ θ m x ≤ 1 := fun m x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hm : ∀ m, ∫ x, F x * (θ m x * dk k φ x) ∂μN n + ∫ x, F x * (dk k (θ m) x * φ x) ∂μN n =
      -∫ x, G x * (θ m x * φ x) ∂μN n := fun m => by
    have h := hG.2 (fun x => θ m x * φ x) (𝒯.mul (hθc m) hφ)
    simp only [dk_mul ((hθc m).differentiable one_ne_zero) (hφ1.differentiable one_ne_zero)] at h
    rw [← integral_add (f := fun x => F x * (θ m x * dk k φ x))
      (g := fun x => F x * (dk k (θ m) x * φ x))
      (int_mul_cont hF ((hθc m).continuous.mul hdφ))
      (int_mul_cont hF ((hdθc m).mul hφ1.continuous))]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h
    ring
  have L1 : Tendsto (fun m => ∫ x, F x * (θ m x * dk k φ x) ∂μN n) atTop
      (𝓝 (∫ x, H.indicator F x * dk k φ x ∂μN n)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x * dk k φ x|)
      (fun m => hF.aestronglyMeasurable.mul ((hθc m).continuous.mul hdφ).aestronglyMeasurable)
      (int_mul_cont hF hdφ).abs (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, show F x * (θ m x * dk k φ x) = θ m x * (F x * dk k φ x) by ring,
        abs_mul, abs_of_nonneg (hθ01 m x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθ01 m x).2
    · have h := ((tendsto_cutL c t0 x).mul_const (dk k φ x)).const_mul (F x)
      convert h using 2
      by_cases hx : x ∈ H <;> simp [H, hx]
  have L3 : Tendsto (fun m => ∫ x, G x * (θ m x * φ x) ∂μN n) atTop
      (𝓝 (∫ x, H.indicator G x * φ x ∂μN n)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |G x * φ x|)
      (fun m => hG.1.aestronglyMeasurable.mul
        ((hθc m).continuous.mul hφ1.continuous).aestronglyMeasurable)
      (int_mul_cont hG.1 hφ1.continuous).abs (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, show G x * (θ m x * φ x) = θ m x * (G x * φ x) by ring,
        abs_mul, abs_of_nonneg (hθ01 m x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθ01 m x).2
    · have h := ((tendsto_cutL c t0 x).mul_const (φ x)).const_mul (G x)
      convert h using 2
      by_cases hx : x ∈ H <;> simp [H, hx]
  obtain ⟨Mθ, hMθ⟩ := deriv_smoothTransition_bound
  obtain ⟨Bφ, hBφ⟩ := ae_bound_cont hφ1.continuous
  have hMθ0 : 0 ≤ Mθ := (abs_nonneg _).trans (hMθ 0)
  set S : ℕ → Cfg n → ℝ := fun m x => (Ioo (t0 - δ m) t0).indicator 1 (c ⬝ᵥ x)
  have hS01 : ∀ m x, 0 ≤ S m x ∧ S m x ≤ 1 := fun m x => by
    simp only [S]
    by_cases h : c ⬝ᵥ x ∈ Ioo (t0 - δ m) t0
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  have hFi : Integrable (fun x => |F x|) (μN n) := (hF.integrable one_le_two).abs
  have hsi : ∀ m, Integrable (fun x => S m x * |F x|) (μN n) := fun m =>
    hFi.bdd_mul (c := 1)
      ((measurable_const.indicator measurableSet_Ioo).comp hcm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hS01 m x).1]; exact (hS01 m x).2)
  have L2 : Tendsto (fun m => ∫ x, F x * (dk k (θ m) x * φ x) ∂μN n) atTop (𝓝 0) := by
    have hB0 : 0 ≤ max Bφ 0 := le_max_right _ _
    have hbound : ∀ m, ‖∫ x, F x * (dk k (θ m) x * φ x) ∂μN n‖ ≤
        Mθ * |c k| * max Bφ 0 * (((m : ℝ) + 1) * ∫ x, S m x * |F x| ∂μN n) := fun m => by
      have hpt : ∀ᵐ x ∂μN n, ‖F x * (dk k (θ m) x * φ x)‖ ≤
          Mθ * |c k| * max Bφ 0 * ((m : ℝ) + 1) * (S m x * |F x|) := by
        filter_upwards [hBφ] with x hx
        rw [Real.norm_eq_abs] at hx ⊢
        have hxB : |φ x| ≤ max Bφ 0 := hx.trans (le_max_left _ _)
        simp only [θ, dk_cutL]
        set s := (t0 - c ⬝ᵥ x) / δ m
        by_cases hs : 0 < s ∧ s < 1
        · have hxi : c ⬝ᵥ x ∈ Ioo (t0 - δ m) t0 := by
            obtain ⟨h1, h2⟩ := hs
            rw [div_pos_iff_of_pos_right (hδ m)] at h1
            rw [div_lt_one (hδ m)] at h2
            constructor <;> linarith
          have hsl : S m x = 1 := by simp only [S]; rw [indicator_of_mem hxi]; rfl
          rw [hsl, one_mul]
          have hinv : 1 / δ m = (m : ℝ) + 1 := by simp only [δ]; field_simp
          rw [abs_mul, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (hδ m)]
          calc |F x| * (|deriv smoothTransition s| * (|c k| / δ m) * |φ x|)
              ≤ |F x| * (Mθ * (|c k| * (1 / δ m)) * max Bφ 0) := by
                rw [mul_one_div]
                gcongr
                exact hMθ _
            _ = Mθ * |c k| * max Bφ 0 * ((m : ℝ) + 1) * |F x| := by rw [hinv]; ring
        · have hz : deriv smoothTransition s = 0 := by
            rw [not_and_or, not_lt, not_lt] at hs
            rcases hs with h | h
            · exact deriv_smoothTransition_of_nonpos h
            · exact deriv_smoothTransition_of_one_le h
          rw [hz]; simp only [zero_mul, mul_zero, abs_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (hS01 m x).1 (abs_nonneg _))
      calc ‖∫ x, F x * (dk k (θ m) x * φ x) ∂μN n‖
          ≤ ∫ x, Mθ * |c k| * max Bφ 0 * ((m : ℝ) + 1) * (S m x * |F x|) ∂μN n :=
            norm_integral_le_of_norm_le ((hsi m).const_mul _) hpt
        _ = _ := by rw [integral_const_mul]; ring
    have hlim := hslab.const_mul (Mθ * |c k| * max Bφ 0)
    rw [mul_zero] at hlim
    exact squeeze_zero_norm hbound hlim
  have hlim := L1.add L2
  rw [add_zero] at hlim
  have heq : (fun m => ∫ x, F x * (θ m x * dk k φ x) ∂μN n +
      ∫ x, F x * (dk k (θ m) x * φ x) ∂μN n) =
      fun m => -∫ x, G x * (θ m x * φ x) ∂μN n := funext hm
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim L3.neg

/-- A linear bound at the plane gives the slab condition. -/
lemma slab_of_bound {F : Cfg n → ℝ} (c : Cfg n) (t0 : ℝ) {L : ℝ}
    (hL : ∀ᵐ x ∂μN n, |F x| ≤ L * |c ⬝ᵥ x - t0|) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ∫ x,
      (Ioo (t0 - 1 / ((m : ℝ) + 1)) t0).indicator 1 (c ⬝ᵥ x) * |F x| ∂μN n) atTop (𝓝 0) := by
  have hcm := measurable_dotProduct_const c
  set S : ℕ → Cfg n → ℝ := fun m x => (Ioo (t0 - 1 / ((m : ℝ) + 1)) t0).indicator 1 (c ⬝ᵥ x)
  have hSm : ∀ m, Measurable (S m) := fun m =>
    (measurable_const.indicator measurableSet_Ioo).comp hcm
  have hS01 : ∀ m x, 0 ≤ S m x ∧ S m x ≤ 1 := fun m x => by
    simp only [S]
    by_cases h : c ⬝ᵥ x ∈ Ioo (t0 - 1 / ((m : ℝ) + 1)) t0
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  -- `(m + 1) S_m |F| ≤ |L| S_m` a.e.
  have hle : ∀ m : ℕ, ∀ᵐ x ∂μN n, ((m : ℝ) + 1) * (S m x * |F x|) ≤ |L| * S m x := fun m => by
    filter_upwards [hL] with x hx
    by_cases h : c ⬝ᵥ x ∈ Ioo (t0 - 1 / ((m : ℝ) + 1)) t0
    · have hS : S m x = 1 := by simp only [S]; rw [indicator_of_mem h]; rfl
      rw [hS, one_mul, mul_one]
      have hd : |c ⬝ᵥ x - t0| ≤ 1 / ((m : ℝ) + 1) := by
        rw [abs_le]; constructor <;> linarith [h.1, h.2]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc ((m : ℝ) + 1) * |F x| ≤ ((m : ℝ) + 1) * (|L| * (1 / ((m : ℝ) + 1))) := by
            gcongr
            exact hx.trans (mul_le_mul (le_abs_self L) hd (abs_nonneg _) (abs_nonneg _))
        _ = |L| := by field_simp
    · have hS : S m x = 0 := by simp only [S]; rw [indicator_of_notMem h]
      rw [hS]; simp
  -- `∫ S_m → 0` by dominated convergence
  have hS0 : Tendsto (fun m => ∫ x, S m x ∂μN n) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ x, (0 : ℝ) ∂μN n := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (hSm m).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hS01 m x).1]; exact (hS01 m x).2)
      (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : c ⬝ᵥ x < t0
    · obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / (t0 - c ⬝ᵥ x))
      filter_upwards [eventually_ge_atTop m0] with m hm
      have hd : 0 < t0 - c ⬝ᵥ x := by linarith
      have h1 : (1 : ℝ) / (t0 - c ⬝ᵥ x) < m + 1 := by
        have := (Nat.cast_le (α := ℝ)).2 hm; linarith
      have h2 : 1 / ((m : ℝ) + 1) < t0 - c ⬝ᵥ x := by
        rw [div_lt_iff₀ hd] at h1
        rw [div_lt_iff₀ (by positivity)]; linarith
      have : c ⬝ᵥ x ∉ Ioo (t0 - 1 / ((m : ℝ) + 1)) t0 := fun h => by linarith [h.1]
      simp only [S]; rw [indicator_of_notMem this]
    · refine Eventually.of_forall fun m => ?_
      have : c ⬝ᵥ x ∉ Ioo (t0 - 1 / ((m : ℝ) + 1)) t0 := fun h => hx h.2
      simp only [S]; rw [indicator_of_notMem this]
  refine squeeze_zero (fun m => mul_nonneg (by positivity)
    (integral_nonneg fun x => mul_nonneg (hS01 m x).1 (abs_nonneg _))) (fun m => ?_)
    (by simpa using hS0.const_mul |L|)
  have hSi : Integrable (S m) (μN n) :=
    (integrable_const (1 : ℝ)).mono (hSm m).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS01 m x).1, norm_one]; exact (hS01 m x).2)
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (by positivity) (mul_nonneg (hS01 m x).1 (abs_nonneg _))) (hSi.const_mul _) (hle m)

/-! ### The half-spaces `xᵢ < xⱼ` -/

/-- The half-space `xᵢ < xⱼ`. -/
def Hij (i j : Fin (n + 1)) : Set (Cfg n) := {x | x i < x j}

lemma measurableSet_Hij (i j : Fin (n + 1)) : MeasurableSet (Hij (n := n) i j) :=
  measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma Hij_eq_HalfL (i j : Fin (n + 1)) :
    Hij (n := n) i j = HalfL (Pi.single i 1 - Pi.single j 1) 0 := by
  ext x
  simp [Hij, HalfL, sub_dotProduct, single_dotProduct]

/-- The cutoff `θ((xⱼ - xᵢ)/δ)`. -/
noncomputable def cutH (i j : Fin (n + 1)) (δ : ℝ) (x : Cfg n) : ℝ :=
  smoothTransition ((x j - x i) / δ)

lemma dk_cutH (i j : Fin (n + 1)) (δ : ℝ) (k : Fin (n + 1)) (x : Cfg n) :
    dk k (cutH i j δ) x = deriv smoothTransition ((x j - x i) / δ) *
      (((Pi.single k (1 : ℝ) : Cfg n) j - (Pi.single k (1 : ℝ) : Cfg n) i) / δ) := by
  have e : cutH (n := n) i j δ = cutL (Pi.single i 1 - Pi.single j 1) 0 δ := by
    funext y
    simp only [cutH, cutL, sub_dotProduct, single_dotProduct, one_mul]
    congr 2; ring
  rw [e, dk_cutL]
  simp only [sub_dotProduct, single_dotProduct, one_mul, Pi.sub_apply]
  congr 2
  · ring
  · simp only [Pi.single_apply, eq_comm (a := k)]; ring

/-- A `C¹` function vanishing on the plane `xᵢ = xⱼ` grows at most linearly away from it. -/
lemma abs_le_of_plane {P : Cfg n → ℝ} (hP : ContDiff ℝ 1 P) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hplane : ∀ x, x i = x j → P x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ CubeC n, x i ≤ x j → |P x| ≤ C * (x j - x i) := by
  obtain ⟨C, hC⟩ := isCompact_cubeC.exists_bound_of_continuousOn
    (hP.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx hle => ?_⟩
  set c := (x i + x j) / 2 with hc
  set y : Cfg n := Function.update (Function.update x i c) j c
  have hyi : y i = c := by simp [y, Function.update_of_ne hij]
  have hyj : y j = c := by simp [y]
  have hy : y ∈ CubeC n := Set.mem_univ_pi.2 fun l => by
    have hxl := Set.mem_univ_pi.1 hx l
    have hxi := Set.mem_univ_pi.1 hx i
    have hxj := Set.mem_univ_pi.1 hx j
    by_cases hlj : l = j
    · subst hlj; rw [hyj]; exact ⟨by linarith [hxi.1, hxl.1, hc], by linarith [hxi.2, hxl.2, hc]⟩
    by_cases hli : l = i
    · subst hli; rw [hyi]; exact ⟨by linarith [hxj.1, hxl.1, hc], by linarith [hxj.2, hxl.2, hc]⟩
    simp only [y, Function.update_of_ne hlj, Function.update_of_ne hli]; exact hxl
  have hPy : P y = 0 := hplane y (by rw [hyi, hyj])
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (C := max C 0)
    (fun z _ => (hP.differentiable one_ne_zero) z)
    (fun z hz => (hC z hz).trans (le_max_left C 0))
    (convex_pi fun _ _ => convex_Icc (0 : ℝ) 1) hy hx
  rw [hPy, sub_zero, Real.norm_eq_abs] at hmv
  refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun l => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hlj : l = j
  · subst hlj; rw [hyj, abs_le]; constructor <;> linarith [hc]
  by_cases hli : l = i
  · subst hli; rw [hyi, abs_le]; constructor <;> linarith [hc]
  simp only [y, Function.update_of_ne hlj, Function.update_of_ne hli, sub_self, abs_zero]
  linarith

/-! ### Functions vanishing linearly on the plane -/

/-- A `C¹` function vanishing on the plane `xᵢ = xⱼ` is `O(|xⱼ - xᵢ|)` on the cube. -/
lemma abs_le_of_plane' {P : Cfg n → ℝ} (hP : ContDiff ℝ 1 P) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hplane : ∀ x, x i = x j → P x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂μN n, |P x| ≤ C * |x j - x i| := by
  obtain ⟨C1, hC1, h1⟩ := abs_le_of_plane hP hij hplane
  obtain ⟨C2, hC2, h2⟩ := abs_le_of_plane hP hij.symm fun x hx => hplane x hx.symm
  refine ⟨max C1 C2, le_max_of_le_left hC1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_cube] with x hx
  rcases le_total (x i) (x j) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (h1 x (cube_subset hx) h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 h))
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    exact (h2 x (cube_subset hx) h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 h))

/-- `logTest η u ε` vanishes linearly on a plane `xᵢ = xⱼ` where `η` vanishes. -/
lemma logTest_le_plane {η u : Cfg n → ℝ} (hη : ContDiff ℝ 1 η) (hu0 : ∀ᵐ x ∂μN n, 0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hplane : ∀ x, x i = x j → η x = 0) :
    ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |logTest η u ε x| ≤ L * |x j - x i| := by
  obtain ⟨C, hC0, hC⟩ := abs_le_of_plane' hη hij hplane
  obtain ⟨B, hB⟩ := ae_bound_cont hη.continuous
  refine ⟨max B 0 / ε * C, by positivity, ?_⟩
  filter_upwards [hB, hC, hu0] with x hx hcx h0
  rw [Real.norm_eq_abs] at hx
  have h2 : η x ^ 2 ≤ max B 0 * (C * |x j - x i|) := by
    rw [sq, ← abs_mul_abs_self]
    exact mul_le_mul (hx.trans (le_max_left _ _)) hcx (abs_nonneg _) (le_max_right _ _)
  calc |logTest η u ε x| ≤ η x ^ 2 / ε := (logTest_bounds hε h0).2.2
    _ ≤ max B 0 * (C * |x j - x i|) / ε := div_le_div_of_nonneg_right h2 hε.le
    _ = max B 0 / ε * C * |x j - x i| := by ring

/-- **Half-space restriction for functions vanishing linearly on the plane.** -/
theorem isWD_half_of_bound {F G : Cfg n → ℝ} {k : Fin (n + 1)} (hF : MemLp F 2 (μN n))
    (hG : IsWD k F G) {i j : Fin (n + 1)} (hij : i ≠ j) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ᵐ x ∂μN n, |F x| ≤ L * |x j - x i|) :
    IsWD k ((Hij i j).indicator F) ((Hij i j).indicator G) := by
  rw [Hij_eq_HalfL]
  refine isWD_iff_isWDT.2 (isWDT_halfL hF (isWD_iff_isWDT.1 hG) _ 0 (slab_of_bound (L := L) _ 0 ?_))
  filter_upwards [hL] with x hx
  rwa [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, sub_zero,
    abs_sub_comm]

/-- **The half-space restriction, `C¹` case.** -/
theorem isWD_half_C1 {P : Cfg n → ℝ} (hP : ContDiff ℝ 1 P)
    (hwall : ∀ x k, (x k = 0 ∨ x k = 1) → P x = 0) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hplane : ∀ x, x i = x j → P x = 0) (k : Fin (n + 1)) :
    IsWD k ((Hij i j).indicator P) ((Hij i j).indicator (dk k P)) := by
  obtain ⟨C, hC0, hC⟩ := abs_le_of_plane' hP hij hplane
  exact isWD_half_of_bound (memLp_cont hP.continuous) (isWD_of_C1 hP hwall k) hij hC0 hC

end DFT.Continuum.Line.GroundState
