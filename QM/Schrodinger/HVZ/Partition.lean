/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Lower

/-!
# The geometric partition of unity and the variational HVZ lower bound (H3)

Stage H3 of `docs/proposals/hvz-ground-state-2026-12.md`. For each electron `j`, smooth
`a_j, b_j` with `a_j² + b_j² = 1` separate `|x_j| ≤ R₀` (`a_j = 1`) from `|x_j| ≥ √2 R₀`
(`a_j = 0`). Expanding `1 = Π_j (a_j² + b_j²)` gives a partition `Σ_S J_S² = 1` over subsets `S`
of electrons with `J_S = Π_{j ∈ S} b_j Π_{j ∉ S} a_j`. `J_∅` has compact support, and on the
support of `J_S`, `S ≠ ∅`, some electron is farther than `R₀` from the origin. All `J_S` have
temperate growth and gradients `O(1/R₀)`. With the IMS formula and `form_ge_split` this gives the
variational HVZ lower bound
`q(ψ) ≥ q(J_∅ ψ) + E_n ∫ (1 - J_∅²) |ψ|² - ε ‖ψ‖²` (`hvz_lower_bound`).

## Main results

* `partJ`, `sum_partJ_sq`, `hasTemperateGrowth_partJ`.
* `hvz_lower_bound`.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap Filter Topology Set Real

/-! ### One-dimensional profiles -/

lemma hasCompactSupport_fderiv_smoothTransition :
    HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
  rcases not_and_or.mp hx with h | h
  · have hloc : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hloc.fderiv_eq]; simp
  · have hloc : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [hloc.fderiv_eq]; simp

lemma hasTemperateGrowth_smoothTransition : Real.smoothTransition.HasTemperateGrowth := by
  refine Function.HasTemperateGrowth.of_fderiv (k := 0) (C := 1)
    (hasCompactSupport_fderiv_smoothTransition.hasTemperateGrowth ?_)
    (Real.smoothTransition.contDiff (n := 1)).differentiable_one fun x => ?_
  · exact (Real.smoothTransition.contDiff (n := ⊤)).fderiv_right (by simp)
  · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
    simpa using Real.smoothTransition.le_one x

/-- The angle `θ(t) = (π/2) s(t - 1)`, `0` for `t ≤ 1` and `π/2` for `t ≥ 2`. -/
noncomputable def angle (t : ℝ) : ℝ := (π / 2) * Real.smoothTransition (t - 1)

/-- The inner profile `cos θ`. -/
noncomputable def profA (t : ℝ) : ℝ := Real.cos (angle t)

/-- The outer profile `sin θ`. -/
noncomputable def profB (t : ℝ) : ℝ := Real.sin (angle t)

lemma hasTemperateGrowth_angle : angle.HasTemperateGrowth := by
  have h : angle = (fun t : ℝ => π / 2) * (Real.smoothTransition ∘ fun t => t - 1) := by
    funext t; rfl
  rw [h]
  exact (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_smoothTransition.comp
    (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const 1)))

lemma hasTemperateGrowth_profA : profA.HasTemperateGrowth :=
  Real.hasTemperateGrowth_cos.comp hasTemperateGrowth_angle

lemma hasTemperateGrowth_profB : profB.HasTemperateGrowth :=
  Real.hasTemperateGrowth_sin.comp hasTemperateGrowth_angle

lemma profA_sq_add_profB_sq (t : ℝ) : profA t ^ 2 + profB t ^ 2 = 1 := by
  rw [profA, profB, add_comm]; exact Real.sin_sq_add_cos_sq _

lemma angle_mem (t : ℝ) : angle t ∈ Icc 0 (π / 2) := by
  have h0 := Real.smoothTransition.nonneg (t - 1)
  have h1 := Real.smoothTransition.le_one (t - 1)
  constructor <;> simp only [angle] <;> nlinarith [Real.pi_pos]

lemma profA_nonneg (t : ℝ) : 0 ≤ profA t :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [(angle_mem t).1, Real.pi_pos], (angle_mem t).2⟩

lemma profA_le_one (t : ℝ) : profA t ≤ 1 := Real.cos_le_one _

lemma abs_profB_le_one (t : ℝ) : |profB t| ≤ 1 := Real.abs_sin_le_one _

lemma abs_profA_le_one (t : ℝ) : |profA t| ≤ 1 := Real.abs_cos_le_one _

lemma profA_of_two_le {t : ℝ} (ht : 2 ≤ t) : profA t = 0 := by
  rw [profA, angle, Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.cos_pi_div_two]

lemma profB_of_le_one {t : ℝ} (ht : t ≤ 1) : profB t = 0 := by
  rw [profB, angle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero]

/-- The derivatives of the profiles vanish outside `[1, 2]` and are bounded. -/
lemma deriv_prof_eq_zero {p : ℝ → ℝ} (hp : p = profA ∨ p = profB) {t : ℝ} (ht : t ∉ Icc 1 2) :
    deriv p t = 0 := by
  have hθ : angle =ᶠ[𝓝 t] fun _ => angle t := by
    rcases not_and_or.mp ht with h | h
    · filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
      have hy' : y < 1 := hy
      simp only [angle, Real.smoothTransition.zero_of_nonpos (by linarith : y - 1 ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
    · filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
      have hy' : 2 < y := hy
      simp only [angle, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - 1),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)]
  rcases hp with rfl | rfl
  · have : profA =ᶠ[𝓝 t] fun _ => profA t := hθ.mono fun y hy => by simp [profA, hy]
    rw [this.deriv_eq]; simp
  · have : profB =ᶠ[𝓝 t] fun _ => profB t := hθ.mono fun y hy => by simp [profB, hy]
    rw [this.deriv_eq]; simp

lemma exists_bound_deriv_prof : ∃ D, 0 ≤ D ∧ ∀ t, |deriv profA t| ≤ D ∧ |deriv profB t| ≤ D := by
  have hA : Continuous (deriv profA) := hasTemperateGrowth_profA.1.continuous_deriv (by simp)
  have hB : Continuous (deriv profB) := hasTemperateGrowth_profB.1.continuous_deriv (by simp)
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hA.continuousOn
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hB.continuousOn
  refine ⟨max (max a b) 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · exact ⟨((ha t ht).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((hb t ht).trans (le_max_right _ _)).trans (le_max_left _ _)⟩
  · rw [deriv_prof_eq_zero (Or.inl rfl) ht, deriv_prof_eq_zero (Or.inr rfl) ht]
    simp

/-! ### The partition on configuration space -/

variable {N : ℕ}

/-- `|x_j|² / R₀²`. -/
noncomputable def radSq (R₀ : ℝ) (j : Fin N) (x : Space (N * 3)) : ℝ := R₀⁻¹ ^ 2 * ‖pos j x‖ ^ 2

/-- The factor of electron `j` in `J_S`: `b_j` if `j ∈ S`, else `a_j`. -/
noncomputable def partFactor (R₀ : ℝ) (S : Finset (Fin N)) (j : Fin N) (x : Space (N * 3)) : ℝ :=
  if j ∈ S then profB (radSq R₀ j x) else profA (radSq R₀ j x)

/-- **The partition** `J_S = Π_{j ∈ S} b_j Π_{j ∉ S} a_j`. -/
noncomputable def partJ (R₀ : ℝ) (S : Finset (Fin N)) (x : Space (N * 3)) : ℝ :=
  ∏ j, partFactor R₀ S j x

lemma hasTemperateGrowth_radSq (R₀ : ℝ) (j : Fin N) : (radSq R₀ j).HasTemperateGrowth := by
  have h : radSq R₀ j = (fun _ => R₀⁻¹ ^ 2) * ((fun v : R3 => ‖v‖ ^ 2) ∘ posCLM j) := by
    funext x; rfl
  rw [h]
  exact (Function.HasTemperateGrowth.const _).mul
    ((Function.hasTemperateGrowth_norm_sq R3).comp (posCLM j).hasTemperateGrowth)

lemma hasTemperateGrowth_partFactor (R₀ : ℝ) (S : Finset (Fin N)) (j : Fin N) :
    (partFactor R₀ S j).HasTemperateGrowth := by
  by_cases hj : j ∈ S
  · have : partFactor R₀ S j = profB ∘ radSq R₀ j := by funext x; simp [partFactor, hj]
    rw [this]; exact hasTemperateGrowth_profB.comp (hasTemperateGrowth_radSq R₀ j)
  · have : partFactor R₀ S j = profA ∘ radSq R₀ j := by funext x; simp [partFactor, hj]
    rw [this]; exact hasTemperateGrowth_profA.comp (hasTemperateGrowth_radSq R₀ j)

lemma hasTemperateGrowth_partJ (R₀ : ℝ) (S : Finset (Fin N)) :
    (partJ R₀ S).HasTemperateGrowth := by
  have h : partJ R₀ S = ∏ j, partFactor R₀ S j := by
    funext x; simp [partJ, Finset.prod_apply]
  rw [h]
  exact Finset.prod_induction _ (fun F : Space (N * 3) → ℝ => F.HasTemperateGrowth)
    (fun _ _ ha hb => ha.mul hb)
    (Function.HasTemperateGrowth.const (E := Space (N * 3)) (1 : ℝ))
    fun j _ => hasTemperateGrowth_partFactor R₀ S j

/-- **The partition of unity**: `Σ_S J_S² = 1`. -/
lemma sum_partJ_sq (R₀ : ℝ) (x : Space (N * 3)) : ∑ S, partJ R₀ S x ^ 2 = 1 := by
  have hS : ∀ S : Finset (Fin N), partJ R₀ S x ^ 2 =
      (∏ j ∈ S, profB (radSq R₀ j x) ^ 2) * ∏ j ∈ Finset.univ \ S, profA (radSq R₀ j x) ^ 2 := by
    intro S
    rw [partJ, ← Finset.prod_pow]
    simp only [partFactor, ite_pow]
    rw [Finset.prod_ite]
    congr 2
    · ext j; simp
    · ext j; simp
  simp_rw [hS]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  simp [add_comm, profA_sq_add_profB_sq]

lemma partJ_empty_nonneg (R₀ : ℝ) (x : Space (N * 3)) : 0 ≤ partJ R₀ ∅ x :=
  Finset.prod_nonneg fun j _ => by simp [partFactor, profA_nonneg]

lemma partJ_empty_le_one (R₀ : ℝ) (x : Space (N * 3)) : partJ R₀ ∅ x ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => by simp [partFactor, profA_nonneg])
    fun j _ => by simp [partFactor, profA_le_one]

lemma hasCompactSupport_partJ_empty {R₀ : ℝ} (hR₀ : 0 < R₀) :
    HasCompactSupport (partJ (N := N) R₀ ∅) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : Space (N * 3)) (2 * (N + 1) * R₀)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  -- some electron is far
  obtain ⟨j, hj⟩ : ∃ j, 2 * R₀ ^ 2 ≤ ‖pos j x‖ ^ 2 := by
    by_contra! h
    have hsum := norm_sq_eq_sum_pos x
    have : ‖x‖ ^ 2 ≤ N * (2 * R₀ ^ 2) := by
      rw [hsum]
      calc ∑ j, ‖pos j x‖ ^ 2 ≤ ∑ _j : Fin N, 2 * R₀ ^ 2 :=
            Finset.sum_le_sum fun j _ => (h j).le
        _ = N * (2 * R₀ ^ 2) := by simp
    have hr : 0 ≤ 2 * ((N : ℝ) + 1) * R₀ := by positivity
    have h2 : (2 * ((N : ℝ) + 1) * R₀) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx hr two_ne_zero
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [sq_nonneg R₀]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [partFactor, Finset.notMem_empty, ite_false]
  refine profA_of_two_le ?_
  rw [radSq, inv_pow, le_inv_mul_iff₀ (by positivity)]
  linarith

lemma far_of_partJ_ne_zero {R₀ : ℝ} (hR₀ : 0 < R₀) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    {x : Space (N * 3)} (hx : partJ R₀ S x ≠ 0) : R₀ < ‖pos i x‖ := by
  have hfac : partFactor R₀ S i x ≠ 0 := fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  simp only [partFactor, hi, ite_true] at hfac
  have h1 : 1 < radSq R₀ i x := by
    by_contra! h; exact hfac (profB_of_le_one h)
  rw [radSq, inv_pow, inv_mul_eq_div, one_lt_div (by positivity)] at h1
  exact (sq_lt_sq₀ hR₀.le (norm_nonneg _)).mp h1

/-! ### Gradient bounds -/

lemma norm_posCLM_le (j : Fin N) : ‖posCLM (N := N) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, posCLM_apply]
  have h := norm_sq_eq_sum_pos x
  have : ‖pos j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (f := fun k => ‖pos k x‖ ^ 2) (fun k _ => by positivity)
      (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

lemma hasFDerivAt_radSq (R₀ : ℝ) (j : Fin N) (x : Space (N * 3)) :
    HasFDerivAt (radSq R₀ j) (R₀⁻¹ ^ 2 • (2 • (innerSL ℝ (pos j x)).comp (posCLM j))) x := by
  have h := ((posCLM (N := N) j).hasFDerivAt (x := x)).norm_sq
  exact h.const_mul (R₀⁻¹ ^ 2)

lemma norm_fderiv_comp_radSq_le {R₀ : ℝ} (hR₀ : 0 < R₀) {p : ℝ → ℝ} (hp : p = profA ∨ p = profB)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ t, |deriv p t| ≤ D) (j : Fin N) (x : Space (N * 3)) :
    HasFDerivAt (fun y => p (radSq R₀ j y))
      (deriv p (radSq R₀ j x) • (R₀⁻¹ ^ 2 • (2 • (innerSL ℝ (pos j x)).comp (posCLM j)))) x ∧
    ‖deriv p (radSq R₀ j x) • (R₀⁻¹ ^ 2 • (2 • (innerSL ℝ (pos j x)).comp (posCLM j)))‖ ≤
      4 * D / R₀ := by
  have hpd : Differentiable ℝ p := by
    rcases hp with rfl | rfl
    · exact hasTemperateGrowth_profA.1.differentiable (by simp)
    · exact hasTemperateGrowth_profB.1.differentiable (by simp)
  refine ⟨(hpd _).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_radSq R₀ j x), ?_⟩
  by_cases hs : radSq R₀ j x ∈ Icc (1 : ℝ) 2
  · have hpos : ‖pos j x‖ ≤ 2 * R₀ := by
      have h2 := hs.2
      rw [radSq, inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
      nlinarith [norm_nonneg (pos j x), sq_nonneg (‖pos j x‖ - 2 * R₀)]
    have hA : ‖(innerSL ℝ (pos j x)).comp (posCLM (N := N) j)‖ ≤ ‖pos j x‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      calc ‖pos j x‖ * ‖posCLM (N := N) j‖ ≤ ‖pos j x‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_posCLM_le j) (norm_nonneg _)
        _ = _ := mul_one _
    rw [two_smul ℕ, ← two_smul ℝ, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hR₀, Real.norm_two]
    calc |deriv p (radSq R₀ j x)| * (R₀⁻¹ ^ 2 * (2 * ‖(innerSL ℝ (pos j x)).comp (posCLM j)‖))
        ≤ D * (R₀⁻¹ ^ 2 * (2 * (2 * R₀))) := by
          gcongr
          · exact hD _
          · exact hA.trans hpos
      _ = 4 * D / R₀ := by field_simp; ring
  · rw [deriv_prof_eq_zero hp hs, zero_smul, norm_zero]
    positivity

lemma exists_bound_fderiv_partJ : ∃ C, 0 ≤ C ∧ ∀ {R₀ : ℝ}, 0 < R₀ → ∀ (S : Finset (Fin N))
    (x : Space (N * 3)), ‖fderiv ℝ (partJ R₀ S) x‖ ≤ C / R₀ := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_prof
  refine ⟨N * (4 * D), by positivity, fun {R₀} hR₀ S x => ?_⟩
  have hf : ∀ j ∈ (Finset.univ : Finset (Fin N)), ∃ F' : Space (N * 3) →L[ℝ] ℝ,
      HasFDerivAt (partFactor R₀ S j) F' x ∧ ‖F'‖ ≤ 4 * D / R₀ := by
    intro j _
    by_cases hj : j ∈ S
    · have hfun : partFactor R₀ S j = fun y => profB (radSq R₀ j y) := by
        funext y; simp [partFactor, hj]
      obtain ⟨h1, h2⟩ := norm_fderiv_comp_radSq_le hR₀ (Or.inr rfl) hD0
        (fun t => (hD t).2) j x
      exact ⟨_, hfun ▸ h1, h2⟩
    · have hfun : partFactor R₀ S j = fun y => profA (radSq R₀ j y) := by
        funext y; simp [partFactor, hj]
      obtain ⟨h1, h2⟩ := norm_fderiv_comp_radSq_le hR₀ (Or.inl rfl) hD0
        (fun t => (hD t).1) j x
      exact ⟨_, hfun ▸ h1, h2⟩
  choose F' hF' hF'le using hf
  classical
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun j => partFactor R₀ S j)
    (g' := fun j => F' j (Finset.mem_univ j)) (x := x) fun j hj => hF' j hj
  have hJ : (fun y => ∏ j ∈ Finset.univ, partFactor R₀ S j y) = partJ R₀ S := rfl
  rw [hJ] at hprod
  rw [hprod.fderiv]
  have habs : ∀ j, |partFactor R₀ S j x| ≤ 1 := fun j => by
    by_cases hj : j ∈ S
    · simp [partFactor, hj, abs_profB_le_one]
    · simp [partFactor, hj, abs_profA_le_one]
  calc ‖∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, partFactor R₀ S j x) •
        F' i (Finset.mem_univ i)‖
      ≤ ∑ i ∈ Finset.univ, ‖(∏ j ∈ Finset.univ.erase i, partFactor R₀ S j x) •
        F' i (Finset.mem_univ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)), 4 * D / R₀ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        have h1 : ∏ j ∈ Finset.univ.erase i, |partFactor R₀ S j x| ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => habs j
        calc (∏ j ∈ Finset.univ.erase i, |partFactor R₀ S j x|) * ‖F' i (Finset.mem_univ i)‖
            ≤ 1 * (4 * D / R₀) := mul_le_mul h1 (hF'le i _) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = N * (4 * D) / R₀ := by simp; ring

/-! ### The variational HVZ lower bound -/

lemma norm_cutMul_sq {d : ℕ} {J : Space d → ℝ} (hJ : J.HasTemperateGrowth) (f : 𝓢(Space d, ℂ))
    (x : Space d) : ‖cutMul J f x‖ ^ 2 = J x ^ 2 * ‖f x‖ ^ 2 := by
  rw [cutMul_apply' hJ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- A pointwise gradient bound controls the integrated IMS error of any finite family. -/
lemma imsError_le_of_fderiv {ι : Type*} [Fintype ι] {d : ℕ} (J : ι → Space d → ℝ)
    {B : ℝ} (hB : ∀ i x, ‖fderiv ℝ (J i) x‖ ≤ B) (f : 𝓢(Space d, ℂ)) :
    imsError J f ≤ (1 / 2) * (d : ℝ) * (Fintype.card ι : ℝ) * B ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  unfold imsError
  have hb : ∀ b : Fin d, ∫ x, (∑ S, (fderiv ℝ (J S) x (Space.basis b)) ^ 2) *
      ‖f x‖ ^ 2 ≤ ∫ x, ((Fintype.card ι : ℝ) * B ^ 2) * ‖f x‖ ^ 2 := by
    intro b
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      ((integrable_norm_sq_schwartz f).const_mul _) (Eventually.of_forall fun x => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∑ S, (fderiv ℝ (J S) x (Space.basis b)) ^ 2 ≤ ∑ _S : ι,
          B ^ 2 := by
          refine Finset.sum_le_sum fun S _ => ?_
          have h1 : |fderiv ℝ (J S) x (Space.basis b)| ≤ B := by
            refine ((fderiv ℝ (J S) x).le_opNorm _).trans ?_
            rw [Space.basis.orthonormal.1 b, mul_one]
            exact hB S x
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by simp
  calc (1 / 2) * ∑ b : Fin d, ∫ x, (∑ S, (fderiv ℝ (J S) x (Space.basis b)) ^ 2) *
        ‖f x‖ ^ 2
      ≤ (1 / 2) * ∑ _b : Fin d, ∫ x, ((Fintype.card ι : ℝ) * B ^ 2)
        * ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hb b) (by norm_num)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          integral_const_mul]
        ring

/-- The IMS error of the partition is `O(1/R₀²)`. -/
lemma imsError_partJ_le {C : ℝ} (hC : ∀ {R₀ : ℝ}, 0 < R₀ → ∀ (S : Finset (Fin N))
    (x : Space (N * 3)), ‖fderiv ℝ (partJ R₀ S) x‖ ≤ C / R₀) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (f : 𝓢(Space (N * 3), ℂ)) :
    imsError (partJ R₀) f ≤ (1 / 2) * ((N * 3 : ℕ) : ℝ) * (Fintype.card (Finset (Fin N)) : ℝ) *
      (C / R₀) ^ 2 * ∫ x, ‖f x‖ ^ 2 :=
  imsError_le_of_fderiv _ (hC hR₀) f

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- On the far region the attraction of electron `i` is at least `-Σ|Z_k|/t`. -/
lemma nucOf_ge {n : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin (n + 1)) {x : Space ((n + 1) * 3)}
    (hx : (∑ k, ‖R k‖) + t < ‖pos i x‖) : -((∑ k, |Z k|) / t) ≤ nucOf R Z i x := by
  rw [nucOf, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hRk : ‖R k‖ ≤ ∑ k, ‖R k‖ :=
    Finset.single_le_sum (f := fun k => ‖R k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hd : t ≤ ‖pos i x - R k‖ := by
    have := norm_sub_norm_le (pos i x) (R k)
    linarith
  have hdpos : 0 < ‖pos i x - R k‖ := ht.trans_le hd
  rw [neg_div, neg_le_neg_iff]
  calc Z k / ‖pos i x - R k‖ ≤ |Z k| / ‖pos i x - R k‖ :=
        div_le_div_of_nonneg_right (le_abs_self _) hdpos.le
    _ ≤ |Z k| / t := div_le_div_of_nonneg_left (abs_nonneg _) ht hd

/-- The attraction costs at most an inverse radius on the exterior mass,
while the IMS cost on the total mass is quadratic in the inverse radius. -/
theorem exterior_form_estimate (n : ℕ) {ι : Type*} [Fintype ι]
    (o : ι) (J : ℝ → ι → Space ((n + 1) * 3) → ℝ) (E : ℝ)
    (P : 𝓢(Space ((n + 1) * 3), ℂ) → Prop)
    (hJt : ∀ L a, (J L a).HasTemperateGrowth)
    (hJsum : ∀ L x, ∑ a, J L a x ^ 2 = 1)
    {C : ℝ} (hC : ∀ {L}, 0 < L → ∀ a x, ‖fderiv ℝ (J L a) x‖ ≤ C / L)
    (hout : ∀ L > 0, ∀ a ≠ o, ∃ i : Fin (n + 1),
      (∀ x, J L a x ≠ 0 → L < ‖pos i x‖) ∧ ∀ ψ, P ψ →
      E * (∫ x, ‖cutMul (J L a) ψ x‖ ^ 2) +
        ∫ x, nucOf R Z i x * ‖cutMul (J L a) ψ x‖ ^ 2 ≤
        kinForm (cutMul (J L a) ψ) + potForm (molecule (n + 1) R Z).potential (cutMul (J L a) ψ))
    {t : ℝ} (ht : 0 < t) (ψ : 𝓢(Space ((n + 1) * 3), ℂ)) (hψ : P ψ) :
    let L := (∑ k, ‖R k‖) + t
    let J₀ := J L o
    let G := (1 / 2) * (((n + 1) * 3 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * C ^ 2
    kinForm (cutMul J₀ ψ) + potForm (molecule (n + 1) R Z).potential (cutMul J₀ ψ) +
        (E - (∑ k, |Z k|) / t) * (∫ x, (1 - J₀ x ^ 2) * ‖ψ x‖ ^ 2) -
        G / L ^ 2 * (∫ x, ‖ψ x‖ ^ 2) ≤ kinForm ψ + potForm (molecule (n + 1) R Z).potential ψ := by
  classical
  set A := ∑ k, |Z k|
  set G := (1 / 2) * (((n + 1) * 3 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * C ^ 2
  set R₀ := (∑ k, ‖R k‖) + t
  have hRm : 0 ≤ ∑ k, ‖R k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR₀ : 0 < R₀ := by linarith
  have hQ := molecule_potential R Z (n + 1)
  set Q := molecule (n + 1) R Z
  set qf : 𝓢(Space ((n + 1) * 3), ℂ) → ℝ := fun g => kinForm g + potForm Q.potential g
  have hims := Q.ims_formula _ hQ (J R₀) (hJt R₀) (hJsum R₀) ψ
  have herr := imsError_le_of_fderiv _ (hC hR₀) ψ
  -- the far pieces
  have hfar : ∀ S ∈ (Finset.univ : Finset ι).erase o,
      (E - A / t) * ∫ x, J R₀ S x ^ 2 * ‖ψ x‖ ^ 2 ≤
        qf (cutMul (J R₀ S) ψ) := by
    intro S hS
    obtain ⟨i, hi, hform⟩ := hout R₀ hR₀ S (Finset.ne_of_mem_erase hS)
    have hsplit := hform ψ hψ
    simp_rw [norm_cutMul_sq (hJt R₀ S)] at hsplit
    have hnuc : -(A / t) * ∫ x, J R₀ S x ^ 2 * ‖ψ x‖ ^ 2 ≤
        ∫ x, nucOf R Z i x * (J R₀ S x ^ 2 * ‖ψ x‖ ^ 2) := by
      rw [← integral_const_mul]
      refine integral_mono (((integrable_norm_sq_schwartz (cutMul (J R₀ S) ψ)).congr
        (Eventually.of_forall fun x => norm_cutMul_sq (hJt R₀ S) ψ x)
        ).const_mul _) ?_ fun x => ?_
      · refine (integrable_nucOf_mul R Z i (cutMul (J R₀ S) ψ)).congr
          (Eventually.of_forall fun x => ?_)
        simp only [norm_cutMul_sq (hJt R₀ S)]
      · by_cases hx : J R₀ S x = 0
        · simp [hx]
        · have hfar := hi x hx
          exact mul_le_mul_of_nonneg_right (nucOf_ge R Z ht i hfar) (by positivity)
    have : E * (∫ x, J R₀ S x ^ 2 * ‖ψ x‖ ^ 2) - A / t *
        ∫ x, J R₀ S x ^ 2 * ‖ψ x‖ ^ 2 ≤ qf (cutMul (J R₀ S) ψ) := by
      simp only [qf]; linarith
    linarith
  have hsum_far : ∑ S ∈ (Finset.univ : Finset ι).erase o,
      ∫ x, J R₀ S x ^ 2 * ‖ψ x‖ ^ 2 = ∫ x, (1 - J R₀ o x ^ 2) * ‖ψ x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun S _ => ((integrable_norm_sq_schwartz
      (cutMul (J R₀ S) ψ)).congr (Eventually.of_forall fun x =>
        norm_cutMul_sq (hJt R₀ S) ψ x))]
    congr 1
    funext x
    rw [← Finset.sum_mul]
    congr 1
    have h := hJsum R₀ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)] at h
    linarith
  have hfar_sum := Finset.sum_le_sum hfar
  rw [← Finset.mul_sum, hsum_far] at hfar_sum
  have hsplit_sum : ∑ S, qf (cutMul (J R₀ S) ψ) = qf (cutMul (J R₀ o) ψ) +
      ∑ S ∈ (Finset.univ : Finset ι).erase o, qf (cutMul (J R₀ S) ψ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ o)).symm
  have hims' : ∑ S, qf (cutMul (J R₀ S) ψ) = qf ψ + imsError (J R₀) ψ := hims
  have herr' : imsError (J R₀) ψ ≤ G / R₀ ^ 2 * ∫ x, ‖ψ x‖ ^ 2 := by
    refine herr.trans (le_of_eq ?_)
    simp only [G]
    field_simp
  change qf (cutMul (J R₀ o) ψ) + _ - _ ≤ qf ψ
  linarith

/-- IMS localization from a finite partition whose exterior terms each admit an ion energy bound.
The predicate on trial functions allows the residual symmetry to enter only in the exterior bound. -/
theorem hvz_lower_bound_of_partition (n : ℕ) {ι : Type*} [Fintype ι]
    (o : ι) (J : ℝ → ι → Space ((n + 1) * 3) → ℝ) (E : ℝ)
    (P : 𝓢(Space ((n + 1) * 3), ℂ) → Prop)
    (hJt : ∀ L a, (J L a).HasTemperateGrowth)
    (hJsum : ∀ L x, ∑ a, J L a x ^ 2 = 1)
    (hinner : ∀ L > 0, HasCompactSupport (J L o) ∧ ∀ x, 0 ≤ J L o x ∧ J L o x ≤ 1)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ {L}, 0 < L → ∀ a x, ‖fderiv ℝ (J L a) x‖ ≤ C / L)
    (hout : ∀ L > 0, ∀ a ≠ o, ∃ i : Fin (n + 1),
      (∀ x, J L a x ≠ 0 → L < ‖pos i x‖) ∧ ∀ ψ, P ψ →
      E * (∫ x, ‖cutMul (J L a) ψ x‖ ^ 2) +
        ∫ x, nucOf R Z i x * ‖cutMul (J L a) ψ x‖ ^ 2 ≤
        kinForm (cutMul (J L a) ψ) + potForm (molecule (n + 1) R Z).potential (cutMul (J L a) ψ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : Space ((n + 1) * 3) → ℝ, J₀.HasTemperateGrowth ∧ HasCompactSupport J₀ ∧
      (∀ x, 0 ≤ J₀ x ∧ J₀ x ≤ 1) ∧ ∀ ψ : 𝓢(Space ((n + 1) * 3), ℂ), P ψ →
        kinForm (cutMul J₀ ψ) + potForm (molecule (n + 1) R Z).potential (cutMul J₀ ψ) +
            E * (∫ x, (1 - J₀ x ^ 2) * ‖ψ x‖ ^ 2) - ε * ∫ x, ‖ψ x‖ ^ 2 ≤
          kinForm ψ + potForm (molecule (n + 1) R Z).potential ψ := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  set A := ∑ k, |Z k|
  set G := (1 / 2) * (((n + 1) * 3 : ℕ) : ℝ) * (Fintype.card ι : ℝ) * C ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hG : 0 ≤ G := by positivity
  set t := (A + G + 1) / ε + 1
  have ht1 : 1 ≤ t := by have : 0 ≤ (A + G + 1) / ε := by positivity
                         linarith
  have ht : 0 < t := by linarith
  set R₀ := (∑ k, ‖R k‖) + t
  have hRm : 0 ≤ ∑ k, ‖R k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR₀ : 0 < R₀ := by linarith
  have hsmall : A / t + G / R₀ ^ 2 ≤ ε := by
    have h1 : G / R₀ ^ 2 ≤ G / t := by
      apply div_le_div_of_nonneg_left hG ht
      nlinarith
    have h2 : (A + G) / t ≤ ε := by
      rw [div_le_iff₀ ht]
      have : (A + G + 1) / ε * ε = A + G + 1 := div_mul_cancel₀ _ hε.ne'
      nlinarith
    calc A / t + G / R₀ ^ 2 ≤ A / t + G / t := by linarith
      _ = (A + G) / t := by ring
      _ ≤ ε := h2
  refine ⟨J R₀ o, hJt R₀ o, (hinner _ hR₀).1, (hinner _ hR₀).2, fun ψ hψ => ?_⟩
  have hbound := exterior_form_estimate R Z n o J E P hJt hJsum hC hout ht ψ hψ
  change kinForm (cutMul (J R₀ o) ψ) + potForm _ (cutMul (J R₀ o) ψ) +
    (E - A / t) * (∫ x, (1 - J R₀ o x ^ 2) * ‖ψ x‖ ^ 2) -
    G / R₀ ^ 2 * (∫ x, ‖ψ x‖ ^ 2) ≤ _ at hbound
  have hJ1 : ∫ x, (1 - J R₀ o x ^ 2) * ‖ψ x‖ ^ 2 ≤ ∫ x, ‖ψ x‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
      (integrable_norm_sq_schwartz ψ) (Eventually.of_forall fun x => ?_)
    · have h1 := ((hinner _ hR₀).2 x).2
      have h0 := ((hinner _ hR₀).2 x).1
      have : 0 ≤ 1 - J R₀ o x ^ 2 := by nlinarith
      positivity
    · have h0 := ((hinner _ hR₀).2 x).1
      have : (1 - J R₀ o x ^ 2) ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (by positivity) this
  have hAt : 0 ≤ A / t := div_nonneg hA ht.le
  have hI0 : 0 ≤ ∫ x, ‖ψ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hfinal : (A / t + G / R₀ ^ 2) * ∫ x, ‖ψ x‖ ^ 2 ≤ ε * ∫ x, ‖ψ x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hsmall hI0
  have hJ1' : A / t * ∫ x, (1 - J R₀ o x ^ 2) * ‖ψ x‖ ^ 2 ≤ A / t * ∫ x, ‖ψ x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hJ1 hAt
  nlinarith

/-- **The variational HVZ lower bound** (H3, modified form approved by Miguel 2026-12-01). For
`n + 1` electrons and every `ε > 0` there is a smooth `J₀` with compact support, `0 ≤ J₀ ≤ 1`, such
that for every Schwartz `ψ`,
`q(ψ) ≥ q(J₀ ψ) + E_n ∫ (1 - J₀²) |ψ|² - ε ‖ψ‖²`. -/
theorem hvz_lower_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : Space ((n + 1) * 3) → ℝ, J₀.HasTemperateGrowth ∧ HasCompactSupport J₀ ∧
      (∀ x, 0 ≤ J₀ x ∧ J₀ x ≤ 1) ∧ ∀ ψ : 𝓢(Space ((n + 1) * 3), ℂ),
        kinForm (cutMul J₀ ψ) + potForm (molecule (n + 1) R Z).potential (cutMul J₀ ψ) +
            molEnergy n R Z * (∫ x, (1 - J₀ x ^ 2) * ‖ψ x‖ ^ 2) - ε * ∫ x, ‖ψ x‖ ^ 2 ≤
          kinForm ψ + potForm (molecule (n + 1) R Z).potential ψ := by
  obtain ⟨J, hJt, hJc, hJ01, hloc⟩ := hvz_lower_bound_of_partition R Z n ∅ partJ
    (molEnergy n R Z) (fun _ ↦ True) hasTemperateGrowth_partJ sum_partJ_sq
    (fun L hL ↦ ⟨hasCompactSupport_partJ_empty hL,
      fun x ↦ ⟨partJ_empty_nonneg L x, partJ_empty_le_one L x⟩⟩) exists_bound_fderiv_partJ
    (fun _ hL S hS ↦ by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact ⟨i, fun _ ↦ far_of_partJ_ne_zero hL hi, fun ψ _ ↦ form_ge_split R Z i _⟩) hε
  exact ⟨J, hJt, hJc, hJ01, fun ψ ↦ hloc ψ trivial⟩

end QM.Schrodinger.HVZ
