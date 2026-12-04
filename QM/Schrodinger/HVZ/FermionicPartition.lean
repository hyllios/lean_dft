/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Exchange

/-!
# An IMS partition distinguishing one escaping electron

## Main results

* `escapeCut_sum_sq` is a partition of unity with one compact interior term and one exterior
  term per electron. Each exterior term is invariant under relabelling the remaining electrons.
-/

open QuantumMechanics QM.Schrodinger.Kato Function Filter Topology MeasureTheory
open scoped ContDiff

namespace QM.Schrodinger.HVZ

variable {N : ℕ}

private noncomputable def rawCut (L : ℝ) : Option (Fin N) → Space (N * 3) → ℝ
  | none => partJ L ∅
  | some i => profB ∘ radSq L i

private theorem rawCut_temp (L : ℝ) (i : Option (Fin N)) : (rawCut L i).HasTemperateGrowth := by
  cases i with
  | none => exact hasTemperateGrowth_partJ L ∅
  | some i => exact hasTemperateGrowth_profB.comp (hasTemperateGrowth_radSq L i)

private theorem abs_rawCut_le (L : ℝ) (i : Option (Fin N)) (x : Space (N * 3)) :
    |rawCut L i x| ≤ 1 := by
  cases i with
  | none => exact (abs_of_nonneg (partJ_empty_nonneg L x)).symm ▸ partJ_empty_le_one L x
  | some i => exact abs_profB_le_one _

private noncomputable def den (L : ℝ) (x : Space (N * 3)) := ∑ i : Option (Fin N), rawCut L i x ^ 2

private theorem den_bounds (L : ℝ) (x : Space (N * 3)) : 1 ≤ den L x ∧ den L x ≤ N + 1 := by
  classical
  constructor
  · have key (s : Finset (Fin N)) :
        1 ≤ (∏ i ∈ s, profA (radSq L i x) ^ 2) + ∑ i ∈ s, profB (radSq L i x) ^ 2 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hprod : ∏ j ∈ s, profA (radSq L j x) ^ 2 ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
            pow_le_one₀ (profA_nonneg _) (profA_le_one _)
        have he := profA_sq_add_profB_sq (radSq L i x)
        have ha : profA (radSq L i x) ^ 2 = 1 - profB (radSq L i x) ^ 2 := by linarith
        rw [ha]
        nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (sq_nonneg (profB (radSq L i x)))]
    simpa [den, Fintype.sum_option, rawCut, partJ, partFactor, Finset.prod_pow] using key Finset.univ
  · calc
      _ ≤ ∑ _ : Option (Fin N), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_rawCut_le L i x)
      _ = _ := by simp

private theorem den_temp (L : ℝ) : (den (N := N) L).HasTemperateGrowth := by
  have he : den (N := N) L = ∑ i : Option (Fin N), rawCut L i * rawCut L i := by
    funext x
    simp [den, Finset.sum_apply, sq]
  rw [he]
  exact Finset.sum_induction _ (fun f : Space (N * 3) → ℝ ↦ f.HasTemperateGrowth)
    (fun _ _ ↦ HasTemperateGrowth.add) (HasTemperateGrowth.const 0) fun i _ ↦
      (rawCut_temp L i).mul (rawCut_temp L i)

/-- A smooth compactly supported extension of the reciprocal square root on the range
of the squared partition norm. -/
private theorem exists_scale_profile (N : ℕ) :
    ∃ g : ℝ → ℝ, g.HasTemperateGrowth ∧ (∀ t ∈ Set.Icc (1 : ℝ) (N + 1), g t = (√t)⁻¹) := by
  let c : ℝ := N + 1
  let b : ContDiffBump c := ⟨N + 1 / 4, N + 1 / 2, by positivity, by linarith⟩
  let g (t : ℝ) := b t * (√t)⁻¹
  have hc : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hdiff : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun t ↦ by
    by_cases ht : t = 0
    · subst t
      apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      change y < 1 / 4 at hy
      have hn : (0 : ℝ) ≤ N := by positivity
      have hb : b y = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by dsimp [c]; linarith)]
        dsimp [b, c]; linarith)
      simp [g, hb]
    · by_cases hp : 0 < t
      · exact b.contDiff.contDiffAt.mul ((Real.contDiffAt_sqrt ht).inv (Real.sqrt_ne_zero'.mpr hp))
      · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds (lt_of_le_of_ne (le_of_not_gt hp) ht)] with y hy
        simp [g, Real.sqrt_eq_zero_of_nonpos hy.le]
  refine ⟨g, hc.hasTemperateGrowth hdiff, fun t ht ↦ ?_⟩
  have hb : b t = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    dsimp [b, c]; linarith [ht.1])
  simp [g, hb]

/-- Normalize the compact interior cutoff and the individual far-electron cutoffs. -/
noncomputable def escapeCut (L : ℝ) (i : Option (Fin N)) (x : Space (N * 3)) : ℝ :=
  rawCut L i x * (√(den L x))⁻¹

theorem escapeCut_temp (L : ℝ) (i : Option (Fin N)) : (escapeCut L i).HasTemperateGrowth := by
  obtain ⟨g, hg, he⟩ := exists_scale_profile N
  have h : escapeCut L i = rawCut L i * (g ∘ den L) := by
    funext x
    exact congrArg (rawCut L i x * ·) (he _ (den_bounds L x)).symm
  exact h ▸ (rawCut_temp L i).mul (hg.comp (den_temp L))

theorem escapeCut_sum_sq (L : ℝ) (x : Space (N * 3)) :
    ∑ i : Option (Fin N), escapeCut L i x ^ 2 = 1 := by
  simp only [escapeCut, mul_pow, ← Finset.sum_mul, inv_pow]
  change den L x * (√(den L x) ^ 2)⁻¹ = 1
  have hp := lt_of_lt_of_le zero_lt_one (den_bounds L x).1
  rw [Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']

theorem escapeCut_interior (L : ℝ) (hL : 0 < L) :
    HasCompactSupport (escapeCut (N := N) L none) ∧
      ∀ x : Space (N * 3), 0 ≤ escapeCut (N := N) L none x ∧ escapeCut L none x ≤ 1 := by
  refine ⟨(hasCompactSupport_partJ_empty hL).mul_right, fun x ↦ ?_⟩
  have hd : 1 ≤ √(den L x) := by
    simpa using Real.sqrt_le_sqrt (den_bounds L x).1
  change 0 ≤ partJ L ∅ x * (√(den L x))⁻¹ ∧ _ ≤ 1
  refine ⟨mul_nonneg (partJ_empty_nonneg _ _) (by positivity), ?_⟩
  exact (mul_le_mul (partJ_empty_le_one _ _) (inv_le_one_of_one_le₀ hd) (by positivity)
    zero_le_one).trans_eq (one_mul _)

theorem far_of_escapeCut_ne_zero {L : ℝ} (hL : 0 < L) {i : Fin N}
    {x : Space (N * 3)} (hx : escapeCut L (some i) x ≠ 0) : L < ‖pos i x‖ := by
  have h1 : 1 < radSq L i x := by
    by_contra! h
    exact hx (by simp [escapeCut, rawCut, profB_of_le_one h])
  rw [radSq, inv_pow, inv_mul_eq_div, one_lt_div (by positivity)] at h1
  exact (sq_lt_sq₀ hL.le (norm_nonneg _)).mp h1

private theorem den_electronPerm (L : ℝ) (p : Equiv.Perm (Fin N)) (x : Space (N * 3)) :
    partJ (N := N) L ∅ (electronPerm p x) = partJ (N := N) L ∅ x ∧
      den (N := N) L (electronPerm p x) = den (N := N) L x := by
  have hr (j : Fin N) : radSq L j (electronPerm p x) = radSq L (p j) x := by
    unfold radSq
    rw [pos_electronPerm]
  have hj : partJ (N := N) L ∅ (electronPerm p x) = partJ (N := N) L ∅ x := by
    simp only [partJ, partFactor, Finset.notMem_empty, ite_false, hr]
    exact Equiv.prod_comp p (fun j : Fin N ↦ profA (radSq L j x))
  have hd : den (N := N) L (electronPerm p x) = den (N := N) L x := by
    simp only [den, Fintype.sum_option, rawCut, hj, Function.comp_apply, hr]
    exact congrArg (partJ (N := N) L ∅ x ^ 2 + ·)
      (Equiv.sum_comp p (fun j : Fin N ↦ profB (radSq L j x) ^ 2))
  exact ⟨hj, hd⟩

/-- All labels enter the interior cutoff symmetrically. -/
theorem escapeCut_none_electronPerm (L : ℝ) (p : Equiv.Perm (Fin N)) (x : Space (N * 3)) :
    escapeCut (N := N) L none (electronPerm p x) = escapeCut (N := N) L none x := by
  obtain ⟨hj, hd⟩ := den_electronPerm L p x
  simp only [escapeCut, rawCut, hj, hd]

/-- Relabelling the particles permutes the far-electron cutoffs. -/
theorem escapeCut_electronPerm (L : ℝ) (i : Fin N) (p : Equiv.Perm (Fin N))
    (x : Space (N * 3)) :
    escapeCut L (some i) (electronPerm p x) = escapeCut L (some (p i)) x := by
  simp only [escapeCut, (den_electronPerm L p x).2, rawCut, Function.comp_apply,
    radSq, pos_electronPerm]

/-- On the support of the interior term every electron has radius at most twice the cutoff scale. -/
theorem near_of_escapeCut_none_ne_zero {L : ℝ} (hL : 0 < L) {x : Space (N * 3)}
    (hx : escapeCut (N := N) L none x ≠ 0) (j : Fin N) : ‖pos j x‖ ≤ 2 * L := by
  by_contra! h
  have hr : 2 ≤ radSq L j x := by
    rw [radSq, inv_pow, le_inv_mul_iff₀ (by positivity)]
    nlinarith [sq_lt_sq₀ (by positivity : 0 ≤ 2 * L) (norm_nonneg (pos j x)) |>.mpr h, sq_nonneg L]
  have hz : partJ L ∅ x = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
    (by simp [partFactor, profA_of_two_le hr])
  exact hx (by simp [escapeCut, rawCut, hz])

private theorem rawCut_derivative_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ i : Option (Fin N), ∀ x : Space (N * 3),
      ‖fderiv ℝ (rawCut L i) x‖ ≤ C / L := by
  obtain ⟨A, hA, ha⟩ := exists_bound_fderiv_partJ (N := N)
  obtain ⟨B, hB, hb⟩ := exists_bound_deriv_prof
  refine ⟨max A (4 * B), hA.trans (le_max_left _ _), fun {L} hL i x ↦ ?_⟩
  cases i with
  | none => exact (ha hL ∅ x).trans (div_le_div_of_nonneg_right (le_max_left _ _) hL.le)
  | some i =>
    obtain ⟨hd, hle⟩ := norm_fderiv_comp_radSq_le hL (Or.inr rfl) hB (fun t ↦ (hb t).2) i x
    exact hd.fderiv ▸ hle.trans (div_le_div_of_nonneg_right (le_max_right _ _) hL.le)

/-- The gradients of all normalized cutoffs decay inversely with the localization radius. -/
theorem escapeCut_derivative_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ i : Option (Fin N), ∀ x : Space (N * 3),
      ‖fderiv ℝ (escapeCut L i) x‖ ≤ C / L := by
  obtain ⟨A, hA, ha⟩ := rawCut_derivative_bound N
  obtain ⟨g, hg, he⟩ := exists_scale_profile N
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := N + 1)).exists_bound_of_continuousOn
    (hg.1.continuous_fderiv (by simp)).continuousOn
  let D := (N + 1 : ℝ) * (2 * A)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max B 0 * D + A, by positivity, fun {L} hL i x ↦ ?_⟩
  have hraw j : DifferentiableAt ℝ (rawCut (N := N) L j) x :=
    (rawCut_temp L j).1.differentiable (by simp) x
  have hdr j : ‖fderiv ℝ (fun y ↦ rawCut L j y * rawCut L j y) x‖ ≤ 2 * A / L := by
    rw [fderiv_fun_mul (hraw j) (hraw j)]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul (abs_rawCut_le L j x) (ha hL j x) (norm_nonneg _) zero_le_one
    linarith [show 2 * A / L = 2 * (A / L) by ring]
  have hden : ‖fderiv ℝ (den L) x‖ ≤ D / L := by
    unfold den
    simp only [sq]
    rw [fderiv_fun_sum (A := fun j y ↦ rawCut L j y * rawCut L j y)
      (fun j _ ↦ (hraw j).fun_mul (hraw j))]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : Option (Fin N), 2 * A / L := Finset.sum_le_sum fun j _ ↦ hdr j
      _ = D / L := by simp [D]; ring
  have hden' := (den_temp (N := N) L).1.differentiable (by simp)
  have hg' := hg.1.differentiable (by simp)
  have hid : escapeCut L i = rawCut L i * (g ∘ den L) := by
    funext y
    exact congrArg (rawCut L i y * ·) (he _ (den_bounds L y)).symm
  have hgrad : ‖fderiv ℝ (g ∘ den L) x‖ ≤ max B 0 * (D / L) := by
    rw [fderiv_comp _ (hg' _) (hden' _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      ((hb _ (den_bounds L x)).trans (le_max_left _ _)) hden (norm_nonneg _) (le_max_right _ _))
  have hscale : ‖(g ∘ den L) x‖ ≤ 1 := by
    rw [Function.comp_apply, he _ (den_bounds L x), norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (den_bounds L x).1)
  rw [hid, fderiv_mul (hraw i) ((hg'.comp hden') x)]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  have hfirst := mul_le_mul (abs_rawCut_le L i x) hgrad (norm_nonneg _) zero_le_one
  have hsecond := mul_le_mul hscale (ha hL i x) (norm_nonneg _) zero_le_one
  change |rawCut L i x| * _ + _ ≤ _
  linarith [show (max B 0 * D + A) / L = max B 0 * (D / L) + A / L by ring]

end QM.Schrodinger.HVZ
