/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.OrbitalSpectrum
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Absence of nodes for a lowest periodic orbital

## Main results

* `periodic_ground_orbital_no_zero` excludes every node of a nonzero real minimizer.
  The competitors √(1 + u²) have squared density 1 + u². Their kinetic deficit is
  exactly the kinetic energy of arsinh(u), even for rough distributional potentials.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville DFT.Continuum.Line.GroundState

private def radius (t : ℝ) := Real.sqrt (1 + t ^ 2)

private lemma radius_pos (t : ℝ) : 0 < radius t := Real.sqrt_pos.mpr (by positivity)
private lemma radius_sq (t : ℝ) : radius t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

private lemma radius_deriv (t : ℝ) : HasDerivAt radius (t / radius t) t := by
  convert (((hasDerivAt_id t).pow 2).const_add 1).sqrt (by dsimp; positivity) using 1
  · rfl
  · simp [radius, div_eq_mul_inv]
    ring

private lemma circle_slopes (t : ℝ) : (t / radius t) ^ 2 + (radius t)⁻¹ ^ 2 = 1 := by
  field_simp [(radius_pos t).ne']
  nlinarith [radius_sq t]

private lemma regular_comp {F d u : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (d t) t)
    (hd : ∀ t, d t ^ 2 ≤ 1) (hu : H1N u) : H1N (F ∘ u) := by
  have lip : LipschitzWith 1 F := lipschitzWith_of_nnNorm_deriv_le
    (fun t => (hF t).differentiableAt) (fun t => by
      change ‖deriv F t‖ ≤ (1 : ℝ)
      rw [(hF t).deriv, Real.norm_eq_abs]
      nlinarith [sq_abs (d t), abs_nonneg (d t), hd t])
  refine ⟨lip.comp_absolutelyContinuousOnInterval hu.1, hu.int_dsq.mono'
    ((measurable_deriv _).pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards [ae_real_deriv hu] with t ht
  rw [((hF _).comp t ht).deriv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hd _)

private lemma regular_pair {u : ℝ → ℝ} (hu : H1N u) :
    H1N (radius ∘ u) ∧ H1N (Real.arsinh ∘ u) ∧
      kinM (radius ∘ u) + kinM (Real.arsinh ∘ u) = kinM u := by
  have hr := regular_comp radius_deriv
    (fun t => by linarith [circle_slopes t, sq_nonneg (radius t)⁻¹]) hu
  have ha := regular_comp Real.hasDerivAt_arsinh
    (fun t => by change (radius t)⁻¹ ^ 2 ≤ 1
                 linarith [circle_slopes t, sq_nonneg (t / radius t)]) hu
  refine ⟨hr, ha, ?_⟩
  rw [kinM, kinM, kinM, ← integral_add hr.int_dsq ha.int_dsq]
  apply integral_congr_ae
  filter_upwards [ae_real_deriv hu] with t ht
  simp only [((radius_deriv _).comp t ht).deriv,
    ((Real.hasDerivAt_arsinh _).comp t ht).deriv, mul_pow]
  change _ + (radius (u t))⁻¹ ^ 2 * _ = _
  rw [← add_mul, circle_slopes, one_mul]

private lemma node_bound {D : RingDual}
    (hmin : ∀ z : periodicSpace, 0 ≤ ‖z.val.snd‖ ^ 2 + D (periodicProduct z z))
    (y : periodicSpace) (hy : ‖y.val.snd‖ ^ 2 + D (periodicProduct y y) = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hz : fnE y.val x = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |fnE y.val t| ≤ Real.sinh (Real.sqrt (D ringOne)) := by
  let f := fnE y.val
  obtain ⟨hr, ha, hkin⟩ := regular_pair (h1N_fnE y.val)
  let r := periodicRep hr (congrArg radius ((periodic_iff _).1 y.prop))
  have he : periodicProduct r r = ringOne + periodicProduct y y := by
    apply Subtype.ext
    apply eq_of_fnE
    intro s hs
    rw [Submodule.coe_add, fnE_add _ _ hs, show fnE ringOne.val s = 1 from periodicRep_eval _ _ hs]
    change fnE (dE2 r.val r.val) s = 1 + fnE (dE2 y.val y.val) s
    rw [fnE_dE2 _ _ hs, fnE_dE2 _ _ hs, show fnE r.val s = radius (f s) from periodicRep_eval _ _ hs]
    simpa only [← sq] using radius_sq (f s)
  have h := hmin r
  rw [he, map_add] at h
  have hkr : ‖r.val.snd‖ ^ 2 = kinM (radius ∘ f) := norm_dN_sq hr
  rw [hkr] at h
  rw [kinM_fnE] at hkin
  have bound : ‖dN ha‖ ≤ Real.sqrt (D ringOne) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_dN_sq]
    linarith
  have osc := abs_prim_sub_le_sqrt (dN ha) ht hx
  have dist : Real.sqrt |t - x| ≤ 1 := by
    apply (Real.sqrt_le_one).mpr
    exact abs_le.mpr ⟨by linarith [ht.1, hx.2], by linarith [ht.2, hx.1]⟩
  have step : |Real.arsinh (fnE y.val t)| ≤ Real.sqrt (D ringOne) := by
    have e : (Real.arsinh ∘ f) t - (Real.arsinh ∘ f) x = prim (dN ha) t - prim (dN ha) x := by
      rw [eq_toE ha ht, eq_toE ha hx, add_sub_add_left_eq_sub]
      rfl
    simp only [Function.comp_apply, f, hz, Real.arsinh_zero, sub_zero] at e
    rw [e]
    exact osc.trans ((mul_le_of_le_one_left (norm_nonneg _) dist).trans bound)
  simpa only [← Real.abs_sinh, Real.sinh_arsinh] using Real.sinh_le_sinh.mpr step

/-- A nonzero real periodic minimizer of a nonnegative shifted Schrödinger form has
no zeros, including at the seam of the ring. -/
theorem periodic_ground_orbital_no_zero (D : RingDual)
    (hmin : ∀ z : periodicSpace, 0 ≤ ‖z.val.snd‖ ^ 2 + D (periodicProduct z z))
    (u : periodicSpace) (hu : ‖u.val.snd‖ ^ 2 + D (periodicProduct u u) = 0) (hn : u ≠ 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : fnE u.val x ≠ 0 := by
  intro hz
  apply hn
  apply Subtype.ext
  apply eq_of_fnE
  intro t ht
  simp only [Submodule.coe_zero, fnE_zero_fn]
  by_contra ht0
  let K := Real.sinh (Real.sqrt (D ringOne))
  let s := (|K| + 1) / fnE u.val t
  have scale : periodicProduct (s • u) (s • u) = (s ^ 2) • periodicProduct u u := by
    apply Subtype.ext
    change dE2 (s • u.val) (s • u.val) = (s ^ 2) • dE2 u.val u.val
    rw [dE2_smul_left, dE2_smul_right, smul_smul, sq]
  have eg : ‖(s • u).val.snd‖ ^ 2 + D (periodicProduct (s • u) (s • u)) = 0 := by
    rw [scale, map_smul]
    change ‖s • u.val.snd‖ ^ 2 + s ^ 2 * _ = 0
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add, hu, mul_zero]
  have h := node_bound hmin (s • u) eg hx (by
    change fnE (s • u.val) x = 0
    rw [fnE_smul' _ _ hx, hz, mul_zero]) ht
  change |fnE (s • u.val) t| ≤ K at h
  rw [fnE_smul' _ _ ht, show s * fnE u.val t = |K| + 1 from div_mul_cancel₀ _ ht0,
    abs_of_pos (by positivity)] at h
  linarith [le_abs_self K]

/-- Orient any normalized real lowest orbital positively by a constant sign. -/
theorem positive_smul_of_ground_orbital (v : RingDual) (E : ℝ) (u : periodicSpace)
    (hn : ‖JE u.val‖ = 1)
    (low : ∀ z : periodicSpace, E * ‖JE z.val‖ ^ 2 ≤ ‖z.val.snd‖ ^ 2 + v (periodicProduct z z))
    (he : ∀ z : periodicSpace, inner ℝ u.val.snd z.val.snd + v (periodicProduct u z) =
      E * inner ℝ (JE u.val) (JE z.val)) :
    ∃ c : ℝ, |c| = 1 ∧ PositiveProfile (fnE (c • u).val) := by
  let D := v - E • ringIntegral
  have shift (z : periodicSpace) : D (periodicProduct z z) =
      v (periodicProduct z z) - E * ‖JE z.val‖ ^ 2 := by
    change _ - E * ringIntegral _ = _
    rw [ringIntegral_apply, norm_JE_sq]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      simpa only [periodicProduct, sq] using fnE_dE2 z.val z.val (Ioo_subset_Icc_self ht)
  have he₀ := he u
  simp only [real_inner_self_eq_norm_sq] at he₀
  have hn₀ : u ≠ 0 := by
    rintro h
    simp [h] at hn
  have nz {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : fnE u.val x ≠ 0 :=
    periodic_ground_orbital_no_zero D (fun z => by rw [shift]; linarith [low z]) u
      (by rw [shift]; linarith) hn₀ hx
  have h0 := nz (left_mem_Icc.mpr zero_le_one)
  let c : ℝ := if 0 < fnE u.val 0 then 1 else -1
  have hc : |c| = 1 := by dsimp [c]; split <;> norm_num
  have hpos : 0 < c * fnE u.val 0 := by
    dsimp [c]; split <;> rename_i h
    · simpa using h
    · simp [lt_of_le_of_ne (le_of_not_gt h) h0]
  let p := c • u
  have ev {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : fnE p.val x = c * fnE u.val x :=
    fnE_smul' _ _ hx
  have pos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < fnE p.val x := by
    by_contra! h
    obtain ⟨t, ht, hzero⟩ := isPreconnected_Icc.intermediate_value hx
      (left_mem_Icc.mpr zero_le_one) (continuousOn_fnE p.val)
      (show 0 ∈ Icc (fnE p.val x) (fnE p.val 0) from ⟨h, (ev (left_mem_Icc.mpr zero_le_one)) ▸ hpos.le⟩)
    rw [ev ht] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · simp [h] at hc
    · exact nz ht h
  obtain ⟨x, hx, hleast⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE p.val)
  exact ⟨c, hc, h1N_fnE _, (periodic_iff _).1 p.prop, _, pos x hx, fun _ ht => hleast ht⟩

/-- The real periodic one-body ground energy is attained at a strictly positive
normalized orbital for every real distributional potential. -/
theorem exists_positive_periodic_ground_orbital (v : RingDual) :
    ∃ (E : ℝ) (p : periodicSpace), PositiveProfile (fnE p.val) ∧ ‖JE p.val‖ = 1 ∧
      (∀ z : periodicSpace, E * ‖JE z.val‖ ^ 2 ≤ ‖z.val.snd‖ ^ 2 + v (periodicProduct z z)) ∧
      ∀ z : periodicSpace, inner ℝ p.val.snd z.val.snd + v (periodicProduct p z) =
        E * inner ℝ (JE p.val) (JE z.val) := by
  obtain ⟨φ, lam, b, _, _, hJ, hq, hb⟩ := exists_periodic_orbitals v
  let u := φ 0
  let E := lam 0
  have hn : ‖JE u.val‖ = 1 := (congrArg norm (hJ 0)).trans (b.orthonormal.1 0)
  have he (z : periodicSpace) : inner ℝ u.val.snd z.val.snd + v (periodicProduct u z) =
      E * inner ℝ (JE u.val) (JE z.val) := by simpa only [u, E, hJ] using hq 0 z
  have low (z : periodicSpace) : E * ‖JE z.val‖ ^ 2 ≤ ‖z.val.snd‖ ^ 2 +
      v (periodicProduct z z) := by simpa [E] using hb 0 z
  obtain ⟨c, hc, hp⟩ := positive_smul_of_ground_orbital v E u hn low he
  let p := c • u
  refine ⟨E, p, hp, ?_, low, fun z => ?_⟩
  · change ‖JE (c • u.val)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, hc, hn, mul_one]
  · have prod : periodicProduct p z = c • periodicProduct u z := Subtype.ext (dE2_smul_left _ _ _)
    change inner ℝ (c • u.val.snd) z.val.snd + v (periodicProduct p z) =
      E * inner ℝ (JE (c • u.val)) (JE z.val)
    rw [prod, map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, smul_eq_mul,
      ← mul_add, he]
    ring

end DFT.Continuum.Torus.GroundState
