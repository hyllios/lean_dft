/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DualAttainment
import ForMathlib.Analysis.Calculus.Deriv.Sandwich

/-!
# Differentiating a fixed-mass periodic Lieb supremum

## Main results

* `ring_lieb_derivative` identifies the derivative from a unique gauge-fixed dual maximizer
  and locally bounded trial energies.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set Filter Topology MeasureTheory ForMathlib SturmLiouville DFT.Continuum.Line.GroundState

abbrev RingMaximizes (A : RingDual → ℝ) (ρ : periodicSpace) (v : RingDual) :=
  IsGreatest (range fun w : RingDual => A w - w ρ) (A v - v ρ)

def ringLiebSup (A : RingDual → ℝ) (ρ : periodicSpace) : EReal :=
  ⨆ w : RingDual, ((A w - w ρ : ℝ) : EReal)

private lemma lieb_at_max {A : RingDual → ℝ} {ρ : periodicSpace} {v : RingDual}
    (hv : RingMaximizes A ρ v) : ringLiebSup A ρ = ((A v - v ρ : ℝ) : EReal) :=
  le_antisymm (iSup_le fun w => EReal.coe_le_coe_iff.mpr (hv.2 (mem_range_self w)))
    (le_iSup (fun w : RingDual => ((A w - w ρ : ℝ) : EReal)) v)

variable {ι : Type*} (A : RingDual → ℝ) (cost : ι → ℝ) (density : ι → periodicSpace)
  (upper : ∀ w u, A w ≤ cost u + w (density u))

include upper in
private lemma nearby_bound (ρ : periodicSpace)
    (trials : ∃ r > 0, ∃ M : ℝ, ∀ h : periodicSpace, ringIntegral h = 0 → ‖h‖ ≤ r →
      ∃ u, density u = ρ + h ∧ cost u ≤ M) :
    ∃ r > 0, ∃ B : ℝ, ∀ q : periodicSpace, ringIntegral q = ringIntegral ρ → ‖q - ρ‖ ≤ r →
      ∀ w : RingDual, w ringOne = 0 → RingMaximizes A q w → ‖w‖ ≤ B := by
  obtain ⟨r, hr, M, trial⟩ := trials
  let L := A 0
  refine ⟨r / 2, half_pos hr, (M - L) / (r / 2) * (1 + ‖ringIntegral‖ * ‖ringOne‖ / 1),
    fun q hq hdist w h0 hw => ?_⟩
  apply dual_norm_le_of_lower_on_ker ringIntegral one_pos (half_pos hr) ringIntegral_one h0
  intro h hh hn
  have hb : ‖q - ρ + h‖ ≤ r := (norm_add_le _ _).trans (by linarith)
  obtain ⟨u, hρ, hM⟩ := trial (q - ρ + h) (by simp [hq, hh]) hb
  have hval := upper w u
  rw [hρ, show ρ + (q - ρ + h) = q + h by abel, map_add] at hval
  have hlow : L ≤ A w - w q := by
    simpa [L] using hw.2 (mem_range_self (0 : RingDual))
  linarith

private lemma eventually_positive (ρ h : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE (ρ + s • h).val t := by
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_fnE ρ.val)
  let B := ‖evE‖ * ‖h‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (div_pos (hp m hm) (by positivity : 0 < B + 1))] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hs
  intro t ht
  change 0 < fnE (ρ.val + s • h.val) t
  rw [fnE_add_smul _ _ _ ht]
  have hb := mul_le_mul_of_nonneg_left (abs_fnE_le h.val ht) (abs_nonneg s)
  change |s| * |fnE h.val t| ≤ |s| * B at hb
  rw [← abs_mul] at hb
  nlinarith [neg_abs_le (s * fnE h.val t), show fnE ρ.val m ≤ fnE ρ.val t from hmin ht,
    abs_nonneg s]

include upper in
/-- Weak limits of gauge-fixed maximizers on a line are again maximizers at the limiting density. -/
private lemma max_at_limit (lower : ∀ w c, (∀ u, c ≤ cost u + w (density u)) → c ≤ A w) (ρ h : periodicSpace)
    (v : RingDual) (hv : RingMaximizes A ρ v) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (p : ℕ → RingDual) (w : RingDual)
    (hw : ∀ a, Tendsto (fun k => p k a) atTop (𝓝 (w a)))
    (hm : ∀ᶠ k in atTop, RingMaximizes A (ρ + s k • h) (p k)) :
    RingMaximizes A ρ w := by
  have hle : A v - v ρ + w ρ ≤ A w := by
    apply lower
    intro u
    have lhs := (((tendsto_const_nhds (x := A v - v ρ)).sub
      (hs.mul_const (v h))).add (hw ρ)).add (hs.mul (hw h))
    have rhs := (hw (density u)).const_add (cost u)
    simp only [zero_mul, sub_zero, add_zero] at lhs
    apply le_of_tendsto_of_tendsto lhs rhs
    filter_upwards [hm] with k hk
    have H : A v - v (ρ + s k • h) ≤
        A (p k) - p k (ρ + s k • h) := hk.2 (mem_range_self v)
    simp only [map_add, map_smul, smul_eq_mul] at H
    have A := upper (p k) u
    linarith
  refine ⟨mem_range_self w, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact (hv.2 (mem_range_self a)).trans (le_sub_iff_add_le.mpr hle)

include upper in
theorem ring_lieb_derivative (lower : ∀ w c, (∀ u, c ≤ cost u + w (density u)) → c ≤ A w)
    (ρ : periodicSpace) (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t)
    (trials : ∃ r > 0, ∃ M : ℝ, ∀ h : periodicSpace, ringIntegral h = 0 → ‖h‖ ≤ r →
      ∃ u, density u = ρ + h ∧ cost u ≤ M)
    (attain : ∀ q : periodicSpace, (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE q.val t) →
      ringIntegral q = ringIntegral ρ → ∃ w, w ringOne = 0 ∧ RingMaximizes A q w)
    (v : RingDual) (hv0 : v ringOne = 0) (hv : RingMaximizes A ρ v)
    (unique : ∀ w, RingMaximizes A ρ w → w ringOne = 0 → w = v)
    (h : periodicSpace) (hh : ringIntegral h = 0) :
    (∀ᶠ s : ℝ in 𝓝 0, ∃ T : ℝ, ringLiebSup A (ρ + s • h) = (T : EReal)) ∧
      HasDerivAt (fun s : ℝ => (ringLiebSup A (ρ + s • h)).toReal) (-v h) 0 := by
  classical
  obtain ⟨r, hr, B, bound⟩ := nearby_bound A cost density upper ρ trials
  let q (s : ℝ) := ρ + s • h
  have hmass (s : ℝ) : ringIntegral (q s) = ringIntegral ρ := by simp [q, hh]
  let good (s : ℝ) := (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE (q s).val t) ∧ ‖q s - ρ‖ ≤ r
  have near : ∀ᶠ s in 𝓝 0, good s := by
    have hc : Continuous (fun s : ℝ => ‖q s - ρ‖) := by dsimp [q]; fun_prop
    have hb : ∀ᶠ s in 𝓝 (0 : ℝ), ‖q s - ρ‖ < r :=
      hc.continuousAt.eventually_lt (g := fun _ => r) continuousAt_const (by simpa [q] using hr)
    exact (eventually_positive ρ h hp).and (hb.mono fun _ e => e.le)
  have pick (s : ℝ) : ∃ w : RingDual, w ringOne = 0 ∧ ‖w‖ ≤ B ∧ (good s → RingMaximizes A (q s) w) := by
    by_cases H : good s
    · obtain ⟨w, hw, hmax⟩ := attain (q s) H.1 (hmass s)
      exact ⟨w, hw, bound _ (hmass _) H.2 _ hw hmax, fun _ => hmax⟩
    · exact ⟨v, hv0, bound _ rfl (by simpa using hr.le) _ hv0 hv, fun e => (H e).elim⟩
  choose p pg pb pmax using pick
  have strong : Tendsto (fun s => p s h) (𝓝 0) (𝓝 (v h)) := by
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    refine tendsto_of_subseq_tendsto fun s hs => ?_
    let a k := (p (s k)).toWeakDual
    have mem k : a k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : RingDual) B :=
      (dist_zero_right (p (s k))).le.trans (pb _)
    obtain ⟨w, _, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ periodicSpace 0 B mem
    have weak (z : periodicSpace) : Tendsto (fun k => p (s (φ k)) z) atTop (𝓝 (w.toStrongDual z)) :=
      ((WeakDual.eval_continuous z).tendsto w).comp hlim
    have wz : w.toStrongDual ringOne = 0 := tendsto_nhds_unique (weak _)
      (tendsto_const_nhds.congr fun k => (pg _).symm)
    have hseq := hs.comp hφ.tendsto_atTop
    have H := max_at_limit A cost density upper lower ρ h v hv _ hseq _ w.toStrongDual weak
      ((hseq.eventually near).mono fun k e => pmax _ e)
    have equal := unique _ H wz
    refine ⟨φ, ?_⟩
    simpa only [equal] using weak h
  refine ⟨near.mono (fun s e => ⟨_, lieb_at_max (pmax s e)⟩),
    hasDerivAt_of_sandwich (b := fun s => -(p s h)) (strong.neg.mono_left nhdsWithin_le_nhds) ?_⟩
  filter_upwards [near] with s e
  simp only [zero_smul, add_zero]
  rw [lieb_at_max (pmax s e), lieb_at_max hv, EReal.toReal_coe, EReal.toReal_coe]
  have lo : A v - v (q s) ≤ _ := (pmax s e).2 (mem_range_self v)
  have hi : A (p s) - p s ρ ≤ _ := hv.2 (mem_range_self (p s))
  simp only [q, map_add, map_smul, smul_eq_mul] at lo hi ⊢
  constructor <;> linarith

end DFT.Continuum.Torus.GroundState
