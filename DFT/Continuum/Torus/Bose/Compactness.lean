/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Pressure

/-!
# Existence of a minimizing scalar field for Bose depletion

## Main results

* `exists_minimum` minimizes the two-channel pressure plus twice the field
  pairing without fixing either the mass or the additive constant.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

open MeasureTheory

private abbrev Dual := WeakDual ℝ periodicSpace

private def level (β : ℝ) (ρ : periodicSpace) (B : ℝ) : Set Dual :=
  {p | ∀ (F : Finset ℕ) (Γ : ℕ → FormEnsemble 0),
    (∑ n ∈ F, exp (-time β n * (ensembleFreeEnergy free (time β n) (Γ n) +
      p (Γ n).density)) / time β n) + 2 * p ρ ≤ B}

private lemma closed_level (β : ℝ) (ρ : periodicSpace) (B : ℝ) :
    IsClosed (level β ρ B) := by
  unfold level
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun F ↦ isClosed_iInter fun Γ ↦ isClosed_le ?_ continuous_const
  exact (continuous_finsetSum F fun n _ ↦
    (continuous_const.mul (continuous_const.add
      (WeakDual.eval_continuous (Γ n).density))).rexp.div_const _).add
      (continuous_const.mul (WeakDual.eval_continuous ρ))

private lemma level_iff (hb : 0 < β) (ρ : periodicSpace) (B : ℝ)
    (s : RingSpectrum free v) :
    v.toWeakDual ∈ level β ρ B ↔
      (∀ i, 0 < s.E i) ∧ pressure s β + 2 * v ρ ≤ B := by
  have pos (n : ℕ) := (div_pos (s.partition_pos (time_pos hb n)) (time_pos hb n)).le
  constructor
  · intro h
    have le (F : Finset ℕ) :
        ∑ n ∈ F, s.partition (time β n) / time β n ≤ B - 2 * v ρ := by
      apply le_sub_iff_add_le.mpr
      refine le_trans (add_le_add_left ?_ _) (h F fun n ↦ s.gibbs_ensemble (time_pos hb n))
      exact Finset.sum_le_sum fun n _ ↦ (congrArg (· / time β n)
        (trial_eq s (time_pos hb n))).symm.le
    have hs := summable_of_sum_le (f := fun n ↦ s.partition (time β n) / time β n) pos le
    exact ⟨stable_of_sum hb hs, le_sub_iff_add_le.mp (hasSum_le_of_sum_le hs.hasSum le)⟩
  · rintro ⟨he, h⟩ F Γ
    refine le_trans (add_le_add_left ?_ _) h
    refine le_trans (Finset.sum_le_sum fun n _ ↦
      div_le_div_of_nonneg_right (trial_le s (time_pos hb n) (Γ n)) (time_pos hb n).le) ?_
    exact (pressure_sum hb he).summable.sum_le_tsum F (fun i _ ↦ pos i)

lemma trial_pos (he : ∀ i, 0 < s.E i) (x : UnitFermion 0) :
    0 < stateKinetic x + v (stateDensity x) := by
  have h := (heat_sum one_pos he).tendsto_atTop_zero.eventually_lt_const one_pos
  obtain ⟨n, hn⟩ := h.exists
  have ht := time_pos one_pos n
  have le := exp_lt_one_iff.mp ((trial_le s ht (FormEnsemble.pure x)).trans_lt hn)
  have := pos_of_mul_neg_right le (neg_nonpos.mpr ht.le)
  simpa [ensembleFreeEnergy, internalEnergy, free] using this

private lemma mass_pos (ρ : periodicSpace) (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) :
    0 < ringIntegral ρ := by
  obtain ⟨x, hx, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_fnE ρ.val)
  rw [ringIntegral_apply]
  have hi : Integrable (fnE ρ.val) vol01 :=
    (continuousOn_fnE _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h : (fun _ ↦ fnE ρ.val x) ≤ᵐ[vol01] fnE ρ.val := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact low (Ioo_subset_Icc_self ht)
  apply lt_of_lt_of_le _ (integral_mono_ae (integrable_const _) hi h)
  simpa using hp x hx

private lemma dual_smul_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c A : ℝ} (p : StrongDual ℝ X) (h : |c| ≤ A) : ‖c • p‖ ≤ A * ‖p‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg p)

private lemma dual_dist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : StrongDual ℝ X) : dist p 0 = ‖p‖ := dist_zero_right _

private lemma bounded_level (hb : 0 < β) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (B : ℝ) :
    ∃ R : ℝ, ∀ v : RingDual, v.toWeakDual ∈ level β ρ B → ‖v‖ ≤ R := by
  let m := ringIntegral ρ
  have hm : 0 < m := mass_pos ρ hp
  let d := m⁻¹ • ρ
  have hd : ringIntegral d = 1 := by
    rw [show d = m⁻¹ • ρ from rfl, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hm.ne'
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < fnE d.val t := by
    change 0 < fnE (m⁻¹ • ρ.val) t
    rw [fnE_smul' _ _ ht]
    exact mul_pos (inv_pos.mpr hm) (hp t ht)
  obtain ⟨r, hr, K, trials⟩ := local_fermion_trials 0 d pos (by simpa using hd) 1
  let A := |K| + |B| / (2 * m)
  refine ⟨(K + A) / r * (1 + ‖ringIntegral‖ * ‖d‖ / 1) + A * ‖ringIntegral‖, ?_⟩
  intro v hv
  obtain ⟨he, h⟩ := (level_iff hb ρ B (ringSpectrum free v)).mp hv
  have low (x : periodicSpace) (hx : ringIntegral x = 0) (hn : ‖x‖ ≤ r) :
      -K ≤ v d + v x := by
    obtain ⟨u, hu, hk⟩ := trials x hx hn
    have H := trial_pos he u
    rw [hu, map_add] at H
    linarith
  have h0 := low 0 (map_zero _) (by simpa using hr.le)
  rw [map_zero, add_zero] at h0
  have upper : v d ≤ |B| / (2 * m) := by
    have hP : 0 ≤ pressure (ringSpectrum free v) β := tsum_nonneg fun n ↦
      (div_pos ((ringSpectrum free v).partition_pos (time_pos hb n)) (time_pos hb n)).le
    rw [le_div_iff₀ (by positivity), show d = m⁻¹ • ρ from rfl, map_smul, smul_eq_mul,
      show m⁻¹ * v ρ * (2 * m) = 2 * v ρ by field_simp]
    linarith [le_abs_self B]
  have ha : |v d| ≤ A := by
    unfold A
    rw [abs_le]
    constructor <;> linarith [le_abs_self K, abs_nonneg K,
      show 0 ≤ |B| / (2 * m) by positivity]
  let w := v - v d • ringIntegral
  have hw : w d = 0 := by simp [w, hd]
  have bound := dual_norm_le_of_lower_on_ker ringIntegral one_pos hr hd hw
    (A := K + A) (by
      intro x hx hn
      simp only [w, sub_apply, smul_apply, hx,
        smul_zero, sub_zero]
      linarith [low x hx hn, le_abs_self (v d)])
  calc
    ‖v‖ = ‖w + v d • ringIntegral‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le w (v d • ringIntegral)).trans
      (add_le_add bound (dual_smul_norm ringIntegral ha))

/-- The comparison includes every choice of spectral basis. -/
def Minimum (s : RingSpectrum free v) (β : ℝ) (ρ : periodicSpace) : Prop :=
  ∀ (w : RingDual) (u : RingSpectrum free w), (∀ j, 0 < u.E j) →
    pressure s β + 2 * v ρ ≤ pressure u β + 2 * w ρ

theorem exists_minimum (hb : 0 < β) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) :
    ∃ (v : RingDual) (s : RingSpectrum free v), (∀ i, 0 < s.E i) ∧ Minimum s β ρ := by
  let s := ringSpectrum free ringIntegral
  have he (i) : 0 < s.E i := by
    rw [← s.energy, state_mass]
    have hn : 0 ≤ stateKinetic (s.u i) := by unfold stateKinetic spinorKinetic; positivity
    simpa [internalEnergy, free] using (add_pos_of_nonneg_of_pos hn one_pos)
  let F (p : Dual) := pressure (ringSpectrum free p.toStrongDual) β + 2 * p ρ
  let B := F ringIntegral.toWeakDual
  let K := level β ρ B
  have h0 : ringIntegral.toWeakDual ∈ K := (level_iff hb ρ B s).mpr ⟨he, le_rfl⟩
  obtain ⟨R, bound⟩ := bounded_level hb ρ hp B
  have compact : IsCompact K := by
    apply (WeakDual.isCompact_closedBall (0 : RingDual) R).of_isClosed_subset (closed_level ..)
    intro p hp'
    rw [mem_preimage, Metric.mem_closedBall, dual_dist]
    exact bound p.toStrongDual hp'
  have test (p : Dual) (a : ℝ) : p ∈ level β ρ a ↔
      (∀ i, 0 < (ringSpectrum free p.toStrongDual).E i) ∧ F p ≤ a :=
    level_iff hb ρ a _
  have lsc : LowerSemicontinuousOn F K := by
    intro p _ a ha
    have mem : p ∈ (level β ρ a)ᶜ := fun h ↦ ha.not_ge ((test p a).mp h).2
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((closed_level β ρ a).isOpen_compl.mem_nhds mem), self_mem_nhdsWithin] with q hq hK
    exact lt_of_not_ge fun h ↦ hq ((test q a).mpr ⟨((test q B).mp hK).1, h⟩)
  obtain ⟨p, hK, hmin⟩ := lsc.exists_isMinOn ⟨_, h0⟩ compact
  refine ⟨p.toStrongDual, ringSpectrum free p.toStrongDual, ((test p B).mp hK).1, ?_⟩
  intro w u hu
  let a := pressure u β + 2 * w ρ
  have hw := (level_iff hb ρ a u).mpr ⟨hu, le_rfl⟩
  rcases le_total a B with ha | ha
  · have hh := (test w.toWeakDual a).mp hw
    exact (hmin ((test w.toWeakDual B).mpr ⟨hh.1, hh.2.trans ha⟩)).trans hh.2
  · exact ((test p B).mp hK).2.trans ha

end DFT.Continuum.Torus.Bose
