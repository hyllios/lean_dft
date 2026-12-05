/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.PositiveDensity
import DFT.Continuum.Torus.GroundState.Ensemble

/-!
# Ensemble representability for spinless particles on the ring

## Main results

* `spinless_ensemble_characterization` characterizes representable densities
  by strict positivity at fixed mass and fixes the mean-zero gauge.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory ForMathlib UnitAddTorus SturmLiouville Filter
open DFT.Continuum.Line.GroundState QM.ManyBody.Torus.Ring

variable {n : ℕ}

private def freeRing (n : ℕ) : RingInteraction n 0 where
  form := 0
  hermitian := ⟨fun x y => by simp⟩
  nonnegative := by simp
  bound := ⟨0, 0, le_rfl, zero_lt_one, le_rfl, by simp⟩

local instance : Unique (Fin (n + 1) → Fin (0 + 1)) where
  default := 0
  uniq s := funext fun i => Fin.eq_zero (s i)

private def toSingle (u : SpinlessState n) : UnitFermion n 0 := by
  refine ⟨⟨fun _ => u.wave, fun _ => u.regular, fun s σ => Lp.ext ?_⟩, ?_⟩
  · filter_upwards [Lp.coeFn_compMeasurePreserving u.wave (perm_preserving σ), u.exchange σ,
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) u.wave] with x hl he hr
    exact hl.trans (he.trans hr.symm)
  · simp [u.norm_one]

private def ofSingle (z : UnitFermion n 0) : SpinlessState n where
  wave := z.val.val 0
  regular := z.val.prop.1 0
  norm_one := by
    have H := z.prop
    rw [Fintype.sum_unique] at H
    change ‖z.val.val 0‖ ^ 2 = 1 at H
    nlinarith [norm_nonneg (z.val.val 0)]
  exchange σ := by
    have he := z.val.prop.2 0 σ
    have eq := (Lp.ext_iff.mp he)
    exact (Lp.coeFn_compMeasurePreserving (z.val.val 0) (perm_preserving σ)).symm.trans
      (eq.trans (Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (z.val.val 0)))

private lemma single_onto (z : UnitFermion n 0) : toSingle (ofSingle z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext s
  exact congrArg z.val.val (Subsingleton.elim 0 s)

private lemma single_density (u : SpinlessState n) : stateDensity (toSingle u) = u.density := by
  apply Subtype.ext
  apply JE_injective
  apply Lp.ext
  refine (JE_ae _).trans ((totalDensityRep_ae _ _).trans ?_)
  refine EventuallyEq.trans ?_ (((totalDensityRep_ae _ _).symm).trans (JE_ae _).symm)
  exact ae_of_all _ fun t => by
    simp only [totalDensity, Fintype.sum_prod_type, Fintype.sum_unique]
    rfl

private lemma single_kinetic (u : SpinlessState n) :
    internalEnergy (freeRing n) (toSingle u) =
      spinorKinetic (fun _ : Unit => u.wave) (fun _ => u.regular) := by
  simp only [internalEnergy, freeRing, LinearMap.zero_apply, Complex.zero_re, add_zero,
    stateKinetic, spinorKinetic, Fintype.sum_unique]
  rfl

private lemma single_energy (u : SpinlessState n) (v : RingDual) :
    internalEnergy (freeRing n) (toSingle u) + v (stateDensity (toSingle u)) = u.energy v := by
  rw [single_kinetic, single_density]; rfl

private lemma single_ground (n : ℕ) (v : RingDual) :
    ringGroundEnergy (freeRing n) v = spinlessGroundEnergy n v := by
  change sInf (range _) = sInf (range _)
  congr 1
  ext a
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨ofSingle z, by change (ofSingle z).energy v = _; rw [← single_energy, single_onto]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨toSingle u, single_energy u v⟩

/-- A finite ensemble with exact periodic Sobolev density, allowing degenerate ground states. -/
def SpinlessRep (n : ℕ) (ρ : periodicSpace) (v : RingDual) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (u : Fin m → SpinlessState n),
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, (u i).energy v = spinlessGroundEnergy n v) ∧ ∑ i, p i • (u i).density = ρ

/-- Attainment of the spinless Lieb dual objective in the mean-zero gauge. -/
theorem spinless_lieb_maximum (n : ℕ) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧ IsGreatest
      (range fun w : RingDual => spinlessGroundEnergy n w - w ρ)
      (spinlessGroundEnergy n v - v ρ) := by
  simpa only [single_ground] using ring_lieb_maximum (freeRing n) ρ hp hm

theorem spinless_rep_of_maximum (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ))
    (v : RingDual) (hv : IsGreatest (range fun w : RingDual => spinlessGroundEnergy n w - w ρ)
      (spinlessGroundEnergy n v - v ρ)) : SpinlessRep n ρ v := by
  obtain ⟨m, _, p, z, hpos, h1, hz, hρ⟩ := ring_ground_ensemble_realization (freeRing n) ρ hp hm v
    (by simpa only [single_ground] using hv)
  refine ⟨m, p, ofSingle ∘ z, hpos, h1, fun i => ?_, ?_⟩
  · rw [Function.comp_apply, ← single_energy, single_onto, hz, single_ground]
  · change ∑ i, p i • (ofSingle (z i)).density = ρ
    simp_rw [← single_density, single_onto]
    exact hρ

theorem SpinlessRep.unique {ρ : periodicSpace} {v w : RingDual} (hv : SpinlessRep n ρ v)
    (hw : SpinlessRep n ρ w) (hv0 : v ringOne = 0) (hw0 : w ringOne = 0) : v = w := by
  obtain ⟨_, p, u, hp, hp1, hu, he⟩ := hv
  obtain ⟨_, q, z, hq, hq1, hz, hf⟩ := hw
  apply spinless_ks_mean_zero_unique _ hv0 hw0
  apply spinless_ks_potential_unique v w u z p q hp hq hp1 hq1 hu hz
  simpa only [map_sum, map_smul] using congrArg densityEmbedding (he.trans hf.symm)

lemma SpinlessRep.positive {ρ : periodicSpace} {v : RingDual} (hv : SpinlessRep n ρ v) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t := by
  obtain ⟨_, p, u, hp, h1, hg, rfl⟩ := hv
  obtain ⟨c, hc, h⟩ := spinless_ensemble_density_positive v u p hp h1 hg
  exact fun t ht => hc.trans_le (h t ht)

theorem spinless_ensemble_characterization (n : ℕ) (ρ : periodicSpace)
    (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) ↔
      ∃! v : RingDual, v ringOne = 0 ∧ SpinlessRep n ρ v := by
  constructor
  · intro hp
    obtain ⟨v, h0, hv⟩ := spinless_lieb_maximum n ρ hp hm
    have H := spinless_rep_of_maximum ρ hp hm v hv
    exact ⟨v, ⟨h0, H⟩, fun w hw => hw.2.unique H hw.1 h0⟩
  · rintro ⟨_, ⟨_, hrep⟩, _⟩
    exact hrep.positive

/-- Unrestricted potentials give the same characterization. -/
theorem spinless_representable_iff {ρ : periodicSpace} (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    (∃ v : RingDual, SpinlessRep n ρ v) ↔ ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t := by
  constructor
  · rintro ⟨_, hv⟩
    exact hv.positive
  · intro hp
    obtain ⟨v, hv, _⟩ := (spinless_ensemble_characterization n ρ hm).mp hp
    exact ⟨v, hv.2⟩

/-- Uniformly bounded trial kinetic energy on a fixed-mass neighborhood of a positive density. -/
theorem spinless_local_trials (n : ℕ) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ r > 0, ∃ M : ℝ, ∀ h : periodicSpace, ringIntegral h = 0 → ‖h‖ ≤ r →
      ∃ u : SpinlessState n, u.density = ρ + h ∧ u.energy 0 ≤ M := by
  obtain ⟨r, hr, M, trial⟩ := local_fermion_trials n ρ hp hm 0
  refine ⟨r, hr, M, fun h hh hb => ?_⟩
  obtain ⟨z, he, ht⟩ := trial h hh hb
  refine ⟨ofSingle z, by rw [← single_density, single_onto, he], ?_⟩
  rw [← single_energy, single_onto]
  simpa [internalEnergy, freeRing] using ht

end DFT.Continuum.Torus.GroundState
