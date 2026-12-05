/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.FermionicDomain

/-!
# Uniform local trial energies at a positive periodic density

## Main results

* `local_fermion_trials` realizes a whole fixed-mass Sobolev ball by normalized
  antisymmetric spinors with uniformly bounded kinetic energy.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set AddCircle ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open QM.ManyBody.Torus.Ring

def ringIntegral : RingDual := ellE.comp periodicSpace.subtypeL

lemma ringIntegral_apply (q : periodicSpace) : ringIntegral q = ∫ t, fnE q.val t ∂vol01 :=
  ellE_apply _

def ringOne : periodicSpace := periodicRep (g := fun _ => 1) (h1N_of_C1 contDiff_const) rfl

lemma ringIntegral_one : ringIntegral ringOne = 1 := by
  rw [ringIntegral_apply]
  calc
    _ = ∫ _ : ℝ, (1 : ℝ) ∂vol01 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact periodicRep_eval _ _ (Ioo_subset_Icc_self ht)
    _ = _ := by simp

/-- The continuous representative of a periodic H¹ density on the quotient circle. -/
def circleField (q : periodicSpace) : C(UnitAddCircle, ℝ) :=
  ⟨liftIoc 1 0 (fnE q.val), liftIoc_zero_continuous ((periodic_iff _).1 q.prop).symm
    (continuousOn_fnE _)⟩

lemma circleField_eval (q : periodicSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleField q (t : UnitAddCircle) = fnE q.val t := by
  change liftIoc (1 : ℝ) 0 (fnE q.val) (t : UnitAddCircle) = _
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    rw [← ((periodic_iff _).1 q.prop)]
    rw [AddCircle.coe_zero, ← AddCircle.coe_period (p := (1 : ℝ))]
    exact liftIoc_zero_coe_apply (f := fnE q.val) ⟨zero_lt_one, le_rfl⟩
  · exact liftIoc_zero_coe_apply (f := fnE q.val) ⟨hp, ht.2⟩

/-- All normalized form-domain states, with the physical spin norm. -/
abbrev UnitFermion (n : ℕ) (spin : ℕ := 1) := {u : fermionDomain (n + 1) spin // (∑ s, ‖u.val s‖ ^ 2) = 1}

def stateDensity {n spin : ℕ} (u : UnitFermion n spin) : periodicSpace :=
  totalDensityRep u.val.val u.val.prop.1

def stateKinetic {n spin : ℕ} (u : UnitFermion n spin) : ℝ :=
  spinorKinetic u.val.val u.val.prop.1

lemma state_mass {n spin : ℕ} (u : UnitFermion n spin) : ringIntegral (stateDensity u) = (n + 1 : ℕ) := by
  rw [ringIntegral_apply, stateDensity,
    integral_congr_ae (totalDensityRep_ae u.val.val u.val.prop.1),
    ← integral_period_cover, integral_totalDensity, u.prop, mul_one]

private lemma density_eq {n spin : ℕ} (u : UnitFermion n spin) (q : periodicSpace)
    (he : totalDensity u.val.val =ᵐ[haarAddCircle] ⇑(circleField q)) : stateDensity u = q := by
  have hh := (totalDensityRep_ae u.val.val u.val.prop.1).trans
    (period_cover.quasiMeasurePreserving.ae_eq_comp he)
  apply Subtype.ext
  apply eq_of_fnE
  intro t ht
  exact (fnE_eq_of_ae ((circleField q).continuous.comp (AddCircle.continuous_mk' 1)) hh t ht).trans
    (circleField_eval q ht)

theorem local_fermion_trials (n : ℕ) (ρ : periodicSpace)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) (hm : ringIntegral ρ = (n + 1 : ℕ)) (spin : ℕ := 1) :
    ∃ r > 0, ∃ M : ℝ, ∀ h : periodicSpace, ringIntegral h = 0 → ‖h‖ ≤ r →
      ∃ u : UnitFermion n spin, stateDensity u = ρ + h ∧ stateKinetic u ≤ M := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuousOn_fnE ρ.val)
  let c := fnE ρ.val x / 2
  have hc : 0 < c := half_pos (hpos x hx)
  let r := c / (‖evE‖ + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : ‖evE‖ * r ≤ c := by
    have he : r * (‖evE‖ + 1) = c := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨A, B, _, hB, trial⟩ := fermionic_density_realization n spin
  refine ⟨r, hr, A + B * ((‖ρ‖ + r) ^ 2 / (4 * c)), fun h hmass hnorm => ?_⟩
  let q := ρ + h
  have hq (t) (ht : t ∈ Icc (0 : ℝ) 1) : c ≤ fnE q.val t := by
    have hh := (abs_fnE_le h.val ht).trans (mul_le_mul_of_nonneg_left hnorm evE.opNorm_nonneg)
    have hm' : 2 * c ≤ fnE ρ.val t := by
      dsimp only [c]
      linarith [show fnE ρ.val x ≤ fnE ρ.val t from hmin ht]
    change c ≤ fnE (ρ.val + h.val) t
    rw [fnE_add _ _ ht]
    linarith [(abs_le.mp hh).1]
  let U : C(UnitAddCircle, ℝ) := ⟨fun x => √(circleField q x),
    Real.continuous_sqrt.comp (circleField q).continuous⟩
  let g (t : ℝ) := U (t : UnitAddCircle)
  have he : EqOn (sqrtProf 0 (fnE q.val)) g (Icc 0 1) := by
    intro t ht
    change sqrtProf 0 _ t = √(circleField q (t : UnitAddCircle))
    simp [sqrtProf_eq ht, circleField_eval q ht]
  have hg := (h1N_sqrtProf (n := 0) (h1N_fnE q.val) hc hq).congr he
  have hkin : kinM g ≤ (‖ρ‖ + r) ^ 2 / (4 * c) := by
    have he' : kinM g = kinM (sqrtProf 0 (fnE q.val)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact congrArg (· ^ 2) (H1N.deriv_eq_of_eqOn he ht).symm
    rw [he']
    have hh := kinM_sqrtProf_le (n := 0) (h1N_fnE q.val) hc hq
    simp only [Nat.cast_zero, zero_add, mul_one, kinM_fnE] at hh
    refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hqn : ‖q‖ ≤ ‖ρ‖ + r := (norm_add_le ρ h).trans (add_le_add_right hnorm _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((Line.GroundState.norm_snd_le _).trans hqn) 2
  have hqm : (∫ x, circleField q x ∂haarAddCircle) = (n + 1 : ℕ) := by
    rw [integral_period_cover]
    calc
      _ = ringIntegral q := by
        rw [ringIntegral_apply]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
          circleField_eval q (Ioo_subset_Icc_self ht)
      _ = _ := by simp [q, hmass, hm]
  have h0 : 0 ≤ᵐ[haarAddCircle] ⇑(circleField q) := by
    apply ae_of_all
    intro y
    obtain ⟨t, ht, rfl⟩ := eq_coe_Ioc y
    rw [circleField_eval q (Ioc_subset_Icc_self ht)]
    exact hc.le.trans (hq t (Ioc_subset_Icc_self ht))
  obtain ⟨_, f, _, _, hrepr, hex, hn, hd, hp, hk⟩ := trial _ U h0 hqm (by rfl) hg
  let u : UnitFermion n spin := ⟨⟨_, mem_fermionDomain_of_repr _ hp hrepr hex⟩, hn⟩
  exact ⟨u, density_eq u q hd, hk.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hkin hB) _)⟩

end DFT.Continuum.Torus.GroundState
