/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.HeatBound
import ForMathlib.Analysis.SpecialFunctions.BoltzmannSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Finite-kinetic-energy ensembles on the ring

## Main results

* `FormEnsemble.density_series` constructs the mixed density by convergence in periodic H¹.
* `FormEnsemble.entropy_bound` bounds its entropy using the diagonal energies
  of its own orthonormal states.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open ForMathlib Real SturmLiouville InnerProductSpace
open DFT.Continuum.Line.GroundState DFT.Continuum.Torus.GroundState

/-- Spectral data of a mixed state with finite mean kinetic energy. -/
structure FormEnsemble (n : ℕ) where
  Index : Type
  u : Index → UnitFermion n
  orthogonal : Orthonormal ℂ (physicalState ∘ u)
  p : Index → ℝ
  nonneg : ∀ i, 0 ≤ p i
  mass : HasSum p 1
  kinetic : Summable (fun i => p i * stateKinetic (u i))

private lemma kinetic_nonneg {n : ℕ} (u : UnitFermion n) : 0 ≤ stateKinetic u := by
  unfold stateKinetic spinorKinetic
  positivity

private instance periodicComplete : CompleteSpace periodicSpace :=
  ((deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).isClosed_ker).isComplete.completeSpace_coe

/-- Uniform linear growth of the H¹ density norm with the kinetic energy. -/
theorem stateDensity_norm_bound (n : ℕ) :
    ∃ B : ℝ, ∀ u : UnitFermion n, ‖stateDensity u‖ ≤ B * (1 + stateKinetic u) := by
  let R := toDual ℝ periodicSpace
  let d (u : UnitFermion n) := (1 + stateKinetic u)⁻¹ • stateDensity u
  have pos (u : UnitFermion n) : 0 < 1 + stateKinetic u := by linarith [kinetic_nonneg u]
  obtain ⟨B,hB⟩ := banach_steinhaus (g := fun u => R (d u)) (fun t => by
    obtain ⟨C, hC, bound⟩ := many_particle_form_bound (R t) (ε := 1) one_pos
    let A := C * (n + 1 : ℕ)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨1 + A, fun u => ?_⟩
    change ‖inner ℝ (d u) t‖ ≤ _
    rw [real_inner_comm]
    change ‖R t (d u)‖ ≤ _
    rw [show R t (d u) = (1 + stateKinetic u)⁻¹ * R t (stateDensity u) from
      (R t).map_smul _ _, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (pos u), inv_mul_eq_div]
    apply (div_le_iff₀ (pos u)).mpr
    have H := bound n _ u.val.val u.val.prop.1
    rw [u.prop, mul_one, one_mul] at H
    change |R t (stateDensity u)| ≤ stateKinetic u + A at H
    nlinarith [mul_nonneg hA (kinetic_nonneg u)])
  refine ⟨B, fun u => ?_⟩
  have H := hB u
  rw [R.norm_map, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pos u),
    inv_mul_eq_div] at H
  exact (div_le_iff₀ (pos u)).mp H

namespace FormEnsemble

variable {n : ℕ} (Γ : FormEnsemble n)

theorem density_series : Summable (fun i => Γ.p i • stateDensity (Γ.u i)) := by
  obtain ⟨B, bound⟩ := stateDensity_norm_bound n
  apply ((Γ.mass.summable.add Γ.kinetic).mul_left B).of_norm_bounded
  intro i
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Γ.nonneg i)]
  change _ ≤ B * (Γ.p i + Γ.p i * stateKinetic (Γ.u i))
  exact (mul_le_mul_of_nonneg_left (bound _) (Γ.nonneg i)).trans_eq (by ring)

/-- A pure state as a one-component ensemble. -/
def pure (u : UnitFermion n) : FormEnsemble n where
  Index := Unit
  u := fun _ => u
  orthogonal := by
    constructor
    · intro _
      have h := PiLp.norm_sq_eq_of_L2 _ (physicalState u)
      rw [show ∑ i, ‖physicalState u i‖ ^ 2 = 1 from u.prop] at h
      change ‖physicalState u‖ = 1
      nlinarith [norm_nonneg (physicalState u)]
    · intro i j h
      exact (h (Subsingleton.elim _ _)).elim
  p := fun _ => 1
  nonneg := fun _ => zero_le_one
  mass := by simp
  kinetic := (hasSum_fintype _).summable

def density : periodicSpace := ∑' i, Γ.p i • stateDensity (Γ.u i)

theorem density_mass : ringIntegral Γ.density = (n + 1 : ℕ) := by
  have H := Γ.density_series.hasSum.mapL ringIntegral
  have h := Γ.mass.mul_right ((n + 1 : ℕ) : ℝ)
  simpa [density, map_smul, state_mass, smul_eq_mul] using H.unique (by
    simpa [map_smul, state_mass, smul_eq_mul] using h)

def internal (W : RingInteraction n) : ℝ := ∑' i, Γ.p i * internalEnergy W (Γ.u i)

def entropy : ℝ := ∑' i, negMulLog (Γ.p i)

@[simp] theorem pure_density (u : UnitFermion n) : (pure u).density = stateDensity u := by
  simp [density, pure]

@[simp] theorem pure_entropy (u : UnitFermion n) : (pure u).entropy = 0 := by
  simp [entropy, pure]

@[simp] theorem pure_internal (u : UnitFermion n) (W : RingInteraction n) :
    (pure u).internal W = internalEnergy W u := by simp [internal, pure]

theorem internal_series (W : RingInteraction n) :
    HasSum (fun i => Γ.p i * internalEnergy W (Γ.u i)) (Γ.internal W) := by
  obtain ⟨a,b,ha,_,hb,hw⟩ := W.bound
  apply Summable.hasSum
  apply ((Γ.kinetic.mul_left (1 + a)).add (Γ.mass.summable.mul_left b)).of_nonneg_of_le
  · intro i
    exact mul_nonneg (Γ.nonneg i) (add_nonneg (kinetic_nonneg _) (W.nonnegative _))
  · intro i
    have h := hw (Γ.u i).val
    rw [(Γ.u i).prop, mul_one] at h
    change _ ≤ a * stateKinetic (Γ.u i) + b at h
    change Γ.p i * (stateKinetic _ + _) ≤ (1 + a) * (Γ.p i * stateKinetic _) + b * Γ.p i
    nlinarith [mul_le_mul_of_nonneg_left h (Γ.nonneg i)]

theorem energy_series (W : RingInteraction n) (v : RingDual) :
    HasSum (fun i => Γ.p i * (internalEnergy W (Γ.u i) + v (stateDensity (Γ.u i))))
      (Γ.internal W + v Γ.density) := by
  simpa [density, mul_add, smul_eq_mul] using
    (Γ.internal_series W).add (Γ.density_series.hasSum.mapL v)

/-- Gibbs' entropy comparison also applies when the ensemble vectors are not energy eigenvectors.
The equality condition here concerns the weights within this fixed family. -/
theorem entropy_bound (W : RingInteraction n) (v : RingDual) {β : ℝ} (hβ : 0 < β) :
    let E i := internalEnergy W (Γ.u i) + v (stateDensity (Γ.u i))
    let Z := ∑' i, exp (-β * E i)
    Summable (fun i => negMulLog (Γ.p i)) ∧
      Γ.entropy ≤ β * (Γ.internal W + v Γ.density) + log Z ∧
      (Γ.entropy = β * (Γ.internal W + v Γ.density) + log Z ↔
        ∀ i, Γ.p i = exp (-β * E i) / Z) := by
  have : Nonempty Γ.Index := by
    by_contra! h
    have := Γ.mass.tsum_eq
    simp at this
  obtain ⟨_, _, bound⟩ := canonical_family_heat_summable W v (η := 1/2) (by norm_num) (by norm_num)
  let E i := internalEnergy W (Γ.u i) + v (stateDensity (Γ.u i))
  have hs : HasSum (fun i => Γ.p i * (β * E i)) (β * (Γ.internal W + v Γ.density)) := by
    convert (Γ.energy_series W v).mul_left β using 1
    ext i
    dsimp [E]
    ring
  have H := gibbs_series (x := fun i => β * E i) Γ.nonneg Γ.mass hs.summable
    (by simpa only [neg_mul] using (bound β hβ Γ.u Γ.orthogonal).1)
  simpa only [hs.tsum_eq, neg_mul, entropy, E] using H

end FormEnsemble

end DFT.Continuum.Torus.Thermal
