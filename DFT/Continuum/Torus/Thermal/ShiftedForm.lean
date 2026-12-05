/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.FormDomain
import ForMathlib.Analysis.InnerProductSpace.FormEigenbasis

/-!
# Coercive polarization of the interacting ring form

## Main results

* `exists_shifted_form` constructs a bounded coercive symmetric form on the
  complete Sobolev graph, with the physical interacting energy on the diagonal.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open DFT.Continuum.Torus.GroundState

variable {n : ℕ}

def graphEquiv (n : ℕ) : FormDomain n ≃ₗ[ℂ] formGraph n :=
  LinearEquiv.ofInjective (formGraphMap n) (by
    intro a b h
    exact Subtype.ext (congrArg (fun x : GraphSpace n => (x 0).ofLp) h))

private lemma norm_graphEquiv (a : FormDomain n) :
    ‖graphEquiv n a‖ = ‖formGraphMap n a‖ := rfl

private lemma norm_inclusion (a : FormDomain n) :
    ‖graphInclusion n (graphEquiv n a)‖ ^ 2 = spinMass a :=
  PiLp.norm_sq_eq_of_L2 _ _

private lemma continuous_of_diag_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : LinearMap.BilinMap ℝ V ℝ) (symm : ∀ x y, b x y = b y x) (B : ℝ)
    (bounds : ∀ x, ‖x‖^2 / 2 ≤ b x x ∧ b x x ≤ B * ‖x‖^2) :
    ∃ A : V →L[ℝ] V →L[ℝ] ℝ, IsCoercive A ∧ ∀ x y, A x y = b x y := by
  have nn (x : V) : 0 ≤ b x x := (by positivity : 0 ≤ ‖x‖ ^ 2 / 2).trans (bounds x).1
  let K := max B 0
  have upper (x : V) : b x x ≤ K * ‖x‖^2 :=
    (bounds x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have mixed (x y : V) : ‖b x y‖ ≤ K * ‖x‖ * ‖y‖ := by
    by_cases h : x = 0
    · simp [h]
    have hpos : 0 < b x x := (by positivity : 0 < ‖x‖^2 / 2).trans_le (bounds x).1
    have H := nn ((b x x) • y - (b x y) • x)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at H
    rw [symm y x] at H
    have cs : b x y ^ 2 ≤ b x x * b y y := by nlinarith
    have bound := mul_le_mul (upper x) (upper y) (nn y) (by dsimp [K]; positivity)
    rw [Real.norm_eq_abs]
    have pos : 0 ≤ K * ‖x‖ * ‖y‖ := by dsimp [K]; positivity
    apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    exact cs.trans (bound.trans_eq (by ring))
  exact ⟨b.mkContinuous₂ K mixed, ⟨1/2, by norm_num, fun x => by
    change 1/2 * ‖x‖ * ‖x‖ ≤ b x x; nlinarith [(bounds x).1]⟩, fun _ _ => rfl⟩

-- heartbeats: transport the physical bilinear form through the Sobolev graph equivalence.
set_option maxHeartbeats 1000000 in
/-- Symmetric bilinear polarization of a shift of the interacting energy. The
constant is relative to the variational ground energy. -/
theorem exists_shifted_form (W : RingInteraction n) (v : RingDual) :
    ∃ c : ℝ, ∃ A : formGraph n →L[ℝ] formGraph n →L[ℝ] ℝ,
      IsCoercive A ∧ (∀ x y, A x y = A y x) ∧ ∀ a : FormDomain n,
      A (graphEquiv n a) (graphEquiv n a) = excessForm W v a a + c * spinMass a := by
  obtain ⟨c,B,_,hb⟩ := shifted_energy_equivalent W v
  let e := (graphEquiv n).symm.toLinearMap.restrictScalars ℝ
  let a := (excessForm W v + c • spinMassForm).compl₁₂ e e
  let b := (2 : ℝ)⁻¹ • (a + a.flip)
  have symm (x y : formGraph n) : b x y = b y x := by
    change 2⁻¹ * (a x y + a y x) = 2⁻¹ * (a y x + a x y)
    exact congrArg (fun t : ℝ => 2⁻¹ * t) (add_comm (a x y) (a y x))
  have diag (x : FormDomain n) : b (graphEquiv n x) (graphEquiv n x) =
      excessForm W v x x + c * spinMass x := by
    have he : e (graphEquiv n x) = x := (graphEquiv n).symm_apply_apply x
    have ha : a (graphEquiv n x) (graphEquiv n x) = excessForm W v x x + c * spinMass x := by
      change excessForm W v (e _) (e _) + c * spinMassForm (e _) (e _) = _
      rw [he, spinMassForm_self]; rfl
    change 2⁻¹ * (a (graphEquiv n x) (graphEquiv n x) + a (graphEquiv n x) (graphEquiv n x)) = _
    exact (show ∀ z : ℝ, 2⁻¹ * (z + z) = z by intro z; ring) (a (graphEquiv n x) (graphEquiv n x)) |>.trans ha
  have bounds (x : formGraph n) : ‖x‖^2 / 2 ≤ b x x ∧ b x x ≤ B * ‖x‖^2 := by
    obtain ⟨x, rfl⟩ := (graphEquiv n).surjective x
    rw [diag, norm_graphEquiv]
    exact hb x
  obtain ⟨A,hc,hA⟩ := continuous_of_diag_bounds b symm B bounds
  exact ⟨c,A,hc,fun x y => (hA x y).trans ((symm x y).trans (hA y x).symm),
    fun x => (hA _ _).trans (diag x)⟩

end DFT.Continuum.Torus.Thermal
