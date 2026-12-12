/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.AtomicGap
import ForMathlib.MeasureTheory.L2.ProductProjection

/-!
# Gap above the neutral pair of independent hydrogen atoms

In coordinates relative to each nucleus, integrate the one-atom form
estimate over the spectator and control both partial overlaps by the overlap
with the joint 1s orbital.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SpaceDHilbertSpace SchwartzMap
open scoped InnerProductSpace ComplexConjugate

local notation "A" => Space 3
local notation "volA" => (volume : Measure (Space 3))
local notation "Q" => (molecule 1 ![(0 : EuclideanSpace ℝ (Fin 3))] (fun _ => 1))

/-- The hydrogen energy of a slice, including its H¹ domain and L² representative. -/
def IsHydrogenSliceEnergy (a : A → ℂ) (e : ℝ) : Prop :=
  ∃ (u : SpaceDHilbertSpace 3) (hu : u ∈ SobolevSubmodule 3 1), ⇑u =ᵐ[volA] a ∧
    formKinetic hu + (∫ x, (Q).potential x * ‖u x‖^2) = e

/-- A Schwartz slice has its ordinary kinetic and Coulomb integrals as energy. -/
theorem isHydrogenSliceEnergy_schwartz (f : 𝓢(A, ℂ)) :
    IsHydrogenSliceEnergy f (kinForm f + potForm (Q).potential f) := by
  let y := (Q).schwartzDom _ (molecule_potential _ _ 1) f
  let x : (Q).hamiltonianOperator.closure.domain := ⟨y.val,(Q).hamiltonianOperator.le_closure.1 y.property⟩
  have hu := SobolevSubmodule.schwartzIncl_mem 1 f
  refine ⟨schwartzIncl volume f,hu,schwartzIncl_coe_ae f,?_⟩
  have h := molecular_form_eq_expectation (N := 1) _ _ x hu
  have eq : (Q).hamiltonianOperator.closure x = (Q).hamiltonianOperator y :=
    ((Q).hamiltonianOperator.le_closure.2 rfl).symm
  rw [eq] at h
  exact h.trans ((Q).form_schwartz _ (molecule_m ..) (molecule_potential ..) f)

private lemma slice_bound {w : SpaceDHilbertSpace 3} {δ : ℝ}
    (gap : ∀ (u : SpaceDHilbertSpace 3) (hu : u ∈ SobolevSubmodule 3 1),
      (-(1/2)+δ)*‖u‖^2 ≤ formKinetic hu + (∫ x, (Q).potential x * ‖u x‖^2) +
        δ*‖inner ℂ w u‖^2) {a : A → ℂ} {e : ℝ} (h : IsHydrogenSliceEnergy a e) :
    (-(1/2)+δ)*(∫ x, ‖a x‖^2) ≤ e + δ*‖∫ x, conj (w x) * a x‖^2 := by
  obtain ⟨u,hu,ha,he⟩ := h
  have mass : ‖u‖^2 = ∫ x, ‖a x‖^2 := (norm_sq_eq_integral _).trans
    (integral_congr_ae (ha.mono fun x hx => congrArg (fun t : ℂ => ‖t‖^2) hx))
  have proj : inner ℂ w u = ∫ x, conj (w x) * a x := (inner_eq_integral_conj_mul _ _).trans
    (integral_congr_ae (ha.mono fun x hx => congrArg (fun t => conj (w x) * t) hx))
  simpa only [mass,he,proj] using gap u hu

private lemma integrate_slice_bound {w : SpaceDHilbertSpace 3} (hw : ‖w‖ = 1) {δ : ℝ}
    (gap : ∀ (u : SpaceDHilbertSpace 3) (hu : u ∈ SobolevSubmodule 3 1),
      (-(1/2)+δ)*‖u‖^2 ≤ formKinetic hu + (∫ x, (Q).potential x * ‖u x‖^2) +
        δ*‖inner ℂ w u‖^2)
    {F : A × A → ℂ} (hF : MemLp F 2 ((volA).prod volA)) {e : A → ℝ} (he : Integrable e)
    (slices : ∀ᵐ x ∂volA, IsHydrogenSliceEnergy (fun y => F (x,y)) (e x)) :
    (-(1/2)+δ)*(∫ z, ‖F z‖^2 ∂(volA).prod volA) ≤
      (∫ x, e x) + δ*(∫ x, ‖∫ y, conj (w y) * F (x,y)‖^2) := by
  have hi := hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hc := (L2.fibre_coefficient_mem hF w hw).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have h := integral_mono_ae (hi.integral_prod_left.const_mul (-(1/2)+δ))
    (he.add (hc.const_mul δ)) (slices.mono fun x hx => slice_bound gap hx)
  simp only [Pi.add_apply] at h
  rwa [integral_add he (hc.const_mul δ), integral_const_mul, integral_const_mul, ← integral_prod _ hi] at h

/-- A positive gap above the product of two 1s orbitals for the sum of the
two atomic forms. Both slice energies are taken in atomic coordinates. -/
theorem hydrogen_neutral_pair_form_gap :
    ∃ (w : SpaceDHilbertSpace 3) (δ : ℝ), ‖w‖ = 1 ∧
      (⇑w =ᵐ[volA] fun x => ((slater 0 x / Real.sqrt Real.pi : ℝ) : ℂ)) ∧ 0 < δ ∧
      ∀ {F : A × A → ℂ}, MemLp F 2 ((volA).prod volA) → ∀ {e₁ e₂ : A → ℝ},
        Integrable e₁ → Integrable e₂ →
        (∀ᵐ y ∂volA, IsHydrogenSliceEnergy (fun x => F (x,y)) (e₁ y)) →
        (∀ᵐ x ∂volA, IsHydrogenSliceEnergy (fun y => F (x,y)) (e₂ x)) →
        (-1+δ)*(∫ z, ‖F z‖^2 ∂(volA).prod volA) ≤
          (∫ y, e₁ y) + (∫ x, e₂ x) + δ*‖∫ z, conj (w z.1 * w z.2) * F z ∂(volA).prod volA‖^2 := by
  obtain ⟨w,δ,hw,ha,hδ,gap⟩ := hydrogen_atomic_form_gap
  refine ⟨w,δ,hw,ha,hδ,?_⟩
  intro F hF e₁ e₂ he₁ he₂ hs₁ hs₂
  have r := integrate_slice_bound hw gap hF he₂ hs₂
  have hs := hF.comp_measurePreserving (Measure.measurePreserving_swap (μ := volA) (ν := volA))
  have l := integrate_slice_bound hw gap hs he₁ hs₁
  have p := mul_le_mul_of_nonneg_left (L2.integral_partial_projection_bound hF w w hw hw) hδ.le
  simp only [Function.comp_apply, Prod.swap_prod_mk] at l
  rw [integral_prod_swap (fun z => ‖F z‖^2)] at l
  linarith

end QM.Dispersion
