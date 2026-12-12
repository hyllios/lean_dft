/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.NeutralPairCoordinates
import QM.Dispersion.MolecularLowerBound

/-!
# Translation of the ionic and neutral channel estimates

The two-body kinetic energy and the electron repulsion are invariant under a
common translation. Both channel bounds therefore hold for arbitrary assigned
nuclear positions.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)

private noncomputable def shift (a : E) : S := posAdj 0 a + posAdj 1 a

private lemma pos_shift (i : Fin 2) (a : E) (x : S) : pos i (x+shift a) = pos i x+a := by
  simp only [shift,pos_add (N := 2),pos_posAdj]
  fin_cases i <;> simp

private noncomputable def translated (a : E) (f : 𝓢(S,ℂ)) := compSubConstCLM ℂ (-shift a) f

private lemma translated_apply (a : E) (f : 𝓢(S,ℂ)) (x : S) :
    translated a f x = f (x+shift a) := by simp [translated]

private lemma kinetic_translated (a : E) (f : 𝓢(S,ℂ)) : kinForm (translated a f) = kinForm f := by
  have der (i : Fin (2*3)) (x : S) : dB i (translated a f) x = dB i f (x+shift a) := by
    rw [dB_apply,dB_apply]
    have eq : ⇑(translated a f) = (⇑f ∘ fun x => x+shift a) := funext (translated_apply a f)
    have D : HasFDerivAt (fun y : S => y+shift a) (ContinuousLinearMap.id ℝ S) x := (hasFDerivAt_id x).add_const _
    rw [eq, ((f.differentiableAt (x := _)).hasFDerivAt.comp x D).fderiv]
    rfl
  simp only [kinForm,der]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (measurePreserving_add_right volume (shift a)).integral_comp (Homeomorph.addRight (shift a)).measurableEmbedding
    (fun x => ‖dB i f x‖^2)

/-- The normalized product centered at the two assigned protons. -/
noncomputable def assignedOrbital (a b : E) (x : S) : ℝ :=
  (Real.exp (-‖pos 0 x-a‖) / Real.sqrt Real.pi) * (Real.exp (-‖pos 1 x-b‖) / Real.sqrt Real.pi)

private lemma translate_integral {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (a : E) (g : S → T) :
    (∫ x, g (x+shift a)) = ∫ x, g x :=
  (measurePreserving_add_right volume (shift a)).integral_comp (Homeomorph.addRight (shift a)).measurableEmbedding g

/-- Stability for either choice of assigned proton at each electron. -/
theorem hydrogen_translated_neutral_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : E) (f : 𝓢(S,ℂ)),
      (-1+δ)*(∫ x, ‖f x‖^2) ≤ kinForm f -
        (∫ x, (‖pos 0 x-a‖⁻¹ + ‖pos 1 x-b‖⁻¹) * ‖f x‖^2) +
        δ*‖∫ x, (assignedOrbital a b x : ℂ) * f x‖^2 := by
  obtain ⟨δ,hd,gap⟩ := hydrogen_assigned_neutral_gap
  refine ⟨δ,hd,fun a b f => ?_⟩
  have h := gap (b-a) (translated a f)
  have p (x : S) : pos 1 (x+shift a)-b = pos 1 x-(b-a) := by rw [pos_shift]; abel
  have q (x : S) : pos 0 (x+shift a)-a = pos 0 x := by rw [pos_shift,add_sub_cancel_right]
  have orb (x : S) : assignedOrbital a b (x+shift a) = neutralProductOrbital (b-a) x := by
    simp only [assignedOrbital,neutralProductOrbital,p,q]
  rw [← translate_integral a (fun x => ‖f x‖^2),
    ← translate_integral a (fun x => (‖pos 0 x-a‖⁻¹ + ‖pos 1 x-b‖⁻¹) * ‖f x‖^2),
    ← translate_integral a (fun x => (assignedOrbital a b x : ℂ) * f x)]
  simpa only [translated_apply,kinetic_translated,p,q,orb] using h

/-- The two-electron potential of a single translated proton. -/
lemma one_proton_potential (a : E) (x : S) :
    (molecule 2 ![a] (fun _ => 1)).potential x =
      -(‖pos 0 x-a‖⁻¹ + ‖pos 1 x-a‖⁻¹) + 1/‖pos 0 x-pos 1 x‖ := by
  change (∑ i : Fin 2, ∑ k : Fin 1, (-1:ℝ)/‖pos i x-(![a] : Fin 1 → E) k‖) +
    (∑ p : ElecPair 2, 1/‖pos p.1.1 x-pos p.1.2 x‖) = _
  rw [sum_elecPair_eq (fun i j => 1/‖pos i x-pos j x‖)]
  simp [Fin.sum_univ_two,div_eq_mul_inv]

/-- A common positive ionic penalty holds at every proton position. -/
theorem hydrogen_translated_ionic_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : E) (f : 𝓢(S,ℂ)),
      (-1+δ)*(∫ x, ‖f x‖^2) ≤ kinForm f + potForm (molecule 2 ![a] (fun _ => 1)).potential f := by
  let e := molEnergy 2 ![(0:E)] (fun _ => 1)
  refine ⟨e+1,by linarith only [hydrogen_ionic_channel_gap],fun a f => ?_⟩
  have h := form_ge_molEnergy ![(0:E)] (fun _ => 1) 2 (translated a f)
  have pot (x : S) : (molecule 2 ![a] (fun _ => 1)).potential (x+shift a) =
      (molecule 2 ![(0:E)] (fun _ => 1)).potential x := by
    simp only [one_proton_potential,pos_shift,add_sub_cancel_right,add_sub_add_right_eq_sub,sub_zero]
  rw [show -1+(e+1) = e by ring, ← translate_integral a (fun x => ‖f x‖^2),potForm,
    ← translate_integral a (fun x => (molecule 2 ![a] (fun _ => 1)).potential x * ‖f x‖^2)]
  simpa only [potForm,kinetic_translated,translated_apply,pot,e] using h

end QM.Dispersion
