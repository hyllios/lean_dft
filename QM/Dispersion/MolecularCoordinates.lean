/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.SingletTrial
import QM.Schrodinger.HVZ.FermionicFormBound

/-!
# The hydrogen pair in molecular Hamiltonian coordinates

## Main results

* `hydrogenConfiguration_measurePreserving` gives the change of variables to laboratory space.
* `hydrogen_molecular_potential` identifies the electronic potential, nuclear repulsion
  and dissociation shift with the Coulomb terms in the dispersion integrals.
* `hydrogen_form_variational` expresses the operator variational bound in these coordinates.
-/

open QuantumMechanics QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato MeasureTheory SpaceDHilbertSpace Filter
open scoped Topology

namespace QM.Dispersion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)

/-- Laboratory configuration for electron positions relative to nuclei at zero and `z`. -/
noncomputable def hydrogenConfiguration (z : E) (p : X) : Space (2 * 3) :=
  splitPos (n := 1) 0 p.1 ((Space.basis (d := 3)).repr.symm (p.2 + z))

private noncomputable def translateSecond (z : E) : X ≃ₜ E × Space 3 :=
  (Homeomorph.refl E).prodCongr ((Homeomorph.addRight z).trans Space.basis.repr.symm.toHomeomorph)

theorem hydrogenConfiguration_measurePreserving (z : E) :
    MeasurePreserving (hydrogenConfiguration z) := by
  have ht := (Space.basis (d := 3)).repr.symm.measurePreserving.comp
    (measurePreserving_add_right (volume : Measure E) z)
  have hp := (MeasurePreserving.id (volume : Measure E)).prod ht
  change MeasurePreserving (translateSecond z) (volume : Measure X) volume at hp
  have hh := (measurePreserving_splitPos (n := 1) 0).comp hp
  exact hh

/-- The laboratory coordinate change is a measurable embedding. -/
theorem hydrogenConfiguration_measurableEmbedding (z : E) : MeasurableEmbedding (hydrogenConfiguration z) := by
  have hh := (measurableEmbedding_splitPos (n := 1) 0).comp (translateSecond z).measurableEmbedding
  exact hh

/-- The two electron positions after the change to laboratory coordinates. -/
theorem hydrogenConfiguration_positions (z : E) (p : X) :
    pos 0 (hydrogenConfiguration z p) = p.1 ∧ pos 1 (hydrogenConfiguration z p) = p.2 + z := by
  refine ⟨pos_splitPos_self .., ?_⟩
  let y := (Space.basis (d := 3)).repr.symm (p.2 + z)
  change pos ((0 : Fin 2).succAbove (0 : Fin 1)) (splitPos 0 p.1 y) = _
  rw [pos_splitPos_succAbove]
  have hp : pos (0 : Fin 1) y = Space.basis.repr y := by
    ext j
    fin_cases j <;> simp [pos, coord, idx, Space.basis_inner] <;> rfl
  exact hp.trans (Space.basis.repr.apply_symm_apply _)

/-- The shifted potential of the neutral two-proton, two-electron Hamiltonian. -/
theorem hydrogen_molecular_potential (R : ℝ) (n : E) (p : X) :
    (molecule 2 ![0, R • n] (fun _ => 1)).potential (hydrogenConfiguration (R • n) p) +
      1/R + 1 = (1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹) + interatomicCoulomb R n p := by
  set z := R • n
  obtain ⟨h0,h1⟩ := hydrogenConfiguration_positions z p
  have pairSum (g : Fin 2 → Fin 2 → ℝ) :
      ∑ a : ElecPair 2, g a.1.1 a.1.2 = g 0 1 := by
    rw [sum_elecPair_eq]
    simp [Fin.sum_univ_two]
  have hp := pairSum (fun i j => 1 / ‖pos i (hydrogenConfiguration z p) -
    pos j (hydrogenConfiguration z p)‖)
  simp only [molecule_potential_eq, molecularPotential, hp, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, sub_zero, interatomicCoulomb]
  change _ + 1/R + 1 = (1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹) +
    (1/R + 1/‖z + (p.2-p.1)‖ - 1/‖z-p.1‖ - 1/‖z+p.2‖)
  rw [add_sub_cancel_right, norm_sub_rev p.1 z, norm_sub_rev p.1 (p.2 + z),
    show p.2 + z - p.1 = z + (p.2-p.1) by abel, add_comm p.2 z]
  simp only [neg_div, one_div]; ring

/-- The molecular ground energy including nuclear repulsion and the dissociation shift
bounds the energy of every H¹ state in atom-centred coordinates, with arbitrary norm. -/
theorem hydrogen_form_variational (R : ℝ) (n : E) {u : SpaceDHilbertSpace (2*3)}
    (hu : u ∈ SobolevSubmodule (2*3) 1) :
    let C := hydrogenConfiguration (R • n)
    (molEnergy 2 ![0, R • n] (fun _ => 1) + 1/R + 1) * (∫ p : X, ‖u (C p)‖^2) ≤
      formKinetic hu +
      ∫ p : X, ((1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹) + interatomicCoulomb R n p) * ‖u (C p)‖^2 := by
  let C := hydrogenConfiguration (R • n)
  let Q := molecule 2 ![0, R • n] (fun _ => 1)
  have changeVars (F : Space (2*3) → ℝ) :
      (∫ p : X, F (C p)) = ∫ x, F x :=
    (hydrogenConfiguration_measurePreserving _).integral_comp (hydrogenConfiguration_measurableEmbedding _) F
  have hpot := molecularPotential_integrable ![0, R • n] (fun _ => 1) hu
  have hm := (Lp.memLp u).norm.integrable_sq
  have hn := norm_sq_eq_integral u
  have hp : (∫ p : X, ((1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹) + interatomicCoulomb R n p) * ‖u (C p)‖^2) =
      (∫ x, Q.potential x * ‖u x‖^2) + (1/R + 1) * ‖u‖^2 := by
    simp_rw [← hydrogen_molecular_potential R n]
    rw [changeVars (fun x => (Q.potential x + 1/R + 1) * ‖u x‖^2), hn]
    simp_rw [add_assoc (Q.potential _) (1/R) 1, add_mul (Q.potential _) (1/R + 1)]
    rw [integral_add hpot (hm.const_mul _), integral_const_mul]
  change (_ + 1/R + 1) * (∫ p : X, ‖u (C p)‖^2) ≤ _ + _
  rw [hp, changeVars (fun x => ‖u x‖^2), ← hn]
  have h := molEnergy_mul_norm_sq_le_form ![0, R • n] (fun _ => 1) hu
  change _ ≤ formKinetic hu + ∫ x, Q.potential x * ‖u x‖^2 at h
  linarith only [h]

/-- The spatial singlet as a real function on the Hamiltonian configuration space. -/
noncomputable def laboratorySinglet (R : ℝ) (n : E) (x : Space (2*3)) : ℝ :=
  singletOrbital R n (pos 0 x, pos 1 x - R • n)

/-- In laboratory coordinates the squared norm still tends to two. -/
theorem tendsto_laboratorySinglet_mass {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => ∫ x, (laboratorySinglet R n x)^2) atTop (𝓝 2) := by
  apply (tendsto_singlet_mass hn).congr
  intro R
  rw [← (hydrogenConfiguration_measurePreserving (R • n)).integral_comp (hydrogenConfiguration_measurableEmbedding _)
    (fun x => (laboratorySinglet R n x)^2)]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨h0,h1⟩ := hydrogenConfiguration_positions (R • n) p
  simp [laboratorySinglet,h0,h1]

end QM.Dispersion
