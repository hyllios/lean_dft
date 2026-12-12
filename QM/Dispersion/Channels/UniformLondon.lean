/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ContinuumLondon
import QM.Dispersion.Channels.MolecularIsotropy

/-!
# Axis-independent London law in the continuum
-/

namespace QM.Dispersion
open QM.Schrodinger.HVZ Filter Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private lemma axis_energy (R : ℝ) {n m : E} (hn : ‖n‖=1) (hm : ‖m‖=1) :
    molEnergy 2 ![0,R • n] (fun _ => 1) = molEnergy 2 ![0,R • m] (fun _ => 1) :=
  hydrogen_energy_isotropic _ _ (by simp [norm_smul,hn,hm])

/-- The dipole reduced-resolvent coefficient is independent of the internuclear axis. -/
theorem continuumLondonCoefficient_isotropic {n m : E} (hn : ‖n‖=1) (hm : ‖m‖=1) :
    continuumLondonCoefficient hn = continuumLondonCoefficient hm := by
  have eq := tendsto_nhds_unique ((hydrogen_london_asymptotic hn).congr fun R =>
    congrArg (fun e : ℝ => R^6*(e+1/R+1)) (axis_energy R hn hm)) (hydrogen_london_asymptotic hm)
  exact neg_injective eq

/-- For every tolerance there is one separation threshold valid for all
unit directions of the internuclear displacement. -/
theorem hydrogen_london_uniform {n : E} (hn : ‖n‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ m : E, ‖m‖=1 →
      |R^6*(molEnergy 2 ![0,R • m] (fun _ => 1)+1/R+1) + continuumLondonCoefficient hn| < ε := by
  filter_upwards [Metric.tendsto_nhds.mp (hydrogen_london_asymptotic hn) ε hε] with R h
  intro m hm
  rw [axis_energy R hm hn]
  simpa only [Real.dist_eq,sub_neg_eq_add] using h

end QM.Dispersion
