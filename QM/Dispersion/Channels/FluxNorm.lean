/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.DualCertificate
import QM.Dispersion.RadialKinetic

/-!
# Angularly averaged norm of the hydrogen dipole certificate

The correction changes only the two tangential components. Its cross
term against the trial gradient vanishes by residual orthogonality.
-/

namespace QM.Dispersion.HydrogenPair
open MeasureTheory Set
local notation "μ" => volume.restrict (Ioi (0 : ℝ))
local notation "ν" => (Measure.prod μ μ)

/-- Half the squared flux norm with the dipole angular averages inserted. -/
noncomputable def radialFluxCost : ℝ :=
  let v := amplitude trial
  let h := amplitude residual
  (2/3:ℝ) * ∫ x : ℝ × ℝ,
    (2*(deriv (fun u => v (u,x.2)) x.1)^2 +
     2*(deriv (fun u => v (x.1,u)) x.2)^2 +
     (2*v x/x.1 + x.1*h x/4)^2 + (2*v x/x.2 + x.2*h x/4)^2) *
      (radialWeight x.1*radialWeight x.2) ∂ν

/-- Exact evaluation including both tangential squares and their cross terms. -/
theorem radialFluxCost_eq : radialFluxCost = (angularDualCost : ℝ) := by
  let v := amplitude trial
  let h := amplitude residual
  let W (x : ℝ × ℝ) := radialWeight x.1*radialWeight x.2
  let D (x : ℝ × ℝ) := ((deriv (fun u => v (u,x.2)) x.1)^2 +
    (deriv (fun u => v (x.1,u)) x.2)^2 + 2*(v x/x.1)^2 + 2*(v x/x.2)^2)*W x
  let P (p q : Poly) (x : ℝ × ℝ) := amplitude p x * amplitude q x * W x
  have intP (p q : Poly) : Integrable (P p q) ν := integrable_amplitude_mul p q
  have mom (p q : Poly) : (2/3:ℝ)*(∫ x, P p q x ∂ν) = (pairing p q : ℝ) := integral_amplitude_mul p q
  have energy : (4/3:ℝ)*(∫ x, D x ∂ν) = 6313807/971504 := trial_radial_energy
  have intD : Integrable D ν := Integrable.of_integral_ne_zero (by intro eq; rw [eq] at energy; norm_num at energy)
  let L := radialPowers 2 0 residual
  let U := radialPowers 0 2 residual
  have cost : radialFluxCost = (2/3:ℝ)*∫ x,
      2*D x + 2*P residual trial x + (P L residual x + P U residual x)/16 ∂ν := by
    apply congrArg (fun z : ℝ => (2/3:ℝ)*z)
    apply integral_congr_ae
    have pos : ∀ᵐ x : ℝ × ℝ ∂ν, x ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).2
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
          (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => ⟨ht,hs⟩)
    filter_upwards [pos] with x hx
    have ht : x.1 ≠ 0 := ne_of_gt hx.1
    have hs : x.2 ≠ 0 := ne_of_gt hx.2
    dsimp only [L,U,P,D,W,h,v]
    rw [amplitude_radialPowers,amplitude_radialPowers]
    field_simp [ht,hs]
    ring
  rw [cost,integral_add (f := fun x => 2*D x + 2*P residual trial x) (g := fun x => (P L residual x + P U residual x)/16) ((intD.const_mul 2).add ((intP residual trial).const_mul 2))
    (((intP L residual).add (intP U residual)).div_const 16),
    integral_add (intD.const_mul 2) ((intP residual trial).const_mul 2),integral_div,
    integral_add (intP L residual) (intP U residual),integral_const_mul,integral_const_mul]
  have orth := mom residual trial
  rw [hydrogenPair_trial_certificate.2.1] at orth
  unfold angularDualCost
  push_cast
  have q := hydrogenPair_trial_certificate.1
  have val : (pairing source trial : ℝ) = 6313807/971504 := by rw [q]; norm_num
  rw [val]
  linarith only [energy,orth,mom L residual,mom U residual]

end QM.Dispersion.HydrogenPair
