/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.UniformControl

/-!
# The scalar density equation in moving coordinates

The circulation equation makes the scalar part of the ring feedback solve
the elliptic equation of the scalar density theorem for the translated density.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set

/-- First time derivative of the target density in the moving frame. -/
noncomputable def Inputs.movingDensityRate (u : Inputs) (a : ℝ) : Fn 1 :=
  -(dx u.J + (2*a) • dx u.n)

/-- Time derivative of the target paramagnetic current in the moving frame. -/
noncomputable def Inputs.movingCurrentRate (u : Inputs) (a α : ℝ) : Fn 1 :=
  u.Jt - (4*a) • dx u.J - (4*a^2) • dx u.n + (2*α) • u.n

variable {N : ℕ} [NeZero N]

/-- At the circulating rate prescribed by the ring feedback, the ring scalar
potential satisfies precisely the scalar density inverse equation. The instantaneous
target density acceleration is minus the spatial derivative of the moving current rate. -/
theorem Inputs.Regular.scalar_elliptic {u : Inputs} {c B : ℝ} (reg : u.Regular c B)
    {w : Fn 1} (hw : VeeAssumption w) (hc : 0 < c) (hB : 0 ≤ B) (a : ℝ)
    {ψ : Wf N 1} (hm : MemH12 ψ) :
    let V := scalarDrive u.n u.J u.Jt w a ψ
    let α := u.rate w a ψ
    IsReal V ∧ IsVPsi w (fun _ => u.n) (fun _ => -dx (u.movingCurrentRate a α)) 0 ψ V := by
  let g := feedback u.n u.J u.Jt w a ψ
  let F := numerator u.n u.J u.Jt w a ψ
  obtain ⟨_, _, num⟩ := numerator_bound (N := N) hw hB
  have hF := (num _ _ _ reg.n_hs reg.n_bound reg.j_hs reg.j_bound reg.jt_hs reg.jt_bound a ψ hm).1
  obtain ⟨_, _, drv⟩ := drive_bound hc hB
  obtain ⟨hg, hV, eqn, _⟩ := drv u.n F reg.n_hs reg.n_bound reg.floor hF
  obtain ⟨real, vr, v0, _, _⟩ := feedback_equations hw hc reg.floor reg.n_hs reg.j_hs reg.jt_hs
    reg.n_real reg.j_real reg.jt_real a hm
  have g0 : g 0 = (u.rate w a ψ : ℂ) := by
    have r := real 0
    rw [neg_zero] at r
    exact (Complex.conj_eq_iff_re.mp r.symm).symm
  refine ⟨vr, hV, v0, fun k => ?_⟩
  have hs := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four reg.n_hs)
  have e := kAct_primitive hs hg.memL2 eqn k
  change kAct u.n (scalarDrive u.n u.J u.Jt w a ψ) k = derivativeSymbol k * (u.n k * g 0 - F k) at e
  rw [e, g0, ← derivative_internalForce w ψ k]
  simp only [F, numerator, Inputs.movingCurrentRate, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Complex.real_smul, dx, bilap, ← symbol_fourth]
  push_cast
  ring

/-- The current-gradient penalty becomes the density-rate penalty of the scalar inverse. -/
theorem Inputs.scalar_eq_nlsPot (u : Inputs) (w : Fn 1) (a : ℝ) (ψ : Wf N 1) :
    u.scalar w a ψ = nlsPot (fun _ => scalarDrive u.n u.J u.Jt w a ψ)
      (fun _ => u.movingDensityRate a) (fun _ => ψ) 0 := by
  unfold Inputs.scalar penaltyBase nlsPot Inputs.movingDensityRate
  simp only [sub_neg_eq_add]
  abel

end DFT.Continuum.Torus.TimeDependent.Current.Ring
