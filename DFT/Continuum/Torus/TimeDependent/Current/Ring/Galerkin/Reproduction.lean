/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.MovingDensity
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.StrongFlow
import DFT.Continuum.Torus.TimeDependent.Density.Literal.LionsMagenes

/-!
# Reproduction of the entire current in the translated scalar frame

The scalar density mismatch theorem removes the penalty. The all-mode current
balance then shows that every coefficient of the paramagnetic current has the
prescribed derivative, including the constant coefficient.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Filter Topology UnitAddTorus ForMathlib

variable {N : ℕ} [NeZero N]

/-- The feedback prescribes the target paramagnetic momentum balance itself,
including its spatial mean. -/
theorem Inputs.Regular.current_force {u : Inputs} {c B : ℝ} (reg : u.Regular c B)
    {w : Fn 1} (hw : VeeAssumption w) (hc : 0 < c) (hB : 0 ≤ B) (a : ℝ)
    {ψ : Wf N 1} (hm : MemH12 ψ) (k : Mom 1) :
    let V := scalarDrive u.n u.J u.Jt w a ψ
    u.movingCurrentRate a (u.rate w a ψ) k =
      derivativeSymbol k^3 * u.n k - internalForce w ψ k - 2*appliedForce u.n V k := by
  let g := feedback u.n u.J u.Jt w a ψ
  let F := numerator u.n u.J u.Jt w a ψ
  obtain ⟨_, _, num⟩ := numerator_bound (N := N) hw hB
  have hF := (num _ _ _ reg.n_hs reg.n_bound reg.j_hs reg.j_bound reg.jt_hs reg.jt_bound a ψ hm).1
  obtain ⟨_, _, drv⟩ := drive_bound hc hB
  obtain ⟨hg, _, eqn, _⟩ := drv u.n F reg.n_hs reg.n_bound reg.floor hF
  obtain ⟨real, _, _, _, _⟩ := feedback_equations hw hc reg.floor reg.n_hs reg.j_hs reg.jt_hs
    reg.n_real reg.j_real reg.jt_real a hm
  have g0 : g 0 = (u.rate w a ψ : ℂ) := by
    have r := real 0
    rw [neg_zero] at r
    exact (Complex.conj_eq_iff_re.mp r.symm).symm
  have hs := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four reg.n_hs)
  have e := appliedForce_primitive hs hg.memL2 k
  change appliedForce u.n (scalarDrive u.n u.J u.Jt w a ψ) k = product u.n g k - u.n k*g 0 at e
  dsimp only
  rw [e, show product u.n g = F from eqn, g0]
  simp only [Inputs.movingCurrentRate, F, numerator, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Complex.real_smul, dx]
  push_cast
  ring

/-- For compatible translated data the penalized solution reproduces the target
density and all current modes. It has a continuous H² scalar potential and is
continuous in the mixed H¹₂ norm. -/
theorem reproduce_moving_current {w : Fn 1} (hw : VeeAssumption w) {τ c B : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) {fermionic : Bool} {ψ₀ : Wf N 1}
    {u : ℝ → Inputs} {a : ℝ → ℝ} {ψ : ℝ → Wf N 1} (hu : ∀ t ∈ Icc 0 τ, (u t).Regular c B)
    (hψ : InClass ψ τ)
    (hsol : IsSolution w (fun t => (u t).scalar w (a t) (ψ t)) ψ₀ τ ψ)
    (data : DensityData N fermionic ψ₀ (fun t => (u t).n)
      (fun t => (u t).movingDensityRate (a t))
      (fun t => -dx ((u t).movingCurrentRate (a t) ((u t).rate w (a t) (ψ t)))) τ c)
    (dj : ∀ k t, t ∈ Icc 0 τ → HasDerivWithinAt (fun s => (u s).J k + (2*a s : ℝ) • (u s).n k)
      ((u t).movingCurrentRate (a t) ((u t).rate w (a t) (ψ t)) k) (Icc 0 τ) t)
    (j0 : paramagnetic ψ₀ = (u 0).J + (2*a 0) • (u 0).n) :
    let V := fun t => scalarDrive (u t).n (u t).J (u t).Jt w (a t) (ψ t)
    (∀ t ∈ Icc 0 τ, density (ψ t) = (u t).n ∧
      paramagnetic (ψ t) = (u t).J + (2*a t) • (u t).n) ∧
      ContH12 ψ τ ∧ AdmissiblePot V τ ∧ IsSolution w V ψ₀ τ ψ := by
  intro V
  let n t := (u t).n
  let dn t := (u t).movingDensityRate (a t)
  let ddn t := -dx ((u t).movingCurrentRate (a t) ((u t).rate w (a t) (ψ t)))
  have eqn t (ht : t ∈ Icc 0 τ) := (hu t ht).scalar_elliptic hw data.c_pos hB (a t)
    (hψ.2.1.choose_spec t ht).1
  have ell t (ht : t ∈ Icc 0 τ) : IsVPsi w n ddn t (ψ t) (V t) := (eqn t ht).2
  have sol : IsSolution w (nlsPot V dn ψ) ψ₀ τ ψ := by
    have eqW : nlsPot V dn ψ = fun t => (u t).scalar w (a t) (ψ t) :=
      funext fun t => ((u t).scalar_eq_nlsPot w (a t) (ψ t)).symm
    rwa [eqW]
  have hh : τ ∈ Ioc 0 τ := ⟨hτ, le_rfl⟩
  obtain ⟨dens, _, realSol⟩ := paper_lemma_3_10_lions_magenes (by decide) hw data hh hψ ell sol
  have reg := (isNLSV_of_isNLS (by decide) hw data hh
    (paper_aux_isNLS (by decide) hw data hh hψ ell sol)).2
  have vf t (ht : t ∈ Icc 0 τ) : IsReal (V t) ∧ MemHs 0 (V t) :=
    ⟨(eqn t ht).1, memHs_mono (by decide) (ell t ht).1⟩
  refine ⟨fun t ht => ⟨dens t ht, ?_⟩, reg.1, ⟨reg.2, fun t ht => ⟨(eqn t ht).1, (ell t ht).2.1⟩⟩, realSol⟩
  funext k
  let error s := paramagnetic (ψ s) k - ((u s).J k + (2*a s : ℝ) • (u s).n k)
  have zero s (hs : s ∈ Icc 0 τ) : HasDerivWithinAt error 0 (Icc 0 τ) s := by
    have bal := scalar_current_balance hw data.symm vf realSol k hs (ell s hs).1
    rw [dens s hs, ← (hu s hs).current_force hw data.c_pos hB (a s)
      (hψ.2.1.choose_spec s hs).1 k] at bal
    simpa only [error, Pi.sub_def, sub_self] using bal.sub (dj k s hs)
  have le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) zero
    (fun s _ => (norm_zero (E := ℂ)).le) (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.le) ht
  have init : error 0 = 0 := by
    dsimp only [error]
    rw [realSol.2.1, j0]
    exact sub_self _
  rw [init, sub_zero, zero_mul] at le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp le)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
