/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.GraphBound

/-!
# Uniform time-derivative bounds on the projected ring flow

The mixed norm bounds the current gradient in L², including before the current has
been reproduced. Together with the graph bound this controls the strong time
derivative of the projected state, the circulation rate, and the coordinate speed.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib

variable {N : ℕ} [NeZero N] {fermionic : Bool} {w : Fn 1} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)

/-- The scalar potential and circulation rate have uniform lower-order bounds on any
mixed-bounded set of states. This estimate is independent of the spectral subspace. -/
theorem scalar_rate_size (hw : VeeAssumption w) {c B M : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ U ≥ 0, ∀ (u : Inputs) (a : ℝ) (ψ : Wf N 1), u.Regular c B → MemH12 ψ →
      1 + normH12Sq ψ + a^2 ≤ M →
      MemL2 (u.scalar w a ψ) ∧ normL2Sq (u.scalar w a ψ) ≤ U ∧ (u.rate w a ψ)^2 ≤ U := by
  obtain ⟨Q, hQ, fields⟩ := feedback_energy_bound (N := N) hw hB hc
  obtain ⟨J, hJ, current⟩ := du_divCurrent_bound (N := N) (D := 1) (by decide)
  let U := 2*(Q+J)*M^2
  refine ⟨U, by dsimp [U]; positivity, ?_⟩
  intro u a ψ reg mixed hm
  have ym := normH12Sq_nonneg' mixed
  have yn : 0 ≤ 1+normH12Sq ψ+a^2 := by linarith [sq_nonneg a]
  obtain ⟨_, base, fb⟩ := fields _ _ _ reg.n_hs reg.n_bound reg.j_hs reg.j_bound reg.jt_hs
    reg.jt_bound reg.floor a ψ mixed
  obtain ⟨jm, jb⟩ := current ψ mixed
  have e := fb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn hm 2) hQ)
  let W := penaltyBase u.n u.J u.Jt w a ψ
  let rate := u.rate w a ψ
  change rate^2 + normHsSq 2 (scalarDrive u.n u.J u.Jt w a ψ) + normHsSq 2 W ≤ Q*M^2 at e
  have rb : rate^2 ≤ Q*M^2 := by
    linarith [nx_normHsSq_nonneg 2 W, nx_normHsSq_nonneg 2 (scalarDrive u.n u.J u.Jt w a ψ)]
  have wb : normL2Sq W ≤ Q*M^2 := by
    apply (nx_normL2Sq_le_H2 base).trans
    linarith [sq_nonneg rate, nx_normHsSq_nonneg 2 (scalarDrive u.n u.J u.Jt w a ψ)]
  have hs : normH12Sq ψ ≤ M := by linarith [sq_nonneg a]
  have jb' := (nx_normL2Sq_le_H1 jm).trans (jb.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ym hs 2) hJ))
  have ub : normL2Sq (u.scalar w a ψ) ≤ U := by
    apply (nx_normL2Sq_sub_le2 base.memL2 jm.memL2).trans
    dsimp only [U]
    linarith only [wb,jb']
  refine ⟨qb_memL2_sub base.memL2 jm.memL2, ub, rb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
  linarith

include he in
/-- A single bound for the derivatives of all three ODE components given the uniform
mixed, circulation and graph bounds. The constant precedes the choice of projection. -/
theorem cutoff_velocity_bound (hw : VeeAssumption w) {c B M G : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ L : ℝ, ∀ (u : Inputs) (a : ℝ) (x : (b.energyProjection E hf L).range),
      u.Regular c B → 1 + normH12Sq x.val.val + a ^ 2 ≤ M → normHsSqN 2 x.val.val ≤ G →
        ‖spectralLin b E hf L w (u.scalar w a x.val.val) x‖ ≤ C ∧
        |u.rate w a x.val.val| ≤ C ∧ |-2*a| ≤ C := by
  obtain ⟨U, hU, fields⟩ := scalar_rate_size (N := N) (M := M) hw hc hB
  obtain ⟨V, hV, vel⟩ := spectralLin_normSq_le b E hf he hw (by decide)
  let Z := V*(1+U)*G
  refine ⟨max (Real.sqrt Z) (max (Real.sqrt U) (2*Real.sqrt M)),
    (Real.sqrt_nonneg _).trans (le_max_left _ _), ?_⟩
  intro L u a x reg hm hg
  obtain ⟨_, _, dom⟩ := spectral_current_control b E hf L he (by decide) hw
  have mixed := (dom x).2.1
  obtain ⟨mem, ub, rb⟩ := fields u a x.val.val reg mixed hm
  have vb := (vel L (u.scalar w a x.val.val) mem x).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl ub) hV) hg
      (ne_normHsSqN_nonneg _ _) (by positivity))
  have ab : a^2 ≤ M := by linarith [normH12Sq_nonneg' mixed]
  refine ⟨(Real.le_sqrt_of_sq_le vb).trans (le_max_left _ _),
    (Real.abs_le_sqrt rb).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  rw [abs_mul]
  exact (show |-2| * |a| ≤ 2*Real.sqrt M by
    simpa using mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ab) zero_le_two).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end DFT.Continuum.Torus.TimeDependent.Current.Ring
