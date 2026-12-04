/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.FeedbackDifference
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.WeakDrive

/-!
# Continuity of the ring feedback in the compactness topology

At fixed circulation and laboratory data only the internal stress numerator changes.
Its negative Sobolev estimate controls the scalar potential and the uniform rate for
states close in H¹. The additional divergence of the trial current in the penalized
potential is controlled by the mixed H¹₁ difference.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex

variable {N : ℕ} [NeZero N]

private theorem weak_norm_scale (r : ℝ) (f : Fn 1) :
    weakNormSq (r • f) = r ^ 2 * weakNormSq f := by
  unfold weakNormSq
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- For identical circulation and data, the reconstructed scalar drive and uniform
rate are stable in the ordinary H¹ norm of the state on mixed-norm bounded sets. -/
theorem state_drive_difference {w : Fn 1} (hw : VeeAssumption w) {B c : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {u : Inputs}, u.Regular c B → ∀ (a : ℝ) {ψ φ : Wf N 1}, MemH12 ψ → MemH12 φ →
      (u.rate w a ψ - u.rate w a φ)^2 +
        normL2Sq (scalarDrive u.n u.J u.Jt w a ψ - scalarDrive u.n u.J u.Jt w a φ) ≤
        C * normHsSqN 1 (ψ-φ) * (normH12Sq ψ + normH12Sq φ) := by
  obtain ⟨Q, hQ, stress⟩ := internalForce_dual_lipschitz (N := N) hw
  obtain ⟨D, hD, est⟩ := weak_drive_difference hc hB
  obtain ⟨_, _, num⟩ := numerator_bound (N := N) hw hB
  refine ⟨D*(1/2:ℝ)^2*Q, by positivity, ?_⟩
  intro u reg a ψ φ hψ hφ
  let f := fun v : Wf N 1 => numerator u.n u.J u.Jt w a v
  have ff v (h : MemH12 v) : MemHs 1 (f v) :=
    (num _ _ _ reg.n_hs reg.n_bound reg.j_hs reg.j_bound reg.jt_hs reg.jt_bound a v h).1
  have eqn : f ψ - f φ = (-(1/2):ℝ) • (internalForce w ψ - internalForce w φ) := by
    unfold f numerator
    rw [← smul_sub, neg_smul, ← smul_neg]
    congr 1
    abel
  have h := est _ _ _ reg.n_hs reg.n_bound reg.n_real reg.floor (ff ψ hψ) (ff φ hφ)
  apply h.trans
  rw [eqn, weak_norm_scale, neg_sq]
  have q := (stress ψ φ hψ hφ).2
  change weakNormSq (internalForce w ψ - internalForce w φ) ≤ _ at q
  calc D * ((1/2:ℝ)^2 * _) ≤ D * ((1/2:ℝ)^2 * _) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q (sq_nonneg _)) hD
       _ = _ := by ring

/-- The full penalized scalar and the circulation rate are stable in the mixed space
in which the normalized Galerkin states converge strongly. -/
theorem state_scalar_difference {w : Fn 1} (hw : VeeAssumption w) {B c M : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {u : Inputs}, u.Regular c B → ∀ (a : ℝ) {ψ φ : Wf N 1},
      MemH12 ψ → MemH12 φ → MemHsN 2 ψ → MemHsN 2 φ → normH12Sq ψ ≤ M → normH12Sq φ ≤ M →
      (u.rate w a ψ - u.rate w a φ)^2 + normL2Sq (u.scalar w a ψ - u.scalar w a φ) ≤
        C * normH11Sq (ψ-φ) := by
  obtain ⟨P, hP, pot⟩ := state_drive_difference (N := N) hw hc hB
  obtain ⟨J, hJ, current⟩ := nx_dj_lip (N := N) (D := 1) (by decide)
  obtain ⟨_, _, field⟩ := feedback_energy_bound (N := N) hw hB hc
  refine ⟨4*P*M+8*J*M, by positivity, ?_⟩
  intro u r a ψ φ hψ hφ hx hy mx my
  let V (v : Wf N 1) := scalarDrive u.n u.J u.Jt w a v
  have mem v (hv : MemH12 v) : MemL2 (V v) := (field _ _ _ r.n_hs r.n_bound r.j_hs r.j_bound
    r.jt_hs r.jt_bound r.floor a v hv).1.memL2
  have hd := pot r a hψ hφ
  have x := nx_H11_le_H12 hψ
  have y := nx_H11_le_H12 hφ
  obtain ⟨jm, jb⟩ := current ψ φ hx hy x.1 y.1
  have q := nx_H1_le_H11 (x.1.sub y.1)
  have en : normH12Sq ψ + normH12Sq φ ≤ 2*M := by linarith
  have ej : normH11Sq ψ + normH11Sq φ ≤ 4*M := by linarith [x.2, y.2]
  have h := hd.trans (mul_le_mul (mul_le_mul_of_nonneg_left q hP) en
    (add_nonneg (normH12Sq_nonneg' hψ) (normH12Sq_nonneg' hφ))
    (mul_nonneg hP (normH11Sq_nonneg' _)))
  have j := jb.trans (mul_le_mul_of_nonneg_left ej (mul_nonneg hJ (normH11Sq_nonneg' _)))
  have eqn : u.scalar w a ψ - u.scalar w a φ = (V ψ - V φ) - (divCurrent ψ - divCurrent φ) := by
    unfold Inputs.scalar penaltyBase V
    abel
  rw [eqn]
  change _ + normL2Sq (V ψ - V φ) ≤ _ at h
  linarith only [sq_nonneg (u.rate w a ψ-u.rate w a φ), h, j,
    nx_normL2Sq_sub_le2 (qb_memL2_sub (mem ψ hψ) (mem φ hφ)) jm]

theorem Inputs.Regular.scalar_memL2 {u : Inputs} {c B : ℝ} (r : u.Regular c B) {w : Fn 1}
    (hw : VeeAssumption w) (hc : 0 < c) (hB : 0 ≤ B) (a : ℝ) {ψ : Wf N 1} (hψ : MemH12 ψ) :
    MemL2 (u.scalar w a ψ) := by
  obtain ⟨_, _, fields⟩ := feedback_energy_bound (N := N) hw hB hc
  have base := (fields _ _ _ r.n_hs r.n_bound r.j_hs r.j_bound r.jt_hs r.jt_bound
    r.floor a ψ hψ).2.1.memL2
  exact qb_memL2_sub base (divCurrent_memHs_zero (by decide) hψ).memL2

/-- Changing all arguments at once costs only the H¹₁ norm of the state difference.
This is the estimate required to identify the feedback on the compact subsequence. -/
theorem mixed_scalar_rate_difference {w : Fn 1} (hw : VeeAssumption w) {c B M : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ K ≥ 0, ∀ {u v : Inputs} {e : ℝ}, u.Regular c B → v.Regular c B →
      u.Difference v e → 0 ≤ e → ∀ {a b : ℝ}, a^2 ≤ M → b^2 ≤ M → (a-b)^2 ≤ e →
      ∀ {ψ φ : Wf N 1}, MemH12 ψ → MemH12 φ → MemHsN 2 ψ → MemHsN 2 φ →
      normH12Sq ψ ≤ M → normH12Sq φ ≤ M → normH11Sq (ψ-φ) ≤ e →
      (u.rate w a ψ - v.rate w b φ)^2 + normL2Sq (u.scalar w a ψ - v.scalar w b φ) ≤ K*e := by
  obtain ⟨A, hA, changeData⟩ := scalar_rate_difference (N := N) hw hc hB hM
  obtain ⟨S, hS, changeState⟩ := state_scalar_difference (N := N) hw hc hB hM
  refine ⟨2*(S+A), by positivity, ?_⟩
  intro u v e ru rv uv he a b ha hb hab ψ φ hψ hφ hx hy mx my hxy
  have same : normH12Sq (φ-φ) ≤ e := by simpa [normH12Sq] using he
  have e₁ := (changeState ru a hψ hφ hx hy mx my).trans (mul_le_mul_of_nonneg_left hxy hS)
  have e₂ := changeData ru rv uv he ha hb hab hφ hφ hy hy my my same
  have p := nx_normL2Sq_sub_le (qb_memL2_sub (ru.scalar_memL2 hw hc hB a hψ)
    (ru.scalar_memL2 hw hc hB a hφ)) (qb_memL2_sub (ru.scalar_memL2 hw hc hB a hφ)
    (rv.scalar_memL2 hw hc hB b hφ))
  have r : (u.rate w a ψ - v.rate w b φ)^2 ≤
      2*(u.rate w a ψ-u.rate w a φ)^2 + 2*(u.rate w a φ-v.rate w b φ)^2 := by
    nlinarith only [sq_nonneg ((u.rate w a ψ-u.rate w a φ)-(u.rate w a φ-v.rate w b φ))]
  linarith only [e₁,e₂,p,r]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
