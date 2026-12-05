/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Observable
import DFT.Continuum.Torus.Thermal.CanonicalState
import ForMathlib.Analysis.SpecialFunctions.BoltzmannPerturbation

/-!
# Response of the ring partition function to a bounded potential

## Main results

* `RingSpectrum.partition_perturbation` controls the partition sum through second order,
  with the linear coefficient given by the actual Gibbs density.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Real ForMathlib InnerProductSpace QM.ManyBody.Torus.Ring DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

private lemma parseval {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun j => ‖⟪x,b j⟫_ℂ‖^2) (‖x‖^2) := by
  have P := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (b.repr x)
  simpa only [ENNReal.toReal_ofNat,rpow_two,b.repr.norm_map,b.repr_apply_apply,norm_inner_symm x] using P

private lemma spectral_moments {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (x z : H) (d : ι → ℝ) (t : ℝ)
    (h : ∀ j, (d j : ℂ) * ⟪x,b j⟫_ℂ = (t : ℂ) * ⟪z,b j⟫_ℂ) :
    HasSum (fun j => d j * ‖⟪x,b j⟫_ℂ‖^2) (t * (⟪z,x⟫_ℂ).re) ∧
    HasSum (fun j => d j ^ 2 * ‖⟪x,b j⟫_ℂ‖^2) (t^2 * ‖z‖^2) := by
  constructor
  · apply ((RCLike.hasSum_re ℂ (b.hasSum_inner_mul_inner z x)).mul_left t).congr_fun
    intro j
    have H := congrArg (fun c : ℂ => (c * ⟪b j,x⟫_ℂ).re) (h j)
    have re_mul (a : ℝ) (v : ℂ) : ((a : ℂ)*v).re = a*v.re := by simp [Complex.mul_re]
    have diag : (⟪x,b j⟫_ℂ * ⟪b j,x⟫_ℂ).re = ‖⟪x,b j⟫_ℂ‖^2 := by
      rw [← inner_conj_symm x (b j), Complex.conj_mul']
      simp [← Complex.ofReal_pow, norm_inner_symm]
    change ((↑(d j) * ⟪x,b j⟫_ℂ) * ⟪b j,x⟫_ℂ).re =
      ((↑t * ⟪z,b j⟫_ℂ) * ⟪b j,x⟫_ℂ).re at H
    change d j * ‖⟪x,b j⟫_ℂ‖^2 = t * (⟪z,b j⟫_ℂ * ⟪b j,x⟫_ℂ).re
    simpa only [mul_assoc,re_mul,diag] using H
  · apply ((parseval b z).mul_left (t^2)).congr_fun
    intro j
    have eq := congrArg (fun c : ℂ => ‖c‖^2) (h j)
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] using eq

namespace RingSpectrum

variable {n : ℕ} {W : RingInteraction n} {v w : RingDual} (s : RingSpectrum W v)
  (u : RingSpectrum W w) {β : ℝ}

private theorem moments (L : StrongDual ℝ CircleL1) (t : ℝ) (hw : w = v + t • localPotential L)
    (i : s.Index) :
    let d j := -β * u.E j - -β * s.E i
    let a j := ‖⟪s.basis i,u.basis j⟫_ℂ‖^2
    HasSum (fun j => d j * a j) ((-β*t) * localPotential L (stateDensity (s.u i))) ∧
      Summable (fun j => d j^2 * a j) ∧ ∑' j, d j^2 * a j ≤ (-β*t)^2 * (localBound n L)^2 := by
  let z := localVector L (s.basis i)
  have he (j : u.Index) := local_residual s u L t hw i j
  have scaled (j : u.Index) :
      ((-β * u.E j - -β * s.E i : ℝ) : ℂ) * ⟪s.basis i,u.basis j⟫_ℂ =
        ((-β*t : ℝ) : ℂ) * ⟪z,u.basis j⟫_ℂ := by
    rw [show -β * u.E j - -β * s.E i = -β*(u.E j - s.E i) by ring,
      Complex.ofReal_mul, mul_assoc, he, ← mul_assoc, ← Complex.ofReal_mul]
  obtain ⟨h1,h2⟩ := spectral_moments u.basis (s.basis i) z _ _ scaled
  refine ⟨?_,h2.summable,h2.tsum_eq.le.trans ?_⟩
  · simpa only [z,localVector_diag] using h1
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
      (localVector_unit_bound L s i) 2) (sq_nonneg _)

theorem partition_perturbation (hβ : 0 < β) (L : StrongDual ℝ CircleL1) (t : ℝ)
    (hw : w = v + t • localPotential L) :
    u.partition β ≤ s.partition β + s.partition β *
      ((-β*t) * localPotential L (s.gibbs_ensemble hβ).density) +
      ((-β*t)^2 * (localBound n L)^2) * (s.partition β + u.partition β) := by
  let k := localPotential L
  let Γ := s.gibbs_ensemble hβ
  have dens := ((Γ.density_series.hasSum.mapL k).mul_left ((-β*t)*s.partition β))
  have D : HasSum (fun i => exp (-β * s.E i) * ((-β*t) * k (stateDensity (s.u i))))
      (s.partition β * ((-β*t) * k Γ.density)) := by
    rw [mul_left_comm, ← mul_assoc]
    apply dens.congr_fun
    intro i
    change _ = (-β * t * s.partition β) * k (s.probability β i • stateDensity (s.u i))
    rw [map_smul,smul_eq_mul]
    change exp (-β * s.E i) * ((-β*t) * k (stateDensity (s.u i))) =
      (-β*t*s.partition β) * ((exp (-β*s.E i) / s.partition β) * k (stateDensity (s.u i)))
    field_simp [(s.partition_pos hβ).ne'] <;> ring
  have swap : v = w + (-t) • k := by rw [hw]; simp [k,neg_smul]
  have col (j : u.Index) := (u.moments (β := β) s L (-t) swap j).2
  have H := exp_sum_perturbation (fun i => -β*s.E i) (fun j => -β*u.E j)
    (fun i j => ‖⟪s.basis i,u.basis j⟫_ℂ‖^2) (fun _ _ => sq_nonneg _) _
    ((-β*t)^2*(localBound n L)^2) (s.heat_sum hβ) (u.heat_sum hβ)
    (fun i => by simpa only [s.basis.orthonormal.1,one_pow] using parseval u.basis (s.basis i))
    (fun j => by simpa only [u.basis.orthonormal.1,one_pow,norm_inner_symm (u.basis j)]
                 using parseval s.basis (u.basis j))
    (fun i => (s.moments u L t hw i).1) (fun i => (s.moments u L t hw i).2)
    (fun j => by
      have swapSq (i : s.Index) : (-β*s.E i - -β*u.E j)^2 = (-β*u.E j - -β*s.E i)^2 := sub_sq_comm _ _
      have sign : (-β * -t)^2 = (-β * t)^2 := by ring
      simpa only [swapSq, sign, norm_inner_symm (u.basis j)] using col j) D.summable
  rwa [D.tsum_eq] at H

end RingSpectrum

end DFT.Continuum.Torus.Thermal
