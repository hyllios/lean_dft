/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SpinlessEnsemble
import ForMathlib.Analysis.Fourier.TorusPerm

/-!
# Smooth antisymmetric Fourier approximation on the period cell

## Main results

* `boxPolynomial_tendsto` gives L² convergence for a wavefunction and each weak derivative.
* `boxPolynomial_exchange` preserves fermionic exchange exactly at every cutoff.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set Filter Topology MeasureTheory ForMathlib UnitAddTorus Complex

open scoped ContDiff

variable {N : ℕ}

private def modes (N M : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

private lemma modes_tendsto (N : ℕ) : Tendsto (modes N) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro j k hj
    apply Fintype.piFinset_subset
    intro i m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m
    refine ⟨∑ i, (m i).natAbs, Fintype.mem_piFinset.mpr fun i => ?_⟩
    have H := Finset.single_le_sum (f := fun i => (m i).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finset.mem_Icc]
    omega

/-- Symmetric box truncation of the configuration Fourier expansion. -/
def boxPolynomial (u : TorusL2 (Fin N)) (M : ℕ) : C(UnitAddTorus (Fin N), ℂ) :=
  ∑ k ∈ modes N M, mFourierCoeff u k • mFourier k

private lemma box_eval (u : TorusL2 (Fin N)) (M : ℕ) (x : UnitAddTorus (Fin N)) :
    boxPolynomial u M x = ∑ k ∈ modes N M, mFourierCoeff u k * mFourier k x := by
  simp [boxPolynomial, ContinuousMap.sum_apply]

abbrev boxWave (u : TorusL2 (Fin N)) (M : ℕ) : TorusL2 (Fin N) :=
  (boxPolynomial u M).toLp 2 (torusMeasure _) ℂ

theorem boxPolynomial_tendsto (u : TorusL2 (Fin N)) :
    Tendsto (boxWave u) atTop (𝓝 u) := by
  have H := (torusBasis.hasSum_repr u).comp (modes_tendsto N)
  change Tendsto (fun M => (boxPolynomial u M).toLp 2 (torusMeasure _) ℂ) _ _
  simpa only [Function.comp_def, boxPolynomial, map_sum, map_smul, torusBasis_repr, torusBasis_apply] using H

theorem boxPolynomial_smooth (u : TorusL2 (Fin N)) (M : ℕ) :
    ContDiff ℝ ∞ (fun x => boxPolynomial u M (torusProj x)) := by
  simp only [box_eval]
  exact ContDiff.sum fun k _ => contDiff_const.mul (isTorusTest_mFourier k).1

private lemma coeff_boxWave (u : TorusL2 (Fin N)) (M : ℕ) (k : Fin N → ℤ) :
    mFourierCoeff (boxWave u M) k = if k ∈ modes N M then mFourierCoeff u k else 0 := by
  simp only [boxWave, boxPolynomial, map_sum, map_smul, ← torusBasis_apply,
    ← torusBasis_repr, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    HilbertBasis.repr_self, lp.single_apply, smul_eq_mul]
  classical
  by_cases hk : k ∈ modes N M <;> simp [Pi.single_apply, hk, eq_comm]

/-- A finite Fourier box is in every integer Sobolev space. -/
theorem boxWave_memWs (u : TorusL2 (Fin N)) (M order : ℕ) : MemWs order (boxWave u M) := by
  apply (summable_sobolev_iff_hasWeakDerivMulti _ _).mp
  apply summable_of_ne_finset_zero (s := modes N M)
  intro k hk
  rw [coeff_boxWave, if_neg hk]
  simp

theorem boxPolynomial_weakDeriv {u d : TorusL2 (Fin N)} {j : Fin N} (h : HasWeakDeriv j u d)
    (M : ℕ) : HasWeakDeriv j (boxWave u M) (boxWave d M) := by
  apply (hasWeakDeriv_iff _ _ _).mpr
  intro k
  rw [coeff_boxWave, coeff_boxWave, (hasWeakDeriv_iff _ _ _).mp h]
  split <;> simp

theorem boxPolynomial_partial {u d : TorusL2 (Fin N)} {j : Fin N} (h : HasWeakDeriv j u d)
    (M : ℕ) (x : Fin N → ℝ) :
    pderiv j (fun y => boxPolynomial u M (torusProj y)) x = boxPolynomial d M (torusProj x) := by
  have H k : IsTorusTest (fun y : Fin N → ℝ => mFourier k (torusProj y)) := isTorusTest_mFourier k
  simp only [box_eval]
  unfold pderiv
  rw [fderiv_fun_sum (fun k _ => (((H k).1.differentiable (by simp) x).const_mul _))]
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change pderiv j (fun y => mFourierCoeff u k * mFourier k (torusProj y)) x = _
  rw [pderiv_const_mul (H k), pderiv_mFourier, (hasWeakDeriv_iff _ _ _).mp h]
  ring

/-- A symmetric Fourier box commutes with coordinate permutations and scalar multiplication. -/
theorem boxPolynomial_exchange_of_coeff (f g : TorusL2 (Fin N)) (M : ℕ)
    (σ : Equiv.Perm (Fin N)) (c : ℂ)
    (hc : ∀ k, mFourierCoeff f (k ∘ σ) = c * mFourierCoeff g k) (x : UnitAddTorus (Fin N)) :
    boxPolynomial f M (x ∘ σ) = c * boxPolynomial g M x := by
  rw [box_eval, box_eval, Finset.mul_sum]
  symm
  let E := σ.symm.arrowCongr (Equiv.refl ℤ)
  apply Finset.sum_equiv E
  · intro k
    change k ∈ modes _ M ↔ k ∘ σ ∈ modes _ M
    simp only [modes, Fintype.mem_piFinset, Function.comp_apply]
    exact σ.surjective.forall
  · intro k _
    change c * _ = mFourierCoeff f (k ∘ σ) * mFourier (k ∘ σ) (x ∘ σ)
    rw [mFourier_comp_equiv, hc, mul_assoc]

theorem boxPolynomial_exchange {n : ℕ} (u : SpinlessState n) (M : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : UnitAddTorus (Fin (n + 1))) :
    boxPolynomial u.wave M (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * boxPolynomial u.wave M x := by
  let c : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hc k : mFourierCoeff u.wave (k ∘ σ) = c * mFourierCoeff u.wave k := by
    rw [← mFourierCoeff_comp_equiv, mFourierCoeff_congr_ae (u.exchange σ) k]
    have he := mFourierCoeff_congr_ae (Lp.coeFn_smul c u.wave) k
    change mFourierCoeff (fun x => c * u.wave x) k = _
    change mFourierCoeff (c • (u.wave : UnitAddTorus _ → ℂ)) k = _
    rw [← he, ← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, torusBasis_repr]
    rfl
  exact boxPolynomial_exchange_of_coeff _ _ M σ c hc x

end DFT.Continuum.Torus.GroundState
