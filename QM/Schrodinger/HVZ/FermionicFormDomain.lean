/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.CoulombForm
import QM.Schrodinger.HVZ.FermionicEnergy

/-!
# Strong approximation on the fermionic molecular form domain

## Main results

Every normalized antisymmetric H¹ state has normalized antisymmetric Schwartz
approximants converging in L² together with each of their weak first derivatives.
-/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology Constants
open scoped FourierTransform

namespace QM.Schrodinger.HVZ

variable {N d : ℕ}

/-- The distributional partial derivative represented by an L² vector. -/
def IsFormDerivative (u : SpaceDHilbertSpace d) (i : Fin d) (v : SpaceDHilbertSpace d) : Prop :=
  ∀ θ : 𝓢(Space d, ℂ), inner ℂ (schwartzIncl volume (dB i θ)) u =
    -inner ℂ (schwartzIncl volume θ) v

private lemma schwartz_derivative (f : 𝓢(Space d, ℂ)) (i : Fin d) :
    IsFormDerivative (schwartzIncl volume f) i (schwartzIncl volume (dB i f)) := by
  intro θ
  have h := momentumCLM_inner (d := d) i θ f
  simp only [SchwartzSubmodule.schwartzEquiv_apply_coe] at h
  simp only [momentumCLM_eq_smul,
    _root_.map_smul, inner_smul_left, inner_smul_right, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg] at h
  change _ * inner ℂ (schwartzIncl volume (dB i θ)) _ =
    _ * inner ℂ _ (schwartzIncl volume (dB i f)) at h
  apply mul_left_cancel₀ (a := Complex.I * (ℏ : ℂ)) (mul_ne_zero Complex.I_ne_zero ℏ_ofReal_ne_zero)
  linear_combination h

lemma IsFormDerivative.unique {u v w : SpaceDHilbertSpace d} {i : Fin d}
    (hv : IsFormDerivative u i v) (hw : IsFormDerivative u i w) : v = w := by
  apply (SchwartzSubmodule.dense d volume).eq_of_inner_right (𝕜 := ℂ)
  rintro _ ⟨θ, rfl⟩
  exact neg_injective ((hv θ).symm.trans (hw θ))

/-- Convergent smoothing coefficients give convergence of each weak derivative in L². -/
lemma smooth_derivatives {g : ℕ → 𝓢(Space d, ℂ)} {b u : SpaceDHilbertSpace d}
    (hg : Tendsto (fun n => schwartzIncl volume (g n)) atTop (𝓝 b))
    (hu : Tendsto (fun n => schwartzIncl volume (formSmooth (g n))) atTop (𝓝 u)) (i : Fin d) :
    ∃ v, IsFormDerivative u i v ∧
      Tendsto (fun n => schwartzIncl volume (dB i (formSmooth (g n)))) atTop (𝓝 v) := by
  have hc := LinearPMap.cauchySeq_of_le (v := fun n => schwartzIncl volume (g n))
    (w := fun n => schwartzIncl volume (g n)) (α := ‖(2 * Real.pi * Complex.I : ℂ)‖)
    (β := 0) (norm_nonneg _) le_rfl (u := fun n => schwartzIncl volume (dB i (formSmooth (g n))))
    (fun n m => by
      simpa only [zero_mul, add_zero, map_sub, dB, ← LineDeriv.lineDerivOpCLM_apply (R := ℂ)] using
        deriv_formSmooth_le (g n - g m) i) hg.cauchySeq hg.cauchySeq
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, ?_, hv⟩
  intro θ
  apply tendsto_nhds_unique (tendsto_const_nhds.inner hu)
  simp_rw [fun n => schwartz_derivative (formSmooth (g n)) i θ]
  exact (tendsto_const_nhds.inner hv).neg

/-- Weak first derivatives on the full Fourier Sobolev submodule H¹. -/
theorem exists_formDerivative {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1)
    (i : Fin d) : ∃ v, IsFormDerivative u i v := by
  obtain ⟨g, b, hg, hu⟩ := exists_formSmooth_tendsto hu
  obtain ⟨v, hv, -⟩ := smooth_derivatives hg hu i
  exact ⟨v, hv⟩

/-- The unique L² weak partial derivative of an H¹ state. -/
def formDerivative {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1) (i : Fin d) :=
  (exists_formDerivative hu i).choose

private lemma smooth_exchange (p : Equiv.Perm (Fin N)) (g : 𝓢(Space (N * 3), ℂ)) :
    formSmooth (exchangeSchwartz p g) = exchangeSchwartz p (formSmooth g) := by
  have hw : smulLeftCLM ℂ besselInv (exchangeSchwartz p g) =
      exchangeSchwartz p (smulLeftCLM ℂ besselInv g) := by
    ext x
    change smulLeftCLM ℂ besselInv (exchangeSchwartz p g) x =
      smulLeftCLM ℂ besselInv g (electronPerm p x)
    simp only [smulLeftCLM_apply_apply besselInv_temperate, besselInv, LinearIsometryEquiv.norm_map]
    rfl
  ext x
  simp only [formSmooth_apply, hw]
  change 𝓕⁻ (exchangeSchwartz p (smulLeftCLM ℂ besselInv g)) x =
    𝓕⁻ (smulLeftCLM ℂ besselInv g) (electronPerm p x)
  simp only [SchwartzMap.fourierInv_coe]
  exact Real.fourierInv_comp_linearIsometry _ _ _

private lemma smooth_antisym (g : 𝓢(Space (N * 3), ℂ)) :
    formSmooth (antisymmetricTrial g) = antisymmetricTrial (formSmooth g) := by
  simp only [antisymmetricTrial, map_smul, map_sum, smooth_exchange]

/-- Normalized antisymmetric Schwartz approximation in the full H¹ norm. -/
theorem exists_fermionic_form_approx {u : SpaceDHilbertSpace (N * 3)}
    (hu : u ∈ SobolevSubmodule (N * 3) 1) (ha : u ∈ fermionicSector N) (hn : ‖u‖ = 1) :
    ∃ f : ℕ → 𝓢(Space (N * 3), ℂ),
      (∀ n, schwartzIncl volume (f n) ∈ fermionicSector N ∧ ‖schwartzIncl volume (f n)‖ = 1) ∧
      Tendsto (fun n => schwartzIncl volume (f n)) atTop (𝓝 u) ∧
      ∀ i, Tendsto (fun n => schwartzIncl volume (dB i (f n))) atTop (𝓝 (formDerivative hu i)) := by
  obtain ⟨g, b, hg, hgu⟩ := exists_formSmooth_tendsto hu
  let k n := antisymmetricTrial (g n)
  let a n := formSmooth (k n)
  have hk : Tendsto (fun n => schwartzIncl volume (k n)) atTop (𝓝 (antisymmetrize N b)) := by
    simpa only [k, ← antisymmetrize_schwartzIncl, Function.comp_def] using
      ((antisymmetrize N).continuous.tendsto b).comp hg
  have ha' : Tendsto (fun n => schwartzIncl volume (a n)) atTop (𝓝 u) := by
    simpa only [a, k, smooth_antisym, ← antisymmetrize_schwartzIncl, antisymmetrize_eq_self ha,
      Function.comp_def] using ((antisymmetrize N).continuous.tendsto u).comp hgu
  have hs n : schwartzIncl volume (a n) ∈ fermionicSector N := by
    simp only [a, k, smooth_antisym, ← antisymmetrize_schwartzIncl, antisymmetrize_mem]
  have hnorm := hn ▸ ha'.norm
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hnorm.eventually (lt_mem_nhds zero_lt_one))
  let c n : ℂ := ((‖schwartzIncl volume (a (n + M))‖⁻¹ : ℝ) : ℂ)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa [c, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hnorm.comp (tendsto_add_atTop_nat M)).inv₀ one_ne_zero)
  refine ⟨fun n => c n • a (n + M), fun n => ?_, ?_, fun i => ?_⟩
  · rw [_root_.map_smul]
    exact ⟨(fermionicSector N).smul_mem _ (hs _), by
      dsimp only [c]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (hM _ (Nat.le_add_left _ _)).ne']⟩
  · simpa only [_root_.map_smul, one_smul, Function.comp_def] using
      hc.smul (ha'.comp (tendsto_add_atTop_nat M))
  · obtain ⟨v, hv, hlim⟩ := smooth_derivatives hk ha' i
    have he := hv.unique (exists_formDerivative hu i).choose_spec
    simpa only [dB, LineDeriv.lineDerivOp_smul, _root_.map_smul, one_smul, Function.comp_def,
      formDerivative, he] using hc.smul (hlim.comp (tendsto_add_atTop_nat M))

end QM.Schrodinger.HVZ
