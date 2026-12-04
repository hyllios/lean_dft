/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.CurrentFlux
import QM.ManyBody.Torus.Position.Solution
import QM.ManyBody.Torus.Operators

/-!
# Cancellation of the mixed current flux

Lemma 3.11 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_current_memLp` supplies square integrability of the physical current in dimensions ≤3.
* `paper_mixed_flux_zero` gives the integration by parts and cancellation at TeX 1241–1253.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open ForMathlib Complex MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N]
local notation "X" => TorusL2 (Fin N × Fin D)
local notation "S" => TorusL2 (Fin D)
local notation "μ" => torusMeasure (Fin D)

/-- The physical current of an H² state with an arbitrary L² vector in the
gradient slot is square integrable in dimensions ≤3, by Lemma 3.3. -/
theorem paper_current_memLp (hD : D ≤ 3) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ)
    (g : Fin D → X) (a : Fin D) :
    MemLp (fun x => (currentFn (wfToL2 Ψ hΨ.memL2N) (fun b => g b) a x : ℂ)) 2 μ := by
  have hd : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨_, _, hr⟩ := rhoBil_bound (N := N) (D := D) (s := 0) (s₁ := 2) (s₂ := 0)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  have h0 : Summable (fun p => totWeight (0 : ℕ) p * ‖toWf (g a) p‖ ^ 2) := by
    simpa only [Nat.cast_zero, ne_totWeight_zero, one_mul, MemL2N] using memL2N_toWf (g a)
  have hmem := (hr Ψ _ (ne_totWeight_two_summable hΨ).1 h0).1.memL2
  let f := fnToL2 _ hmem
  have he := (rhoBil_eq_iff_ae Ψ _ hΨ.memL2N (memL2N_toWf (g a)) f
    ((Lp.memLp f).integrable (by norm_num))).mp
    (funext fun m => (mFourierCoeff_fnToL2 _ hmem m).symm)
  rw [wfToL2_toWf] at he
  have h : MemLp (fun x => (2 : ℝ) * (f x).im) 2 μ := (Lp.memLp f).im.const_mul 2
  refine (memLp_congr_ae ?_).mp (h.ofReal (K := ℂ))
  filter_upwards [he] with x hx
  change ((2 * (f x).im : ℝ) : ℂ) = _
  rw [← hx]
  simp [rhoBilFn, marginal, currentFn, Complex.mul_im, mul_assoc]

/-- The two imaginary mixed marginals in TeX 1248–1252 have equal divergence
when the physical currents do. Their difference pairs to zero against the
gradient of every H¹ test potential, including `V_Ψ − V_Φ` used in Lemma 3.11. -/
theorem paper_mixed_flux_zero (hD : D ≤ 3) {Ψ Φ : Wf N D}
    (hΨ : MemHsN 2 Ψ) (hΦ : MemHsN 2 Φ) (h12 : MemH12 Ψ)
    (he : divCurrent Ψ = divCurrent Φ) (g h : Fin D → X)
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Ψ hΨ.memL2N) (g a))
    (hh : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 Φ hΦ.memL2N) (h a))
    (F : S) (G : Fin D → S) (hG : ∀ a, HasWeakDeriv a F (G a)) :
    let ψ := wfToL2 Ψ hΨ.memL2N
    let φ := wfToL2 Φ hΦ.memL2N
    (∑ a, ∫ x, (((rhoBilFn (fun y => ψ y - φ y) (g a) x).im -
      (rhoBilFn (fun y => g a y - h a y) φ x).im : ℝ) : ℂ) * G a x ∂μ) = 0 := by
  let ψ := wfToL2 Ψ hΨ.memL2N
  let φ := wfToL2 Φ hΦ.memL2N
  let J := fun a => (paper_current_memLp hD hΨ g a).toLp _
  let K := fun a => (paper_current_memLp hD hΦ h a).toLp _
  let d := fnToL2 _ (divCurrent_memHs_zero hD h12).memL2
  have hJ a := (paper_current_memLp hD hΨ g a).coeFn_toLp
  have hK a := (paper_current_memLp hD hΦ h a).coeFn_toLp
  have e := equal_current_flux hΨ hΦ g h hg hh J K G d F hJ hK
    (mFourierCoeff_fnToL2 _ _) he hG
  have hi (A B : S) : Integrable (fun x => conj (A x) * B x) μ :=
    (L2.integrable_inner (𝕜 := ℂ) A B).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hz := sub_eq_zero.mpr e
  rw [← Finset.sum_sub_distrib] at hz
  dsimp only
  apply (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 from ?_)).resolve_left (by norm_num)
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans hz
  rw [← integral_const_mul, ← integral_sub (hi (J a) (G a)) (hi (K a) (G a))]
  apply integral_congr_ae
  filter_upwards [hJ a, hK a, polarized_current ψ φ g h a] with x hj hk hp
  change J a x = _ at hj
  change K a x = _ at hk
  rw [hj, hk, conj_ofReal, conj_ofReal]
  have hp' := congrArg Complex.ofReal hp.symm
  dsimp only [ψ, φ] at hp'
  push_cast at hp' ⊢
  linear_combination (G a x) * hp'

end QM.ManyBody.Torus
