/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12
import QM.ManyBody.Torus.Position.Solution
import ForMathlib.Analysis.Fourier.TorusSobolevTime

/-!
# Total-momentum multipliers on the configuration torus

## Main results

The plane waves diagonalize the distributional total momentum squared
(see `totalMomSqTest_mFourier` in `QM.ManyBody.Torus.Position.Sobolev`). Their spectral synthesis in position L² gives
the maximal domain of each multiplier and the exact total-momentum bracket norm.
See Definition 2.5 and Lemmas 3.3, 3.6 and 3.8. Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open ForMathlib UnitAddTorus

variable {N D : ℕ}
local notation "X" => TorusL2 (Fin N × Fin D)

/-- The plane-wave spectral expansion converges in position L². The momentum label of
each plane wave is the sum of its particle labels, in units of `2π`. -/
def HasTotalMomMultiplier (g : Mom D → ℝ) (f h : X) : Prop :=
  HasSum (fun n : Fin N × Fin D → ℤ =>
    ((g (totalMom (Function.curry n)) : ℂ) * mFourierCoeff f n) • torusBasis n) h

/-- The position-space spectral graph corresponds exactly to the existing action on
many-body coefficients, including unbounded symbols on their natural domains. -/
theorem hasTotalMomMultiplier_iff (g : Mom D → ℝ) (f h : X) :
    HasTotalMomMultiplier g f h ↔ toWf h = rgMul g (toWf f) := by
  classical
  constructor
  · intro hs
    funext p
    let n := Function.uncurry p
    let b : HilbertBasis (Fin N × Fin D → ℤ) ℂ X := torusBasis
    have hm := hs.mapL (innerSL ℂ (b n))
    have ht := hm.tsum_eq
    simp only [innerSL_apply_apply, inner_smul_right] at ht
    have ho (j) : inner ℂ (b n) (torusBasis j) = if n = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal n j
    simp_rw [ho, mul_ite, mul_one, mul_zero] at ht
    have he : inner ℂ (b n) h = mFourierCoeff h n :=
      (b.repr_apply_apply h n).symm.trans (torusBasis_repr h n)
    simpa [toWf, rgMul, n, he, b, Function.curry_uncurry] using ht.symm
  · intro he
    have hs := torusBasis.hasSum_repr h
    apply hs.congr_fun
    intro n
    have hc := congrFun he (Function.curry n)
    simpa [torusBasis_repr, toWf, rgMul] using congrArg (fun c : ℂ => c • torusBasis n) hc.symm

/-- Maximal L² domain of the multiplier. The output is unique as an a.e. class. -/
theorem exists_totalMomMultiplier_iff (g : Mom D → ℝ) (f : X) :
    (∃! h : X, HasTotalMomMultiplier g f h) ↔ MemL2N (rgMul g (toWf f)) := by
  constructor
  · rintro ⟨h, hh, _⟩
    rw [← (hasTotalMomMultiplier_iff _ _ _).mp hh]
    exact memL2N_toWf _
  · intro hd
    refine ⟨wfToL2 _ hd, (hasTotalMomMultiplier_iff _ _ _).mpr (toWf_wfToL2 _ hd), ?_⟩
    intro y hy
    apply toWf_injective
    rw [toWf_wfToL2]
    exact (hasTotalMomMultiplier_iff _ _ _).mp hy

/-- Parseval for the real power of the total-momentum bracket, in the exact norm
used for Lemma 3.3. -/
theorem norm_sq_totalMomBracket (s : ℝ) (f h : X)
    (hh : HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s / 2)) f h) :
    ‖h‖ ^ 2 = totNormSq s (fun p => ‖toWf f p‖) := by
  rw [← normL2SqN_toWf, (hasTotalMomMultiplier_iff _ _ _).mp hh]
  apply tsum_congr
  intro p
  simp only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, totWeight]
  rw [← Real.rpow_mul_natCast (bracket_pos _).le]
  norm_num

/-- The operator used in the energy commutator is the square of the clipped
magnitude of the total momentum on each position-space plane wave. -/
theorem totalMomCutoffSq_iff {M : ℝ} (hM : 0 ≤ M) (f h : X) :
    HasTotalMomMultiplier (fun q => min (√(kSq q)) M ^ 2) f h ↔
      toWf h = rgMul (rgB M) (toWf f) := by
  rw [← show rgB M = fun q => min (√(kSq q)) M ^ 2 from funext (rgB_eq_sq hM)]
  exact hasTotalMomMultiplier_iff _ _ _

/-- In each Cartesian direction the generator of total translations is the sum
of the individual weak momenta. In particular this applies to every H¹ state. -/
theorem hasTotalMomMultiplier_component (a : Fin D) (f : X) (d : Fin N → X)
    (hd : ∀ j, HasWeakDeriv (j,a) f (d j)) :
    HasTotalMomMultiplier (fun q => kComp q a) f ((-Complex.I) • ∑ j, d j) := by
  apply (hasTotalMomMultiplier_iff _ _ _).mpr
  funext p
  let n := Function.uncurry p
  have hc : mFourierCoeff (⇑((-Complex.I) • ∑ j, d j)) n =
      -Complex.I * ∑ j, mFourierCoeff (d j) n := by
    simp only [← torusBasis_repr, map_smul, map_sum, lp.coeFn_smul, lp.coeFn_sum,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  change mFourierCoeff _ n = _ * mFourierCoeff f n
  rw [hc]
  simp_rw [(hasWeakDeriv_iff _ _ _).mp (hd _) n]
  simp only [kComp, totalMom, Finset.sum_apply, Int.cast_sum, n, Function.uncurry_apply_pair]
  push_cast
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring_nf
  simp [Complex.I_sq]

/-- The unsquared clipped magnitude acts everywhere on position L². -/
theorem exists_totalMomCutoff (M : ℝ) (hM : 0 ≤ M) (f : X) :
    ∃! h : X, HasTotalMomMultiplier (fun q => min (√(kSq q)) M) f h := by
  apply (exists_totalMomMultiplier_iff _ _).mpr
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    ((memL2N_toWf f).mul_left (M ^ 2))
  simp only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _) hM)
    (min_le_right _ M) 2) (sq_nonneg _)

/-- The weak H¹ norm and the paper Fourier norm are equivalent on their common domain. -/
theorem position_wsNormSq_comparable :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ f : X, MemWs 1 f →
      a * normHsSqN 1 (toWf f) ≤ wsNormSq 1 f ∧
        wsNormSq 1 f ≤ b * normHsSqN 1 (toWf f) := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ := normHsSqN_equiv N D 1
  refine ⟨a, b, ha, hb, fun f hf => ?_⟩
  let G (α : Fin N × Fin D → ℕ) :=
    if e : ∃ g, HasWeakDerivMulti α f g then e.choose else 0
  have hG (α) (hα : α ∈ multiIdxLeOn (Fin N × Fin D) 1) : HasWeakDerivMulti α f (G α) := by
    have he := hf α (mem_multiIdxLeOn.mp hα)
    dsimp only [G]
    rw [dite_eq_left he]
    exact he.choose_spec
  have hbds := h (toWf f) (memL2N_toWf f) G
  rw [wfToL2_toWf] at hbds
  exact hbds hG

/-- Equivalence between the shifted Hamiltonian form of Definition 2.5 and the
weak spatial derivative norm on the form domain. -/
theorem position_form_norm_bounds [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee) :
    ∃ K₀ ≥ (0 : ℝ), ∀ K ≥ K₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : X, MemWs 1 f → c * wsNormSq 1 f ≤ rgQf Vee K (toWf f) ∧
        rgQf Vee K (toWf f) ≤ C * wsNormSq 1 f := by
  obtain ⟨a, b, ha, hb, hab⟩ := position_wsNormSq_comparable (N := N) (D := D)
  obtain ⟨K₀, hK₀, hk⟩ := rg_Qf_bounds (N := N) hV
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  have hpos : 0 < 2 + K + K₀ := by linarith
  refine ⟨(2 * b)⁻¹, (2 + K + K₀) / a, by positivity, by positivity, fun f hf => ?_⟩
  have hf' := (memHsN_iff_memWs 1 _ (memL2N_toWf f)).mpr (by rwa [wfToL2_toWf])
  obtain ⟨h1, h2⟩ := hk K hK (toWf f) hf'
  obtain ⟨h3, h4⟩ := hab f hf
  constructor
  · rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * b)]
    calc wsNormSq 1 f ≤ b * normHsSqN 1 (toWf f) := h4
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
  · refine h2.trans ?_
    calc (2 + K + K₀) * normHsSqN 1 (toWf f)
        = ((2 + K + K₀) / a) * (a * normHsSqN 1 (toWf f)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- For every positive real power, the weighted form energy is equivalent to the
summed squared weak-derivative norms of the state and its total-momentum power.
The constants are even uniform in the power. The zero-order energy is the single
form in `position_form_norm_bounds`. -/
theorem position_weighted_form_norm_bounds [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee) :
    ∃ K₀ ≥ (0 : ℝ), ∀ K ≥ K₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (s : ℝ) (f h : X), HasTotalMomMultiplier (fun q => (√(kSq q)) ^ s) f h →
        MemWs 1 f → MemWs 1 h →
        let energy := rgQf Vee K (toWf f) + rgQf Vee K (rgMul (fun q => (√(kSq q)) ^ s) (toWf f))
        c * (wsNormSq 1 f + wsNormSq 1 h) ≤ energy ∧ energy ≤ C * (wsNormSq 1 f + wsNormSq 1 h) := by
  obtain ⟨K₀, hK₀, hk⟩ := position_form_norm_bounds (N := N) hV
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨c, C, hc, hC, hb⟩ := hk K hK
  refine ⟨c, C, hc, hC, fun s f h hh hf hm => ?_⟩
  dsimp only
  rw [← (hasTotalMomMultiplier_iff _ _ _).mp hh, mul_add, mul_add]
  exact ⟨add_le_add (hb f hf).1 (hb h hm).1, add_le_add (hb f hf).2 (hb h hm).2⟩

/-- Under the paper's normalization that the unshifted Hamiltonian is bounded
below by one, its unshifted form defines the same position Sobolev norm. Applying
this bound to both terms of the weighted energy gives the printed normalization. -/
theorem position_unshifted_form_norm_bounds [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee)
    (hlower : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee 0 u) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : X, MemWs 1 f →
      c * wsNormSq 1 f ≤ rgQf Vee 0 (toWf f) ∧ rgQf Vee 0 (toWf f) ≤ C * wsNormSq 1 f := by
  obtain ⟨K, hK, h⟩ := position_form_norm_bounds (N := N) hV
  obtain ⟨c, C, hc, hC, hb⟩ := h K le_rfl
  have hk : 0 < 1 + K := by linarith
  refine ⟨c / (1 + K), C, div_pos hc hk, hC, fun f hf => ?_⟩
  have hm := (memHsN_iff_memWs 1 _ (memL2N_toWf f)).mpr (by rwa [wfToL2_toWf])
  obtain ⟨hlo, hup⟩ := hb f hf
  rw [rgQf_shift hm K 0, sub_zero] at hlo hup
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_left (hlower _ hm) hK]
  · exact (le_add_of_nonneg_right (mul_nonneg hK (ne_normL2SqN_nonneg _))).trans hup

end DFT.Continuum.Torus.TimeDependent.Density
