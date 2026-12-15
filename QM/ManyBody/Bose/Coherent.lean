/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Analytic.Uniqueness
import ForMathlib.Analysis.InnerProductSpace.GramIsometry

/-!
# The coherent vectors of one bosonic mode

## Main results

* `inner_coherent` and `coherent_total` compute the Gram kernel and prove totality.
* `displace_coherent` realizes translation with the Weyl factor by a unitary.
-/

namespace QM.ManyBody.BoseMode

open Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- The full single-mode number space. -/
abbrev Ladder := ↥(lp (fun _ : ℕ => ℂ) 2)

/-- Square root of a factorial as a complex scalar. -/
def rootFact (n : ℕ) : ℂ := Real.sqrt (n.factorial : ℝ)

lemma rootFact_ne (n : ℕ) : rootFact n ≠ 0 := by
  have hn := Nat.factorial_pos n
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.sqrt_pos_of_pos (by exact_mod_cast hn : 0 < (n.factorial : ℝ))).ne'

lemma rootFact_sq (n : ℕ) : rootFact n ^ 2 = (n.factorial : ℂ) := by
  rw [rootFact, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

private lemma mem (z : ℂ) : Memℓp (fun n => z ^ n / rootFact n) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  refine (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2)).summable.congr fun n => ?_
  have h := congrArg norm (rootFact_sq n)
  simp only [norm_pow, Complex.norm_natCast] at h
  norm_num [norm_div, norm_pow, div_pow, h, ← pow_mul, mul_comm]

/-- Unnormalized coherent vector. -/
def coherent (z : ℂ) : Ladder := ⟨_, mem z⟩

@[simp] lemma coherent_apply (z : ℂ) (n : ℕ) :
    coherent z n = z ^ n / rootFact n := rfl

theorem inner_coherent (z w : ℂ) :
    ⟪coherent z, coherent w⟫_ℂ = Complex.exp (conj z * w) := by
  rw [Complex.exp_eq_exp_ℂ]
  apply (lp.hasSum_inner (𝕜 := ℂ) (coherent z) (coherent w)).unique
  refine (NormedSpace.expSeries_div_hasSum_exp (conj z * w)).congr_fun fun n => ?_
  rw [RCLike.inner_apply, coherent_apply, coherent_apply]
  have h : conj (rootFact n) = rootFact n := Complex.conj_ofReal _
  simp only [map_div₀, map_pow]
  rw [h, div_mul_div_comm, ← pow_two, rootFact_sq, mul_pow, mul_comm]

private lemma analytic {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z, HasSum (fun n => a n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  refine ⟨1, ?_, by norm_num, fun {z} _ => ?_⟩
  · have hs : Summable a := by simpa using (h 1).summable
    simpa using (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable
      (r := 1) (by simpa [FormalMultilinearSeries.ofScalars_norm] using hs.norm)
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h z

lemma coefficients {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z, HasSum (fun n => a n * z ^ n) (f z))
    (k : ∀ z, HasSum (fun n => b n * z ^ n) (f z)) : a = b :=
  (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ a b).mp
    ((analytic h).eq_formalMultilinearSeries (analytic k))

lemma coherent_series (v : Ladder) (z : ℂ) :
    HasSum (fun n => (conj (v n) / rootFact n) * z ^ n) ⟪v, coherent z⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) v (coherent z)).congr_fun fun n => ?_
  rw [RCLike.inner_apply, coherent_apply]
  ring

theorem coherent_total :
    (span ℂ (Set.range coherent)).topologicalClosure = ⊤ := by
  apply topologicalClosure_eq_top_iff.mpr
  apply eq_bot_iff.mpr
  intro v hv
  have he (z : ℂ) : ⟪v, coherent z⟫_ℂ = 0 :=
    (mem_orthogonal' _ _).mp hv _ (subset_span (Set.mem_range_self z))
  have hs (z : ℂ) := coherent_series v z
  simp_rw [he] at hs
  have hc := coefficients (f := fun _ => 0) (b := fun _ => 0) hs (by intro z; simp)
  change v = 0
  apply lp.ext
  funext n
  have h : conj (v n) / rootFact n = 0 := congrFun hc n
  simpa [rootFact_ne] using h

/-- Scalar factor in the displacement of an unnormalized coherent vector. -/
def factor (φ z : ℂ) := Complex.exp (-(conj φ * φ) / 2 - conj φ * z)

private def shifted (φ z : ℂ) := factor φ z • coherent (z + φ)

private lemma shifted_gram (φ z w : ℂ) :
    ⟪coherent z, coherent w⟫_ℂ = ⟪shifted φ z, shifted φ w⟫_ℂ := by
  rw [shifted, shifted, inner_smul_left, inner_smul_right, inner_coherent, inner_coherent,
    factor, factor, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_ofNat, starRingEnd_self_apply]
  ring

private lemma shifted_total (φ : ℂ) :
    (span ℂ (Set.range (shifted φ))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← coherent_total]
  apply topologicalClosure_mono
  apply span_le.mpr
  rintro _ ⟨z, rfl⟩
  have h : shifted φ (z - φ) ∈ span ℂ (Set.range (shifted φ)) :=
    subset_span (Set.mem_range_self _)
  have hn : factor φ (z - φ) ≠ 0 := Complex.exp_ne_zero _
  have hx := Submodule.smul_mem _ (factor φ (z - φ))⁻¹ h
  simpa [shifted, inv_smul_smul₀ hn] using hx

private theorem exists_displace (φ : ℂ) :
    ∃ U : Ladder ≃ₗᵢ[ℂ] Ladder, ∀ z, U (coherent z) = shifted φ z :=
  Matrix.exists_unitary_of_total_gram _ _ (shifted_gram φ) coherent_total (shifted_total φ)

/-- Weyl displacement on the whole Hilbert space. -/
def displace (φ : ℂ) := (exists_displace φ).choose

theorem displace_coherent (φ z : ℂ) :
    displace φ (coherent z) = factor φ z • coherent (z + φ) :=
  (exists_displace φ).choose_spec z

end
end QM.ManyBody.BoseMode
