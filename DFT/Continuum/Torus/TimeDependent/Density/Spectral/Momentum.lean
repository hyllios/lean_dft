/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.ODE

/-!
# Total-momentum symbols and interacting spectral cutoffs

## Main results

Bounded real symbols commute with the energy cutoff. Each cutoff sector has bounded
total-momentum support, and the corresponding current has bounded momentum support as well.
All declarations are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp InnerProductSpace ComplexConjugate

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hV : VeeAssumption Vee)

local notation3 "X" => ↥(b.energyProjection E hf L).range

omit [NeZero N] in
private theorem symbol_mem_lp {a : Wf N D} : Memℓp a 2 ↔ MemL2N a := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [MemL2N]

omit [NeZero N] in
private theorem symbol_norm_sq (x : ℓ²(Fin N → Mom D, ℂ)) : ‖x‖ ^ 2 = normL2SqN x := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

omit [NeZero N] in
private theorem symbol_inner (x y : exchangeSector N D fermionic) :
    inner ℂ x y = innerN x.val y.val := by
  change inner ℂ x.val y.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

/-- Multiplication by a bounded real function of total momentum on the exchange sector. -/
noncomputable def sectorSymbol (g : Mom D → ℝ) {G : ℝ} (hg : ∀ q, |g q| ≤ G) :
    exchangeSector N D fermionic →L[ℂ] exchangeSector N D fermionic := by
  let S := exchangeSector N D fermionic
  have hb (x : S) : MemL2N (rgMul g x.val) ∧
      normL2SqN (rgMul g x.val) ≤ G ^ 2 * normL2SqN x.val := by
    have h := rg_rgMul_weighted hg (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (Φ := (x.val : Wf N D)) (by simpa [MemL2N] using symbol_mem_lp.1 x.val.prop)
    simpa [MemL2N, normL2SqN] using h
  let T (x : S) : S :=
    ⟨⟨rgMul g x.val, symbol_mem_lp.2 (hb x).1⟩, rg_isSymm_rgMul g x.prop⟩
  let A : S →ₗ[ℂ] S :=
    { toFun := T
      map_add' := fun x y => by
        apply Subtype.ext
        apply lp.ext
        funext p
        change (g (totalMom p) : ℂ) * (x.val p + y.val p) = _
        exact mul_add _ _ _
      map_smul' := fun c x => by
        apply Subtype.ext
        apply lp.ext
        exact rgMul_smul g c x.val }
  apply A.mkContinuous G
  intro x
  change ‖(T x).val‖ ≤ G * ‖x.val‖
  have hg0 : 0 ≤ G := (abs_nonneg (g 0)).trans (hg 0)
  refine le_of_sq_le_sq ?_ (mul_nonneg hg0 (norm_nonneg _))
  rw [mul_pow, symbol_norm_sq, symbol_norm_sq]
  exact (hb x).2

/-- The sector multiplier acts coefficientwise. -/
theorem sectorSymbol_apply (g : Mom D → ℝ) {G : ℝ} (hg : ∀ q, |g q| ≤ G)
    (x : exchangeSector N D fermionic) :
    ⇑((sectorSymbol g hg x).val) = rgMul g x.val := by
  rfl

include he hV in
private theorem symbol_basis_orthogonal (g : Mom D → ℝ) {G : ℝ} (hg : ∀ q, |g q| ≤ G)
    {i j : ι} (hne : E i ≠ E j) :
    inner ℂ (b i) (sectorSymbol g hg (b j)) = 0 := by
  rw [symbol_inner, sectorSymbol_apply]
  let v := rgMul g (b j).val
  have hv : MemHsN 2 v := (rg_rgMul_weighted hg
    (w := fun p => 1 + kSqN p ^ 2) (fun p => by positivity) (he j).1).1
  have heig : hamAct Vee 0 v = (E j : ℂ) • v := by
    have hm := rg_hamK_rgMul Vee 0 g (b j).val
    simpa only [hamK, Complex.ofReal_zero, zero_smul, add_zero, (he j).2, rgMul_smul] using hm
  have h := ne_ham0_sym hV (he i).1 hv
  rw [heig, (he i).2, ne_inner_smul_left, ne_inner_smul_right, Complex.conj_ofReal] at h
  have hn : (E j : ℂ) ≠ (E i : ℂ) := by exact_mod_cast hne.symm
  exact (mul_eq_mul_right_iff.mp h).resolve_left hn

include he hV in
/-- Momentum symbols commute with energy cutoffs, including within degenerate eigenspaces. -/
theorem spectral_symbol_commute (g : Mom D → ℝ) {G : ℝ} (hg : ∀ q, |g q| ≤ G)
    (x : exchangeSector N D fermionic) :
    sectorSymbol g hg (b.energyProjection E hf L x) =
      b.energyProjection E hf L (sectorSymbol g hg x) := by
  classical
  let U := b.energySubspace E L
  let T := sectorSymbol (fermionic := fermionic) g hg (N := N)
  let := b.finiteDimensional_energySubspace E L (hf L)
  have hs (u v : exchangeSector N D fermionic) : inner ℂ (T u) v = inner ℂ u (T v) := by
    simp only [symbol_inner, T, sectorSymbol_apply, rg_inner_rgMul]
  have hinv : U ≤ U.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change T (b j) ∈ U
    have hfix : b.energyProjection E hf L (T (b j)) = T (b j) := by
      apply b.repr.injective
      apply lp.ext
      funext i
      rw [b.energyProjection_apply, b.repr_apply_apply]
      by_cases hi : i ∈ (hf L).toFinset
      · exact b.orthonormal.inner_right_sum _ hi
      · have hne : E i ≠ E j := by
          intro hij
          exact hi ((hf L).mem_toFinset.mpr (show E i ≤ L from hij ▸ hj))
        have h0 := symbol_basis_orthogonal b E he hV g hg hne
        rw [b.repr_apply_apply, h0]
        simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, hi]
    exact U.starProjection_eq_self_iff.mp hfix
  change T (U.starProjection x) = U.starProjection (T x)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hinv (by exact (U.orthogonalProjectionOnto x).prop)
  · intro w hw
    rw [← map_sub, hs]
    exact Submodule.starProjection_inner_eq_zero x _ (hinv hw)

include he hV in
private theorem spectral_fiber_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : X) p, x.val.val p ≠ 0 → kSq (totalMom p) ≤ B := by
  classical
  obtain ⟨C, hC, hc⟩ := spectralCutoff_weighted_range b E hf he hV L 2 (by norm_num)
  refine ⟨C, hC.le, ?_⟩
  intro x p hp
  let q := totalMom p
  let g (r : Mom D) : ℝ := if r = q then 1 else 0
  have hg (r) : |g r| ≤ 1 := by simp [g]; split <;> norm_num
  let y := sectorSymbol g hg x.val
  have hy : y ∈ (b.energyProjection E hf L).range := by
    obtain ⟨z, hz⟩ := x.prop
    exact ⟨sectorSymbol g hg z, (spectral_symbol_commute b E hf L he hV g hg z).symm.trans
      (congrArg (sectorSymbol g hg) hz)⟩
  have ey : (y.val : Wf N D) = rgMul g x.val.val := sectorSymbol_apply g hg x.val
  have hny : y.val p ≠ 0 := by
    rw [show y.val p = rgMul g x.val.val p from congrFun ey p]
    simpa [rgMul, g, q] using hp
  have hpos : 0 < normL2SqN y.val := (sq_pos_of_pos (norm_pos_iff.mpr hny)).trans_le
    ((symbol_mem_lp.1 y.val.prop).le_tsum p (fun i _ => sq_nonneg _))
  have hconst : rgMul (fun r => 1 + kSq r) y.val = (1 + kSq q) • (y.val : Wf N D) := by
    funext i
    by_cases h : totalMom i = q
    · simp [rgMul, h, Complex.real_smul]
    · have hz : y.val i = 0 := by simp [ey, rgMul, g, h]
      simp [rgMul, hz]
  have h := hc y hy
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at h
  have hh := (ne_normL2SqN_le_H2 h.1).trans h.2
  rw [hconst, nx_normL2SqN_rsmul] at hh
  change _ ≤ C * ‖y.val‖ ^ 2 at hh
  rw [symbol_norm_sq] at hh
  have := le_of_mul_le_mul_right hh hpos
  nlinarith [kSq_nonneg q, sq_nonneg (kSq q)]

private theorem spectral_current_support {a : Wf N D} {B : ℝ}
    (ha : ∀ p, a p ≠ 0 → kSq (totalMom p) ≤ B) {q : Mom D}
    (hq : divCurrent a q ≠ 0) : kSq q ≤ 4 * B := by
  by_contra! hgt
  apply hq
  have hzero (p : Fin N → Mom D) :
      a p = 0 ∨ a (Function.update p 0 (p 0 + q)) = 0 := by
    by_contra! hn
    have hp := ha p hn.1
    have hs := ha _ hn.2
    rw [update_zero_add, totalMom_add_single] at hs
    have hd := kSq_sub_le (totalMom p + q) (totalMom p)
    rw [add_sub_cancel_left] at hd
    linarith
  have hz₁ : rhoBil a (lapOne a) q = 0 := by
    unfold rhoBil
    suffices hh : ∀ p, conj (a p) * lapOne a (Function.update p 0 (p 0 + q)) = 0 by
      simp only [hh, tsum_zero, mul_zero]
    intro p
    rcases hzero p with h | h <;> simp [lapOne, h]
  have hz₂ : rhoBil (lapOne a) a q = 0 := by
    unfold rhoBil
    suffices hh : ∀ p, conj (lapOne a p) * a (Function.update p 0 (p 0 + q)) = 0 by
      simp only [hh, tsum_zero, mul_zero]
    intro p
    rcases hzero p with h | h <;> simp [lapOne, h]
  simp [divCurrent, hz₁, hz₂]

include he hV in
/-- A single positive cutoff recovers the exact symbol on every occupied total momentum and
every nonzero Fourier coefficient of the associated current divergence throughout the range. -/
theorem spectral_symbol_cutoff :
    ∃ M : ℝ, 0 < M ∧ ∀ x : X,
      (∀ p, x.val.val p ≠ 0 → rgB M (totalMom p) = kSq (totalMom p)) ∧
      ∀ q, divCurrent x.val.val q ≠ 0 → rgB M q = kSq q := by
  obtain ⟨B, hB, hb⟩ := spectral_fiber_bound b E hf L he hV
  refine ⟨1 + 2 * B, by positivity, fun x => ⟨?_, ?_⟩⟩
  · intro p hp
    exact min_eq_left (by nlinarith [hb x p hp, sq_nonneg B])
  · intro q hq
    exact min_eq_left (by nlinarith [spectral_current_support (hb x) hq, sq_nonneg B])

end DFT.Continuum.Torus.TimeDependent.Density
