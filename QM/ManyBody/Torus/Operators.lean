/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.VeeOpN
import Mathlib.Algebra.Order.Chebyshev
import QM.ManyBody.Torus.OneBody
import QM.ManyBody.Torus.ForceBalance
import ForMathlib.Analysis.Normed.WeightedL2
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.GroupTheory.Perm.FinPairs
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# Operator facts shared by the energy steps: pairings, one-body products, `V_ee`, `H₀`

Momentum-space facts used both by the energy step of Lemma 3.11 (`NLSEnergy*.lean`) and by the
regularized energy of Lemma 3.8 (`Regularity*.lean`) of arXiv:2611.22942, and by the Galerkin
proof of Lemma 3.9 (`NLSExists*.lean`). The three families had identical copies of these lemmas;
the `NLSEnergy*` copies (prefix `ne_`) are kept here and the others were removed.

* Pairings `⟨a, b⟩ = ∑ conj â b̂` (`innerN`): additivity, Cauchy–Schwarz, conjugate symmetry.
* The one-body product in the coordinate of particle `j`, for nonnegative sequences,
  `neMulJ j f b (p⃗) = ∑_q f(q) b(p⃗ - q e_j)`, and `ne_rhoJ_bound`:
  `(∑ a · neMulJ j f b)² ≤ C ‖⟨𝒫⟩^{s₁} a‖²₂ ‖f‖²₂ ‖⟨𝒫⟩^{s₂} b‖²₂`, `s₁ + s₂ > D/2`
  (Lemma 3.3 moved from particle `1` to particle `j`; from `rhoAbs_bound`).
* The interaction `∑_{j<k} V_ee(x_j - x_k)` (`veeAct`): each pair is the two-body operator `𝒱`
  of `VeeOpN.lean` after relabelling, which gives `ne_veeAct_bound` (`H¹ → L²`) and
  `ne_veeAct_sym` (symmetry).
* `ne_ham0_sym`, `ne_ham0_bound`: `H₀ = -Δ + V_ee` is symmetric and `‖H₀ a‖²₂ ≤ C ‖a‖²_{H²}`.
* `ne_quad_deriv`: for an operator `A` that is additive, bounded `H² → L²` and symmetric on `H²`,
  and `δ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)`, the function `t ↦ Re ⟨δ, A δ⟩` is continuous on `[0,T]`
  with derivative `2 Re ⟨∂ₜδ, A δ⟩`. This is the elementary product rule: no Lions–Magenes
  argument is needed, because `A δ(t)` is continuous in `L²` and the symmetry moves `A` off the
  difference quotient.
* The one-body potential on particle `j` (`neMj`, `ne_potAct_eq_sum`) and `⟨𝒫⟩⁴ ≤ 2N²(1 + |p⃗|⁴)`
  (`ne_totWeight_two_le`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

section
variable {N D : ℕ}

/-- Multiplication by a real function `g(P)` of the total momentum `P = ∑ⱼ pⱼ`. -/
noncomputable def rgMul (g : Mom D → ℝ) (Φ : Wf N D) : Wf N D := fun p =>
  (g (totalMom p) : ℂ) * Φ p

end

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Elementary facts -/

theorem ne_totWeight_nonneg (s : ℝ) (p : Fin N → Mom D) : 0 ≤ totWeight s p :=
  Real.rpow_nonneg (bracket_pos _).le s

/-- The total momentum does not depend on the labelling of the particles. -/
theorem ne_totalMom_comp (σ : Equiv.Perm (Fin N)) (p : Fin N → Mom D) :
    totalMom (p ∘ σ) = totalMom p := by
  simp only [totalMom, Function.comp_apply]
  exact Equiv.sum_comp σ (fun j => p j)

theorem ne_totWeight_comp (σ : Equiv.Perm (Fin N)) (s : ℝ) (p : Fin N → Mom D) :
    totWeight s (p ∘ σ) = totWeight s p := by
  simp only [totWeight, ne_totalMom_comp]

/-- `totWeight 0 = 1`. -/
theorem ne_totWeight_zero (p : Fin N → Mom D) : totWeight 0 p = 1 := by
  simp [totWeight]

/-- `∑ⱼ (V - V')(x_j) Φ = ∑ⱼ V(x_j) Φ - ∑ⱼ V'(x_j) Φ`. -/
theorem ne_potAct_sub_left {V V' : Fn D} (hV : Summable fun q => ‖V q‖ ^ 2)
    (hV' : Summable fun q => ‖V' q‖ ^ 2) {Φ : Wf N D} (hΦ : MemL2N Φ) :
    potAct (V - V') Φ = potAct V Φ - potAct V' Φ := by
  funext p
  simp only [potAct, Pi.sub_apply, sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinj : Function.Injective fun q : Mom D => Function.update p j (p j - q) := by
    intro q₁ q₂ h
    have := congrFun h j
    simpa using this
  exact (fb_summable_slice hV hΦ hinj).tsum_sub (fb_summable_slice hV' hΦ hinj)

/-! ## Pairings -/

theorem ne_summable_inner {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) :
    Summable fun p => conj (a p) * b p := by
  refine Summable.of_norm_bounded ((ForMathlib.summable_mul_and_tsum_mul_sq_le
    (f := fun p => ‖a p‖) (g := fun p => ‖b p‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) ha hb).1) fun p => ?_
  simp

theorem ne_inner_add_right {a b c : Wf N D} (hab : Summable fun p => conj (a p) * b p)
    (hac : Summable fun p => conj (a p) * c p) :
    innerN a (b + c) = innerN a b + innerN a c := by
  simp only [innerN, Pi.add_apply, mul_add]
  exact hab.tsum_add hac

theorem ne_inner_sub_right {a b c : Wf N D} (hab : Summable fun p => conj (a p) * b p)
    (hac : Summable fun p => conj (a p) * c p) :
    innerN a (b - c) = innerN a b - innerN a c := by
  simp only [innerN, Pi.sub_apply, mul_sub]
  exact hab.tsum_sub hac

theorem ne_inner_add_left {a b c : Wf N D} (hac : Summable fun p => conj (a p) * c p)
    (hbc : Summable fun p => conj (b p) * c p) :
    innerN (a + b) c = innerN a c + innerN b c := by
  simp only [innerN, Pi.add_apply, map_add, add_mul]
  exact hac.tsum_add hbc

theorem ne_inner_sub_left {a b c : Wf N D} (hac : Summable fun p => conj (a p) * c p)
    (hbc : Summable fun p => conj (b p) * c p) :
    innerN (a - b) c = innerN a c - innerN b c := by
  simp only [innerN, Pi.sub_apply, map_sub, sub_mul]
  exact hac.tsum_sub hbc

/-- `⟨a, b⟩ = conj ⟨b, a⟩`. -/
theorem ne_inner_conj (a b : Wf N D) : innerN a b = conj (innerN b a) := by
  simp only [innerN, Complex.conj_tsum, map_mul, Complex.conj_conj]
  exact tsum_congr fun p => mul_comm _ _

/-- `⟨a, a⟩ = ‖a‖²`. -/
theorem ne_inner_self (a : Wf N D) : innerN a a = ((normL2SqN a : ℝ) : ℂ) := by
  simp only [innerN, normL2SqN, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.conj_mul']
  push_cast
  ring

/-- Cauchy–Schwarz: `|⟨a, b⟩| ≤ ‖a‖ ‖b‖`. -/
theorem ne_norm_inner_le {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) :
    ‖innerN a b‖ ≤ √(normL2SqN a) * √(normL2SqN b) := by
  have h := norm_pairS_le ha hb 0
  have e : pairS 0 a b = innerN a b := by simp [pairS, innerN]
  rwa [e] at h

/-- `⟨a, c b⟩ = c ⟨a, b⟩`. -/
theorem ne_inner_smul_right (a b : Wf N D) (c : ℂ) : innerN a (c • b) = c * innerN a b := by
  simp only [innerN, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun p => by ring

/-- `⟨c a, b⟩ = conj c ⟨a, b⟩`. -/
theorem ne_inner_smul_left (a b : Wf N D) (c : ℂ) : innerN (c • a) b = conj c * innerN a b := by
  simp only [innerN, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun p => by ring

/-- `H²` functions are in `L²`, with `‖a‖² ≤ ‖a‖²_{H²}`. -/
theorem ne_normL2SqN_le_H2 {a : Wf N D} (ha : MemHsN 2 a) : normL2SqN a ≤ normHsSqN 2 a :=
  Summable.tsum_le_tsum (fun p => le_mul_of_one_le_left (sq_nonneg _)
    (by have := sq_nonneg (kSqN p); linarith)) ha.memL2N ha

/-! ## One-body products in the coordinate of particle `j` -/

section OneBody

variable [NeZero N]

/-- The one-body product of nonnegative sequences in the coordinate of particle `j`:
`∑_q f(q) b(p⃗ - q e_j)`. -/
noncomputable def neMulJ (j : Fin N) (f : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ)
    (p : Fin N → Mom D) : ℝ :=
  ∑' q, f q * b (Function.update p j (p j - q))

omit [NeZero N] in
theorem ne_neMulJ_nonneg (j : Fin N) {f : Mom D → ℝ} {b : (Fin N → Mom D) → ℝ}
    (hf : ∀ q, 0 ≤ f q) (hb : ∀ p, 0 ≤ b p) (p : Fin N → Mom D) : 0 ≤ neMulJ j f b p :=
  tsum_nonneg fun q => mul_nonneg (hf q) (hb _)

/-- `neMulJ j` is `mulAbs` (particle `0`) after relabelling `0 ↔ j`. -/
theorem ne_neMulJ_swap (j : Fin N) (f : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ)
    (p : Fin N → Mom D) :
    neMulJ j f b (p ∘ Equiv.swap (0 : Fin N) j)
      = mulAbs f (fun r => b (r ∘ Equiv.swap (0 : Fin N) j)) p := by
  simp only [neMulJ, mulAbs, ne_comp_swap_apply]
  refine tsum_congr fun q => ?_
  rw [ne_update_swap]

/-- **Lemma 3.3 in the coordinate of particle `j`**, as a trilinear bound for nonnegative
sequences: `(∑_{p⃗} a(p⃗) ∑_q f(q) b(p⃗ - q e_j))² ≤ C ‖⟨𝒫⟩^{s₁} a‖²₂ ‖f‖²₂ ‖⟨𝒫⟩^{s₂} b‖²₂` for
`s₁, s₂ ≥ 0`, `s₁ + s₂ > D/2`. -/
theorem ne_rhoJ_bound {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (j : Fin N) (a : (Fin N → Mom D) → ℝ) (f : Mom D → ℝ)
      (b : (Fin N → Mom D) → ℝ), (∀ p, 0 ≤ a p) → (∀ q, 0 ≤ f q) → (∀ p, 0 ≤ b p) →
      Summable (fun p => totWeight s₁ p * a p ^ 2) → Summable (fun q => f q ^ 2) →
      Summable (fun p => totWeight s₂ p * b p ^ 2) →
      (∀ p, Summable fun q => f q * b (Function.update p j (p j - q))) ∧
      Summable (fun p => a p * neMulJ j f b p) ∧
      (∑' p, a p * neMulJ j f b p) ^ 2
        ≤ C * totNormSq s₁ a * (∑' q, f q ^ 2) * totNormSq s₂ b := by
  obtain ⟨C, hC, hr⟩ := rhoAbs_bound (N := N) (D := D) (s := 0) (by simpa using h₁)
    (by simpa using h₂) (by simpa using hsum)
  refine ⟨C, hC, fun j a f b ha0 hf0 hb0 hA hF hB => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  let e := fbPermEquiv (D := D) (Equiv.swap (0 : Fin N) j)
  let aτ : (Fin N → Mom D) → ℝ := fun r => a (e r)
  let bτ : (Fin N → Mom D) → ℝ := fun r => b (e r)
  have hwτ : ∀ (s : ℝ) (g : (Fin N → Mom D) → ℝ) (p : Fin N → Mom D),
      totWeight s p * g (e p) ^ 2 = totWeight s (e p) * g (e p) ^ 2 := fun s g p => by
    simp only [e, ne_fbPermEquiv_apply, ne_totWeight_comp]
  have hAτ : Summable fun p => totWeight s₁ p * aτ p ^ 2 :=
    (e.summable_iff.mpr hA).congr fun p => (hwτ s₁ a p).symm
  have hBτ : Summable fun p => totWeight s₂ p * bτ p ^ 2 :=
    (e.summable_iff.mpr hB).congr fun p => (hwτ s₂ b p).symm
  have hnA : totNormSq s₁ aτ = totNormSq s₁ a := by
    simp only [totNormSq, aτ, hwτ s₁ a]
    exact e.tsum_eq (fun p => totWeight s₁ p * a p ^ 2)
  have hnB : totNormSq s₂ bτ = totNormSq s₂ b := by
    simp only [totNormSq, bτ, hwτ s₂ b]
    exact e.tsum_eq (fun p => totWeight s₂ p * b p ^ 2)
  obtain ⟨hpt, hsm, hle⟩ := hr aτ bτ (fun _ => ha0 _) (fun _ => hb0 _) hAτ hBτ
  have hR : ∀ q, (Summable fun p => a p * b (Function.update p j (p j - q))) ∧
      ∑' p, a p * b (Function.update p j (p j - q)) = rhoAbs aτ bτ (-q) / N := by
    intro q
    have hc : ∀ p, a (e p) * b (Function.update (e p) j (e p j - q))
        = aτ p * bτ (Function.update p 0 (p 0 + -q)) := by
      intro p
      simp only [aτ, bτ, e, ne_fbPermEquiv_apply]
      rw [ne_update_swap, ne_comp_swap_apply, sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      exact (hpt (-q)).congr fun p => (hc p).symm
    · rw [← e.tsum_eq (fun p => a p * b (Function.update p j (p j - q))), tsum_congr hc,
        rhoAbs]
      exact (mul_div_cancel_left₀ _ hN0).symm
  let R : Mom D → ℝ := fun q => ∑' p, a p * b (Function.update p j (p j - q))
  have hrho0 : ∀ m, 0 ≤ rhoAbs aτ bτ m := fun m =>
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun p => mul_nonneg (ha0 _) (hb0 _))
  have hR0 : ∀ q, 0 ≤ R q := fun q => tsum_nonneg fun p => mul_nonneg (ha0 _) (hb0 _)
  have hRle : ∀ q, R q ^ 2 ≤ (1 + kSq (-q) ^ 0) * rhoAbs aτ bτ (-q) ^ 2 := fun q => by
    have h1 : R q ≤ rhoAbs aτ bτ (-q) := by
      change ∑' p, a p * b (Function.update p j (p j - q)) ≤ _
      rw [(hR q).2]
      exact div_le_self (hrho0 _) hN1
    have h2 := pow_le_pow_left₀ (hR0 q) h1 2
    have h3 := sq_nonneg (rhoAbs aτ bτ (-q))
    simp only [pow_zero]
    linarith
  have hsmneg : Summable fun q => (1 + kSq (-q) ^ 0) * rhoAbs aτ bτ (-q) ^ 2 :=
    (Equiv.neg (Mom D)).summable_iff.mpr hsm
  have hRsq : Summable fun q => R q ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hRle hsmneg
  have hRsum : ∑' q, R q ^ 2 ≤ C * totNormSq s₁ a * totNormSq s₂ b := by
    refine (Summable.tsum_le_tsum hRle hRsq hsmneg).trans ?_
    have hneg := (Equiv.neg (Mom D)).tsum_eq (fun m => (1 + kSq m ^ 0) * rhoAbs aτ bτ m ^ 2)
    simp only [Equiv.neg_apply] at hneg
    rw [hneg, ← hnA, ← hnB]
    exact hle
  obtain ⟨hfR, hfRle⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le hf0 hR0 hF hRsq
  let G : Mom D × (Fin N → Mom D) → ℝ := fun x =>
    f x.1 * (a x.2 * b (Function.update x.2 j (x.2 j - x.1)))
  have hG0 : 0 ≤ G := fun x => mul_nonneg (hf0 _) (mul_nonneg (ha0 _) (hb0 _))
  have hcol : ∀ q, ∑' p, G (q, p) = f q * R q := fun q => by
    change ∑' p, f q * (a p * b (Function.update p j (p j - q)))
      = f q * ∑' p, a p * b (Function.update p j (p j - q))
    exact tsum_mul_left
  have hG : Summable G := (summable_prod_of_nonneg hG0).mpr
    ⟨fun q => (hR q).1.mul_left (f q), hfR.congr fun q => (hcol q).symm⟩
  have hrow : ∀ p, ∑' q, G (q, p) = a p * neMulJ j f b p := fun p => by
    change ∑' q, f q * (a p * b (Function.update p j (p j - q)))
      = a p * ∑' q, f q * b (Function.update p j (p j - q))
    rw [← tsum_mul_left]
    exact tsum_congr fun q => by ring
  have hGs : Summable fun x : (Fin N → Mom D) × Mom D => G (x.2, x.1) := hG.prod_symm
  have hS : Summable fun p => ∑' q, G (q, p) :=
    ((summable_prod_of_nonneg (f := fun x : (Fin N → Mom D) × Mom D => G (x.2, x.1))
      (fun x => hG0 _)).mp hGs).2
  have hG' : Summable (Function.uncurry fun q p => G (q, p)) := hG
  have hcomm : ∑' p, ∑' q, G (q, p) = ∑' q, ∑' p, G (q, p) := hG'.tsum_comm
  refine ⟨fun p => ne_slice_summable hf0 hb0 hF
    (ne_summable_sq_of_weight (ne_one_le_totWeight h₂) hB) j p,
    hS.congr hrow, ?_⟩
  rw [← tsum_congr hrow, hcomm, tsum_congr hcol]
  calc (∑' q, f q * R q) ^ 2 ≤ (∑' q, f q ^ 2) * ∑' q, R q ^ 2 := hfRle
    _ ≤ (∑' q, f q ^ 2) * (C * totNormSq s₁ a * totNormSq s₂ b) :=
        mul_le_mul_of_nonneg_left hRsum (tsum_nonneg fun _ => sq_nonneg _)
    _ = C * totNormSq s₁ a * (∑' q, f q ^ 2) * totNormSq s₂ b := by ring

end OneBody

/-! ## The interaction `∑_{j<k} V_ee(x_j - x_k)` -/

section Pair

variable [NeZero N]

/-- The pair interaction `V(x_j - x_k)`: `∑_q V̂(q) Φ̂(p⃗ - q e_j + q e_k)`. -/
noncomputable def nePair (j k : Fin N) (V : Fn D) (Φ : Wf N D) : Wf N D := fun p =>
  ∑' q, V q * Φ (Function.update (Function.update p j (p j - q)) k (p k + q))

omit [NeZero N] in
theorem ne_veeAct_eq_sum (Vee : Fn D) (Φ : Wf N D) (p : Fin N → Mom D) :
    veeAct Vee Φ p = ∑ j, ∑ k, if j < k then nePair j k Vee Φ p else 0 := rfl

/-- After relabelling, the pair `(j, k)` is the pair `(0, 1)` of `vonOp`. -/
theorem ne_vonOp_perm (V : Fn D) (Φ : Wf N D) {j k : Fin N} {π : Equiv.Perm (Fin N)}
    (hj : π j = 0) (hk : π k = 1) :
    vonOp V (permWf π Φ) = permWf π (nePair j k V Φ) := by
  funext r
  simp only [vonOp, permWf, nePair, vonShift]
  refine tsum_congr fun q => ?_
  rw [Function.update_comp_equiv, Function.update_comp_equiv]
  have h0 : π.symm 0 = j := by rw [Equiv.symm_apply_eq, hj]
  have h1 : π.symm 1 = k := by rw [Equiv.symm_apply_eq, hk]
  simp only [h0, h1, Function.comp_apply, hj, hk]

variable {V : Fn D} (hreal : ∀ q, conj (V q) = V q) (heven : ∀ q, V (-q) = V q)
  (hV : MemL2 V) {C : ℝ} (hC0 : 0 ≤ C) (hC : VoFormBound V C)
include hreal heven hV hC0 hC

/-- `‖V(x_j - x_k) Φ‖²₂ ≤ C ‖Φ‖²_{H¹}`. -/
theorem ne_pair_bound {j k : Fin N} (hjk : j < k) {Φ : Wf N D} (hΦ : MemHsN 1 Φ) :
    Summable (fun p => ‖nePair j k V Φ p‖ ^ 2) ∧
      ∑' p, ‖nePair j k V Φ p‖ ^ 2 ≤ C * normHsSqN 1 Φ := by
  have h01 := ne_one_ne_zero_of_lt hjk
  obtain ⟨π, hj, hk⟩ := ne_exists_perm (ne_of_lt hjk) h01
  let e := fbPermEquiv (D := D) π
  have hw : ∀ r, (1 : ℝ) * ((1 + kSq (r 0)) * ‖permWf π Φ r‖ ^ 2)
      ≤ (1 + kSqN (e r) ^ 1) * ‖Φ (e r)‖ ^ 2 := by
    intro r
    simp only [one_mul, pow_one, e, ne_fbPermEquiv_apply, permWf, kSqN_comp_perm]
    gcongr
    exact kSq_le_kSqN r 0
  have hΦe : Summable fun r => (1 + kSqN (e r) ^ 1) * ‖Φ (e r)‖ ^ 2 :=
    e.summable_iff.mpr hΦ
  have hs : Summable fun r => (1 : ℝ) * ((1 + kSq (r 0)) * ‖permWf π Φ r‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun r => by
      rw [one_mul]; exact mul_nonneg (bracket_pos _).le (sq_nonneg _)) hw hΦe
  obtain ⟨hsum, hle⟩ := von_bound h01 hreal heven hV hC0 hC (W := fun _ => (1 : ℝ))
    (fun _ => one_pos) (fun _ _ => rfl) hs
  have hfun : ∀ r, ‖nePair j k V Φ (e r)‖ ^ 2 = 1 * ‖vonOp V (permWf π Φ) r‖ ^ 2 := fun r => by
    rw [one_mul, ne_vonOp_perm V Φ hj hk]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← e.summable_iff]
    exact hsum.congr fun r => (hfun r).symm
  · rw [← e.tsum_eq (fun p => ‖nePair j k V Φ p‖ ^ 2), tsum_congr hfun]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [normHsSqN, ← e.tsum_eq (fun p => (1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2)]
    exact Summable.tsum_le_tsum hw hs hΦe

/-- `V(x_j - x_k)` is symmetric: `⟨a, V b⟩ = ⟨V a, b⟩` for `a ∈ H¹`, `b ∈ L²`. -/
theorem ne_pair_sym {j k : Fin N} (hjk : j < k) {a b : Wf N D} (ha : MemHsN 1 a)
    (hb : MemL2N b) :
    Summable (fun p => conj (a p) * nePair j k V b p) ∧
      Summable (fun p => conj (nePair j k V a p) * b p) ∧
      innerN a (nePair j k V b) = innerN (nePair j k V a) b := by
  have h01 := ne_one_ne_zero_of_lt hjk
  obtain ⟨π, hj, hk⟩ := ne_exists_perm (ne_of_lt hjk) h01
  let e := fbPermEquiv (D := D) π
  have ha' : Summable fun r => (1 + kSq (r 0)) * ‖permWf π a r‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun r => mul_nonneg (bracket_pos _).le (sq_nonneg _))
      (fun r => ?_) (e.summable_iff.mpr ha)
    simp only [pow_one, e, Function.comp_apply, ne_fbPermEquiv_apply, permWf, kSqN_comp_perm]
    gcongr
    exact kSq_le_kSqN r 0
  have hb' : MemL2N (permWf π b) := (memL2N_permWf π b).mpr hb
  obtain ⟨s1, s2, hsym⟩ := von_sym h01 hreal heven hV hC0 hC ha' hb'
  have e1 : ∀ r, conj (permWf π a r) * vonOp V (permWf π b) r
      = conj (a (e r)) * nePair j k V b (e r) := fun r => by
    rw [ne_vonOp_perm V b hj hk]; rfl
  have e2 : ∀ r, conj (vonOp V (permWf π a) r) * permWf π b r
      = conj (nePair j k V a (e r)) * b (e r) := fun r => by
    rw [ne_vonOp_perm V a hj hk]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← e.summable_iff]
    exact (Summable.of_norm s1).congr e1
  · rw [← e.summable_iff]
    exact (Summable.of_norm s2).congr e2
  · rw [innerN, innerN, ← e.tsum_eq (fun p => conj (a p) * nePair j k V b p),
      ← e.tsum_eq (fun p => conj (nePair j k V a p) * b p), ← tsum_congr e1, ← tsum_congr e2]
    exact hsym

end Pair

section Vee

variable [NeZero N]

/-- **The interaction maps `H¹` to `L²`**: `‖∑_{j<k} V_ee(x_j - x_k) Φ‖²₂ ≤ C ‖Φ‖²_{H¹}`. -/
theorem ne_veeAct_bound {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ Φ : Wf N D, MemHsN 1 Φ →
      MemL2N (veeAct Vee Φ) ∧ normL2SqN (veeAct Vee Φ) ≤ C * normHsSqN 1 Φ := by
  obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
  have hVL : MemL2 Vee := hVee.summable_sq
  have hre : ∀ q, conj (Vee q) = Vee q := hVee.real
  refine ⟨(N : ℝ) * N * ((N : ℝ) * N * Cf), by positivity, fun Φ hΦ => ?_⟩
  have hS0 : 0 ≤ normHsSqN 1 Φ :=
    tsum_nonneg fun p => mul_nonneg (by have := kSqN_nonneg p; positivity) (sq_nonneg _)
  set g : Fin N → Fin N → (Fin N → Mom D) → ℝ := fun j k p =>
    if j < k then ‖nePair j k Vee Φ p‖ ^ 2 else 0 with hg
  have hgs : ∀ j k, Summable (g j k) ∧ ∑' p, g j k p ≤ Cf * normHsSqN 1 Φ := by
    intro j k
    by_cases hjk : j < k
    · obtain ⟨h1, h2⟩ := ne_pair_bound hre hVee.even hVL hCf0 hCf hjk hΦ
      simp only [hg, hjk, ite_true]
      exact ⟨h1, h2⟩
    · simp only [hg, hjk, ite_false, tsum_zero]
      exact ⟨summable_zero, by positivity⟩
  have hpt : ∀ p, ‖veeAct Vee Φ p‖ ^ 2 ≤ (N : ℝ) * N * ∑ j, ∑ k, g j k p := by
    intro p
    rw [ne_veeAct_eq_sum]
    have hz : ∀ j k, ‖(if j < k then nePair j k Vee Φ p else 0)‖ ^ 2 = g j k p := by
      intro j k
      by_cases hjk : j < k <;> simp [hg, hjk]
    have h1 : ‖∑ j, ∑ k, (if j < k then nePair j k Vee Φ p else 0)‖
        ≤ ∑ j, ∑ k, ‖(if j < k then nePair j k Vee Φ p else 0)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    have h2 : (∑ j, ∑ k, ‖(if j < k then nePair j k Vee Φ p else 0)‖) ^ 2
        ≤ (N : ℝ) * ∑ j, (∑ k, ‖(if j < k then nePair j k Vee Φ p else 0)‖) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun j => ∑ k, ‖(if j < k then nePair j k Vee Φ p else 0)‖)
      simpa using this
    have h3 : ∀ j, (∑ k, ‖(if j < k then nePair j k Vee Φ p else 0)‖) ^ 2
        ≤ (N : ℝ) * ∑ k, g j k p := by
      intro j
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun k => ‖(if j < k then nePair j k Vee Φ p else 0)‖)
      simpa [hz] using this
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖∑ j, ∑ k, (if j < k then nePair j k Vee Φ p else 0)‖ ^ 2
        ≤ (N : ℝ) * ∑ j, (∑ k, ‖(if j < k then nePair j k Vee Φ p else 0)‖) ^ 2 := h4.trans h2
      _ ≤ (N : ℝ) * ∑ j, ((N : ℝ) * ∑ k, g j k p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h3 j) (Nat.cast_nonneg _)
      _ = (N : ℝ) * N * ∑ j, ∑ k, g j k p := by rw [← Finset.mul_sum]; ring
  have hsumg : Summable fun p => ∑ j, ∑ k, g j k p :=
    summable_sum fun j _ => summable_sum fun k _ => (hgs j k).1
  have hR : Summable fun p => (N : ℝ) * N * ∑ j, ∑ k, g j k p := hsumg.mul_left _
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt hR
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hR).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => (hgs j k).1]
  simp_rw [Summable.tsum_finsetSum fun k _ => (hgs _ k).1]
  have hsum2 : ∑ j, ∑ k, ∑' p, g j k p ≤ (N : ℝ) * N * Cf * normHsSqN 1 Φ :=
    calc ∑ j, ∑ k, ∑' p, g j k p ≤ ∑ j : Fin N, ∑ k : Fin N, Cf * normHsSqN 1 Φ :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => (hgs j k).2
      _ = (N : ℝ) * N * Cf * normHsSqN 1 Φ := by simp; ring
  calc (N : ℝ) * N * ∑ j, ∑ k, ∑' p, g j k p ≤ (N : ℝ) * N * ((N : ℝ) * N * Cf * normHsSqN 1 Φ) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = _ := by ring

end Vee

/-! ## Sobolev facts -/

theorem ne_memHsN_sub {s : ℕ} {a b : Wf N D} (ha : MemHsN s a) (hb : MemHsN s b) :
    MemHsN s (a - b) :=
  summable_weighted_sub (w := fun p => 1 + kSqN p ^ s)
    (fun p => by have := pow_nonneg (kSqN_nonneg p) s; linarith) ha hb

theorem ne_normHsSqN_sub_le {s : ℕ} {a b : Wf N D} (ha : MemHsN s a) (hb : MemHsN s b) :
    normHsSqN s (a - b) ≤ 2 * normHsSqN s a + 2 * normHsSqN s b := by
  have hw : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p ^ s := fun p => by
    have := pow_nonneg (kSqN_nonneg p) s; linarith
  have hle : ∀ p, (1 + kSqN p ^ s) * ‖(a - b) p‖ ^ 2
      ≤ 2 * ((1 + kSqN p ^ s) * ‖a p‖ ^ 2) + 2 * ((1 + kSqN p ^ s) * ‖b p‖ ^ 2) := fun p => by
    have h := norm_sub_sq_le (a p) (b p)
    have := hw p
    simp only [Pi.sub_apply]
    nlinarith
  have hs := ne_memHsN_sub ha hb
  unfold normHsSqN
  rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  exact Summable.tsum_le_tsum hle hs ((ha.mul_left 2).add (hb.mul_left 2))

theorem ne_normHsSqN_nonneg (s : ℕ) (a : Wf N D) : 0 ≤ normHsSqN s a :=
  tsum_nonneg fun p => mul_nonneg (by have := pow_nonneg (kSqN_nonneg p) s; linarith)
    (sq_nonneg _)

theorem ne_normL2SqN_nonneg (a : Wf N D) : 0 ≤ normL2SqN a :=
  tsum_nonneg fun _ => sq_nonneg _

/-- `H² ⊂ H¹`, with `‖a‖²_{H¹} ≤ 2 ‖a‖²_{H²}`. -/
theorem ne_memHsN_one {a : Wf N D} (ha : MemHsN 2 a) :
    MemHsN 1 a ∧ normHsSqN 1 a ≤ 2 * normHsSqN 2 a := by
  have hle : ∀ p, (1 + kSqN p ^ 1) * ‖a p‖ ^ 2 ≤ 2 * ((1 + kSqN p ^ 2) * ‖a p‖ ^ 2) := by
    intro p
    have h := sq_nonneg (kSqN p - 1)
    have h2 := sq_nonneg ‖a p‖
    nlinarith
  have hs : MemHsN 1 a := Summable.of_nonneg_of_le
    (fun p => mul_nonneg (by have := kSqN_nonneg p; linarith) (sq_nonneg _)) hle (ha.mul_left 2)
  refine ⟨hs, ?_⟩
  rw [normHsSqN, normHsSqN, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hs (ha.mul_left 2)

/-- `‖-Δ a‖²₂ ≤ ‖a‖²_{H²}`. -/
theorem ne_kinAct_bound {a : Wf N D} (ha : MemHsN 2 a) :
    MemL2N (kinAct a) ∧ normL2SqN (kinAct a) ≤ normHsSqN 2 a := by
  have hle : ∀ p, ‖kinAct a p‖ ^ 2 ≤ (1 + kSqN p ^ 2) * ‖a p‖ ^ 2 := fun p => by
    simp only [kinAct, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have := sq_nonneg ‖a p‖
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle ha
  exact ⟨hs, Summable.tsum_le_tsum hle hs ha⟩

/-- `-Δ` is symmetric (a real multiplier). -/
theorem ne_kin_sym (a b : Wf N D) : innerN a (kinAct b) = innerN (kinAct a) b := by
  simp only [innerN, kinAct, map_mul, Complex.conj_ofReal]
  exact tsum_congr fun p => by ring

/-- `H₀ = -Δ + V_ee`. -/
theorem ne_ham0_eq (Vee : Fn D) (a : Wf N D) : hamAct Vee 0 a = kinAct a + veeAct Vee a := by
  funext p
  simp [hamAct, potAct]

theorem ne_inner_rsmul_left (r : ℝ) (a b : Wf N D) : innerN (r • a) b = r * innerN a b := by
  simp only [innerN, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [← tsum_mul_left]
  exact tsum_congr fun p => by ring

theorem ne_abs_re_inner_le {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) :
    |(innerN a b).re| ≤ √(normL2SqN a) * √(normL2SqN b) :=
  (Complex.abs_re_le_norm _).trans (ne_norm_inner_le ha hb)

section NeZero

variable [NeZero N]

/-- **`V_ee` is symmetric**: `⟨a, V_ee b⟩ = ⟨V_ee a, b⟩` for `a ∈ H¹`, `b ∈ L²`. -/
theorem ne_veeAct_sym {Vee : Fn D} (hVee : VeeAssumption Vee) {a b : Wf N D} (ha : MemHsN 1 a)
    (hb : MemL2N b) : innerN a (veeAct Vee b) = innerN (veeAct Vee a) b := by
  obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
  have hVL : MemL2 Vee := hVee.summable_sq
  have hP := fun j k (h : j < k) => ne_pair_sym (N := N) hVee.real hVee.even hVL hCf0 hCf h ha hb
  have hL : ∀ p, conj (a p) * veeAct Vee b p
      = ∑ j, ∑ k, if j < k then conj (a p) * nePair j k Vee b p else 0 := fun p => by
    rw [ne_veeAct_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hR : ∀ p, conj (veeAct Vee a p) * b p
      = ∑ j, ∑ k, if j < k then conj (nePair j k Vee a p) * b p else 0 := fun p => by
    rw [ne_veeAct_eq_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have sL : ∀ j k, Summable fun p => if j < k then conj (a p) * nePair j k Vee b p else 0 := by
    intro j k
    by_cases h : j < k
    · simpa [h] using (hP j k h).1
    · simp [h]
  have sR : ∀ j k, Summable fun p => if j < k then conj (nePair j k Vee a p) * b p else 0 := by
    intro j k
    by_cases h : j < k
    · simpa [h] using (hP j k h).2.1
    · simp [h]
  rw [innerN, innerN, tsum_congr hL, tsum_congr hR,
    Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => sL j k,
    Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => sR j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Summable.tsum_finsetSum fun k _ => sL j k, Summable.tsum_finsetSum fun k _ => sR j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j < k
  · simpa [h, innerN] using (hP j k h).2.2
  · simp [h]

/-- `‖H₀ a‖²₂ ≤ C ‖a‖²_{H²}`. -/
theorem ne_ham0_bound {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ a : Wf N D, MemHsN 2 a →
      MemL2N (hamAct Vee 0 a) ∧ normL2SqN (hamAct Vee 0 a) ≤ C * normHsSqN 2 a := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨2 + 4 * Cv, by positivity, fun a ha => ?_⟩
  obtain ⟨hk, hkb⟩ := ne_kinAct_bound ha
  obtain ⟨h1, h1b⟩ := ne_memHsN_one ha
  obtain ⟨hvv, hvb⟩ := hv a h1
  rw [ne_ham0_eq]
  refine ⟨hk.add hvv, (normL2SqN_add_le hk hvv).trans ?_⟩
  nlinarith [ne_normHsSqN_nonneg 2 a]

/-- `H₀` is symmetric on `H²`. -/
theorem ne_ham0_sym {Vee : Fn D} (hVee : VeeAssumption Vee) {a b : Wf N D} (ha : MemHsN 2 a)
    (hb : MemHsN 2 b) : innerN a (hamAct Vee 0 b) = innerN (hamAct Vee 0 a) b := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hka := (ne_kinAct_bound ha).1
  have hkb := (ne_kinAct_bound hb).1
  have hva := (hv a (ne_memHsN_one ha).1).1
  have hvb := (hv b (ne_memHsN_one hb).1).1
  rw [ne_ham0_eq, ne_ham0_eq, ne_inner_add_right (ne_summable_inner ha.memL2N hkb)
    (ne_summable_inner ha.memL2N hvb), ne_inner_add_left (ne_summable_inner hka hb.memL2N)
    (ne_summable_inner hva hb.memL2N), ne_kin_sym,
    ne_veeAct_sym hVee (ne_memHsN_one ha).1 hb.memL2N]

omit [NeZero N] in
theorem ne_ham0_sub {Vee : Fn D} (hVee : VeeAssumption Vee) {a b : Wf N D} (ha : MemHsN 2 a)
    (hb : MemHsN 2 b) : hamAct Vee 0 (a - b) = hamAct Vee 0 a - hamAct Vee 0 b :=
  hamAct_sub hVee.summable_sq (by simp) ha.memL2N hb.memL2N

end NeZero

/-! ## The product rule for `Re ⟨δ, A δ⟩` -/

section Deriv

variable {A : Wf N D → Wf N D} {CA : ℝ}
  (hlin : ∀ a b, MemHsN 2 a → MemHsN 2 b → A (a - b) = A a - A b)
  (hbd : ∀ a, MemHsN 2 a → MemL2N (A a) ∧ normL2SqN (A a) ≤ CA * normHsSqN 2 a)
  (hsym : ∀ a b, MemHsN 2 a → MemHsN 2 b → innerN a (A b) = innerN (A a) b)
include hlin hbd hsym

/-- `Re ⟨y, Ay⟩ - Re ⟨x, Ax⟩ = Re ⟨y - x, A(y - x)⟩ + 2 Re ⟨y - x, Ax⟩`. -/
theorem ne_quad_diff {x y : Wf N D} (hx : MemHsN 2 x) (hy : MemHsN 2 y) :
    (innerN y (A y)).re - (innerN x (A x)).re
      = (innerN (y - x) (A (y - x))).re + 2 * (innerN (y - x) (A x)).re := by
  have hd := ne_memHsN_sub hy hx
  have hAx := (hbd x hx).1
  have hAy := (hbd y hy).1
  have hAd : A (y - x) = A y - A x := hlin y x hy hx
  have e1 : innerN (y - x) (A y) = innerN y (A y) - innerN x (A y) :=
    ne_inner_sub_left (ne_summable_inner hy.memL2N hAy) (ne_summable_inner hx.memL2N hAy)
  have e2 : innerN x (A (y - x)) = innerN x (A y) - innerN x (A x) := by
    rw [hAd]
    exact ne_inner_sub_right (ne_summable_inner hx.memL2N hAy)
      (ne_summable_inner hx.memL2N hAx)
  have e3 : innerN x (A (y - x)) = innerN (A x) (y - x) := hsym x (y - x) hx hd
  have e4 : innerN (y - x) (A (y - x)) = innerN (y - x) (A y) - innerN (y - x) (A x) := by
    rw [hAd]
    exact ne_inner_sub_right (ne_summable_inner hd.memL2N hAy)
      (ne_summable_inner hd.memL2N hAx)
  have e5 : (innerN (A x) (y - x)).re = (innerN (y - x) (A x)).re := by
    rw [ne_inner_conj, Complex.conj_re]
  have : (innerN y (A y)).re - (innerN x (A x)).re
      = (innerN (y - x) (A y)).re + (innerN x (A (y - x))).re := by
    rw [e1, e2]; simp only [Complex.sub_re]; ring
  rw [this, e3, e5, e4, Complex.sub_re]
  ring

/-- **The product rule**: `t ↦ Re ⟨δ, Aδ⟩` is continuous on `[0,T]` with derivative
`2 Re ⟨∂ₜδ, Aδ⟩`, for `δ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)`. -/
theorem ne_quad_deriv {δ δ' : ℝ → Wf N D} {T : ℝ} (hc : ContHsN 2 δ T)
    (hd : HasDerivL2N δ δ' T) :
    ContinuousOn (fun u => (innerN (δ u) (A (δ u))).re) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => (innerN (δ u) (A (δ u))).re)
        (2 * (innerN (δ' t) (A (δ t))).re) (Icc 0 T) t := by
  have hCA : ∀ a, MemHsN 2 a → 0 ≤ CA * normHsSqN 2 a := fun a ha =>
    (ne_normL2SqN_nonneg _).trans (hbd a ha).2
  -- the `L²` norm of `A (δ u - δ t)` and of `δ u - δ t` tend to zero
  have hlimA : ∀ t ∈ Icc 0 T, Tendsto (fun u => √(normL2SqN (A (δ u - δ t))))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    intro t ht
    have h0 := hc.2 t ht
    have hCA0 : Tendsto (fun u => √(max CA 0) * √(normHsSqN 2 (δ u - δ t))) (𝓝[Icc 0 T] t)
        (𝓝 0) := by simpa using (h0.sqrt).const_mul √(max CA 0)
    refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hCA0
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hm := ne_memHsN_sub (hc.1 u hu) (hc.1 t ht)
    rw [← Real.sqrt_mul (le_max_right _ _)]
    refine Real.sqrt_le_sqrt ((hbd _ hm).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (ne_normHsSqN_nonneg _ _)
  have hlimd : ∀ t ∈ Icc 0 T, Tendsto (fun u => √(normL2SqN (δ u - δ t)))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    intro t ht
    have h0 : Tendsto (fun u => √(normHsSqN 2 (δ u - δ t))) (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa using (hc.2 t ht).sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Real.sqrt_le_sqrt (ne_normL2SqN_le_H2 (ne_memHsN_sub (hc.1 u hu) (hc.1 t ht)))
  -- the difference identity, with the Cauchy–Schwarz bounds
  have hdiff : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      (innerN (δ u) (A (δ u))).re - (innerN (δ t) (A (δ t))).re
        = (innerN (δ u - δ t) (A (δ u - δ t))).re + 2 * (innerN (δ u - δ t) (A (δ t))).re :=
    fun t ht u hu => ne_quad_diff hlin hbd hsym (hc.1 t ht) (hc.1 u hu)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · -- continuity
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun u => √(normL2SqN (δ u - δ t)) * √(normL2SqN (A (δ u - δ t)))
        + 2 * (√(normL2SqN (δ u - δ t)) * √(normL2SqN (A (δ t))))) (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa using ((hlimd t ht).mul (hlimA t ht)).add
        (((hlimd t ht).mul_const √(normL2SqN (A (δ t)))).const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hm := ne_memHsN_sub (hc.1 u hu) (hc.1 t ht)
    rw [Real.norm_eq_abs, hdiff t ht u hu]
    have b1 := ne_abs_re_inner_le hm.memL2N (hbd _ hm).1
    have b2 := ne_abs_re_inner_le hm.memL2N (hbd _ (hc.1 t ht)).1
    calc |(innerN (δ u - δ t) (A (δ u - δ t))).re + 2 * (innerN (δ u - δ t) (A (δ t))).re|
        ≤ |(innerN (δ u - δ t) (A (δ u - δ t))).re| + 2 * |(innerN (δ u - δ t) (A (δ t))).re| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_two]
      _ ≤ _ := by linarith
  · -- the derivative
    obtain ⟨hd1, hd2⟩ := hd
    rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have hsub : 𝓝[Icc 0 T \ {t}] t ≤ 𝓝[Icc 0 T] t := nhdsWithin_mono _ sdiff_subset
    set e : ℝ → Wf N D := fun u => (u - t)⁻¹ • (δ u - δ t) - δ' t with he
    have hlime : Tendsto (fun u => √(normL2SqN (e u))) (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
      simpa using (hd2 t ht).sqrt
    have hlim : Tendsto (fun u => √(normL2SqN (e u)) * √(normL2SqN (A (δ u - δ t)))
        + √(normL2SqN (δ' t)) * √(normL2SqN (A (δ u - δ t)))
        + 2 * (√(normL2SqN (e u)) * √(normL2SqN (A (δ t))))) (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
      have hA := (hlimA t ht).mono_left hsub
      simpa using ((hlime.mul hA).add (hA.const_mul _)).add
        ((hlime.mul_const √(normL2SqN (A (δ t)))).const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ∈ Icc 0 T := hu.1
    have hut : u - t ≠ 0 := sub_ne_zero.mpr hu.2
    have hm := ne_memHsN_sub (hc.1 u hu') (hc.1 t ht)
    have hAm := (hbd _ hm).1
    have hAt := (hbd _ (hc.1 t ht)).1
    have hδ' := hd1 t ht
    have hq : MemL2N ((u - t)⁻¹ • (δ u - δ t)) := hm.memL2N.smul _
    have hem : MemL2N (e u) := hq.sub hδ'
    have hqe : (u - t)⁻¹ • (δ u - δ t) = e u + δ' t := by simp [he]
    -- the slope in terms of `e`
    have hslope : slope (fun u => (innerN (δ u) (A (δ u))).re) t u
        - 2 * (innerN (δ' t) (A (δ t))).re
        = (innerN (e u) (A (δ u - δ t))).re + (innerN (δ' t) (A (δ u - δ t))).re
          + 2 * (innerN (e u) (A (δ t))).re := by
      rw [slope_def_field, hdiff t ht u hu']
      have k1 : (innerN (δ u - δ t) (A (δ u - δ t))).re
          = (u - t) * (innerN ((u - t)⁻¹ • (δ u - δ t)) (A (δ u - δ t))).re := by
        rw [ne_inner_rsmul_left, Complex.re_ofReal_mul]
        field_simp
      have k2 : (innerN (δ u - δ t) (A (δ t))).re
          = (u - t) * (innerN ((u - t)⁻¹ • (δ u - δ t)) (A (δ t))).re := by
        rw [ne_inner_rsmul_left, Complex.re_ofReal_mul]
        field_simp
      rw [k1, k2, hqe, ne_inner_add_left (ne_summable_inner hem hAm)
        (ne_summable_inner hδ' hAm), ne_inner_add_left (ne_summable_inner hem hAt)
        (ne_summable_inner hδ' hAt), Complex.add_re, Complex.add_re]
      field_simp
      ring
    rw [Real.norm_eq_abs, hslope]
    have b1 := ne_abs_re_inner_le hem hAm
    have b2 := ne_abs_re_inner_le hδ' hAm
    have b3 := ne_abs_re_inner_le hem hAt
    calc |(innerN (e u) (A (δ u - δ t))).re + (innerN (δ' t) (A (δ u - δ t))).re
          + 2 * (innerN (e u) (A (δ t))).re|
        ≤ |(innerN (e u) (A (δ u - δ t))).re| + |(innerN (δ' t) (A (δ u - δ t))).re|
          + 2 * |(innerN (e u) (A (δ t))).re| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_two]
          linarith [abs_add_le (innerN (e u) (A (δ u - δ t))).re
            (innerN (δ' t) (A (δ u - δ t))).re]
      _ ≤ _ := by linarith

end Deriv

/-! ## One-body potentials and `⟨𝒫⟩⁴` -/

/-- `|p⃗ - q e_j|²`, componentwise. -/
theorem ne_kSqN_update (p : Fin N → Mom D) (j : Fin N) (x : Mom D) :
    kSqN (Function.update p j x) = kSqN p - kSq (p j) + kSq x := by
  unfold kSqN
  have h : ∀ i, kSq (Function.update p j x i) = Function.update (fun i => kSq (p i)) j (kSq x) i :=
    fun i => Function.apply_update (fun _ => kSq) p j x i
  simp_rw [h]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase]
  ring

section NeZero

variable [NeZero N]

/-- `⟨P⟩⁴ ≤ 2N²(1 + |p⃗|⁴)`. -/
theorem ne_totWeight_two_le (p : Fin N → Mom D) :
    totWeight 2 p ≤ 2 * (N : ℝ) ^ 2 * (1 + kSqN p ^ 2) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hP := kSq_totalMom_le p
  have hP0 := kSq_nonneg (totalMom p)
  have hx := kSqN_nonneg p
  rw [totWeight, Real.rpow_two]
  have h1 : (1 + kSq (totalMom p)) ^ 2 ≤ (1 + N * kSqN p) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((N : ℝ) * kSqN p - 1),
    mul_nonneg (sq_nonneg (kSqN p)) (by linarith : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1)]

/-- `‖⟨𝒫⟩² Φ‖²₂ ≤ 2N² ‖Φ‖²_{H²}`. -/
theorem ne_totWeight_two_summable {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    Summable (fun p => totWeight 2 p * ‖Φ p‖ ^ 2) ∧
      ∑' p, totWeight 2 p * ‖Φ p‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 * normHsSqN 2 Φ := by
  have hle : ∀ p, totWeight 2 p * ‖Φ p‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 * ((1 + kSqN p ^ 2) * ‖Φ p‖ ^ 2) :=
    fun p => by
      have := mul_le_mul_of_nonneg_right (ne_totWeight_two_le p) (sq_nonneg ‖Φ p‖)
      linarith
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg 2 p)
    (sq_nonneg _)) hle (hΦ.mul_left _)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hΦ.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left]
  rfl

/-- The one-body potential acting on particle `j`: `∑_q f̂(q) Φ̂(p⃗ - q e_j)`. -/
noncomputable def neMj (j : Fin N) (f : Fn D) (Φ : Wf N D) : Wf N D := fun p =>
  ∑' q, f q * Φ (Function.update p j (p j - q))

omit [NeZero N] in
theorem ne_potAct_eq_sum (f : Fn D) (Φ : Wf N D) : potAct f Φ = ∑ j, neMj j f Φ := by
  funext p
  simp [potAct, neMj, Finset.sum_apply]

omit [NeZero N] in
theorem ne_memL2N_sum {ι : Type*} (s : Finset ι) {Φ : ι → Wf N D} (h : ∀ i ∈ s, MemL2N (Φ i)) :
    MemL2N (∑ i ∈ s, Φ i) :=
  Finset.sum_induction Φ MemL2N (fun _ _ ha hb => ha.add hb) (by simp [MemL2N]) h

end NeZero

end DFT.Continuum.Torus.TDDFT
