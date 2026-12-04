/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Sum
import ForMathlib.GroupTheory.Perm.FinPairs

/-!
# Rearrangements for Lemma 3.8

Identities between absolutely convergent series used in the proof of Lemma 3.8 of
arXiv:2611.22942:

* `rg_im_inner_vee_mulOne`: `⟨V_ee Φ, W(x₁) Φ⟩` is real (two commuting real multiplication
  operators); a rearrangement of a triple series by `(p⃗, r, q) ↦ (p⃗ - L r - q e₁, -r, -q)`.
* `rg_two_im_eq`: for a real weight `F(p⃗)`,
  `2 Im ∑ F conj Ψ̂ (W(x₁) Ψ)^ = Im ∑_{p⃗,q} (F(p⃗) - F(p⃗ - q e₁)) conj Ψ̂(p⃗) Ŵ(q) Ψ̂(p⃗ - q e₁)`
  (the substitution `(p⃗, q) ↦ (p⃗ - q e₁, -q)`, as in the paper's computation of `A₁`).
* `rg_divCurrent_eq`: `∑_{p⃗} (|p₁|² - |p₁ - q|²) conj Ψ̂(p⃗) Ψ̂(p⃗ - q e₁) = i ∇·j_Ψ(-q) / N`.
* `rg_inner_potAct_symm`: for (anti)symmetric states, `⟨X, g ∑ⱼ W(x_j) Ψ⟩ = N ⟨X, g W(x₁) Ψ⟩`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## A weighted double series -/

/-- **Absolute convergence** of `∑_{p⃗,r} |V̂(r)| |Φ̂(p⃗ - L r)| X(p⃗)` for `V̂ ∈ ℓ²`, `X ∈ ℓ²` and
`∑ ⟨p_j⟩⁴ |Φ̂|² < ∞` with `(L r)_j = r` (`D ≤ 3`): as in `summable_convTriple`, with
`ω = ⟨p_j - r⟩⁴`, `|V̂| |Φ̂| X ≤ ω |V̂|² |Φ̂|² + X²/ω`. -/
theorem rg_summable_pairX (hD : D ≤ 3) {V : Fn D} (hV2 : Summable fun q => ‖V q‖ ^ 2)
    {Φ : Wf N D} (j : Fin N) (hw : Summable fun p => (1 + kSq (p j)) ^ 2 * ‖Φ p‖ ^ 2)
    (L : Mom D → (Fin N → Mom D)) (hL : ∀ q, L q j = q) {X : (Fin N → Mom D) → ℝ}
    (hX0 : ∀ p, 0 ≤ X p) (hX : Summable fun p => X p ^ 2) :
    Summable (fun x : (Fin N → Mom D) × Mom D => ‖V x.2‖ * ‖Φ (x.1 - L x.2)‖ * X x.1) := by
  have hDr : (D : ℝ) < 2 * 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  have hsg₁ : Summable fun x : (Fin N → Mom D) × Mom D =>
      (1 + kSq (x.1 j)) ^ 2 * ‖Φ x.1‖ ^ 2 * ‖V x.2‖ ^ 2 :=
    Summable.mul_of_nonneg (f := fun p => (1 + kSq (p j)) ^ 2 * ‖Φ p‖ ^ 2)
      (g := fun q => ‖V q‖ ^ 2) hw hV2
      (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => sq_nonneg _)
  have hsg₂ : Summable fun x : (Fin N → Mom D) × Mom D =>
      X x.1 ^ 2 * (1 + kSq x.2) ^ (-(2 : ℝ)) :=
    Summable.mul_of_nonneg (f := fun p => X p ^ 2)
      (g := fun q : Mom D => (1 + kSq q) ^ (-(2 : ℝ))) hX
      (summable_bracket_rpow_neg hDr)
      (fun _ => sq_nonneg _) (fun q => Real.rpow_nonneg (bracket_pos q).le _)
  have hG₁ := (shearEquiv L).summable_iff.mpr hsg₁
  have hG₂ := (diagEquiv j).summable_iff.mpr hsg₂
  refine Summable.of_nonneg_of_le (fun x => by have := hX0 x.1; positivity) (fun x => ?_)
    (hG₁.add hG₂)
  obtain ⟨p, q⟩ := x
  have hj : (p - L q) j = p j - q := by simp [hL]
  have hω : 0 < (1 + kSq (p j - q)) ^ 2 := by have := bracket_pos (p j - q); positivity
  have hrp : (1 + kSq (p j - q)) ^ (-(2 : ℝ)) = 1 / (1 + kSq (p j - q)) ^ 2 := by
    rw [Real.rpow_neg (bracket_pos _).le, Real.rpow_two, one_div]
  have key := mul_le_weighted hω (mul_nonneg (norm_nonneg (V q))
    (norm_nonneg (Φ (p - L q)))) (hX0 p)
  simp only [Function.comp_apply, shearEquiv_apply, diagEquiv_apply, hj, hrp]
  calc ‖V q‖ * ‖Φ (p - L q)‖ * X p
      ≤ (1 + kSq (p j - q)) ^ 2 * (‖V q‖ * ‖Φ (p - L q)‖) ^ 2
        + X p ^ 2 / (1 + kSq (p j - q)) ^ 2 := key
    _ = _ := by ring

/-! ## `⟨V_ee Φ, W(x₁) Φ⟩` is real -/

/-- The substitution `(p⃗, r, q) ↦ (p⃗ - L₁ r - L₂ q, -r, -q)`, an involution for odd `L₁, L₂`. -/
def rgRefl3 (L₁ L₂ : Mom D → (Fin N → Mom D)) (h₁ : ∀ q, L₁ (-q) = -L₁ q)
    (h₂ : ∀ q, L₂ (-q) = -L₂ q) :
    (((Fin N → Mom D) × Mom D) × Mom D) ≃ (((Fin N → Mom D) × Mom D) × Mom D) where
  toFun x := ((x.1.1 - L₁ x.1.2 - L₂ x.2, -x.1.2), -x.2)
  invFun x := ((x.1.1 - L₁ x.1.2 - L₂ x.2, -x.1.2), -x.2)
  left_inv x := by
    obtain ⟨⟨p, r⟩, q⟩ := x
    simp only [h₁, h₂, neg_neg, sub_neg_eq_add, Prod.mk.injEq, and_true]
    abel
  right_inv x := by
    obtain ⟨⟨p, r⟩, q⟩ := x
    simp only [h₁, h₂, neg_neg, sub_neg_eq_add, Prod.mk.injEq, and_true]
    abel

/-- **Two real multiplication operators commute in the pairing**: for `U, V` real
(`Û(-q) = conj Û(q)`) and odd `L₁, L₂`, an absolutely convergent triple series
`∑ conj(Û(r) Φ̂(p⃗ - L₁ r)) V̂(q) Φ̂(p⃗ - L₂ q)` is real. -/
theorem rg_triple_real {U V : Fn D} (hU : ∀ q, U (-q) = conj (U q))
    (hV : ∀ q, V (-q) = conj (V q)) {Φ : Wf N D} {L₁ L₂ : Mom D → (Fin N → Mom D)}
    (h₁ : ∀ q, L₁ (-q) = -L₁ q) (h₂ : ∀ q, L₂ (-q) = -L₂ q) :
    conj (∑' x : ((Fin N → Mom D) × Mom D) × Mom D,
        conj (U x.1.2 * Φ (x.1.1 - L₁ x.1.2)) * (V x.2 * Φ (x.1.1 - L₂ x.2)))
      = ∑' x : ((Fin N → Mom D) × Mom D) × Mom D,
        conj (U x.1.2 * Φ (x.1.1 - L₁ x.1.2)) * (V x.2 * Φ (x.1.1 - L₂ x.2)) := by
  rw [Complex.conj_tsum, ← (rgRefl3 L₁ L₂ h₁ h₂).tsum_eq]
  refine tsum_congr fun x => ?_
  obtain ⟨⟨p, r⟩, q⟩ := x
  simp only [rgRefl3, Equiv.coe_fn_mk, map_mul, Complex.conj_conj, hU, hV, h₁, h₂]
  rw [show p - L₁ r - L₂ q - -L₁ r = p - L₂ q by abel,
    show p - L₁ r - L₂ q - -L₂ q = p - L₁ r by abel]
  ring

section NeZero

variable [NeZero N]

/-- **`⟨V_ee Φ, W(x₁) Φ⟩ ∈ ℝ`** for `Φ ∈ H²`, `W` real in `H²` (`D ≤ 3`). -/
theorem rg_im_inner_vee_mulOne (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {W : Fn D}
    (hWr : IsReal W) (hW : MemHs 2 W) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    (innerN (veeAct Vee Φ) (mulOne W Φ)).im = 0 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hΦ2 := hΦ.memL2N
  have hVr : ∀ q, Vee (-q) = conj (Vee q) := fun q => by rw [hVee.even, hVee.real]
  have hWr' : ∀ q, W (-q) = conj (W q) := hWr
  set L₂ : Mom D → (Fin N → Mom D) := fun q => Pi.single 0 q with hL₂
  have h₂ : ∀ q, L₂ (-q) = -L₂ q := fun q => by simp [hL₂, Pi.single_neg]
  -- `X = |W| ⋆ |Φ|` in `ℓ²`
  obtain ⟨C₁, -, hb1⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 2) (s₂ := 0)
    (by norm_num) le_rfl (by linarith)
  have hWw : Summable fun q => (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hΦw : Summable fun p => (1 + kSqN p ^ 0) * totWeight 0 p * ‖Φ p‖ ^ 2 :=
    (hΦ2.mul_left 2).congr fun p => by rw [ne_totWeight_zero]; simp only [pow_zero]; ring
  obtain ⟨hpt, hX, -⟩ := hb1 (fun q => ‖W q‖) (fun p => ‖Φ p‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hWw hΦw
  set X := mulAbs (fun q => ‖W q‖) (fun p => ‖Φ p‖) with hXdef
  have hX0 : ∀ p, 0 ≤ X p := fun p => tsum_nonneg fun q => mul_nonneg (norm_nonneg _)
    (norm_nonneg _)
  have hX2 : Summable fun p => X p ^ 2 :=
    (hX.mul_left (1 / 2)).congr fun p => by simp only [pow_zero]; ring
  have hptq : ∀ p, Summable fun q => ‖W q‖ * ‖Φ (p - L₂ q)‖ := fun p =>
    (hpt p).congr fun q => by simp only [hL₂, update_sub_eq]
  have hXeq : ∀ p, ∑' q, ‖W q‖ * ‖Φ (p - L₂ q)‖ = X p := fun p => by
    simp only [hXdef, mulAbs, hL₂, update_sub_eq]
  -- the pair terms
  have hpair : ∀ j k : Fin N, j < k →
      Summable (fun p => conj (∑' r, Vee r * Φ (p - (Pi.single j r - Pi.single k r)))
        * mulOne W Φ p) ∧
      (∑' p, conj (∑' r, Vee r * Φ (p - (Pi.single j r - Pi.single k r))) * mulOne W Φ p).im
        = 0 := by
    intro j k hjk
    set L₁ : Mom D → (Fin N → Mom D) := fun r => Pi.single j r - Pi.single k r with hL₁
    have h₁ : ∀ q, L₁ (-q) = -L₁ q := fun q => by
      simp only [hL₁]; rw [Pi.single_neg, Pi.single_neg]; abel
    have hL₁j : ∀ q, L₁ q j = q := fun q => by simp [hL₁, Pi.single_eq_of_ne (ne_of_lt hjk)]
    set T : ((Fin N → Mom D) × Mom D) × Mom D → ℂ := fun x =>
      conj (Vee x.1.2 * Φ (x.1.1 - L₁ x.1.2)) * (W x.2 * Φ (x.1.1 - L₂ x.2)) with hT
    have hnT : ∀ x, ‖T x‖ = (‖Vee x.1.2‖ * ‖Φ (x.1.1 - L₁ x.1.2)‖)
        * (‖W x.2‖ * ‖Φ (x.1.1 - L₂ x.2)‖) := fun x => by
      simp [hT]
    have hS2 := rg_summable_pairX hD hVee.summable_sq j (hΦ.weight j) L₁ hL₁j hX0 hX2
    have hTn : Summable fun x => ‖T x‖ := by
      refine (summable_prod_of_nonneg (fun x => norm_nonneg _)).mpr ⟨fun y => ?_, ?_⟩
      · simp only [hnT]; exact (hptq y.1).mul_left _
      · refine hS2.congr fun y => ?_
        simp only [hnT, tsum_mul_left, hXeq]
    have hTs : Summable T := hTn.of_norm
    have hreal := rg_triple_real (Φ := Φ) hVr hWr' h₁ h₂
    -- the triple series is the pairing
    have hrow : ∀ y : (Fin N → Mom D) × Mom D, ∑' q, T (y, q)
        = conj (Vee y.2 * Φ (y.1 - L₁ y.2)) * mulOne W Φ y.1 := fun y => by
      simp only [hT, mulOne, hL₂, update_sub_eq]
      exact tsum_mul_left
    have hrow2 : ∀ p, ∑' r, ∑' q, T ((p, r), q)
        = conj (∑' r, Vee r * Φ (p - L₁ r)) * mulOne W Φ p := fun p => by
      simp only [fun r => hrow (p, r)]
      rw [Complex.conj_tsum, tsum_mul_right]
    have hP1 := hTs.prod
    have hP2 := hP1.prod
    have hsum : ∑' x, T x = ∑' p, conj (∑' r, Vee r * Φ (p - L₁ r)) * mulOne W Φ p := by
      rw [hTs.tsum_prod, hP1.tsum_prod]
      exact tsum_congr hrow2
    refine ⟨hP2.congr hrow2, ?_⟩
    rw [← hsum]
    have := congrArg Complex.im hreal
    rw [Complex.conj_im] at this
    linarith
  -- assemble the pairs
  have hsplit : ∀ p, conj (veeAct Vee Φ p) * mulOne W Φ p
      = ∑ j, ∑ k, if j < k then conj (∑' r, Vee r * Φ (p - (Pi.single j r - Pi.single k r)))
        * mulOne W Φ p else 0 := fun p => by
    rw [veeAct_eq_sum, Finset.sum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hsm : ∀ j k : Fin N, Summable fun p => if j < k then
      conj (∑' r, Vee r * Φ (p - (Pi.single j r - Pi.single k r))) * mulOne W Φ p else 0 := by
    intro j k
    by_cases h : j < k
    · simpa [h] using (hpair j k h).1
    · simp [h]
  rw [innerN, tsum_congr hsplit, Summable.tsum_finsetSum fun j _ => summable_sum fun k _ =>
    hsm j k, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Summable.tsum_finsetSum fun k _ => hsm j k, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : j < k
  · simpa [h] using (hpair j k h).2
  · simp [h]

/-! ## The kinetic part: the substitution `(p⃗, q) ↦ (p⃗ - q e₁, -q)` -/

/-- **The computation of `A₁`**: for a real weight `F` and real `W`, with both double series
absolutely convergent,
`2 Im ∑ F conj Ψ̂ (W(x₁) Ψ)^ = Im ∑_{p⃗,q} (F(p⃗) - F(p⃗')) conj Ψ̂(p⃗) Ŵ(q) Ψ̂(p⃗')`,
`p⃗' = p⃗ - q e₁`. -/
theorem rg_two_im_eq {F : (Fin N → Mom D) → ℝ} {W : Fn D} (hWr : IsReal W) {Ψ : Wf N D}
    (hT : Summable fun x : (Fin N → Mom D) × Mom D => (F x.1 : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2)))))
    (hT' : Summable fun x : (Fin N → Mom D) × Mom D =>
      (F (Function.update x.1 0 (x.1 0 - x.2)) : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))) :
    2 * (∑' p, (F p : ℂ) * (conj (Ψ p) * mulOne W Ψ p)).im
      = (∑' x : (Fin N → Mom D) × Mom D,
          ((F x.1 - F (Function.update x.1 0 (x.1 0 - x.2)) : ℝ) : ℂ)
          * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))).im := by
  set T := fun x : (Fin N → Mom D) × Mom D => (F x.1 : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2)))) with hTdef
  set T' := fun x : (Fin N → Mom D) × Mom D => (F (Function.update x.1 0 (x.1 0 - x.2)) : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2)))) with hT'def
  have hS : ∑' p, (F p : ℂ) * (conj (Ψ p) * mulOne W Ψ p) = ∑' x, T x := by
    rw [hT.tsum_prod]
    refine tsum_congr fun p => ?_
    simp only [hTdef, mulOne]
    rw [← tsum_mul_left, ← tsum_mul_left]
  have hLneg : ∀ q : Mom D, Pi.single (M := fun _ : Fin N => Mom D) 0 (-q) = -Pi.single 0 q :=
    fun q => by rw [Pi.single_neg]
  have hrefl : ∀ x, conj (T (reflEquiv (fun q => Pi.single 0 q) hLneg x)) = T' x := by
    intro x
    obtain ⟨p, q⟩ := x
    simp only [hTdef, hT'def, reflEquiv_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have e1 : p - Pi.single 0 q = Function.update p 0 (p 0 - q) := (update_sub_eq p 0 q).symm
    have e2 : Function.update (p - Pi.single (0 : Fin N) q) 0
        ((p - Pi.single (0 : Fin N) q : Fin N → Mom D) 0 - -q) = p := by
      rw [update_sub_eq, Pi.single_neg]; abel
    rw [e2, e1, hWr q]
    simp only [Complex.conj_conj]
    ring
  have hconj : conj (∑' x, T x) = ∑' x, T' x := by
    rw [Complex.conj_tsum, ← (reflEquiv (fun q => Pi.single 0 q) hLneg).tsum_eq]
    exact tsum_congr hrefl
  have hdiff : ∑' x, T x - ∑' x, T' x = ∑' x : (Fin N → Mom D) × Mom D,
      ((F x.1 - F (Function.update x.1 0 (x.1 0 - x.2)) : ℝ) : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2)))) := by
    rw [← hT.tsum_sub hT']
    refine tsum_congr fun x => ?_
    simp only [hTdef, hT'def]
    push_cast
    ring
  rw [← hdiff, ← hconj, hS, Complex.sub_im, Complex.conj_im]
  ring

/-- **The current**: `∑_{p⃗} (|p₁|² - |p₁ - q|²) conj Ψ̂(p⃗) Ψ̂(p⃗ - q e₁) = i ∇·j_Ψ(-q) / N` for
`Ψ ∈ H²`; the series converges absolutely. -/
theorem rg_divCurrent_eq {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) (q : Mom D) :
    Summable (fun p => ((kSq (p 0) - kSq (p 0 - q) : ℝ) : ℂ)
      * (conj (Ψ p) * Ψ (Function.update p 0 (p 0 - q)))) ∧
    ∑' p, ((kSq (p 0) - kSq (p 0 - q) : ℝ) : ℂ) * (conj (Ψ p) * Ψ (Function.update p 0 (p 0 - q)))
      = I * divCurrent Ψ (-q) / N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hΨ2 := hΨ.memL2N
  have hL := hΨ.lapOne
  set s : Fin N → Mom D := Pi.single 0 (-q) with hs
  have hsh : ∀ p, Function.update p 0 (p 0 + -q) = p + s := fun p => update_zero_add p (-q)
  have hsh' : ∀ p, Function.update p 0 (p 0 - q) = p + s := fun p => by
    rw [sub_eq_add_neg]; exact hsh p
  have h₁ := summable_pairS hΨ2 hL s
  have h₂ := summable_pairS hL hΨ2 s
  have key : ∀ p, conj (Ψ p) * lapOne Ψ (p + s) - conj (lapOne Ψ p) * Ψ (p + s)
      = ((kSq (p 0) - kSq (p 0 - q) : ℝ) : ℂ) * (conj (Ψ p) * Ψ (Function.update p 0 (p 0 - q)))
      := by
    intro p
    have e : (p + s) 0 = p 0 - q := by simp [hs, sub_eq_add_neg]
    simp only [lapOne, map_mul, map_neg, Complex.conj_ofReal, e, hsh']
    push_cast
    ring
  have hsum' := (h₁.sub h₂).congr key
  refine ⟨hsum', ?_⟩
  have hdiv : divCurrent Ψ (-q) = -I * (N * (pairS s Ψ (lapOne Ψ) - pairS s (lapOne Ψ) Ψ)) := by
    simp only [divCurrent, rhoBil, pairS, hsh]
    ring
  have hp : pairS s Ψ (lapOne Ψ) - pairS s (lapOne Ψ) Ψ = ∑' p, ((kSq (p 0) - kSq (p 0 - q) : ℝ)
      : ℂ) * (conj (Ψ p) * Ψ (Function.update p 0 (p 0 - q))) := by
    simp only [pairS]
    rw [← h₁.tsum_sub h₂, tsum_congr key]
  rw [hdiv, hp]
  field_simp
  rw [show I ^ 2 = -1 from I_sq]
  ring

/-! ## Reduction to the first particle for (anti)symmetric states -/

/-- `(∑ⱼ W(x_j)) Ψ` at `p⃗ ∘ (0 j)` is `ε W(x₁) Ψ` at `p⃗`, for (anti)symmetric `Ψ`. -/
theorem rg_mulJ_swap {fermionic : Bool} {Ψ : Wf N D} (hΨ : IsSymm fermionic Ψ) (W : Fn D)
    (j : Fin N) (p : Fin N → Mom D) :
    (∑' q, W q * Ψ (Function.update (p ∘ Equiv.swap (0 : Fin N) j) j
        ((p ∘ Equiv.swap (0 : Fin N) j) j - q)))
      = (if fermionic then ((Equiv.Perm.sign (Equiv.swap (0 : Fin N) j) : ℤ) : ℂ) else 1)
        * mulOne W Ψ p := by
  rw [mulOne, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [ne_comp_swap_apply, ← ne_update_swap, hΨ]
  ring

/-- **Reduction to the first particle**: for (anti)symmetric `X, Ψ` (same statistics) and a
function `g` of the total momentum, `⟨X, g ∑ⱼ W(x_j) Ψ⟩ = N ⟨X, g W(x₁) Ψ⟩`, provided the
right-hand series converges. -/
theorem rg_inner_potAct_symm {fermionic : Bool} {X Ψ : Wf N D} (hX : IsSymm fermionic X)
    (hΨ : IsSymm fermionic Ψ) (g : Mom D → ℝ) (W : Fn D)
    (hs : Summable fun p => conj (X p) * rgMul g (mulOne W Ψ) p) :
    innerN X (rgMul g (potAct W Ψ)) = N * innerN X (rgMul g (mulOne W Ψ)) := by
  set Y : Fin N → Wf N D := fun j p => ∑' q, W q * Ψ (Function.update p j (p j - q)) with hY
  have hpot : rgMul g (potAct W Ψ) = ∑ j, rgMul g (Y j) := by
    funext p
    simp only [rgMul, potAct, Finset.sum_apply, hY, Finset.mul_sum]
  -- each particle gives the same pairing
  have hj : ∀ j, Summable (fun p => conj (X p) * rgMul g (Y j) p) ∧
      innerN X (rgMul g (Y j)) = innerN X (rgMul g (mulOne W Ψ)) := by
    intro j
    set σ := Equiv.swap (0 : Fin N) j
    let e := fbPermEquiv (D := D) σ
    have hpt : ∀ p, conj (X (e p)) * rgMul g (Y j) (e p) = conj (X p) * rgMul g (mulOne W Ψ) p := by
      intro p
      simp only [e, ne_fbPermEquiv_apply, rgMul, ne_totalMom_comp, hY]
      rw [rg_mulJ_swap hΨ W j p, hX σ p, map_mul]
      linear_combination (conj (X p) * ((g (totalMom p) : ℂ) * mulOne W Ψ p))
        * rg_conj_sign_mul fermionic σ
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      exact hs.congr fun p => (hpt p).symm
    · rw [innerN, innerN, ← e.tsum_eq]
      exact tsum_congr hpt
  rw [hpot]
  have hsplit : ∀ p, conj (X p) * (∑ j, rgMul g (Y j)) p = ∑ j, conj (X p) * rgMul g (Y j) p :=
    fun p => by rw [Finset.sum_apply, Finset.mul_sum]
  rw [innerN, tsum_congr hsplit, Summable.tsum_finsetSum fun j _ => (hj j).1]
  calc ∑ j, ∑' p, conj (X p) * rgMul g (Y j) p
      = ∑ _j : Fin N, innerN X (rgMul g (mulOne W Ψ)) := Finset.sum_congr rfl fun j _ => (hj j).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
