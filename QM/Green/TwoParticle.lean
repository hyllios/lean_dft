/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.RealTime

/-!
# The time-ordered two-particle Green's function

The four fields have independent real times. Creators precede annihilators at
equal times, as in the one-particle time-ordered function.

## Main results

* `greenTwoState_swap_ann` and `greenTwoState_swap_cre` give fermionic exchange antisymmetry.
* `greenTwoState_zero` recovers the negative two-body reduced density matrix.
* `greenTwoState_eq_lehmann` expands each chronological product in an energy eigenbasis.
-/

namespace QM.Green

open QM.Finite QM.ManyBody Matrix Complex

private noncomputable def orderPair {α : Type*} (a b : ℝ × α)
    (f : ℝ × α → ℝ × α → ℂ) : ℂ :=
  if a.1 < b.1 then -f b a else f a b

-- Merge two pairs already sorted from latest to earliest. Each creator that passes
-- one annihilator changes the sign, including at a tie.
private noncomputable def mergePairs {α : Type*} (f : (ℝ × α) → (ℝ × α) → (ℝ × α) → (ℝ × α) → ℂ)
    (a b c d : ℝ × α) : ℂ :=
  if c.1 < b.1 then f a b c d
  else if c.1 < a.1 then
    if d.1 < b.1 then -f a c b d else f a c d b
  else if d.1 < a.1 then
    if d.1 < b.1 then f c a b d else -f c a d b
  else f c d a b

/-- Apply a four-field kernel in descending time order, with the fermionic sorting sign.
The first two arguments are annihilators and the last two are creators. At a tie, creators
come first and the input order is preserved within each kind. -/
noncomputable def timeOrderFour {α : Type*}
    (f : (ℝ × α) → (ℝ × α) → (ℝ × α) → (ℝ × α) → ℂ) (a b c d : ℝ × α) : ℂ :=
  orderPair a b fun x y => orderPair c d (mergePairs f x y)

variable {M : ℕ}

private noncomputable abbrev Op (M : ℕ) := Fock M →L[ℂ] Fock M

private noncomputable def fourTrace (H ρ : FockOp M) (a b c d : ℝ × Op M) : ℂ :=
  trace (ρ * toFockCLM.symm (heis H a.1 a.2 * heis H b.1 b.2 *
    heis H c.1 c.2 * heis H d.1 d.2))

/-- The four-time fermionic Green's function, with prefactor `(-i)² = -1` and
input fields `cᵢ(t₁), cⱼ(t₂), cₗ†(s₂), cₖ†(s₁)` in that order. -/
noncomputable def greenTwoState (H ρ : FockOp M) (i j k l : Fin M) (t₁ t₂ s₁ s₂ : ℝ) : ℂ :=
  -timeOrderFour (fourTrace H ρ) (t₁, annOp i) (t₂, annOp j) (s₂, creOp l) (s₁, creOp k)

private lemma fourTrace_swap_adjacent (H ρ : FockOp M) (hH : H.IsHermitian) (t : ℝ)
    (X Y : Op M) (hXY : Y * X + X * Y = 0) (c d : ℝ × Op M) :
    fourTrace H ρ (t, Y) (t, X) c d = -fourTrace H ρ (t, X) (t, Y) c d ∧
    fourTrace H ρ c (t, Y) (t, X) d = -fourTrace H ρ c (t, X) (t, Y) d ∧
    fourTrace H ρ c d (t, Y) (t, X) = -fourTrace H ρ c d (t, X) (t, Y) := by
  have mulNeg (P Q : Op M) : P * (-Q) = -(P * Q) := by
    apply ContinuousLinearMap.ext
    intro v
    exact map_neg P (Q v)
  have negMul (P Q : Op M) : (-P) * Q = -(P * Q) := rfl
  have hp : heis H t Y * heis H t X = -(heis H t X * heis H t Y) := by
    rw [← heis_mul hH, ← heis_mul hH, eq_neg_of_add_eq_zero_left hXY]
    simp only [heis, mulNeg, negMul]
  refine ⟨?_, ?_, ?_⟩
  · simp [fourTrace, hp]
  · simp only [fourTrace, mul_assoc _ (heis H t Y) (heis H t X),
      mul_assoc _ (heis H t X) (heis H t Y), hp, mulNeg, negMul, map_neg, Matrix.mul_neg, trace_neg]
  · simp only [fourTrace, mul_assoc _ (heis H t Y) (heis H t X),
      mul_assoc _ (heis H t X) (heis H t Y), hp, mulNeg, map_neg, Matrix.mul_neg, trace_neg]

private lemma merge_swap_ann (H ρ : FockOp M) (hH : H.IsHermitian) (t : ℝ) (i j : Fin M)
    (c d : ℝ × Op M) :
    mergePairs (fourTrace H ρ) (t, annOp j) (t, annOp i) c d =
      -mergePairs (fourTrace H ρ) (t, annOp i) (t, annOp j) c d := by
  obtain ⟨h₁, h₂, h₃⟩ := fourTrace_swap_adjacent H ρ hH t _ _ (annOp_mul_annOp_add j i) c d
  by_cases hc : c.1 < t
  · simpa only [mergePairs, ite_eq_left hc] using h₁
  · by_cases hd : d.1 < t
    · simpa only [mergePairs, ite_eq_right hc, ite_eq_left hd] using h₂
    · simpa only [mergePairs, ite_eq_right hc, ite_eq_right hd] using h₃

private lemma merge_swap_cre (H ρ : FockOp M) (hH : H.IsHermitian) (t : ℝ) (k l : Fin M)
    (a b : ℝ × Op M) :
    mergePairs (fourTrace H ρ) a b (t, creOp k) (t, creOp l) =
      -mergePairs (fourTrace H ρ) a b (t, creOp l) (t, creOp k) := by
  obtain ⟨h₁, h₂, h₃⟩ := fourTrace_swap_adjacent H ρ hH t _ _ (creOp_mul_creOp_add k l) a b
  by_cases hb : t < b.1
  · simpa only [mergePairs, ite_eq_left hb] using h₃
  · by_cases ha : t < a.1
    · simpa only [mergePairs, ite_eq_right hb, ite_eq_left ha] using h₂
    · simpa only [mergePairs, ite_eq_right hb, ite_eq_right ha] using h₁

/-- Exchanging the incoming mode--time pairs changes the sign, also at coincident times. -/
theorem greenTwoState_swap_ann (H ρ : FockOp M) (hH : H.IsHermitian) (i j k l : Fin M)
    (t₁ t₂ s₁ s₂ : ℝ) : greenTwoState H ρ j i k l t₂ t₁ s₁ s₂ =
      -greenTwoState H ρ i j k l t₁ t₂ s₁ s₂ := by
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · simp [greenTwoState, timeOrderFour, orderPair, h, h.asymm]
  · simp only [greenTwoState, timeOrderFour, orderPair, lt_self_iff_false, ite_false, neg_neg]
    split_ifs <;> simp [merge_swap_ann H ρ hH t₁ i j]
  · simp [greenTwoState, timeOrderFour, orderPair, h, h.asymm]

/-- Exchanging the outgoing mode--time pairs changes the sign, also at coincident times. -/
theorem greenTwoState_swap_cre (H ρ : FockOp M) (hH : H.IsHermitian) (i j k l : Fin M)
    (t₁ t₂ s₁ s₂ : ℝ) : greenTwoState H ρ i j l k t₁ t₂ s₂ s₁ =
      -greenTwoState H ρ i j k l t₁ t₂ s₁ s₂ := by
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · simp only [greenTwoState, timeOrderFour, orderPair, h, h.asymm, ite_false, ite_true]
    split_ifs <;> simp
  · simp only [greenTwoState, timeOrderFour, orderPair, lt_self_iff_false, ite_false, neg_neg]
    split_ifs <;> simp [merge_swap_cre H ρ hH s₁ k l]
  · simp only [greenTwoState, timeOrderFour, orderPair, h, h.asymm, ite_false, ite_true]
    split_ifs <;> simp

/-- For an ensemble, four zero times give minus the two-body matrix with creator
indices first. Stationarity is unnecessary for this identity. -/
theorem greenTwoState_zero {ι : Type*} [Fintype ι] (H : FockOp M)
    (w : ι → ℝ) (Ψ : ι → Fock M) (i j k l : Fin M) :
    greenTwoState H (∑ a, (w a : ℂ) • proj (Ψ a)) i j k l 0 0 0 0 =
      -rdm2Ens w Ψ (k, l) (i, j) := by
  simp only [greenTwoState, timeOrderFour, orderPair, mergePairs, lt_self_iff_false, ite_false,
    fourTrace, heis_zero, trace_sum_proj_mul]
  congr 1
  simp only [rdm2Ens, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg ((w a : ℂ) * ·) ?_
  change rdm2 (Ψ a) (l, k) (j, i) = _
  rw [rdm2_swap_left (Ψ a) k l, rdm2_swap_right (Ψ a) (k, l) i j, neg_neg]

/-- Lehmann expansion of the four-time function in any energy eigenbasis in which
the ensemble is diagonal. Each of the four matrix elements carries its own time and
energy difference. The last intermediate index returns to the initial state. -/
theorem greenTwoState_eq_lehmann {ι : Type*} [Fintype ι] {H : FockOp M} (hH : H.IsHermitian)
    (b : OrthonormalBasis ι ℂ (Fock M)) {E : ι → ℝ}
    (hb : ∀ a, toFockCLM H (b a) = (E a : ℂ) • b a) (p : ι → ℝ)
    (i j k l : Fin M) (t₁ t₂ s₁ s₂ : ℝ) :
    let elem (x : ℝ × (Fock M →L[ℂ] Fock M)) (a c : ι) :=
      Complex.exp (I * (E a - E c : ℝ) * x.1) * inner ℂ (b a) (x.2 (b c))
    greenTwoState H (∑ a, (p a : ℂ) • proj (b a)) i j k l t₁ t₂ s₁ s₂ =
      -timeOrderFour (fun x y z u =>
        ∑ a, (p a : ℂ) * ∑ c, elem x a c * ∑ d, elem y c d *
          ∑ e, elem z d e * elem u e a)
        (t₁, annOp i) (t₂, annOp j) (s₂, creOp l) (s₁, creOp k) := by
  intro elem
  have he (x : ℝ × Op M) (a c : ι) :
      inner ℂ (b a) (heis H x.1 x.2 (b c)) = elem x a c := by
    change inner ℂ (b a) (evol H (-x.1) (x.2 (evol H x.1 (b c)))) = _
    rw [inner_evol_of_eigen hH (hb a), evol_apply_of_eigen (hb c), map_smul,
      inner_smul_right, ← mul_assoc, ← Complex.exp_add]
    dsimp [elem]
    push_cast
    ring_nf
  have insertBasis (x : ℝ × Op M) (a : ι) (v : Fock M) :
      inner ℂ (b a) (heis H x.1 x.2 v) = ∑ c, elem x a c * inner ℂ (b c) v := by
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, inner_sum, map_smul, inner_smul_right, he, mul_comm]
  unfold greenTwoState
  congr 2
  funext x y z u
  rw [fourTrace, trace_sum_proj_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg ((p a : ℂ) * ·) ?_
  change inner ℂ (b a)
    (heis H x.1 x.2 (heis H y.1 y.2 (heis H z.1 z.2 (heis H u.1 u.2 (b a))))) = _
  rw [insertBasis x]
  refine Finset.sum_congr rfl fun c _ => congrArg (elem x a c * ·) ?_
  rw [insertBasis y]
  refine Finset.sum_congr rfl fun d _ => congrArg (elem y c d * ·) ?_
  rw [insertBasis z]
  exact Finset.sum_congr rfl fun e _ => congrArg (elem z d e * ·) (he u e a)

end QM.Green
