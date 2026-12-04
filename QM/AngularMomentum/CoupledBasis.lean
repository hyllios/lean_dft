/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QM.AngularMomentum.CGSeries

/-!
# Normalized coupled states and Clebsch–Gordan coefficients

The spin inner product makes the raising and lowering operators adjoints. Normalizing the
product and coupled bases gives their change-of-basis matrix.

## Main results

* `cgCoeff_eq_pairIp` expresses each coefficient as an inner product.
* `cg_orthogonal_left`, `cg_orthogonal_right` and `cg_recursion` give orthogonality and recursion.
-/

namespace QM.AngularMomentum

open Module

/-! ### The inner product on `V_j` -/

/-- `N_k = Π_{i<k} (i + 1)(n - i)`, the squared norm of `e_k`. -/
noncomputable def spinN (n k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (((i : ℝ) + 1) * ((n : ℝ) - i))

lemma spinN_succ (n k : ℕ) : spinN n (k + 1) = spinN n k * (((k : ℝ) + 1) * ((n : ℝ) - k)) := by
  rw [spinN, Finset.prod_range_succ]; rfl

lemma spinN_pos {n k : ℕ} (hk : k ≤ n) : 0 < spinN n k := by
  refine Finset.prod_pos fun i hi => ?_
  have := Finset.mem_range.mp hi
  have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

/-- The inner product on `V_j` in which `e_k` has squared norm `N_k`. -/
noncomputable def spinIp (n : ℕ) (f g : Fin (n + 1) → ℝ) : ℝ := ∑ i, f i * g i * spinN n i

/-- **`S₊† = S₋`.** -/
theorem spinIp_Sp (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    spinIp n (spinSp n f) g = spinIp n f (spinSm n g) := by
  unfold spinIp
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hl : spinSp n f (Fin.last n) = 0 := by
    rw [spinSp_apply, dite_eq_right (by simp)]
  have h0 : spinSm n g 0 = 0 := by rw [spinSm_apply, dite_eq_left rfl]
  rw [hl, h0, zero_mul, zero_mul, add_zero, mul_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) < n := j.2
  rw [spinSp_apply, dite_eq_left (by simp [hj]), spinSm_apply,
    dite_eq_right (Fin.succ_ne_zero j)]
  have e1 : (⟨(Fin.castSucc j : ℕ) + 1, by simp⟩ : Fin (n + 1)) = j.succ :=
    Fin.ext (by simp)
  have e2 : (⟨(j.succ : ℕ) - 1, by simp⟩ : Fin (n + 1)) = Fin.castSucc j :=
    Fin.ext (by simp)
  rw [e1, e2]
  simp only [Fin.val_castSucc, Fin.val_succ, spinN_succ]
  ring

lemma spinN_eq (n k : ℕ) : spinN n k = ((k.factorial * n.descFactorial k : ℕ) : ℝ) := by
  induction k with
  | zero => simp [spinN]
  | succ k ih =>
    rw [spinN_succ, ih, Nat.factorial_succ, Nat.descFactorial_succ]
    rcases le_or_gt k n with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr h]; simp

lemma spinN_nonneg (n k : ℕ) : 0 ≤ spinN n k := by rw [spinN_eq]; positivity

lemma spinN_eq_zero {n k : ℕ} (h : n < k) : spinN n k = 0 := by
  rw [spinN_eq, (Nat.descFactorial_eq_zero_iff_lt).mpr h]; simp

/-! ### The inner product on `V_{j₁} ⊗ V_{j₂}` -/

section Pair

variable (n₁ n₂ : ℕ)

/-- The inner product on the product in which `e_x ⊗ e_y` has squared norm `N_x N_y`. -/
noncomputable def pairIp (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) : ℝ :=
  ∑ q, f q * g q * (spinN n₁ q.1 * spinN n₂ q.2)

variable {n₁ n₂}

lemma pairIp_comm (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ f g = pairIp n₁ n₂ g f := by
  unfold pairIp; exact Finset.sum_congr rfl fun _ _ => by ring

lemma pairIp_add_left (f g h : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (f + g) h = pairIp n₁ n₂ f h + pairIp n₁ n₂ g h := by
  unfold pairIp; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

lemma pairIp_add_right (f g h : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ f (g + h) = pairIp n₁ n₂ f g + pairIp n₁ n₂ f h := by
  rw [pairIp_comm, pairIp_add_left, pairIp_comm g, pairIp_comm h]

lemma pairIp_smul_left (c : ℝ) (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (c • f) g = c * pairIp n₁ n₂ f g := by
  unfold pairIp; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma pairIp_smul_right (c : ℝ) (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ f (c • g) = c * pairIp n₁ n₂ f g := by
  rw [pairIp_comm, pairIp_smul_left, pairIp_comm]

lemma pairIp_zero_left (g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) : pairIp n₁ n₂ 0 g = 0 := by
  simp [pairIp]

lemma spinN_mul_pos (q : Fin (n₁ + 1) × Fin (n₂ + 1)) : 0 < spinN n₁ q.1 * spinN n₂ q.2 :=
  mul_pos (spinN_pos (Nat.lt_succ_iff.mp q.1.2)) (spinN_pos (Nat.lt_succ_iff.mp q.2.2))

lemma pairIp_self_pos {f : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ} (hf : f ≠ 0) :
    0 < pairIp n₁ n₂ f f := by
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by
    by_contra h; exact hf (funext fun q => not_not.mp fun hq => h ⟨q, hq⟩)
  unfold pairIp
  refine Finset.sum_pos' (fun i _ => mul_nonneg (mul_self_nonneg _) (spinN_mul_pos i).le)
    ⟨q, Finset.mem_univ _, mul_pos (mul_self_pos.mpr hq) (spinN_mul_pos q)⟩

lemma pairIp_self_nonneg (f : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) : 0 ≤ pairIp n₁ n₂ f f := by
  by_cases hf : f = 0
  · rw [hf, pairIp_zero_left]
  · exact (pairIp_self_pos hf).le

lemma eq_zero_of_pairIp_self {f : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ}
    (h : pairIp n₁ n₂ f f = 0) : f = 0 := by
  by_contra hf; exact (pairIp_self_pos hf).ne' h

lemma pairIp_onFst (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (onFst (spinSp n₁) f) g = pairIp n₁ n₂ f (onFst (spinSm n₁) g) := by
  unfold pairIp
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := spinIp_Sp n₁ (fun i => f (i, y)) (fun i => g (i, y))
  simp only [spinIp] at h
  simp only [onFst_apply]
  calc _ = (∑ x, spinSp n₁ (fun i => f (i, y)) x * g (x, y) * spinN n₁ x) * spinN n₂ y := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ x, f (x, y) * spinSm n₁ (fun i => g (i, y)) x * spinN n₁ x) * spinN n₂ y := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma pairIp_onSnd (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (onSnd (spinSp n₂) f) g = pairIp n₁ n₂ f (onSnd (spinSm n₂) g) := by
  unfold pairIp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := spinIp_Sp n₂ (fun j => f (x, j)) (fun j => g (x, j))
  simp only [spinIp] at h
  simp only [onSnd_apply]
  calc _ = (∑ y, spinSp n₂ (fun j => f (x, j)) y * g (x, y) * spinN n₂ y) * spinN n₁ x := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ y, f (x, y) * spinSm n₂ (fun j => g (x, j)) y * spinN n₂ y) * spinN n₁ x := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`J₊† = J₋`.** -/
theorem pairIp_Jp (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (pairJp n₁ n₂ f) g = pairIp n₁ n₂ f (pairJm n₁ n₂ g) := by
  simp only [pairJp, pairJm, LinearMap.add_apply, pairIp_add_left, pairIp_add_right,
    pairIp_onFst, pairIp_onSnd]

lemma pairIp_Jm (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (pairJm n₁ n₂ f) g = pairIp n₁ n₂ f (pairJp n₁ n₂ g) := by
  rw [pairIp_comm, ← pairIp_Jp, pairIp_comm]

lemma pairIp_Jz (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (pairJz n₁ n₂ f) g = pairIp n₁ n₂ f (pairJz n₁ n₂ g) := by
  unfold pairIp
  exact Finset.sum_congr rfl fun ⟨x, y⟩ _ => by rw [pairJz_apply, pairJz_apply]; ring

lemma pairIp_S2 (f g : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ ((isSU2_pair (K := ℝ) n₁ n₂).S2 f) g =
      pairIp n₁ n₂ f ((isSU2_pair (K := ℝ) n₁ n₂).S2 g) := by
  simp only [IsSU2.S2, LinearMap.add_apply, mul_apply_eq_comp, pairIp_add_left,
    pairIp_add_right, pairIp_Jm, pairIp_Jz, ← pairIp_Jp]

/-- Eigenvectors of a self-adjoint operator for distinct eigenvalues are orthogonal. -/
lemma pairIp_eq_zero_of_eigen {A : End ℝ (Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ)}
    (hA : ∀ f g, pairIp n₁ n₂ (A f) g = pairIp n₁ n₂ f (A g))
    {v w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ} {a b : ℝ} (hv : A v = a • v) (hw : A w = b • w)
    (hab : a ≠ b) : pairIp n₁ n₂ v w = 0 := by
  have h := hA v w
  rw [hv, hw, pairIp_smul_left, pairIp_smul_right] at h
  have : (a - b) * pairIp n₁ n₂ v w = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)

end Pair

/-! ### Clebsch–Gordan coefficients -/

section CG

variable {n₁ n₂ : ℕ}

variable (n₁ n₂) in
/-- The unnormalized coupled state `(J₋)^k hw_p`, with `J = j₁ + j₂ - p` and `M = J - k`. -/
noncomputable abbrev cgLadder (p k : ℕ) : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ :=
  (isSU2_pair (K := ℝ) n₁ n₂).ladder (hw n₁ n₂ p) k

lemma cgLadder_zero (p : ℕ) : cgLadder n₁ n₂ p 0 = hw n₁ n₂ p := by
  simp [cgLadder, IsSU2.ladder]

lemma cgLadder_ne_zero {p k : ℕ} (hp : p ≤ min n₁ n₂) (hk : k ≤ n₁ + n₂ - 2 * p) :
    cgLadder n₁ n₂ p k ≠ 0 :=
  (isSU2_pair n₁ n₂).ladder_ne_zero_of_le (hw_ladder_stop n₁ n₂ hp).1 hk

/-- `‖|J, M - 1⟩‖² = (J + M)(J - M + 1) ‖|J, M⟩‖²` for the unnormalized ladder. -/
lemma pairIp_cgLadder_succ {p : ℕ} (hp : p ≤ min n₁ n₂) (k : ℕ) :
    pairIp n₁ n₂ (cgLadder n₁ n₂ p (k + 1)) (cgLadder n₁ n₂ p (k + 1)) =
      ((k : ℝ) + 1) * ((n₁ : ℝ) + n₂ - 2 * p - k) *
        pairIp n₁ n₂ (cgLadder n₁ n₂ p k) (cgLadder n₁ n₂ p k) := by
  have h1 := (isSU2_pair (K := ℝ) n₁ n₂).Sp_ladder_succ (pairJp_hw (K := ℝ) hp)
    (pairJz_hw (K := ℝ) p) k
  rw [cgLadder, IsSU2.ladder_succ, ← pairIp_Jp, ← IsSU2.ladder_succ, h1, pairIp_smul_left]
  ring

variable (n₁ n₂) in
/-- The component of `(J₋)^k hw_p` along `e_x ⊗ e_y`, extended by zero to all `x, y : ℕ`. -/
noncomputable def cgAmp (p k x y : ℕ) : ℝ :=
  if h : x ≤ n₁ ∧ y ≤ n₂ then
    cgLadder n₁ n₂ p k (⟨x, Nat.lt_succ_of_le h.1⟩, ⟨y, Nat.lt_succ_of_le h.2⟩)
  else 0

lemma cgAmp_fin (p k : ℕ) (x : Fin (n₁ + 1)) (y : Fin (n₂ + 1)) :
    cgAmp n₁ n₂ p k x y = cgLadder n₁ n₂ p k (x, y) := by
  rw [cgAmp, dite_eq_left ⟨Nat.lt_succ_iff.mp x.2, Nat.lt_succ_iff.mp y.2⟩]

lemma cgAmp_of_not {p k x y : ℕ} (h : ¬(x ≤ n₁ ∧ y ≤ n₂)) : cgAmp n₁ n₂ p k x y = 0 := by
  rw [cgAmp, dite_eq_right h]

/-- The `J₋` recursion for the unnormalized components. -/
lemma cgAmp_succ {p k x y : ℕ} (hx : x ≤ n₁) (hy : y ≤ n₂) :
    cgAmp n₁ n₂ p (k + 1) x y =
      (if x = 0 then 0 else cgAmp n₁ n₂ p k (x - 1) y) +
        (if y = 0 then 0 else cgAmp n₁ n₂ p k x (y - 1)) := by
  rw [cgAmp, dite_eq_left ⟨hx, hy⟩, cgLadder, IsSU2.ladder_succ]
  change onFst (spinSm (K := ℝ) n₁) _ _ + onSnd (spinSm (K := ℝ) n₂) _ _ = _
  rw [onFst_apply, onSnd_apply, spinSm_apply, spinSm_apply]
  congr 1
  · by_cases h0 : x = 0
    · subst h0; rfl
    · have h0' : (⟨x, Nat.lt_succ_of_le hx⟩ : Fin (n₁ + 1)) ≠ 0 := by
        rw [Ne, Fin.ext_iff]; exact h0
      rw [dite_eq_right h0', ite_eq_right h0, cgAmp, dite_eq_left ⟨by omega, hy⟩]
  · by_cases h0 : y = 0
    · subst h0; rfl
    · have h0' : (⟨y, Nat.lt_succ_of_le hy⟩ : Fin (n₂ + 1)) ≠ 0 := by
        rw [Ne, Fin.ext_iff]; exact h0
      rw [dite_eq_right h0', ite_eq_right h0, cgAmp, dite_eq_left ⟨hx, by omega⟩]

/-- **Selection rule** for the unnormalized components. -/
lemma cgAmp_eq_zero {p k x y : ℕ} (h : x + y ≠ p + k) : cgAmp n₁ n₂ p k x y = 0 := by
  induction k generalizing x y with
  | zero =>
    by_cases hr : x ≤ n₁ ∧ y ≤ n₂
    · rw [cgAmp, dite_eq_left hr, cgLadder_zero]; exact hw_of_ne (by simpa using h)
    · exact cgAmp_of_not hr
  | succ k ih =>
    by_cases hr : x ≤ n₁ ∧ y ≤ n₂
    · rw [cgAmp_succ hr.1 hr.2]
      split_ifs with h1 h2 h2
      · ring
      · rw [ih (by omega)]; ring
      · rw [ih (by omega)]; ring
      · rw [ih (by omega), ih (by omega)]; ring
    · exact cgAmp_of_not hr

variable (n₁ n₂) in
/-- **Clebsch–Gordan coefficients** `⟨j₁ m₁; j₂ m₂ | J M⟩` with `j₁ = n₁/2`, `j₂ = n₂/2`,
`J = j₁ + j₂ - p`, `M = J - k`, `m₁ = j₁ - x` and `m₂ = j₂ - y`: the coordinate of the normalized
`|J, M⟩` along the normalized `|j₁ m₁⟩ ⊗ |j₂ m₂⟩` (`cgCoeff_eq_pairIp`). It vanishes for `x > n₁` or
`y > n₂`. -/
noncomputable def cgCoeff (p k x y : ℕ) : ℝ :=
  cgAmp n₁ n₂ p k x y * √(spinN n₁ x * spinN n₂ y) /
    √(pairIp n₁ n₂ (cgLadder n₁ n₂ p k) (cgLadder n₁ n₂ p k))

variable (n₁ n₂) in
/-- The normalized coupled state `|J, M⟩`. -/
noncomputable def cgState (p k : ℕ) : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ :=
  (√(pairIp n₁ n₂ (cgLadder n₁ n₂ p k) (cgLadder n₁ n₂ p k)))⁻¹ • cgLadder n₁ n₂ p k

variable (n₁ n₂) in
/-- The normalized product state `|j₁ m₁⟩ ⊗ |j₂ m₂⟩`. -/
noncomputable def prodState (q : Fin (n₁ + 1) × Fin (n₂ + 1)) : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ :=
  Pi.single q (√(spinN n₁ q.1 * spinN n₂ q.2))⁻¹

lemma pairIp_single_left (q : Fin (n₁ + 1) × Fin (n₂ + 1)) (c : ℝ)
    (f : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) :
    pairIp n₁ n₂ (Pi.single q c) f = c * f q * (spinN n₁ q.1 * spinN n₂ q.2) := by
  unfold pairIp
  rw [Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp)]
  simp

/-- The product states are orthonormal. -/
theorem pairIp_prodState (q q' : Fin (n₁ + 1) × Fin (n₂ + 1)) :
    pairIp n₁ n₂ (prodState n₁ n₂ q) (prodState n₁ n₂ q') = if q = q' then 1 else 0 := by
  rw [prodState, pairIp_single_left, prodState]
  by_cases h : q = q'
  · subst h
    rw [Pi.single_eq_same, ← mul_inv, ← sq,
      Real.sq_sqrt (spinN_mul_pos q).le, inv_mul_cancel₀ (spinN_mul_pos q).ne']
    simp
  · rw [Pi.single_eq_of_ne h]; simp [h]

/-- The Clebsch–Gordan coefficient is the coordinate `⟨j₁ m₁; j₂ m₂ | J M⟩` of the normalized
coupled state along the normalized product state. -/
theorem cgCoeff_eq_pairIp (p k : ℕ) (q : Fin (n₁ + 1) × Fin (n₂ + 1)) :
    cgCoeff n₁ n₂ p k q.1 q.2 = pairIp n₁ n₂ (prodState n₁ n₂ q) (cgState n₁ n₂ p k) := by
  rw [prodState, pairIp_single_left, cgState, cgCoeff, cgAmp_fin, Pi.smul_apply, smul_eq_mul]
  rw [show ∀ a b c d : ℝ, a⁻¹ * (b⁻¹ * c) * d = c / b * (d / a) from fun _ _ _ _ => by ring,
    Real.div_sqrt]
  ring

/-- **Selection rule**: `⟨j₁ m₁; j₂ m₂ | J M⟩ = 0` unless `M = m₁ + m₂`. -/
theorem cgCoeff_eq_zero {p k x y : ℕ} (h : x + y ≠ p + k) : cgCoeff n₁ n₂ p k x y = 0 := by
  rw [cgCoeff, cgAmp_eq_zero h]; simp

/-- **Condon–Shortley phase**: `⟨j₁ j₁; j₂ (J - j₁) | J J⟩ > 0`. -/
theorem cgCoeff_phase {p : ℕ} (hp : p ≤ min n₁ n₂) : 0 < cgCoeff n₁ n₂ p 0 0 p := by
  have hp2 : p ≤ n₂ := le_trans hp (min_le_right _ _)
  have h1 : cgAmp n₁ n₂ p 0 0 p = 1 := by
    rw [cgAmp, dite_eq_left ⟨Nat.zero_le _, hp2⟩, cgLadder_zero, hw_of_eq (by simp)]
    rfl
  rw [cgCoeff, h1, one_mul]
  refine div_pos (Real.sqrt_pos.mpr (mul_pos (spinN_pos (Nat.zero_le _)) (spinN_pos hp2)))
    (Real.sqrt_pos.mpr (pairIp_self_pos (cgLadder_ne_zero hp (Nat.zero_le _))))

lemma cgCoeff_of_not {p k x y : ℕ} (h : ¬(x ≤ n₁ ∧ y ≤ n₂)) : cgCoeff n₁ n₂ p k x y = 0 := by
  rw [cgCoeff, cgAmp_of_not h]; simp

lemma cgCoeff_fin (p k : ℕ) (x : Fin (n₁ + 1)) (y : Fin (n₂ + 1)) :
    cgCoeff n₁ n₂ p k x y = cgState n₁ n₂ p k (x, y) * √(spinN n₁ x * spinN n₂ y) := by
  rw [cgCoeff, cgState, cgAmp_fin, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

lemma cgLadder_eq_zero_of_ne {p p' k k' : ℕ} (hp : p ≤ min n₁ n₂) (hp' : p' ≤ min n₁ n₂)
    (hne : ¬(p = p' ∧ k = k')) :
    pairIp n₁ n₂ (cgLadder n₁ n₂ p k) (cgLadder n₁ n₂ p' k') = 0 := by
  by_cases hpp : p = p'
  · subst hpp
    have hkk : k ≠ k' := fun h => hne ⟨rfl, h⟩
    refine pairIp_eq_zero_of_eigen pairIp_Jz
      ((isSU2_pair n₁ n₂).Sz_ladder (pairJz_hw (K := ℝ) p) k)
      ((isSU2_pair n₁ n₂).Sz_ladder (pairJz_hw (K := ℝ) p) k') ?_
    intro h; apply hkk; exact_mod_cast sub_right_inj.mp h
  · refine pairIp_eq_zero_of_eigen pairIp_S2
      ((isSU2_pair n₁ n₂).S2_ladder (pairJp_hw (K := ℝ) hp) (pairJz_hw (K := ℝ) p) k)
      ((isSU2_pair n₁ n₂).S2_ladder (pairJp_hw (K := ℝ) hp') (pairJz_hw (K := ℝ) p') k') ?_
    intro h
    have m1 := min_le_left n₁ n₂
    have m2 := min_le_right n₁ n₂
    have h1 : (2 * p : ℝ) ≤ n₁ + n₂ := by exact_mod_cast (show 2 * p ≤ n₁ + n₂ by omega)
    have h2 : (2 * p' : ℝ) ≤ n₁ + n₂ := by exact_mod_cast (show 2 * p' ≤ n₁ + n₂ by omega)
    have h3 : ((p' : ℝ) - p) * ((n₁ + n₂ : ℝ) - p - p' + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hpp (by exact_mod_cast (sub_eq_zero.mp h4).symm)
    · linarith

/-- The normalized coupled states are orthonormal. -/
theorem pairIp_cgState {p p' k k' : ℕ} (hp : p ≤ min n₁ n₂) (hk : k ≤ n₁ + n₂ - 2 * p)
    (hp' : p' ≤ min n₁ n₂) :
    pairIp n₁ n₂ (cgState n₁ n₂ p k) (cgState n₁ n₂ p' k') = if p = p' ∧ k = k' then 1 else 0 := by
  rw [cgState, cgState, pairIp_smul_left, pairIp_smul_right]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hpos := pairIp_self_pos (cgLadder_ne_zero hp hk)
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [cgLadder_eq_zero_of_ne hp hp' h]; ring

lemma sum_cgCoeff_mul (p k p' k' : ℕ) :
    ∑ x ∈ Finset.range (n₁ + 1), ∑ y ∈ Finset.range (n₂ + 1),
      cgCoeff n₁ n₂ p k x y * cgCoeff n₁ n₂ p' k' x y =
        pairIp n₁ n₂ (cgState n₁ n₂ p k) (cgState n₁ n₂ p' k') := by
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  unfold pairIp
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [cgCoeff_fin, cgCoeff_fin]
  have hN : √(spinN n₁ x * spinN n₂ y) * √(spinN n₁ x * spinN n₂ y) =
      spinN n₁ x * spinN n₂ y := Real.mul_self_sqrt (spinN_mul_pos (x, y)).le
  linear_combination (cgState n₁ n₂ p k (x, y) * cgState n₁ n₂ p' k' (x, y)) * hN

/-- **First orthogonality relation**
`Σ_{m₁ m₂} ⟨j₁ m₁; j₂ m₂ | J M⟩ ⟨j₁ m₁; j₂ m₂ | J' M'⟩ = δ_{J J'} δ_{M M'}`. -/
theorem cg_orthogonal_left {p p' k k' : ℕ} (hp : p ≤ min n₁ n₂) (hk : k ≤ n₁ + n₂ - 2 * p)
    (hp' : p' ≤ min n₁ n₂) :
    ∑ x ∈ Finset.range (n₁ + 1), ∑ y ∈ Finset.range (n₂ + 1),
      cgCoeff n₁ n₂ p k x y * cgCoeff n₁ n₂ p' k' x y = if p = p' ∧ k = k' then 1 else 0 := by
  rw [sum_cgCoeff_mul, pairIp_cgState hp hk hp']

lemma card_cgIdx : Fintype.card (CGIdx n₁ n₂) = Fintype.card (Fin (n₁ + 1) × Fin (n₂ + 1)) := by
  rw [Fintype.card_sigma, Fintype.card_prod]
  simp only [Fintype.card_fin]
  exact sum_cg_dims n₁ n₂

/-- **Second orthogonality relation**
`Σ_{J M} ⟨j₁ m₁; j₂ m₂ | J M⟩ ⟨j₁ m₁'; j₂ m₂' | J M⟩ = δ_{m₁ m₁'} δ_{m₂ m₂'}`. -/
theorem cg_orthogonal_right {x x' y y' : ℕ} (hx : x ≤ n₁) (hx' : x' ≤ n₁) (hy : y ≤ n₂)
    (hy' : y' ≤ n₂) :
    ∑ p ∈ Finset.range (min n₁ n₂ + 1), ∑ k ∈ Finset.range (n₁ + n₂ - 2 * p + 1),
      cgCoeff n₁ n₂ p k x y * cgCoeff n₁ n₂ p k x' y' = if x = x' ∧ y = y' then 1 else 0 := by
  classical
  let A : Matrix (Fin (n₁ + 1) × Fin (n₂ + 1)) (CGIdx n₁ n₂) ℝ :=
    fun q i => cgCoeff n₁ n₂ i.1 i.2 q.1 q.2
  have hA : A.transpose * A = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    simp only [A]
    have hi := cg_orthogonal_left (k' := i'.2) (Nat.lt_succ_iff.mp i.1.2)
      (Nat.lt_succ_iff.mp i.2.2) (Nat.lt_succ_iff.mp i'.1.2) (n₁ := n₁) (n₂ := n₂)
    rw [Finset.sum_range] at hi
    simp_rw [Finset.sum_range] at hi
    rw [Fintype.sum_prod_type, hi]
    obtain ⟨⟨p, hp⟩, ⟨k, hk⟩⟩ := i
    obtain ⟨⟨p', hp'⟩, ⟨k', hk'⟩⟩ := i'
    by_cases h : p = p' ∧ k = k'
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro he
      simp only [Sigma.mk.injEq, Fin.mk.injEq] at he
      obtain ⟨rfl, he2⟩ := he
      exact h ⟨rfl, by simpa using he2⟩
  have hAA : A * A.transpose = 1 := (Matrix.mul_eq_one_comm_of_card_eq (CGIdx n₁ n₂)
    (Fin (n₁ + 1) × Fin (n₂ + 1)) ℝ card_cgIdx).mp hA
  have h := congrFun (congrFun hAA (⟨x, Nat.lt_succ_of_le hx⟩, ⟨y, Nat.lt_succ_of_le hy⟩))
    (⟨x', Nat.lt_succ_of_le hx'⟩, ⟨y', Nat.lt_succ_of_le hy'⟩)
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply] at h
  simp only [Matrix.transpose_apply] at h
  simp only [A] at h
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  rw [h]
  simp [Prod.ext_iff, Fin.ext_iff]

/-- **The `J₋` recursion**
`√((J + M)(J - M + 1)) ⟨m₁ m₂ | J, M - 1⟩ =
  √((j₁ - m₁)(j₁ + m₁ + 1)) ⟨m₁ + 1, m₂ | J M⟩ + √((j₂ - m₂)(j₂ + m₂ + 1)) ⟨m₁, m₂ + 1 | J M⟩`
in the labels `M = J - k`, `m₁ = j₁ - x`, `m₂ = j₂ - y`, where `J + M = 2J - k`,
`J - M + 1 = k + 1`, `j₁ - m₁ = x` and `j₁ + m₁ + 1 = n₁ + 1 - x`. -/
theorem cg_recursion {p : ℕ} (hp : p ≤ min n₁ n₂) (k x y : ℕ) :
    √(((k : ℝ) + 1) * ((n₁ : ℝ) + n₂ - 2 * p - k)) * cgCoeff n₁ n₂ p (k + 1) x y =
      √((x : ℝ) * ((n₁ : ℝ) + 1 - x)) * cgCoeff n₁ n₂ p k (x - 1) y +
        √((y : ℝ) * ((n₂ : ℝ) + 1 - y)) * cgCoeff n₁ n₂ p k x (y - 1) := by
  set P := pairIp n₁ n₂ (cgLadder n₁ n₂ p k) (cgLadder n₁ n₂ p k) with hPdef
  set a : ℝ := ((k : ℝ) + 1) * ((n₁ : ℝ) + n₂ - 2 * p - k) with ha
  have hP1 : pairIp n₁ n₂ (cgLadder n₁ n₂ p (k + 1)) (cgLadder n₁ n₂ p (k + 1)) = a * P :=
    pairIp_cgLadder_succ hp k
  have hR : √((x : ℝ) * ((n₁ : ℝ) + 1 - x)) * cgCoeff n₁ n₂ p k (x - 1) y +
        √((y : ℝ) * ((n₂ : ℝ) + 1 - y)) * cgCoeff n₁ n₂ p k x (y - 1) =
      cgAmp n₁ n₂ p (k + 1) x y * √(spinN n₁ x * spinN n₂ y) / √P := by
    by_cases hr : x ≤ n₁ ∧ y ≤ n₂
    · rw [cgAmp_succ hr.1 hr.2, cgCoeff, cgCoeff]
      have t1 : √((x : ℝ) * ((n₁ : ℝ) + 1 - x)) *
          (cgAmp n₁ n₂ p k (x - 1) y * √(spinN n₁ (x - 1) * spinN n₂ y) / √P) =
          (if x = 0 then 0 else cgAmp n₁ n₂ p k (x - 1) y) * √(spinN n₁ x * spinN n₂ y) / √P := by
        split_ifs with h0
        · subst h0; simp
        · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          have hx : (0 : ℝ) ≤ ((x' + 1 : ℕ) : ℝ) * ((n₁ : ℝ) + 1 - ((x' + 1 : ℕ) : ℝ)) := by
            have : ((x' + 1 : ℕ) : ℝ) ≤ n₁ := by exact_mod_cast hr.1
            push_cast at this ⊢; nlinarith
          rw [Nat.add_sub_cancel, spinN_succ,
            show spinN n₁ x' * (((x' : ℝ) + 1) * ((n₁ : ℝ) - x')) * spinN n₂ y =
              (((x' + 1 : ℕ) : ℝ) * ((n₁ : ℝ) + 1 - ((x' + 1 : ℕ) : ℝ))) *
                (spinN n₁ x' * spinN n₂ y) by push_cast; ring,
            Real.sqrt_mul hx]
          ring
      have t2 : √((y : ℝ) * ((n₂ : ℝ) + 1 - y)) *
          (cgAmp n₁ n₂ p k x (y - 1) * √(spinN n₁ x * spinN n₂ (y - 1)) / √P) =
          (if y = 0 then 0 else cgAmp n₁ n₂ p k x (y - 1)) * √(spinN n₁ x * spinN n₂ y) / √P := by
        split_ifs with h0
        · subst h0; simp
        · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
          have hy : (0 : ℝ) ≤ ((y' + 1 : ℕ) : ℝ) * ((n₂ : ℝ) + 1 - ((y' + 1 : ℕ) : ℝ)) := by
            have : ((y' + 1 : ℕ) : ℝ) ≤ n₂ := by exact_mod_cast hr.2
            push_cast at this ⊢; nlinarith
          rw [Nat.add_sub_cancel, spinN_succ,
            show spinN n₁ x * (spinN n₂ y' * (((y' : ℝ) + 1) * ((n₂ : ℝ) - y'))) =
              (((y' + 1 : ℕ) : ℝ) * ((n₂ : ℝ) + 1 - ((y' + 1 : ℕ) : ℝ))) *
                (spinN n₁ x * spinN n₂ y') by push_cast; ring,
            Real.sqrt_mul hy]
          ring
      rw [t1, t2]; ring
    · rw [cgAmp_of_not hr, zero_mul, zero_div]
      have t1 : √((x : ℝ) * ((n₁ : ℝ) + 1 - x)) * cgCoeff n₁ n₂ p k (x - 1) y = 0 := by
        by_cases hx1 : x = n₁ + 1
        · subst hx1; push_cast; simp
        · rw [cgCoeff_of_not (by omega), mul_zero]
      have t2 : √((y : ℝ) * ((n₂ : ℝ) + 1 - y)) * cgCoeff n₁ n₂ p k x (y - 1) = 0 := by
        by_cases hy1 : y = n₂ + 1
        · subst hy1; push_cast; simp
        · rw [cgCoeff_of_not (by omega), mul_zero]
      rw [t1, t2, add_zero]
  rw [hR, cgCoeff, hP1]
  by_cases hP0 : P = 0
  · simp [hP0]
  have hPpos : 0 < P := lt_of_le_of_ne (pairIp_self_nonneg _) (Ne.symm hP0)
  by_cases ha0 : a ≤ 0
  · have hz : cgLadder n₁ n₂ p (k + 1) = 0 := by
      refine eq_zero_of_pairIp_self ?_
      rw [hP1]
      exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha0 hPpos.le)
        (hP1 ▸ pairIp_self_nonneg _)
    have hamp : cgAmp n₁ n₂ p (k + 1) x y = 0 := by
      unfold cgAmp; split_ifs
      · rw [hz]; rfl
      · rfl
    simp [hamp]
  · push Not at ha0
    rw [Real.sqrt_mul ha0.le]
    have h1 : √a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
    have h2 : √P ≠ 0 := (Real.sqrt_pos.mpr hPpos).ne'
    field_simp

end CG

end QM.AngularMomentum
