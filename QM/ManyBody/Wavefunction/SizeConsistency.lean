/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Wavefunction.Exponential

/-!
# Size consistency

**Coupled cluster is size consistent.** Split the orbitals into `A` and `Aᶜ`, with Hamiltonians
`H_A`, `H_B` whose integrals live on `A` and `Aᶜ` (no interaction between the subsystems). If
`e^{T_A} Φ_S` and `e^{T_B} Φ_S` are eigenstates of `H_A` and `H_B`, with `T_A` exciting inside `A`
and `T_B` inside `Aᶜ`, then `e^{T_A + T_B} Φ_S` is an eigenstate of `H_A + H_B` with energy
`E_A + E_B`, and `T_A + T_B` is its unique cluster operator. The key point is that `H_A` commutes
with excitations outside `A`.

**Truncated CI is not.** For one half-filled Hubbard dimer the singlet ground state lies in
`span{Φ₀, Φ_D}` (reference and double excitation), with CI matrix `!![a, c; c, b]`,
`a = -2t + U/2`, `b = 2t + U/2`, `c = U/2`. For two noninteracting copies, CI truncated at doubles
works in `span{Φ₀Φ₀, Φ_DΦ₀, Φ₀Φ_D}` and misses the quadruple excitation `Φ_DΦ_D`, which the exact
product state needs. For every `c ≠ 0` the truncated energy lies strictly above `2 E₁`. This part is
stated for the reduced CI matrices. The reduction of the Fock-space problem to them (by spin and
spatial symmetry, and the absence of coupling between the copies) was checked numerically and is
not formalized.

## Main definitions

* `clusterSpaceOn S A`, `SupportedOn A h V`: excitations and Hamiltonians local to `A`.
* `ciOne`, `cidTwo`, `ciTwo`, `groundOne`: the reduced CI matrices and the one-copy energy.

## Main results

* `sizeConsistent`: **size consistency of coupled cluster**.
* `groundOne_two_lt_cidTwo`, `hubbardDimer_cid_gt`: CID is not size consistent.
* `exists_ciTwo_eigen`: full CI is size consistent for the same model.
-/

namespace QM.ManyBody

open Matrix Finset IsNilpotent

variable {M : ℕ}

/-- The excitations of `S` inside the orbital set `A`. -/
noncomputable def clusterSpaceOn (S A : Finset (Fin M)) : Submodule ℂ (FockOp M) :=
  Submodule.span ℂ {X | ∃ k, 0 < k ∧ ∃ a i : Fin k → Fin M, (∀ m, a m ∉ S ∧ a m ∈ A) ∧
    (∀ m, i m ∈ S ∧ i m ∈ A) ∧ X = excString a i}

variable {S A : Finset (Fin M)}

lemma clusterSpaceOn_le : clusterSpaceOn S A ≤ clusterSpace S :=
  Submodule.span_mono fun _ ⟨k, hk, a, i, ha, hi, h⟩ =>
    ⟨k, hk, a, i, fun m => (ha m).1, fun m => (hi m).1, h⟩

/-- Operators built from the modes of `A` commute with single excitations outside `A`. -/
lemma commute_clusterSpaceOn_of {Y : FockOp M}
    (hY : ∀ b j, b ∉ A → j ∉ A → Commute (cre b * ann j) Y) {X : FockOp M}
    (hX : X ∈ clusterSpaceOn S Aᶜ) : Commute X Y := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, -, a, i, ha, hi, rfl⟩ := hx
    rw [excString_eq fun m m' h => (ha m').1 (by rw [← h]; exact (hi m).1)]
    exact Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
      exact hY _ _ (mem_compl.1 (ha m).2) (mem_compl.1 (hi m).2)
  | zero => exact Commute.zero_left _
  | add x z _ _ h1 h2 => exact h1.add_left h2
  | smul c x _ h => exact h.smul_left c

lemma commute_cre_of_notMem {b j p : Fin M} (hjp : j ≠ p) : Commute (cre b * ann j) (cre p) :=
  hop_commute_cre hjp

lemma commute_ann_of_notMem {b j p : Fin M} (hpb : p ≠ b) : Commute (cre b * ann j) (ann p) :=
  (ann_commute_hop hpb).symm

/-- A Hamiltonian whose integrals live on `A`. -/
def SupportedOn (A : Finset (Fin M)) (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : Prop :=
  (∀ p q, h p q ≠ 0 → p ∈ A ∧ q ∈ A) ∧
    ∀ p q r s, V (p, q) (r, s) ≠ 0 → p ∈ A ∧ q ∈ A ∧ r ∈ A ∧ s ∈ A

lemma commute_ham_of_supportedOn {h : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hs : SupportedOn A h V) {b j : Fin M}
    (hb : b ∉ A) (hj : j ∉ A) : Commute (cre b * ann j) (ham h V) := by
  have hc : ∀ p, p ∈ A → Commute (cre b * ann j) (cre p) := fun p hp =>
    commute_cre_of_notMem fun e => hj (e ▸ hp)
  have ha : ∀ p, p ∈ A → Commute (cre b * ann j) (ann p) := fun p hp =>
    commute_ann_of_notMem fun e => hb (e ▸ hp)
  refine Commute.add_right ?_ ?_
  · refine Commute.sum_right _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ => ?_
    by_cases h0 : h p q = 0
    · rw [h0, zero_smul]; exact Commute.zero_right _
    · obtain ⟨hp, hq⟩ := hs.1 p q h0
      exact ((hc p hp).mul_right (ha q hq)).smul_right _
  · refine Commute.smul_right (Commute.sum_right _ _ _ fun p _ => Commute.sum_right _ _ _
      fun q _ => Commute.sum_right _ _ _ fun r _ => Commute.sum_right _ _ _ fun s _ => ?_) _
    by_cases h0 : V (p, q) (r, s) = 0
    · rw [h0, zero_smul]; exact Commute.zero_right _
    · obtain ⟨hp, hq, hr, hs'⟩ := hs.2 p q r s h0
      exact ((((hc p hp).mul_right (hc q hq)).mul_right (ha s hs')).mul_right
        (ha r hr)).smul_right _

lemma commute_exp_of_commute {X Y : FockOp M} (hX : X ∈ clusterSpace S) (h : Commute X Y) :
    Commute (exp X) Y := by
  rw [exp_eq_sum (pow_card_succ_eq_zero hX)]
  exact Commute.sum_left _ _ _ fun n _ => (h.pow_left n).smul_left _

lemma oneBody_add (h₁ h₂ : Matrix (Fin M) (Fin M) ℂ) :
    oneBody (h₁ + h₂) = oneBody h₁ + oneBody h₂ := by
  simp only [oneBody, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma twoBody_add (V₁ V₂ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    twoBody (V₁ + V₂) = twoBody V₁ + twoBody V₂ := by
  simp only [twoBody, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

lemma ham_add (h₁ h₂ : Matrix (Fin M) (Fin M) ℂ)
    (V₁ V₂ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    ham (h₁ + h₂) (V₁ + V₂) = ham h₁ V₁ + ham h₂ V₂ := by
  rw [ham, ham, ham, oneBody_add, twoBody_add]
  abel

/-- **Size consistency of coupled cluster.** Let the orbitals split into `A` and `Aᶜ` with no
interaction between the two subsystems, `H = H_A + H_B`. If `e^{T_A} Φ_S` is an eigenstate of `H_A`
(`T_A` exciting inside `A`) and `e^{T_B} Φ_S` one of `H_B` (`T_B` exciting inside `Aᶜ`), then
`e^{T_A + T_B} Φ_S` is an eigenstate of `H` with energy `E_A + E_B`, and `T_A + T_B` is its unique
cluster operator. -/
theorem sizeConsistent {hA hB : Matrix (Fin M) (Fin M) ℂ}
    {VA VB : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hsA : SupportedOn A hA VA)
    (hsB : SupportedOn Aᶜ hB VB) {TA TB : FockOp M} (hTA : TA ∈ clusterSpaceOn S A)
    (hTB : TB ∈ clusterSpaceOn S Aᶜ) {EA EB : ℂ}
    (heA : toFockCLM (ham hA VA) (toFockCLM (exp TA) (det S)) =
      EA • toFockCLM (exp TA) (det S))
    (heB : toFockCLM (ham hB VB) (toFockCLM (exp TB) (det S)) =
      EB • toFockCLM (exp TB) (det S)) :
    toFockCLM (ham (hA + hB) (VA + VB)) (toFockCLM (exp (TA + TB)) (det S)) =
        (EA + EB) • toFockCLM (exp (TA + TB)) (det S) ∧
      ∀ T ∈ clusterSpace S,
        toFockCLM (exp T) (det S) = toFockCLM (exp (TA + TB)) (det S) → T = TA + TB := by
  have hTA' := clusterSpaceOn_le hTA
  have hTB' := clusterSpaceOn_le hTB
  have hcomm := clusterSpace_commute hTA' hTB'
  have hsplit : exp (TA + TB) = exp TA * exp TB :=
    exp_add_of_commute hcomm (isNilpotent_of_mem hTA') (isNilpotent_of_mem hTB')
  have hsplit' : exp (TA + TB) = exp TB * exp TA := by
    rw [add_comm]
    exact exp_add_of_commute hcomm.symm (isNilpotent_of_mem hTB') (isNilpotent_of_mem hTA')
  -- `H_A` commutes with `e^{T_B}` and `H_B` with `e^{T_A}`
  have cA : Commute (exp TB) (ham hA VA) := commute_exp_of_commute hTB'
    (commute_clusterSpaceOn_of (fun b j hb hj => commute_ham_of_supportedOn hsA hb hj) hTB)
  have hTA'' : TA ∈ clusterSpaceOn S Aᶜᶜ := by rwa [compl_compl]
  have cB : Commute (exp TA) (ham hB VB) := commute_exp_of_commute hTA'
    (commute_clusterSpaceOn_of (S := S) (A := Aᶜ)
      (fun b j hb hj => commute_ham_of_supportedOn hsB hb hj) hTA'')
  refine ⟨?_, fun T hT h => (exp_bijOn (S := S)).injOn hT (add_mem hTA' hTB') h⟩
  have e1 : toFockCLM (ham hA VA) (toFockCLM (exp (TA + TB)) (det S)) =
      EA • toFockCLM (exp (TA + TB)) (det S) :=
    calc toFockCLM (ham hA VA) (toFockCLM (exp (TA + TB)) (det S))
        = toFockCLM (ham hA VA * (exp TB * exp TA)) (det S) := by
          rw [toFockCLM_mul_det, hsplit']
      _ = toFockCLM (exp TB) (toFockCLM (ham hA VA) (toFockCLM (exp TA) (det S))) := by
          rw [← mul_assoc, ← cA.eq, mul_assoc, toFockCLM_mul_det, toFockCLM_mul_det]
      _ = EA • toFockCLM (exp (TA + TB)) (det S) := by
          rw [heA, map_smul, toFockCLM_mul_det, hsplit']
  have e2 : toFockCLM (ham hB VB) (toFockCLM (exp (TA + TB)) (det S)) =
      EB • toFockCLM (exp (TA + TB)) (det S) :=
    calc toFockCLM (ham hB VB) (toFockCLM (exp (TA + TB)) (det S))
        = toFockCLM (ham hB VB * (exp TA * exp TB)) (det S) := by
          rw [toFockCLM_mul_det, hsplit]
      _ = toFockCLM (exp TA) (toFockCLM (ham hB VB) (toFockCLM (exp TB) (det S))) := by
          rw [← mul_assoc, ← cB.eq, mul_assoc, toFockCLM_mul_det, toFockCLM_mul_det]
      _ = EB • toFockCLM (exp (TA + TB)) (det S) := by
          rw [heB, map_smul, toFockCLM_mul_det, hsplit]
  rw [ham_add, map_add, _root_.add_apply, e1, e2, add_smul]


/-! ### Truncated CI is not size consistent -/

/-- The CI matrix of one two-level system in the basis `{Φ₀, Φ_D}` (reference and its double
excitation). For the half-filled Hubbard dimer, `a = -2t + U/2`, `b = 2t + U/2`, `c = U/2`. -/
def ciOne (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]

/-- The CI matrix of two noninteracting copies truncated at double excitations, in the basis
`{Φ₀Φ₀, Φ_DΦ₀, Φ₀Φ_D}` (the quadruple excitation `Φ_DΦ_D` is dropped). -/
def cidTwo (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![2 * a, c, c; c, a + b, 0; c, 0, a + b]

/-- The full CI matrix of two noninteracting copies, basis `{Φ₀Φ₀, Φ_DΦ₀, Φ₀Φ_D, Φ_DΦ_D}`. -/
def ciTwo (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2 * a, c, c, 0; c, a + b, 0, c; c, 0, a + b, c; 0, c, c, 2 * b]

/-- The lowest eigenvalue `(a + b)/2 - √(((b - a)/2)² + c²)` of `ciOne a b c`. -/
noncomputable def groundOne (a b c : ℝ) : ℝ := (a + b) / 2 - √(((b - a) / 2) ^ 2 + c ^ 2)

section TwoLevel

variable {a b c : ℝ}

private lemma gap_pos (hc : c ≠ 0) :
    0 < a - groundOne a b c ∧ 0 < b - groundOne a b c ∧
      (a - groundOne a b c) * (b - groundOne a b c) = c ^ 2 := by
  set d := (b - a) / 2
  set r := √(d ^ 2 + c ^ 2)
  have hc2 : 0 < c ^ 2 := by positivity
  have hr2 : r ^ 2 = d ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : |d| < r := (Real.lt_sqrt (abs_nonneg d)).2 (by rw [sq_abs]; linarith)
  have h1 := le_abs_self d
  have h2 := neg_abs_le d
  have ha : a - groundOne a b c = r - d := by simp only [groundOne, r, d]; ring
  have hb : b - groundOne a b c = r + d := by simp only [groundOne, r, d]; ring
  rw [ha, hb]
  refine ⟨by linarith, by linarith, by linear_combination hr2⟩

/-- `groundOne` is the ground-state energy of one copy (CI = full CI for one copy). -/
theorem groundOne_le (hc : c ≠ 0) (y : Fin 2 → ℝ) :
    groundOne a b c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (ciOne a b c *ᵥ y) := by
  obtain ⟨hα, -, hαβ⟩ := gap_pos (a := a) (b := b) hc
  set E := groundOne a b c
  have hQ : y ⬝ᵥ (ciOne a b c *ᵥ y) - E * (y ⬝ᵥ y) =
      (a - E) * y 0 ^ 2 + 2 * c * y 0 * y 1 + (b - E) * y 1 ^ 2 := by
    simp [ciOne, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have key : (a - E) * ((a - E) * y 0 ^ 2 + 2 * c * y 0 * y 1 + (b - E) * y 1 ^ 2) =
      ((a - E) * y 0 + c * y 1) ^ 2 := by
    linear_combination (y 1) ^ 2 * hαβ
  have : 0 ≤ (a - E) * y 0 ^ 2 + 2 * c * y 0 * y 1 + (b - E) * y 1 ^ 2 := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hα hneg
    nlinarith [sq_nonneg ((a - E) * y 0 + c * y 1)]
  linarith

theorem exists_ciOne_eigen (hc : c ≠ 0) :
    ∃ y : Fin 2 → ℝ, y ≠ 0 ∧ ciOne a b c *ᵥ y = groundOne a b c • y := by
  obtain ⟨-, -, hαβ⟩ := gap_pos (a := a) (b := b) hc
  refine ⟨![c, -(a - groundOne a b c)], fun h => hc (by simpa using congrFun h 0), ?_⟩
  ext k
  fin_cases k
  · simp [ciOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [ciOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination (-1 : ℝ) * hαβ

/-- **Full CI of two copies is size consistent**: the product state `y ⊗ y` is an eigenvector of
the two-copy CI matrix with energy `2 E₁`, and its quadruple component `y₁²` is nonzero. -/
theorem exists_ciTwo_eigen (hc : c ≠ 0) :
    ∃ x : Fin 4 → ℝ, x 3 ≠ 0 ∧ ciTwo a b c *ᵥ x = (2 * groundOne a b c) • x := by
  obtain ⟨hα, -, hαβ⟩ := gap_pos (a := a) (b := b) hc
  set E := groundOne a b c
  refine ⟨![c ^ 2, -(c * (a - E)), -(c * (a - E)), (a - E) ^ 2], by simpa using hα.ne', ?_⟩
  ext k
  fin_cases k
  · simp [ciTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [ciTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; linear_combination (-c) * hαβ
  · simp [ciTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; linear_combination (-c) * hαβ
  · simp [ciTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linear_combination (2 * (a - E)) * hαβ

/-- **Truncated CI (CID) is not size consistent**: for two noninteracting copies of a two-level
system with coupling `c ≠ 0`, every state in the doubles-truncated space has energy strictly above
twice the single-copy ground-state energy. -/
theorem groundOne_two_lt_cidTwo (hc : c ≠ 0) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    2 * groundOne a b c * (x ⬝ᵥ x) < x ⬝ᵥ (cidTwo a b c *ᵥ x) := by
  obtain ⟨hα, hβ, hαβ⟩ := gap_pos (a := a) (b := b) hc
  set E := groundOne a b c
  set Q := 2 * (a - E) * x 0 ^ 2 + 2 * c * x 0 * (x 1 + x 2) + (a + b - 2 * E) * (x 1 ^ 2 + x 2 ^ 2)
  have hQ : x ⬝ᵥ (cidTwo a b c *ᵥ x) - 2 * E * (x ⬝ᵥ x) = Q := by
    simp [cidTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Q]
    ring
  have key : 2 * (a - E) * Q = (2 * (a - E) * x 0 + c * (x 1 + x 2)) ^ 2 +
      2 * (a - E) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) + (a - E) * (b - E) * (x 1 - x 2) ^ 2 := by
    simp only [Q]
    linear_combination (x 1 + x 2) ^ 2 * hαβ
  have hpos : 0 < 2 * (a - E) * Q := by
    rw [key]
    by_cases h12 : x 1 = 0 ∧ x 2 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext k
        fin_cases k <;> simp [h0, h12.1, h12.2]
      rw [h12.1, h12.2]
      have : 0 < (2 * (a - E) * x 0) ^ 2 := by positivity
      nlinarith
    · have h12' : 0 < x 1 ^ 2 + x 2 ^ 2 := by
        rcases not_and_or.1 h12 with h | h
        · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
        · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
      have : 0 < 2 * (a - E) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by positivity
      nlinarith [sq_nonneg (2 * (a - E) * x 0 + c * (x 1 + x 2)), mul_pos hα hβ,
        sq_nonneg (x 1 - x 2), mul_nonneg (mul_pos hα hβ).le (sq_nonneg (x 1 - x 2))]
  have : 0 < Q := pos_of_mul_pos_right hpos (by positivity)
  linarith

end TwoLevel

/-- For the half-filled Hubbard dimer the single-copy ground-state energy is
`E₁ = (U - √(U² + 16 t²)) / 2`. -/
theorem groundOne_hubbard (t U : ℝ) :
    groundOne (-2 * t + U / 2) (2 * t + U / 2) (U / 2) = (U - √(U ^ 2 + 16 * t ^ 2)) / 2 := by
  have h : ((2 * t + U / 2 - (-2 * t + U / 2)) / 2) ^ 2 + (U / 2) ^ 2 =
      (U ^ 2 + 16 * t ^ 2) / 2 ^ 2 := by ring
  rw [groundOne, h, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- **CID on two noninteracting Hubbard dimers is not size consistent**: for every `U ≠ 0`, every
state in the doubles-truncated space of two copies has energy strictly above
`2 E₁ = U - √(U² + 16 t²)`, which full CI attains (`exists_ciTwo_eigen`). -/
theorem hubbardDimer_cid_gt (t : ℝ) {U : ℝ} (hU : U ≠ 0) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (U - √(U ^ 2 + 16 * t ^ 2)) * (x ⬝ᵥ x) <
      x ⬝ᵥ (cidTwo (-2 * t + U / 2) (2 * t + U / 2) (U / 2) *ᵥ x) := by
  have := groundOne_two_lt_cidTwo (a := -2 * t + U / 2) (b := 2 * t + U / 2)
    (div_ne_zero hU two_ne_zero) hx
  rwa [groundOne_hubbard, mul_div_cancel₀ _ two_ne_zero] at this

end QM.ManyBody
