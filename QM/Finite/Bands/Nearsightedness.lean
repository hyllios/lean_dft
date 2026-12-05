/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nearsightedness of gapped density matrices

Let `H` be a Hermitian matrix on a finite set of sites with a distance function `d`. Suppose
`H` has hopping range `r`, its eigenvalues lie in `[-K, K]`, and no eigenvalue lies within `δ`
of the chemical potential `μ`. Then the entries of the spectral projector below `μ` decay
exponentially in the distance. The prefactor and the rate depend only on `K`, `δ` and `r`, not
on the sites or their number. This is Kohn's nearsightedness principle in finite dimension.

The proof approximates the step function by the Bernstein-type polynomial
`Σ_{j<n} C(2n, j) tʲ (1 - t)^(2n-j)`, which differs from the step by at most `(4t(1 - t))ⁿ`.
A polynomial of degree `2n` in `H` has range `2nr`. No contour integral or degree bound on the
graph is needed.

## Main results

* `HasRange.pow` bounds the range of matrix powers.
* `norm_cfc_apply_le` bounds the entries of a function of a Hermitian matrix by its sup norm on
  the eigenvalues.
* `abs_step_sub_bernstein_le` is the scalar approximation bound.
* `norm_specProj_apply_le` gives the exponential decay with explicit constants.
* `nearsightedness` states the decay with constants depending only on `K`, `δ` and `r`.
-/

namespace QM.Finite

open Matrix Finset

variable {ι : Type*}

/-! ### Range of a matrix -/

/-- A matrix has range `s` for the distance `d` when its entries vanish beyond distance `s`. -/
def HasRange (d : ι → ι → ℝ) (A : Matrix ι ι ℂ) (s : ℝ) : Prop :=
  ∀ x y, s < d x y → A x y = 0

namespace HasRange

variable {d : ι → ι → ℝ} {A B : Matrix ι ι ℂ} {s t : ℝ}

lemma mono (h : HasRange d A s) (hst : s ≤ t) : HasRange d A t :=
  fun x y hxy => h x y (hst.trans_lt hxy)

lemma zero : HasRange d (0 : Matrix ι ι ℂ) s := fun _ _ _ => rfl

lemma one [DecidableEq ι] (hd0 : ∀ x, d x x = 0) : HasRange d (1 : Matrix ι ι ℂ) 0 := by
  intro x y hxy
  have hne : x ≠ y := by rintro rfl; rw [hd0] at hxy; exact lt_irrefl _ hxy
  exact one_apply_ne hne

lemma add (hA : HasRange d A s) (hB : HasRange d B s) : HasRange d (A + B) s := by
  intro x y hxy; simp [hA x y hxy, hB x y hxy]

lemma sub (hA : HasRange d A s) (hB : HasRange d B s) : HasRange d (A - B) s := by
  intro x y hxy; simp [hA x y hxy, hB x y hxy]

lemma smul (c : ℂ) (hA : HasRange d A s) : HasRange d (c • A) s := by
  intro x y hxy; simp [hA x y hxy]

lemma sum {κ : Type*} (S : Finset κ) {F : κ → Matrix ι ι ℂ}
    (h : ∀ k ∈ S, HasRange d (F k) s) : HasRange d (∑ k ∈ S, F k) s := by
  intro x y hxy
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk x y hxy

lemma mul [Fintype ι] (hdt : ∀ x y z, d x z ≤ d x y + d y z) (hA : HasRange d A s)
    (hB : HasRange d B t) :
    HasRange d (A * B) (s + t) := by
  intro x z hxz
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hxy : s < d x y
  · simp [hA x y hxy]
  · have hyz : t < d y z := by linarith [hdt x y z]
    simp [hB y z hyz]

lemma pow [Fintype ι] [DecidableEq ι] (hd0 : ∀ x, d x x = 0) (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (hA : HasRange d A s) (n : ℕ) : HasRange d (A ^ n) (n * s) := by
  induction n with
  | zero => simpa using one hd0
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hdt hA
    convert this using 1
    push_cast; ring

end HasRange

variable [Fintype ι] [DecidableEq ι]

/-! ### Entries of functions of a Hermitian matrix -/

/-- Each row of a unitary matrix has unit norm. -/
lemma sum_norm_sq_row_eq_one {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (x : ι) :
    ∑ i, ‖U x i‖ ^ 2 = 1 := by
  have h : (U * star U) x x = (1 : Matrix ι ι ℂ) x x := by rw [mem_unitaryGroup_iff.1 hU]
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h' : ((∑ i, ‖U x i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  exact_mod_cast h'

/-- The entries of `U D Uᴴ` with `U` unitary and `D` diagonal are bounded by the largest
diagonal entry. -/
lemma norm_unitary_diagonal_apply_le {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (v : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ i, ‖v i‖ ≤ ε) (x y : ι) :
    ‖(U * diagonal v * star U) x y‖ ≤ ε := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.star_apply]
  calc ‖∑ i, U x i * v i * star (U y i)‖
      ≤ ∑ i, ‖U x i * v i * star (U y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ε * ((‖U x i‖ ^ 2 + ‖U y i‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        have h1 : ‖U x i‖ * ‖U y i‖ ≤ (‖U x i‖ ^ 2 + ‖U y i‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖U x i‖ - ‖U y i‖)]
        calc ‖U x i‖ * ‖v i‖ * ‖U y i‖ = ‖v i‖ * (‖U x i‖ * ‖U y i‖) := by ring
          _ ≤ ε * ((‖U x i‖ ^ 2 + ‖U y i‖ ^ 2) / 2) := mul_le_mul (hv i) h1 (by positivity) hε
    _ = ε := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
          sum_norm_sq_row_eq_one hU, sum_norm_sq_row_eq_one hU]
        ring

lemma continuousOn_spectrum {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn f

/-- The entries of a function of a Hermitian matrix are bounded by the largest value of the
function on the eigenvalues. -/
theorem norm_cfc_apply_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) {ε : ℝ}
    (hf : ∀ i, |f (hH.eigenvalues i)| ≤ ε) (x y : ι) : ‖cfc f H x y‖ ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hf x)
  rw [IsHermitian.cfc_eq hH, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  refine norm_unitary_diagonal_apply_le hH.eigenvectorUnitary.2 _ hε (fun i => ?_) x y
  simpa [Function.comp_apply] using hf i

/-! ### The scalar approximation -/

/-- The Bernstein-type polynomial `Σ_{j<n} C(2n, j) tʲ (1 - t)^(2n-j)`. -/
def bernsteinLow (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range n, ((2 * n).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * n - j)

/-- The complementary sum over `n ≤ j ≤ 2n`. -/
def bernsteinHigh (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Ico n (2 * n + 1), ((2 * n).choose j : ℝ) * t ^ j * (1 - t) ^ (2 * n - j)

lemma bernsteinLow_add_high (n : ℕ) (t : ℝ) : bernsteinLow n t + bernsteinHigh n t = 1 := by
  have h := add_pow t (1 - t) (2 * n)
  rw [add_sub_cancel, one_pow] at h
  rw [bernsteinLow, bernsteinHigh, Finset.sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n + 1)]
  calc _ = ∑ m ∈ range (2 * n + 1), t ^ m * (1 - t) ^ (2 * n - m) * ((2 * n).choose m : ℝ) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = 1 := h.symm

lemma sum_choose_two_mul (n : ℕ) : ∑ j ∈ range (2 * n + 1), ((2 * n).choose j : ℝ) = 4 ^ n := by
  have := Nat.sum_range_choose (2 * n)
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [← h4]; exact_mod_cast this

lemma bernsteinLow_nonneg (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bernsteinLow n t :=
  Finset.sum_nonneg fun j _ => by
    have : 0 ≤ 1 - t := by linarith
    positivity

lemma bernsteinHigh_nonneg (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ bernsteinHigh n t :=
  Finset.sum_nonneg fun j _ => by
    have : 0 ≤ 1 - t := by linarith
    positivity

lemma bernsteinLow_le {n : ℕ} {t : ℝ} (h1 : t ≤ 1) (ht : 1 / 2 ≤ t) :
    bernsteinLow n t ≤ (4 * t * (1 - t)) ^ n := by
  have hu : 0 ≤ 1 - t := by linarith
  have hut : 1 - t ≤ t := by linarith
  calc bernsteinLow n t
      ≤ ∑ j ∈ range n, ((2 * n).choose j : ℝ) * (t * (1 - t)) ^ n := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := (Finset.mem_range.1 hj).le
        have e1 : t ^ j * (1 - t) ^ (2 * n - j) = t ^ j * (1 - t) ^ n * (1 - t) ^ (n - j) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        have e2 : (t * (1 - t)) ^ n = t ^ j * (1 - t) ^ n * t ^ (n - j) := by
          rw [mul_pow, mul_comm (t ^ j), mul_assoc, ← pow_add, Nat.add_sub_cancel' hjn]; ring
        rw [mul_assoc, e1, e2]
        gcongr
    _ ≤ ∑ j ∈ range (2 * n + 1), ((2 * n).choose j : ℝ) * (t * (1 - t)) ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun _ _ _ => by positivity
    _ = (4 * t * (1 - t)) ^ n := by
        rw [← Finset.sum_mul, sum_choose_two_mul, ← mul_pow]; ring

lemma bernsteinHigh_le {n : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ht : t ≤ 1 / 2) :
    bernsteinHigh n t ≤ (4 * t * (1 - t)) ^ n := by
  have hu : 0 ≤ 1 - t := by linarith
  have hut : t ≤ 1 - t := by linarith
  calc bernsteinHigh n t
      ≤ ∑ j ∈ Ico n (2 * n + 1), ((2 * n).choose j : ℝ) * (t * (1 - t)) ^ n := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hnj, hj2⟩ := Finset.mem_Ico.1 hj
        have e1 : t ^ j * (1 - t) ^ (2 * n - j) = t ^ n * (1 - t) ^ (2 * n - j) * t ^ (j - n) := by
          rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hnj]
        have e2 : (t * (1 - t)) ^ n = t ^ n * (1 - t) ^ (2 * n - j) * (1 - t) ^ (j - n) := by
          rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
        rw [mul_assoc, e1, e2]
        gcongr
    _ ≤ ∑ j ∈ range (2 * n + 1), ((2 * n).choose j : ℝ) * (t * (1 - t)) ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    _ = (4 * t * (1 - t)) ^ n := by
        rw [← Finset.sum_mul, sum_choose_two_mul, ← mul_pow]; ring

/-- The step function minus the Bernstein-type polynomial is at most `(4t(1 - t))ⁿ` on `[0,1]`.
The step is `1` below `1/2` and `0` from `1/2` on. -/
theorem abs_step_sub_bernstein_le (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |(if t < 1 / 2 then 1 else 0) - bernsteinLow n t| ≤ (4 * t * (1 - t)) ^ n := by
  split_ifs with ht
  · have := bernsteinLow_add_high n t
    rw [show 1 - bernsteinLow n t = bernsteinHigh n t by linarith,
      abs_of_nonneg (bernsteinHigh_nonneg n h0 h1)]
    exact bernsteinHigh_le h0 h1 ht.le
  · rw [zero_sub, abs_neg, abs_of_nonneg (bernsteinLow_nonneg n h0 h1)]
    exact bernsteinLow_le h1 (not_lt.1 ht)

/-! ### The spectral projector -/

/-- The spectral projector of `H` onto the eigenvalues below `μ` (the zero-temperature density
matrix at chemical potential `μ`). -/
noncomputable def specProj (H : Matrix ι ι ℂ) (μ : ℝ) : Matrix ι ι ℂ :=
  cfc (fun e : ℝ => if e < μ then (1 : ℝ) else 0) H

/-- The matrix `T = (H - (μ - M)) / (2M)` that maps the window `[μ - M, μ + M]` to `[0, 1]`. -/
noncomputable def shiftScale (H : Matrix ι ι ℂ) (μ M : ℝ) : Matrix ι ι ℂ :=
  ((2 * M : ℝ) : ℂ)⁻¹ • (H - ((μ - M : ℝ) : ℂ) • 1)

/-- The scalar version of `shiftScale`. -/
noncomputable def shiftScaleR (μ M e : ℝ) : ℝ := (e - (μ - M)) / (2 * M)

/-- The Bernstein-type polynomial of `T`, a polynomial in `H` of degree `2n`. -/
noncomputable def bernsteinMat (H : Matrix ι ι ℂ) (μ M : ℝ) (n : ℕ) : Matrix ι ι ℂ :=
  ∑ j ∈ range n, (((2 * n).choose j : ℝ) : ℂ) •
    (shiftScale H μ M ^ j * (1 - shiftScale H μ M) ^ (2 * n - j))

open Polynomial in
lemma bernsteinMat_eq_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ M : ℝ) (n : ℕ) :
    bernsteinMat H μ M n = cfc (fun e => bernsteinLow n (shiftScaleR μ M e)) H := by
  set τ : ℝ[X] := C (2 * M)⁻¹ * (X - C (μ - M))
  set q : ℝ[X] := ∑ j ∈ range n, C ((2 * n).choose j : ℝ) * τ ^ j * (1 - τ) ^ (2 * n - j)
  have hq : (fun e => bernsteinLow n (shiftScaleR μ M e)) = fun e => q.eval e := by
    funext e
    simp only [q, τ, bernsteinLow, shiftScaleR, eval_finsetSum, eval_mul, eval_pow, eval_C,
      eval_sub, eval_X, eval_one]
    refine Finset.sum_congr rfl fun j _ => by rw [div_eq_inv_mul]
  have hHsa : IsSelfAdjoint H := hH
  rw [hq, cfc_polynomial q H]
  have hτ : aeval H τ = shiftScale H μ M := by
    ext a b
    simp only [τ, shiftScale, map_mul, aeval_C, map_sub, aeval_X, Matrix.mul_apply,
      algebraMap_matrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    by_cases hab : a = b <;> simp [hab, Complex.ofReal_inv, Complex.ofReal_mul]
  simp only [q, bernsteinMat, map_sum, map_mul, map_pow, map_sub, map_one, hτ, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul]

omit [Fintype ι] in
lemma hasRange_shiftScale {d : ι → ι → ℝ} (hd0 : ∀ x, d x x = 0) {H : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hH : HasRange d H r) (μ M : ℝ) : HasRange d (shiftScale H μ M) r :=
  (hH.sub ((HasRange.one hd0).smul _ |>.mono hr)).smul _

lemma hasRange_bernsteinMat {d : ι → ι → ℝ} (hd0 : ∀ x, d x x = 0)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {H : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hH : HasRange d H r) (μ M : ℝ) (n : ℕ) :
    HasRange d (bernsteinMat H μ M n) (2 * n * r) := by
  refine HasRange.sum _ fun j hj => HasRange.smul _ ?_
  have hj : j ≤ 2 * n := by have := Finset.mem_range.1 hj; omega
  have hT := hasRange_shiftScale hd0 hr hH μ M
  have h1T : HasRange d (1 - shiftScale H μ M) r := ((HasRange.one hd0).mono hr).sub hT
  have := (hT.pow hd0 hdt j).mul hdt (h1T.pow hd0 hdt (2 * n - j))
  refine this.mono (le_of_eq ?_)
  rw [← add_mul]; congr 1; push_cast [Nat.cast_sub hj]; ring

/-- The Bernstein approximation of the spectral projector has error at most
`(1 - δ²/M²)ⁿ` in every entry, when all eigenvalues lie in `[μ - M, μ + M]` and at distance
at least `δ` from `μ`. -/
theorem norm_specProj_sub_bernsteinMat_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ M δ : ℝ}
    (hM : 0 < M) (hδ : 0 ≤ δ) (hwin : ∀ i, |hH.eigenvalues i - μ| ≤ M)
    (hgap : ∀ i, δ ≤ |hH.eigenvalues i - μ|) (n : ℕ) (x y : ι) :
    ‖(specProj H μ - bernsteinMat H μ M n) x y‖ ≤ (1 - δ ^ 2 / M ^ 2) ^ n := by
  have hHsa : IsSelfAdjoint H := hH
  rw [bernsteinMat_eq_cfc hH, specProj,
    ← cfc_sub _ _ H (continuousOn_spectrum hH _) (continuousOn_spectrum hH _)]
  refine norm_cfc_apply_le hH _ (fun i => ?_) x y
  set e := hH.eigenvalues i
  set t := shiftScaleR μ M e
  have hw := abs_le.1 (hwin i)
  have ht0 : 0 ≤ t := by
    simp only [t, shiftScaleR]; apply div_nonneg <;> linarith
  have ht1 : t ≤ 1 := by
    simp only [t, shiftScaleR]; rw [div_le_one (by linarith)]; linarith
  have hstep : (if e < μ then (1 : ℝ) else 0) = if t < 1 / 2 then 1 else 0 := by
    have : e < μ ↔ t < 1 / 2 := by
      simp only [t, shiftScaleR]; rw [div_lt_iff₀ (by linarith)]; constructor <;> intro <;> linarith
    simp only [this]
  have h4 : 4 * t * (1 - t) = 1 - (e - μ) ^ 2 / M ^ 2 := by
    simp only [t, shiftScaleR]; field_simp; ring
  have hsq : δ ^ 2 / M ^ 2 ≤ (e - μ) ^ 2 / M ^ 2 := by
    have h2 : δ ^ 2 ≤ (e - μ) ^ 2 := by
      rw [← sq_abs (e - μ)]; exact pow_le_pow_left₀ hδ (hgap i) 2
    exact div_le_div_of_nonneg_right h2 (by positivity)
  calc |(if e < μ then (1 : ℝ) else 0) - bernsteinLow n t|
      ≤ (4 * t * (1 - t)) ^ n := by rw [hstep]; exact abs_step_sub_bernstein_le n ht0 ht1
    _ ≤ (1 - δ ^ 2 / M ^ 2) ^ n := by
        have : 0 ≤ 4 * t * (1 - t) := by
          have : 0 ≤ 1 - t := by linarith
          positivity
        rw [h4] at this ⊢
        gcongr

/-! ### Exponential decay -/

/-- The base `q = 1 - δ² / (4(K + δ)²)` of the decay. -/
noncomputable def nsBase (K δ : ℝ) : ℝ := 1 - δ ^ 2 / (2 * (K + δ)) ^ 2

/-- The decay rate `γ = -log q / (2r)`. -/
noncomputable def nsRate (K δ r : ℝ) : ℝ := -Real.log (nsBase K δ) / (2 * r)

lemma nsBase_pos {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) : 0 < nsBase K δ := by
  rw [nsBase, sub_pos, div_lt_one (by positivity)]
  nlinarith

lemma nsBase_lt_one {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) : nsBase K δ < 1 := by
  rw [nsBase, sub_lt_self_iff]; positivity

lemma nsRate_pos {K δ r : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hr : 0 < r) : 0 < nsRate K δ r := by
  rw [nsRate]
  have := Real.log_neg (nsBase_pos hK hδ) (nsBase_lt_one hK hδ)
  apply div_pos (by linarith) (by linarith)

/-- Moving `μ` into `[-(K + δ), K + δ]` changes neither the projector nor the gap. -/
lemma exists_clamp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {K δ μ : ℝ} (hK : 0 ≤ K)
    (hδ : 0 < δ)
    (hspec : ∀ i, |hH.eigenvalues i| ≤ K) (hgap : ∀ i, δ ≤ |hH.eigenvalues i - μ|) :
    ∃ μ', |μ'| ≤ K + δ ∧ specProj H μ = specProj H μ' ∧ ∀ i, δ ≤ |hH.eigenvalues i - μ'| := by
  have hHsa : IsSelfAdjoint H := hH
  have key : ∀ μ', (∀ i, (hH.eigenvalues i < μ ↔ hH.eigenvalues i < μ')) →
      specProj H μ = specProj H μ' := by
    intro μ' h
    refine cfc_congr ?_
    rw [hH.spectrum_real_eq_range_eigenvalues]
    rintro - ⟨i, rfl⟩
    simp only [h i]
  have hb := fun i => abs_le.1 (hspec i)
  by_cases h1 : K + δ < μ
  · refine ⟨K + δ, by rw [abs_of_pos (by linarith)], key _ fun i => ?_, fun i => ?_⟩
    · constructor <;> intro <;> linarith [(hb i).2]
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [(hb i).2])]; linarith [(hb i).2]
  by_cases h2 : μ < -(K + δ)
  · refine ⟨-(K + δ), by rw [abs_neg, abs_of_pos (by linarith)], key _ fun i => ?_,
      fun i => ?_⟩
    · constructor <;> intro <;> linarith [(hb i).1]
    · rw [abs_of_nonneg (by linarith [(hb i).1])]; linarith [(hb i).1]
  exact ⟨μ, abs_le.2 ⟨by linarith, by linarith⟩, rfl, hgap⟩

/-- **Nearsightedness with explicit constants.** Let `H` be Hermitian with hopping range
`r > 0` for a distance `d`, eigenvalues in `[-K, K]`, and no eigenvalue within `δ > 0` of `μ`.
Then `|P_xy| ≤ q⁻¹ exp(-γ d(x, y))` with `q = 1 - δ²/(4(K + δ)²)` and `γ = -log q / (2r)`. -/
theorem norm_specProj_apply_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {d : ι → ι → ℝ}
    (hd0 : ∀ x, d x x = 0) (hdt : ∀ x y z, d x z ≤ d x y + d y z) {K δ r μ : ℝ}
    (hK : 0 ≤ K) (hδ : 0 < δ) (hr : 0 < r) (hHr : HasRange d H r)
    (hspec : ∀ i, |hH.eigenvalues i| ≤ K) (hgap : ∀ i, δ ≤ |hH.eigenvalues i - μ|) (x y : ι) :
    ‖specProj H μ x y‖ ≤ (nsBase K δ)⁻¹ * Real.exp (-nsRate K δ r * d x y) := by
  obtain ⟨μ', hμ', hP, hgap'⟩ := exists_clamp hH hK hδ hspec hgap
  rw [hP]
  set M := 2 * (K + δ) with hMdef
  have hM : 0 < M := by positivity
  have hwin : ∀ i, |hH.eigenvalues i - μ'| ≤ M := fun i => by
    calc |hH.eigenvalues i - μ'| ≤ |hH.eigenvalues i| + |μ'| := abs_sub _ _
      _ ≤ M := by linarith [hspec i]
  set q := nsBase K δ with hqdef
  have hq0 : 0 < q := nsBase_pos hK hδ
  have hq1 : q < 1 := nsBase_lt_one hK hδ
  set D := d x y
  set c := ⌈D / (2 * r)⌉₊
  set n := c - 1
  have hB : bernsteinMat H μ' M n x y = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [bernsteinMat, hn]
    · refine hasRange_bernsteinMat hd0 hdt hr.le hHr μ' M n x y ?_
      have hD : 0 ≤ D / (2 * r) := by
        by_contra hneg
        have : c = 0 := Nat.ceil_eq_zero.2 (le_of_lt (not_le.1 hneg))
        omega
      have hc : (c : ℝ) < D / (2 * r) + 1 := Nat.ceil_lt_add_one hD
      have hnc : (n : ℝ) + 1 = c := by
        have : n + 1 = c := by omega
        exact_mod_cast this
      have : (n : ℝ) < D / (2 * r) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
  have herr := norm_specProj_sub_bernsteinMat_le hH hM hδ.le hwin hgap' n x y
  rw [Matrix.sub_apply, hB, sub_zero] at herr
  refine herr.trans ?_
  have hnD : D / (2 * r) - 1 ≤ n := by
    have h1 : D / (2 * r) ≤ c := Nat.le_ceil _
    have h2 : (c : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : c ≤ n + 1)
    linarith
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hqM : 1 - δ ^ 2 / M ^ 2 = q := rfl
  rw [hqM, ← Real.exp_log hq0, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [nsRate, ← hqdef]
  have : -(-Real.log q / (2 * r)) * D = Real.log q * (D / (2 * r)) := by ring
  rw [this]
  nlinarith

/-- **Nearsightedness.** For every `K ≥ 0`, gap `δ > 0` and hopping range `r > 0` there are
constants `C` and `γ > 0` such that every gapped Hermitian matrix with these parameters, on any
finite set of sites with any distance, has a zero-temperature density matrix with
`|P_xy| ≤ C exp(-γ d(x, y))`. -/
theorem nearsightedness (K δ r : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
      (hH : H.IsHermitian) (d : ι → ι → ℝ) (μ : ℝ), (∀ x, d x x = 0) →
      (∀ x y z, d x z ≤ d x y + d y z) → HasRange d H r →
      (∀ i, |hH.eigenvalues i| ≤ K) → (∀ i, δ ≤ |hH.eigenvalues i - μ|) →
      ∀ x y, ‖specProj H μ x y‖ ≤ C * Real.exp (-γ * d x y) :=
  ⟨_, _, nsRate_pos hK hδ hr, fun _ _ _ _ hH _ _ hd0 hdt hHr hspec hgap x y =>
    norm_specProj_apply_le hH hd0 hdt hK hδ hr hHr hspec hgap x y⟩

end QM.Finite
