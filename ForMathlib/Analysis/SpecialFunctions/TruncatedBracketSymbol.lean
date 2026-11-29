/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.SpecialFunctions.TruncatedBracket

/-!
# The Fourier symbol bounds behind Lemma 3.8 of Lauritsen–Lewin–Oldenburg

In the proof of the regularized energy propagation (Lemma 3.8 of arXiv:2611.22942) the energy
derivative is written in Fourier variables. With `N`-particle momenta `p⃗ = (p₁, …, p_N)`, the shift
`p⃗ - p = (p₁ - p, p₂, …, p_N)` of one distinguished particle, total momentum `P = ∑ⱼ pⱼ` and the
truncated norm `|·|_M`, the key symbol is

`Ξ = |p⃗|² (|P|_M⁴ - |p|_M⁴) - |p⃗ - p|² (|P - p|_M⁴ - |p|_M⁴)`,

and the paper's claim (3.14) is
`|Ξ| ≤ C ⟨p⟩² ⟨p⃗⟩ ⟨|P|_M⟩² ⟨p⃗ - p⟩ ⟨|P - p|_M⟩² (⟨p⟩⁻² + ⟨P⟩⁻² + ⟨P - p⟩⁻²)`.

Momenta are vectors of an arbitrary real normed space `E` (the paper's `2πℤ^D ⊂ ℝ^D` is a special
case), particles are indexed by a finite type `ι` with a distinguished particle `i₀`, and `|p⃗|` is
the `L²` norm of `PiLp 2`. All constants depend only on `card ι`.

## Main results

* `xi_eq_split`: the splitting of `Ξ` used in the proof.
* `a1Symbol_sub_a11Symbol`: `A₁`-symbol minus `A₁₁`-symbol equals `Ξ`.
* `bound_315`: the three inequalities (3.15) when `|P - p| ≤ |P|`.
* `abs_xi_le_316`: the bound (3.16) when `|P - p| ≤ |P|`.
* `abs_xi_le`: the claim (3.14).
* `abs_tnorm_sq_sub_le`: the commutator symbol bound for `A₂`.

All statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

open ForMathlib Real

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `N`-particle momentum configurations with the `L²` norm `|p⃗|² = ∑ⱼ |pⱼ|²`. -/
abbrev Config (ι E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : ι => E)

/-- Total momentum `P = ∑ⱼ pⱼ`. -/
def total (pv : Config ι E) : E := ∑ i, pv i

/-- The shift `p⃗ - p` of the distinguished particle `i₀` by `p`. -/
def shift (i₀ : ι) (pv : Config ι E) (p : E) : Config ι E :=
  pv - WithLp.toLp 2 (Pi.single i₀ p)

/-- The symbol `Ξ` of the proof of Lemma 3.8. -/
noncomputable def xi (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) : ℝ :=
  ‖pv‖ ^ 2 * (tnorm M (total pv) ^ 4 - tnorm M p ^ 4)
    - ‖shift i₀ pv p‖ ^ 2 * (tnorm M (total pv - p) ^ 4 - tnorm M p ^ 4)

/-- The symbol of `A₁ = 2 Im ⟨T(1 + |P|_M⁴)Ψ, VΨ⟩` after symmetrization. -/
noncomputable def a1Symbol (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) : ℝ :=
  ‖pv‖ ^ 2 * (1 + tnorm M (total pv) ^ 4) - ‖shift i₀ pv p‖ ^ 2 * (1 + tnorm M (total pv - p) ^ 4)

/-- The symbol of `A₁₁ = ∫ V (1 + |∇|_M⁴) ∇·j_Ψ`. -/
noncomputable def a11Symbol (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) : ℝ :=
  (1 + tnorm M p ^ 4) * (‖pv‖ ^ 2 - ‖shift i₀ pv p‖ ^ 2)

/-- The right-hand side of (3.14), without the constant. -/
noncomputable def xiWeight (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) : ℝ :=
  br ‖p‖ ^ 2 * br ‖pv‖ * br (tnorm M (total pv)) ^ 2 * br ‖shift i₀ pv p‖
    * br (tnorm M (total pv - p)) ^ 2
    * (1 / br ‖p‖ ^ 2 + 1 / br ‖total pv‖ ^ 2 + 1 / br ‖total pv - p‖ ^ 2)

lemma total_shift (i₀ : ι) (pv : Config ι E) (p : E) : total (shift i₀ pv p) = total pv - p := by
  simp [total, shift, Finset.sum_sub_distrib]

lemma norm_shift_sub_le (i₀ : ι) (pv : Config ι E) (p : E) :
    |‖pv‖ - ‖shift i₀ pv p‖| ≤ ‖p‖ := by
  have := abs_norm_sub_norm_le pv (shift i₀ pv p)
  rwa [shift, sub_sub_cancel, PiLp.toLp_single, PiLp.norm_single] at this

lemma xi_eq_split (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) :
    xi i₀ M pv p = (‖pv‖ ^ 2 - ‖shift i₀ pv p‖ ^ 2) * (tnorm M (total pv) ^ 4 - tnorm M p ^ 4)
      + ‖shift i₀ pv p‖ ^ 2 * (tnorm M (total pv) ^ 4 - tnorm M (total pv - p) ^ 4) := by
  unfold xi
  ring

lemma a1Symbol_sub_a11Symbol (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) :
    a1Symbol i₀ M pv p - a11Symbol i₀ M pv p = xi i₀ M pv p := by
  unfold a1Symbol a11Symbol xi
  ring

omit [Fintype ι] in
/-- Shifting by `p` and then by `-p` is the identity. -/
lemma shift_shift_neg (i₀ : ι) (pv : Config ι E) (p : E) :
    shift i₀ (shift i₀ pv p) (-p) = pv := by
  simp only [shift, Pi.single_neg, WithLp.toLp_neg, sub_neg_eq_add, sub_add_cancel]

/-- The involution `(p⃗, p) ↦ (p⃗ - p, -p)` flips the sign of `Ξ`. -/
lemma xi_shift_neg (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) :
    xi i₀ M (shift i₀ pv p) (-p) = -xi i₀ M pv p := by
  unfold xi
  rw [shift_shift_neg, total_shift, sub_neg_eq_add, sub_add_cancel, tnorm_neg]
  ring

/-- The involution `(p⃗, p) ↦ (p⃗ - p, -p)` leaves the weight of (3.14) invariant. -/
lemma xiWeight_shift_neg (i₀ : ι) (M : ℝ) (pv : Config ι E) (p : E) :
    xiWeight i₀ M (shift i₀ pv p) (-p) = xiWeight i₀ M pv p := by
  unfold xiWeight
  rw [shift_shift_neg, total_shift, sub_neg_eq_add, sub_add_cancel, norm_neg]
  ring

/-- The inequalities (3.15): if `|P - p| ≤ |P|` then `|p| ≤ 2|P|`, `|p|_M ≤ 2|P|_M` and
`|p⃗ - p| ≤ (1 + 2√N) |p⃗|`. -/
theorem bound_315 (i₀ : ι) {M : ℝ} (hM : 0 ≤ M) (pv : Config ι E) (p : E)
    (h : ‖total pv - p‖ ≤ ‖total pv‖) :
    ‖p‖ ≤ 2 * ‖total pv‖ ∧ tnorm M p ≤ 2 * tnorm M (total pv) ∧
      ‖shift i₀ pv p‖ ≤ (1 + 2 * √(Fintype.card ι)) * ‖pv‖ := by
  have h1 : ‖p‖ ≤ 2 * ‖total pv‖ := by
    have := norm_sub_le (total pv) (total pv - p)
    rw [sub_sub_cancel] at this
    linarith
  refine ⟨h1, ?_, ?_⟩
  · unfold tnorm
    rcases min_cases ‖total pv‖ M with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] <;>
      linarith [min_le_left ‖p‖ M, min_le_right ‖p‖ M]
  · have h2 := (abs_sub_le_iff.mp (norm_shift_sub_le i₀ pv p)).2
    have h3 : ‖total pv‖ ≤ √(Fintype.card ι) * ‖pv‖ := norm_sum_le_sqrt_card_mul pv
    linarith

/-- Real-variable core of (3.16). -/
private lemma core_316 {u w a A s B c : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hc : 0 ≤ c) (huw : |u - w| ≤ a) (hwu : w ≤ c * u)
    (hAs : |A - s| ≤ B) (hAB : |A - B| ≤ s) (hsA : s ≤ 2 * A) (hBA : B ≤ A) :
    |(u ^ 2 - w ^ 2) * (A ^ 4 - s ^ 4) + w ^ 2 * (A ^ 4 - B ^ 4)|
      ≤ 15 * (1 + c) * A ^ 3 * u * (a * B + w * s) := by
  have h1 : |u ^ 2 - w ^ 2| ≤ a * ((1 + c) * u) := by
    rw [show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring, abs_mul, abs_of_nonneg (add_nonneg hu hw)]
    exact mul_le_mul huw (by linarith) (by positivity) ha
  have h2 : |A ^ 4 - s ^ 4| ≤ B * (15 * A ^ 3) := by
    rw [show A ^ 4 - s ^ 4 = (A - s) * ((A + s) * (A ^ 2 + s ^ 2)) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (add_nonneg hA hs) (by positivity))]
    refine mul_le_mul hAs ?_ (by positivity) hB
    have hs2 : s ^ 2 ≤ 4 * A ^ 2 := by nlinarith
    calc (A + s) * (A ^ 2 + s ^ 2) ≤ (3 * A) * (5 * A ^ 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 15 * A ^ 3 := by ring
  have h3 : |A ^ 4 - B ^ 4| ≤ s * (4 * A ^ 3) := by
    rw [show A ^ 4 - B ^ 4 = (A - B) * ((A + B) * (A ^ 2 + B ^ 2)) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (add_nonneg hA hB) (by positivity))]
    refine mul_le_mul hAB ?_ (by positivity) hs
    have hB2 : B ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hB hBA 2
    calc (A + B) * (A ^ 2 + B ^ 2) ≤ (2 * A) * (2 * A ^ 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 4 * A ^ 3 := by ring
  have h4 : w ^ 2 ≤ c * u * w := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hwu hw
  have e1 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg ha (mul_nonneg (by linarith) hu))
  have e2 := mul_le_mul h4 h3 (abs_nonneg _) (mul_nonneg (mul_nonneg hc hu) hw)
  have e3 : 0 ≤ (15 + 11 * c) * (w * s * A ^ 3 * u) := by
    have : 0 ≤ w * s * A ^ 3 * u := by positivity
    positivity
  calc _ ≤ |u ^ 2 - w ^ 2| * |A ^ 4 - s ^ 4| + w ^ 2 * |A ^ 4 - B ^ 4| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
    _ ≤ _ := by linarith

/-- The bound (3.16) with an explicit constant. -/
theorem abs_xi_le_316' (i₀ : ι) {M : ℝ} (hM : 0 ≤ M) (pv : Config ι E) (p : E)
    (h : ‖total pv - p‖ ≤ ‖total pv‖) :
    |xi i₀ M pv p| ≤ 30 * (1 + √(Fintype.card ι)) * tnorm M (total pv) ^ 3 * ‖pv‖
      * (‖p‖ * tnorm M (total pv - p) + ‖shift i₀ pv p‖ * tnorm M p) := by
  obtain ⟨-, hsA, hwu⟩ := bound_315 i₀ hM pv p h
  have hAB := abs_tnorm_sub_tnorm_le hM (total pv) (total pv - p)
  rw [sub_sub_cancel] at hAB
  rw [xi_eq_split]
  calc _ ≤ 15 * (1 + (1 + 2 * √(Fintype.card ι))) * tnorm M (total pv) ^ 3 * ‖pv‖
      * (‖p‖ * tnorm M (total pv - p) + ‖shift i₀ pv p‖ * tnorm M p) :=
        core_316 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (tnorm_nonneg hM _)
          (tnorm_nonneg hM _) (tnorm_nonneg hM _) (by positivity) (norm_shift_sub_le i₀ pv p) hwu
          (abs_tnorm_sub_tnorm_le hM (total pv) p) hAB hsA (tnorm_le_tnorm h)
    _ = _ := by ring

/-- The bound (3.16): if `|P - p| ≤ |P|` then
`|Ξ| ≤ C |P|_M³ |p⃗| (|p| |P - p|_M + |p⃗ - p| |p|_M)`. -/
theorem abs_xi_le_316 (i₀ : ι) : ∃ C > 0, ∀ M > 0, ∀ (pv : Config ι E) (p : E),
    ‖total pv - p‖ ≤ ‖total pv‖ →
    |xi i₀ M pv p| ≤ C * tnorm M (total pv) ^ 3 * ‖pv‖
      * (‖p‖ * tnorm M (total pv - p) + ‖shift i₀ pv p‖ * tnorm M p) := by
  exact ⟨30 * (1 + √(Fintype.card ι)), by positivity,
    fun M hM pv p h => abs_xi_le_316' i₀ hM.le pv p h⟩

/-- `⟨b⟩ ≤ (1 + c) ⟨w⟩` whenever `0 ≤ b ≤ c w`. -/
private lemma br_le_mul_br {b c w : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b ≤ c * w) :
    br b ≤ (1 + c) * br w := by
  have hw' := br_pos w
  rw [br, sqrt_le_left (by positivity), mul_pow, br_sq]
  have : b ^ 2 ≤ (c * w) ^ 2 := pow_le_pow_left₀ hb h 2
  nlinarith [mul_nonneg hc (sq_nonneg w), sq_nonneg c, mul_nonneg (sq_nonneg c) (sq_nonneg w)]

/-- Lower bounds for the weight of (3.14), keeping one of its three terms. -/
private lemma weight_lower {βa βP βb X : ℝ} (ha : 0 < βa) (hP : 0 < βP) (hb : 0 < βb)
    (hX : 0 ≤ X) :
    X ≤ βa ^ 2 * X * (1 / βa ^ 2 + 1 / βP ^ 2 + 1 / βb ^ 2) ∧
      βa ^ 2 * X ≤ βb ^ 2 * (βa ^ 2 * X * (1 / βa ^ 2 + 1 / βP ^ 2 + 1 / βb ^ 2)) := by
  have e1 : βa ^ 2 * X * (1 / βa ^ 2) = X := by field_simp
  have e2 : βb ^ 2 * (βa ^ 2 * X * (1 / βb ^ 2)) = βa ^ 2 * X := by field_simp
  have t1 : 0 ≤ βa ^ 2 * X * (1 / βa ^ 2) := by rw [e1]; exact hX
  have t2 : 0 ≤ βa ^ 2 * X * (1 / βP ^ 2) := mul_nonneg (mul_nonneg (by positivity) hX)
    (by positivity)
  have t3 : 0 ≤ βa ^ 2 * X * (1 / βb ^ 2) := mul_nonneg (mul_nonneg (by positivity) hX)
    (by positivity)
  have hb2 : 0 ≤ βb ^ 2 := by positivity
  rw [mul_add, mul_add]
  constructor
  · linarith
  · rw [mul_add, mul_add, e2]
    nlinarith [mul_nonneg hb2 t1, mul_nonneg hb2 t2]

/-- Real-variable core of (3.14), case `|p| ≤ |P - p|`. -/
private lemma core_314_i {K c u w a A s B X : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hB : 0 ≤ B) (hX : X ≤ K * A ^ 3 * u * (a * B + w * s)) (hsB : s ≤ B)
    (hAB : A ≤ 2 * B) (haw : a ≤ c * w) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    X ≤ 2 * K * (1 + c) * (A ^ 2 * B ^ 2 * u * w) := by
  have h1 : a * B + w * s ≤ (1 + c) * (w * B) := by
    have := mul_le_mul_of_nonneg_right haw hB
    have := mul_le_mul_of_nonneg_left hsB hw
    linarith
  have h2 : A ^ 3 ≤ 2 * B * A ^ 2 := by
    rw [show A ^ 3 = A * A ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hAB (sq_nonneg A)
  calc X ≤ (K * u) * (A ^ 3 * (a * B + w * s)) := by linarith
    _ ≤ (K * u) * ((2 * B * A ^ 2) * ((1 + c) * (w * B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) (by positivity))
          (mul_nonneg hK hu)
    _ = _ := by ring

/-- Real-variable core of (3.14), case `|P - p| ≤ |p|`. -/
private lemma core_314_ii {K c u w a A s B βa βb βw βB X : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (ha : 0 ≤ a) (hs : 0 ≤ s) (hB : 0 ≤ B) (hβb : 0 ≤ βb)
    (hX : X ≤ K * A ^ 3 * u * (a * B + w * s)) (hAs : A ≤ 2 * s)
    (hY : s * βb ≤ βa * βB) (hbw : βb ≤ (1 + c) * βw) (haa : a ≤ βa) (hww : w ≤ βw)
    (hBB : B ≤ βB) :
    βb ^ 2 * X ≤ 2 * K * (2 + c) * (A ^ 2 * u * (βa ^ 2 * βB ^ 2 * βw)) := by
  have hβa : 0 ≤ βa := ha.trans haa
  have hβB : 0 ≤ βB := hB.trans hBB
  have hβw : 0 ≤ βw := hw.trans hww
  have hY0 : 0 ≤ s * βb := mul_nonneg hs hβb
  have hS : 0 ≤ a * B + w * s := by positivity
  have h1 : βb ^ 2 * X ≤ (K * A ^ 2 * u) * (A * (βb ^ 2 * (a * B + w * s))) := by
    have := mul_le_mul_of_nonneg_left hX (sq_nonneg βb)
    linarith
  have h2 : A * (βb ^ 2 * (a * B + w * s)) ≤ 2 * s * (βb ^ 2 * (a * B + w * s)) :=
    mul_le_mul_of_nonneg_right hAs (by positivity)
  have h4 : (s * βb) * βb * (a * B) ≤ (βa * βB) * ((1 + c) * βw) * (βa * βB) :=
    mul_le_mul (mul_le_mul hY hbw hβb (mul_nonneg hβa hβB)) (mul_le_mul haa hBB hB hβa)
      (mul_nonneg ha hB) (mul_nonneg (mul_nonneg hβa hβB) (by positivity))
  have h5 : (s * βb) ^ 2 * w ≤ (βa * βB) ^ 2 * βw :=
    mul_le_mul (pow_le_pow_left₀ hY0 hY 2) hww hw (sq_nonneg _)
  have h6 : 2 * s * (βb ^ 2 * (a * B + w * s)) ≤ 2 * ((2 + c) * (βa ^ 2 * βB ^ 2 * βw)) := by
    have e : 2 * s * (βb ^ 2 * (a * B + w * s))
        = 2 * ((s * βb) * βb * (a * B) + (s * βb) ^ 2 * w) := by ring
    rw [e]
    nlinarith
  have hKAu : 0 ≤ K * A ^ 2 * u := by positivity
  calc βb ^ 2 * X ≤ (K * A ^ 2 * u) * (2 * ((2 + c) * (βa ^ 2 * βB ^ 2 * βw))) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans h6) hKAu)
    _ = _ := by ring

/-- The claim (3.14) with an explicit constant, when `|P - p| ≤ |P|`. -/
private lemma abs_xi_le_of_le (i₀ : ι) {M : ℝ} (hM : 0 ≤ M) (pv : Config ι E) (p : E)
    (h : ‖total pv - p‖ ≤ ‖total pv‖) :
    |xi i₀ M pv p| ≤ 60 * (1 + √(Fintype.card ι)) * (2 + √(Fintype.card ι))
      * xiWeight i₀ M pv p := by
  have hc : 0 ≤ √(Fintype.card ι) := sqrt_nonneg _
  have hK : 0 ≤ 30 * (1 + √(Fintype.card ι)) := by positivity
  have h316 := abs_xi_le_316' i₀ hM pv p h
  have hAB := abs_tnorm_sub_tnorm_le hM (total pv) (total pv - p)
  rw [sub_sub_cancel] at hAB
  have hAB' := (abs_sub_le_iff.mp hAB).1
  have hbw : ‖total pv - p‖ ≤ √(Fintype.card ι) * ‖shift i₀ pv p‖ := by
    rw [← total_shift]
    exact norm_sum_le_sqrt_card_mul _
  have hW : xiWeight i₀ M pv p = br ‖p‖ ^ 2
      * (br ‖pv‖ * br (tnorm M (total pv)) ^ 2 * br ‖shift i₀ pv p‖
        * br (tnorm M (total pv - p)) ^ 2)
      * (1 / br ‖p‖ ^ 2 + 1 / br ‖total pv‖ ^ 2 + 1 / br ‖total pv - p‖ ^ 2) := by
    unfold xiWeight
    ring
  have hX0 : 0 ≤ br ‖pv‖ * br (tnorm M (total pv)) ^ 2 * br ‖shift i₀ pv p‖
      * br (tnorm M (total pv - p)) ^ 2 := by
    have := br_pos ‖pv‖
    have := br_pos (tnorm M (total pv))
    have := br_pos ‖shift i₀ pv p‖
    have := br_pos (tnorm M (total pv - p))
    positivity
  obtain ⟨hW1, hW2⟩ := weight_lower (br_pos ‖p‖) (br_pos ‖total pv‖)
    (br_pos ‖total pv - p‖) hX0
  rw [← hW] at hW1 hW2
  have hA0 := tnorm_nonneg hM (total pv)
  have hB0 := tnorm_nonneg hM (total pv - p)
  have hs0 := tnorm_nonneg hM p
  have hu0 := norm_nonneg pv
  have hw0 := norm_nonneg (shift i₀ pv p)
  have hlu := le_br ‖pv‖
  have hlw := le_br ‖shift i₀ pv p‖
  have hlA := le_br (tnorm M (total pv))
  have hlB := le_br (tnorm M (total pv - p))
  have hW0 : 0 ≤ xiWeight i₀ M pv p := hX0.trans hW1
  rcases le_total ‖p‖ ‖total pv - p‖ with hab | hab
  · -- case `|p| ≤ |P - p|`
    have hsB : tnorm M p ≤ tnorm M (total pv - p) := tnorm_le_tnorm hab
    have key := core_314_i hK hu0 hw0 hB0 h316 hsB (by linarith) (hab.trans hbw) hs0
      (norm_nonneg p)
    have hprod : tnorm M (total pv) ^ 2 * tnorm M (total pv - p) ^ 2 * ‖pv‖
        * ‖shift i₀ pv p‖
        ≤ br ‖pv‖ * br (tnorm M (total pv)) ^ 2 * br ‖shift i₀ pv p‖
          * br (tnorm M (total pv - p)) ^ 2 := by
      have hA2 := pow_le_pow_left₀ hA0 hlA 2
      have hB2 := pow_le_pow_left₀ hB0 hlB 2
      have n1 := mul_nonneg (br_pos ‖pv‖).le (sq_nonneg (br (tnorm M (total pv))))
      have n2 := mul_nonneg n1 (br_pos ‖shift i₀ pv p‖).le
      calc _ = ‖pv‖ * tnorm M (total pv) ^ 2 * ‖shift i₀ pv p‖ * tnorm M (total pv - p) ^ 2 := by
            ring
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul hlu hA2 (sq_nonneg _) (br_pos _).le) hlw hw0
            n1) hB2 (sq_nonneg _) n2
    have hC : 2 * (30 * (1 + √(Fintype.card ι))) * (1 + √(Fintype.card ι))
        ≤ 60 * (1 + √(Fintype.card ι)) * (2 + √(Fintype.card ι)) := by nlinarith
    calc _ ≤ 2 * (30 * (1 + √(Fintype.card ι))) * (1 + √(Fintype.card ι))
          * (tnorm M (total pv) ^ 2 * tnorm M (total pv - p) ^ 2 * ‖pv‖ * ‖shift i₀ pv p‖) := key
      _ ≤ 60 * (1 + √(Fintype.card ι)) * (2 + √(Fintype.card ι)) * xiWeight i₀ M pv p :=
        mul_le_mul hC (hprod.trans hW1) (by positivity) (by positivity)
  · -- case `|P - p| ≤ |p|`
    have hBs : tnorm M (total pv - p) ≤ tnorm M p := tnorm_le_tnorm hab
    have hY := tnorm_mul_br_le hM hab
    have key := core_314_ii hK hc hu0 hw0 (norm_nonneg p) hs0 hB0 (br_pos _).le h316
      (by linarith) hY
      (br_le_mul_br (norm_nonneg _) hc hbw) (le_br _) hlw hlB
    have hb2 := br_pos ‖total pv - p‖
    have hprod : tnorm M (total pv) ^ 2 * ‖pv‖
        * (br ‖p‖ ^ 2 * br (tnorm M (total pv - p)) ^ 2 * br ‖shift i₀ pv p‖)
        ≤ br ‖p‖ ^ 2 * (br ‖pv‖ * br (tnorm M (total pv)) ^ 2 * br ‖shift i₀ pv p‖
          * br (tnorm M (total pv - p)) ^ 2) := by
      have hA2 := pow_le_pow_left₀ hA0 hlA 2
      have n1 : 0 ≤ br ‖p‖ ^ 2 * br (tnorm M (total pv - p)) ^ 2 * br ‖shift i₀ pv p‖ :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (br_pos _).le
      calc _ = (br ‖p‖ ^ 2 * br (tnorm M (total pv - p)) ^ 2 * br ‖shift i₀ pv p‖)
            * (tnorm M (total pv) ^ 2 * ‖pv‖) := by ring
        _ ≤ (br ‖p‖ ^ 2 * br (tnorm M (total pv - p)) ^ 2 * br ‖shift i₀ pv p‖)
            * (br (tnorm M (total pv)) ^ 2 * br ‖pv‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hA2 hlu hu0 (sq_nonneg _)) n1
        _ = _ := by ring
    have hCpos : 0 ≤ 60 * (1 + √(Fintype.card ι)) * (2 + √(Fintype.card ι)) := by positivity
    refine le_of_mul_le_mul_left ?_ (pow_pos hb2 2)
    calc br ‖total pv - p‖ ^ 2 * |xi i₀ M pv p|
        ≤ 2 * (30 * (1 + √(Fintype.card ι))) * (2 + √(Fintype.card ι))
          * (tnorm M (total pv) ^ 2 * ‖pv‖
            * (br ‖p‖ ^ 2 * br (tnorm M (total pv - p)) ^ 2 * br ‖shift i₀ pv p‖)) := key
      _ ≤ 60 * (1 + √(Fintype.card ι)) * (2 + √(Fintype.card ι))
          * (br ‖total pv - p‖ ^ 2 * xiWeight i₀ M pv p) := by
        rw [show 2 * (30 * (1 + √(Fintype.card ι))) = 60 * (1 + √(Fintype.card ι)) by ring]
        exact mul_le_mul_of_nonneg_left (hprod.trans hW2) hCpos
      _ = _ := by ring

/-- The claim (3.14) of the proof of Lemma 3.8. -/
theorem abs_xi_le (i₀ : ι) : ∃ C > 0, ∀ M > 0, ∀ (pv : Config ι E) (p : E),
    |xi i₀ M pv p| ≤ C * xiWeight i₀ M pv p := by
  refine ⟨60 * (1 + √(Fintype.card ι)) * (2 + √(Fintype.card ι)), by positivity, ?_⟩
  intro M hM pv p
  rcases le_total ‖total pv - p‖ ‖total pv‖ with h | h
  · exact abs_xi_le_of_le i₀ hM.le pv p h
  · have h' : ‖total (shift i₀ pv p) - -p‖ ≤ ‖total (shift i₀ pv p)‖ := by
      rwa [total_shift, sub_neg_eq_add, sub_add_cancel]
    have := abs_xi_le_of_le i₀ hM.le (shift i₀ pv p) (-p) h'
    rwa [xi_shift_neg, abs_neg, xiWeight_shift_neg] at this

/-- The commutator symbol bound in the estimate of `A₂` (proof of Lemma 3.8):
`||P|_M² - |P - p|_M²| ≤ C ⟨p⟩² ⟨P - p⟩² (⟨p⟩⁻² + ⟨P - p⟩⁻²)`. -/
theorem abs_tnorm_sq_sub_le : ∃ C > 0, ∀ M > 0, ∀ P p : E,
    |tnorm M P ^ 2 - tnorm M (P - p) ^ 2|
      ≤ C * (br ‖p‖ ^ 2 * br ‖P - p‖ ^ 2 * (1 / br ‖p‖ ^ 2 + 1 / br ‖P - p‖ ^ 2)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro M hM P p
  have ha := br_pos ‖p‖
  have hb := br_pos ‖P - p‖
  have e : br ‖p‖ ^ 2 * br ‖P - p‖ ^ 2 * (1 / br ‖p‖ ^ 2 + 1 / br ‖P - p‖ ^ 2)
      = br ‖P - p‖ ^ 2 + br ‖p‖ ^ 2 := by
    field_simp
  rw [e]
  have hAB := abs_tnorm_sub_tnorm_le hM.le P (P - p)
  rw [sub_sub_cancel] at hAB
  have hA0 := tnorm_nonneg hM.le P
  have hB0 := tnorm_nonneg hM.le (P - p)
  have hs0 := tnorm_nonneg hM.le p
  have hsa : tnorm M p ≤ br ‖p‖ := (tnorm_le_norm M p).trans (le_br _)
  have hBb : tnorm M (P - p) ≤ br ‖P - p‖ := (tnorm_le_norm M (P - p)).trans (le_br _)
  have hA : tnorm M P ≤ tnorm M (P - p) + tnorm M p := by linarith [(abs_sub_le_iff.mp hAB).1]
  have h1 : |tnorm M P ^ 2 - tnorm M (P - p) ^ 2|
      ≤ tnorm M p * (tnorm M P + tnorm M (P - p)) := by
    rw [show tnorm M P ^ 2 - tnorm M (P - p) ^ 2
        = (tnorm M P - tnorm M (P - p)) * (tnorm M P + tnorm M (P - p)) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hA0 hB0)]
    exact mul_le_mul_of_nonneg_right hAB (add_nonneg hA0 hB0)
  have h2 := pow_le_pow_left₀ hs0 hsa 2
  have h3 := pow_le_pow_left₀ hB0 hBb 2
  nlinarith [mul_le_mul_of_nonneg_left hA hs0, sq_nonneg (tnorm M p - tnorm M (P - p))]

end DFT.Continuum.Torus.TDDFT
