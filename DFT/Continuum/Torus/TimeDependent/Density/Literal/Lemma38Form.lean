/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.CutoffEnergyError
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Cont

/-!
# Section 3 of arXiv:2611.22942 in the paper's literal form, part 4: Lemma 3.8 off `H²`

`paper_lemma_3_8` (`CutoffEnergyError.lean`) proves Lemma 3.8 (paper l.851–866) for `Ψ ∈ H²`. The
paper states it for every `Ψ ∈ L²_a`; the inequality says something only when its right side is
finite, that is for `Ψ ∈ H¹` with `⟨𝒫⟩²Ψ ∈ L²` (`paper_aux_rhs_finite_iff`). On that set the
two terms `⟨Ψ, H₀ 𝒱Ψ⟩`, `⟨|𝒫|²_M Ψ, H₀ |𝒫|²_M 𝒱Ψ⟩` are read as values of the quadratic form of
`H₀` (form domain `H¹`; `formH0`), and the current term keeps the encoding of `paper_lemma_3_8`
(`divCurrent`, whose series converge there: `paper_lemma_3_8_full_wd`). On `H²` the form reading
agrees with the operator reading (`paper_aux_rgDForm_eq_rgD`), so the new statement contains the
old one. Conventions as in `Differences.lean`: momentum space, squared coefficient norms, `√` of
them for norms, explicit membership hypotheses (no `tsum` of a non-summable family enters a
statement, D14).

Proof of `paper_lemma_3_8_full` (the paper's Fourier rearrangement of `A₁` does not converge
absolutely off `H²`, so the proof approximates): `Ψₖ = P_{S_k} Ψ` (finite support,
permutation-invariant cutoff `nxS k`) is in `H²` and symmetric, so `paper_lemma_3_8` applies; its
right side is at most that of `Ψ`; the form terms converge because `formH0` is continuous on
`H¹ × H¹` and `𝒱`, `|𝒫|²_M` are bounded on `H¹`; the current term converges by dominated
convergence (twice), dominated through Lemma 3.3 (`rhoAbs_bound`, `s = 0`).

All statements here are *pending approval* (repository rule `docs/AGENTS.md` §4); all proofs are
complete (step 22, lane Y, standard axioms only). The `paper_aux_*` lemmas are proof-internal
helpers.

## Main definitions

* `formH0`: the sesquilinear form `⟨Φ, (H₀ + K) Y⟩` on `H¹ × H¹`.
* `rgDForm`: `2 Im⟨Ψ, (H₀ + K) 𝒱Ψ⟩ + 2 Im⟨bΨ, (H₀ + K) b𝒱Ψ⟩` in the form sense, `b = |𝒫|²_M`.

## Main statements

* `paper_lemma_3_8_full`: Lemma 3.8 for every symmetric or antisymmetric `Ψ` with finite right
  side.
* `paper_lemma_3_8_full_wd`: every series in that statement converges under its hypotheses.
* `paper_lemma_3_8_of_full`: the full lemma contains the `H²` statement of `paper_lemma_3_8`.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Topology
open scoped ComplexConjugate

variable {D N : ℕ}

section Energy

/-- The sesquilinear form of `H₀ + K`:
`⟨Φ, (H₀ + K) Y⟩ = ∑_{p⃗} conj Φ̂(p⃗) (|p⃗|² + K) Ŷ(p⃗) + ⟨Φ, V_ee Y⟩`,
with `V_ee = ∑_{j<k} V_ee(x_j - x_k)` (`veeAct`) acting on the right argument as in the paper's
`⟨Ψ, H₀ 𝒱Ψ⟩`. Its form domain is `H¹ × H¹`: there both series converge
(`paper_aux_formH0_summable`), and for `Y ∈ H²` it is the inner product `⟨Φ, (H₀ + K) Y⟩`
(`paper_aux_formH0_eq_inner_hamK`).
`K` is the constant shift of `paper_lemma_3_8` (`hamK`). -/
noncomputable def formH0 (Vee : Fn D) (K : ℝ) (Φ Y : Wf N D) : ℂ :=
  ∑' p, conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p + innerN Φ (veeAct Vee Y)

/-- The left side of Lemma 3.8 without the current term, in the form sense:
`2 Im⟨Ψ, (H₀ + K) 𝒱Ψ⟩ + 2 Im⟨bΨ, (H₀ + K) b 𝒱Ψ⟩`, `𝒱 = ∑ⱼ W(x_j)` (`potAct`),
`b = |𝒫|²_M` (`rgMul (rgB M)`, a function of the total momentum). Defined (all series convergent)
for `W ∈ H²`, `Ψ ∈ H¹`, `D ≤ 3` (`paper_lemma_3_8_full_wd`); equal to `rgD` for `Ψ ∈ H²`
(`paper_aux_rgDForm_eq_rgD`). -/
noncomputable def rgDForm (Vee : Fn D) (K M : ℝ) (W : Fn D) (Ψ : Wf N D) : ℝ :=
  2 * (formH0 Vee K Ψ (potAct W Ψ)).im
    + 2 * (formH0 Vee K (rgMul (rgB M) Ψ) (rgMul (rgB M) (potAct W Ψ))).im

/-- The first term of the right side of Lemma 3.8 is finite exactly on `H¹`:
`‖⟨|𝒫|_M⟩² Ψ‖_{H¹} < ∞ ⟺ Ψ ∈ H¹` (the multiplier `1 + |𝒫|²_M` lies in `[1, 1 + M²]`). -/
theorem paper_aux_rhs_finite_iff (M : ℝ) (Ψ : Wf N D) :
    MemHsN 1 (rgMul (fun P => 1 + rgB M P) Ψ) ↔ MemHsN 1 Ψ := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) h
    · have := kSqN_nonneg p; positivity
    · have hb := rgB_nonneg M (totalMom p)
      have hw : 0 ≤ 1 + kSqN p ^ 1 := by have := kSqN_nonneg p; positivity
      simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + rgB M (totalMom p)), mul_pow]
      have h1 : 1 ≤ (1 + rgB M (totalMom p)) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hw (sq_nonneg ‖Ψ p‖)]
  · intro h
    exact (rg_rgMul_weighted (g := fun P => 1 + rgB M P) (G := 1 + M ^ 2)
      (fun P => by
        rw [abs_of_nonneg (by have := rgB_nonneg M P; linarith)]
        linarith [rgB_le_sq M P])
      (fun p => by have := kSqN_nonneg p; positivity) h).1

/-- `H¹ ⊂ L²` for `N`-body coefficient sequences. -/
theorem paper_aux_memL2N_of_H1 {Φ : Wf N D} (h : MemHsN 1 Φ) : MemL2N Φ :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => le_mul_of_one_le_left (sq_nonneg _)
    (by have := kSqN_nonneg p; simp only [pow_one]; linarith)) h

/-- The kinetic series of `formH0` on `H¹ × H¹`, with its Cauchy–Schwarz bound:
`∑ (1 + |K|) (1 + |p⃗|²) |Φ̂| |Ŷ|` converges and dominates it termwise. -/
theorem paper_aux_formH0_kin (K : ℝ) {Φ Y : Wf N D} (hΦ : MemHsN 1 Φ) (hY : MemHsN 1 Y) :
    Summable (fun p => (1 + |K|) * ((√(1 + kSqN p) * ‖Φ p‖) * (√(1 + kSqN p) * ‖Y p‖))) ∧
      (∀ p, ‖conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p‖
        ≤ (1 + |K|) * ((√(1 + kSqN p) * ‖Φ p‖) * (√(1 + kSqN p) * ‖Y p‖))) ∧
      (∑' p, (√(1 + kSqN p) * ‖Φ p‖) * (√(1 + kSqN p) * ‖Y p‖)) ^ 2
        ≤ normHsSqN 1 Φ * normHsSqN 1 Y := by
  have h1 : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p := fun p => by have := kSqN_nonneg p; linarith
  have e : ∀ (Z : Wf N D) (p : Fin N → Mom D),
      (√(1 + kSqN p) * ‖Z p‖) ^ 2 = (1 + kSqN p ^ 1) * ‖Z p‖ ^ 2 :=
    fun Z p => by rw [mul_pow, Real.sq_sqrt (h1 p), pow_one]
  have hf2 : Summable fun p => (√(1 + kSqN p) * ‖Φ p‖) ^ 2 := hΦ.congr fun p => (e Φ p).symm
  have hg2 : Summable fun p => (√(1 + kSqN p) * ‖Y p‖) ^ 2 := hY.congr fun p => (e Y p).symm
  obtain ⟨hfg, hle⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (fun p => by positivity) (fun p => by positivity) hf2 hg2
  refine ⟨hfg.mul_left (1 + |K|), fun p => ?_, ?_⟩
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hfg' : (√(1 + kSqN p) * ‖Φ p‖) * (√(1 + kSqN p) * ‖Y p‖)
        = (1 + kSqN p) * (‖Φ p‖ * ‖Y p‖) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (h1 p)]
    rw [hfg']
    have hk := kSqN_nonneg p
    have habs : |kSqN p + K| ≤ (1 + |K|) * (1 + kSqN p) := by
      have := abs_add_le (kSqN p) K
      rw [abs_of_nonneg hk] at this
      nlinarith [abs_nonneg K]
    have hn : 0 ≤ ‖Φ p‖ * ‖Y p‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right habs hn]
  · refine hle.trans_eq ?_
    simp only [normHsSqN, e]

/-- The form `formH0` is defined on `H¹ × H¹`: the kinetic series converges, the inner series of
`V_ee Y` converge at every `p⃗`, `V_ee Y ∈ L²`, and the pairing `⟨Φ, V_ee Y⟩` converges. -/
theorem paper_aux_formH0_summable {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) {Φ Y : Wf N D}
    (hΦ : MemHsN 1 Φ) (hY : MemHsN 1 Y) :
    Summable (fun p => conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p) ∧
      (∀ p (j k : Fin N), j < k → Summable fun q =>
        Vee q * Y (Function.update (Function.update p j (p j - q)) k (p k + q))) ∧
      MemL2N (veeAct Vee Y) ∧ Summable (fun p => conj (Φ p) * veeAct Vee Y p) := by
  have hΦ2 := paper_aux_memL2N_of_H1 hΦ
  have hY2 := paper_aux_memL2N_of_H1 hY
  have hkin := paper_aux_formH0_kin K hΦ hY
  have hin : ∀ p (j k : Fin N), j < k → Summable fun q =>
      Vee q * Y (Function.update (Function.update p j (p j - q)) k (p k + q)) := by
    intro p j k hjk
    have hYf : Summable fun q =>
        ‖Y (Function.update (Function.update p j (p j - q)) k (p k + q))‖ ^ 2 :=
      hY2.comp_injective (nx_update2_injective p hjk)
    obtain ⟨hs, -⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le (fun q => norm_nonneg (Vee q))
      (fun q => norm_nonneg _) hVee.summable_sq hYf
    exact Summable.of_norm (hs.congr fun q => (norm_mul _ _).symm)
  refine ⟨Summable.of_norm_bounded hkin.1 hkin.2.1, hin, ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : veeAct Vee Y = 0 := by funext p; simp [veeAct]
    rw [h0]
    refine ⟨?_, ?_⟩
    · change Summable fun p => ‖(0 : Wf 0 D) p‖ ^ 2
      simp
    · simp
  · have : NeZero N := ⟨by omega⟩
    obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
    exact ⟨(hv Y hY).1, ne_summable_inner hΦ2 (hv Y hY).1⟩

variable [NeZero N]

/-- `|p + m| ≤ |p| + |m|`. -/
theorem paper_aux_sqrt_kSq_add_le (x m : Mom D) : √(kSq (x + m)) ≤ √(kSq x) + √(kSq m) :=
  sqrt_kSq_add_le x m

/-- `|p| ≤ |p + m| + |m|`. -/
theorem paper_aux_sqrt_kSq_le_add (x m : Mom D) : √(kSq x) ≤ √(kSq (x + m)) + √(kSq m) := by
  have h := rg_abs_sqrt_kSq_sub x (x + m)
  rw [sub_add_cancel_left, kSq_neg] at h
  linarith [le_abs_self (√(kSq x) - √(kSq (x + m)))]

/-- Cauchy–Schwarz along the shift `p⃗ ↦ p⃗ + m e₁`. -/
theorem paper_aux_sh_summable {a b : (Fin N → Mom D) → ℝ} (ha0 : ∀ p, 0 ≤ a p)
    (hb0 : ∀ p, 0 ≤ b p) (ha : Summable fun p => a p ^ 2) (hb : Summable fun p => b p ^ 2)
    (m : Mom D) : Summable fun p => a p * b (Function.update p 0 (p 0 + m)) := by
  have hb' : Summable fun p => b (Function.update p 0 (p 0 + m)) ^ 2 :=
    (shiftFirst (N := N) (D := D) m).summable_iff.mpr hb
  exact (ForMathlib.summable_mul_and_tsum_mul_sq_le ha0 (fun p => hb0 _) ha hb').1

/-- **The current of a dominated `Φ`.** If `|Φ̂| ≤ |Ψ̂|` with `Ψ ∈ H¹`, then the two inner series
of `divCurrent Φ` converge, its one-series form is dominated termwise by
`|m| (r(p⃗) u(p⃗ + m e₁) + u(p⃗) r(p⃗ + m e₁))` (`r = |p₁| |Ψ̂|`, `u = |Ψ̂|`), a summable family,
and `|∇·j_Φ(m)| ≤ |m| (ρ_{r,u} + ρ_{u,r})(m)`. -/
theorem paper_aux_div_dom {Ψ Φ : Wf N D} {r u : (Fin N → Mom D) → ℝ}
    (hr : ∀ p, r p = √(kSq (p 0)) * ‖Ψ p‖) (hu : ∀ p, u p = ‖Ψ p‖) (hΨ : MemHsN 1 Ψ)
    (hΦ : ∀ p, ‖Φ p‖ ≤ ‖Ψ p‖) (m : Mom D) :
    Summable (fun p => conj (Φ p) * lapOne Φ (Function.update p 0 (p 0 + m))) ∧
      Summable (fun p => conj (lapOne Φ p) * Φ (Function.update p 0 (p 0 + m))) ∧
      Summable (fun p => √(kSq m) * (r p * u (Function.update p 0 (p 0 + m))
        + u p * r (Function.update p 0 (p 0 + m)))) ∧
      (∀ p, ‖((kDot m (p 0) + kDot m (p 0 + m) : ℝ) : ℂ)
          * (conj (Φ p) * Φ (Function.update p 0 (p 0 + m)))‖
        ≤ √(kSq m) * (r p * u (Function.update p 0 (p 0 + m))
          + u p * r (Function.update p 0 (p 0 + m)))) ∧
      ‖divCurrent Φ m‖ ≤ √(kSq m) * (rhoAbs r u m + rhoAbs u r m) := by
  have hr0 : ∀ p, 0 ≤ r p := fun p => by rw [hr]; positivity
  have hu0 : ∀ p, 0 ≤ u p := fun p => by rw [hu]; positivity
  have hu2 : Summable fun p => u p ^ 2 :=
    (paper_aux_memL2N_of_H1 hΨ).congr fun p => by rw [hu]
  have hr2 : Summable fun p => r p ^ 2 := by
    refine Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => ?_) hΨ
    rw [hr, mul_pow, Real.sq_sqrt (kSq_nonneg _), pow_one]
    have := kSq_le_kSqN p 0
    have := sq_nonneg ‖Ψ p‖
    nlinarith
  have S1 := paper_aux_sh_summable hr0 hu0 hr2 hu2 m
  have S2 := paper_aux_sh_summable hu0 hr0 hu2 hr2 m
  have S3 := paper_aux_sh_summable hr0 hr0 hr2 hr2 m
  have hx : ∀ p : Fin N → Mom D, (Function.update p 0 (p 0 + m)) 0 = p 0 + m :=
    fun p => Function.update_self _ _ _
  have hsm := Real.sqrt_nonneg (kSq m)
  have hrx : ∀ p, r (Function.update p 0 (p 0 + m))
      = √(kSq (p 0 + m)) * ‖Ψ (Function.update p 0 (p 0 + m))‖ := fun p => by rw [hr, hx]
  have hnl : ∀ x : Fin N → Mom D, ‖lapOne Φ x‖ = kSq (x 0) * ‖Φ x‖ := fun x => by
    rw [lapOne, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (kSq_nonneg (x 0))]
  have f1 : Summable (fun p => conj (Φ p) * lapOne Φ (Function.update p 0 (p 0 + m))) := by
    refine Summable.of_norm_bounded (S3.add (S2.mul_left (√(kSq m)))) fun p => ?_
    rw [norm_mul, Complex.norm_conj, hnl, hx, hrx, hr p, hu p]
    set x := Function.update p 0 (p 0 + m)
    have t := paper_aux_sqrt_kSq_add_le (p 0) m
    have hk := kSq_nonneg (p 0 + m)
    have e := Real.mul_self_sqrt hk
    calc ‖Φ p‖ * (kSq (p 0 + m) * ‖Φ x‖) ≤ ‖Ψ p‖ * (kSq (p 0 + m) * ‖Ψ x‖) :=
          mul_le_mul (hΦ p) (mul_le_mul_of_nonneg_left (hΦ x) hk) (by positivity)
            (norm_nonneg _)
      _ = ‖Ψ p‖ * √(kSq (p 0 + m)) * ‖Ψ x‖ * √(kSq (p 0 + m)) := by
          linear_combination (-(‖Ψ p‖ * ‖Ψ x‖)) * e
      _ ≤ ‖Ψ p‖ * √(kSq (p 0 + m)) * ‖Ψ x‖ * (√(kSq (p 0)) + √(kSq m)) :=
          mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by ring
  have f2 : Summable (fun p => conj (lapOne Φ p) * Φ (Function.update p 0 (p 0 + m))) := by
    refine Summable.of_norm_bounded (S3.add (S1.mul_left (√(kSq m)))) fun p => ?_
    rw [norm_mul, Complex.norm_conj, hnl, hrx, hr p, hu]
    set x := Function.update p 0 (p 0 + m)
    have t := paper_aux_sqrt_kSq_le_add (p 0) m
    have hk := kSq_nonneg (p 0)
    have e := Real.mul_self_sqrt hk
    calc kSq (p 0) * ‖Φ p‖ * ‖Φ x‖ ≤ kSq (p 0) * ‖Ψ p‖ * ‖Ψ x‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hΦ p) hk) (hΦ x) (norm_nonneg _)
            (by positivity)
      _ = √(kSq (p 0)) * ‖Ψ p‖ * ‖Ψ x‖ * √(kSq (p 0)) := by
          linear_combination (-(‖Ψ p‖ * ‖Ψ x‖)) * e
      _ ≤ √(kSq (p 0)) * ‖Ψ p‖ * ‖Ψ x‖ * (√(kSq (p 0 + m)) + √(kSq m)) :=
          mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by ring
  have f3 := (S1.add S2).mul_left (√(kSq m))
  have f4 : ∀ p, ‖((kDot m (p 0) + kDot m (p 0 + m) : ℝ) : ℂ)
      * (conj (Φ p) * Φ (Function.update p 0 (p 0 + m)))‖
      ≤ √(kSq m) * (r p * u (Function.update p 0 (p 0 + m))
        + u p * r (Function.update p 0 (p 0 + m))) := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, hrx, hr p,
      hu p, hu]
    set x := Function.update p 0 (p 0 + m)
    have hw := nx_abs_w_le m (p 0)
    calc |kDot m (p 0) + kDot m (p 0 + m)| * (‖Φ p‖ * ‖Φ x‖)
        ≤ (√(kSq m) * (√(kSq (p 0)) + √(kSq (p 0 + m)))) * (‖Ψ p‖ * ‖Ψ x‖) :=
          mul_le_mul hw (mul_le_mul (hΦ p) (hΦ x) (norm_nonneg _) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨f1, f2, f3, f4, ?_⟩
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) f4 f3
  rw [divCurrent_eq Φ m f1 f2, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum f4 hsum f3)) (Nat.cast_nonneg N)).trans_eq ?_
  rw [tsum_mul_left, Summable.tsum_add S1 S2]
  simp only [rhoAbs]
  ring

/-- Termwise bound for the current pairing: `|conj V̂ (1 + |q|⁴_M) (∇·j)^| ≤ |V̂| (1 + M⁴) X`
whenever `|(∇·j_Φ)^(q)| ≤ X`. -/
theorem paper_aux_current_term_le (M : ℝ) (V : Fn D) {Φ : Wf N D} {X : ℝ} (q : Mom D)
    (hX : ‖divCurrent Φ q‖ ≤ X) :
    ‖conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Φ q‖ ≤ ‖V q‖ * (1 + M ^ 4) * X := by
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hb0 := rgB_nonneg M q
  have h4 : rgB M q ^ 2 ≤ M ^ 4 := by
    calc rgB M q ^ 2 ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ hb0 (rgB_le_sq M q) 2
      _ = M ^ 4 := by ring
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) hX
    (norm_nonneg _) (by positivity)

/-- The dominating series of the current pairing converges (Lemma 3.3 with `s = 0`,
`(s₁, s₂) = (0, 2)` and `(2, 0)`, and `|q| V̂ ∈ ℓ²`). -/
theorem paper_aux_current_outer (hD : D ≤ 3) (M : ℝ) {V : Fn D} (hV : MemHs 2 V) {Ψ : Wf N D}
    {r u : (Fin N → Mom D) → ℝ} (hr : ∀ p, r p = √(kSq (p 0)) * ‖Ψ p‖) (hu : ∀ p, u p = ‖Ψ p‖)
    (hΨ : MemHsN 1 Ψ) (hP : MemL2N (rgMul (fun P => 1 + kSq P) Ψ)) :
    Summable fun q => ‖V q‖ * (1 + M ^ 4) * (√(kSq q) * (rhoAbs r u q + rhoAbs u r q)) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  have hr0 : ∀ p, 0 ≤ r p := fun p => by rw [hr]; positivity
  have hu0 : ∀ p, 0 ≤ u p := fun p => by rw [hu]; positivity
  have hr2 : Summable fun p => totWeight 0 p * r p ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)) (fun p => ?_) hΨ
    rw [totWeight, Real.rpow_zero, one_mul, hr, mul_pow, Real.sq_sqrt (kSq_nonneg _), pow_one]
    have := kSq_le_kSqN p 0
    have := sq_nonneg ‖Ψ p‖
    nlinarith
  have hu2 : Summable fun p => totWeight 2 p * u p ^ 2 := hP.congr fun p => by
    rw [rg_totWeight_two_eq, hu, rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (bracket_pos _).le, mul_pow]
  obtain ⟨C1, -, hb1⟩ := rhoAbs_bound (N := N) (D := D) (s := 0) (s₁ := 0) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  obtain ⟨C2, -, hb2⟩ := rhoAbs_bound (N := N) (D := D) (s := 0) (s₁ := 2) (s₂ := 0)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  have hA : Summable fun q => rhoAbs r u q ^ 2 :=
    (((hb1 r u hr0 hu0 hr2 hu2).2.1).mul_left (1 / 2)).congr fun q => by rw [pow_zero]; ring
  have hB : Summable fun q => rhoAbs u r q ^ 2 :=
    (((hb2 u r hu0 hr0 hu2 hr2).2.1).mul_left (1 / 2)).congr fun q => by rw [pow_zero]; ring
  have hf2 : Summable fun q => (‖V q‖ * √(kSq q)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => ?_) hV
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg _)]
    have := kSq_nonneg q
    have := sq_nonneg ‖V q‖
    nlinarith [sq_nonneg (kSq q - 1)]
  obtain ⟨sA, -⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le (fun q => by positivity)
    (ne_rhoAbs_nonneg hr0 hu0) hf2 hA
  obtain ⟨sB, -⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le (fun q => by positivity)
    (ne_rhoAbs_nonneg hu0 hr0) hf2 hB
  exact ((sA.add sB).mul_left (1 + M ^ 4)).congr fun q => by ring

/-- **Lemma 3.8 is well posed off `H²`.** For `D ≤ 3`, `V ∈ H²`, `Ψ ∈ H¹` with `⟨𝒫⟩²Ψ ∈ L²`:
the series defining `𝒱Ψ = ∑ⱼ V(x_j)Ψ` converge, the four arguments of the two forms in `rgDForm`
lie in `H¹` (so `paper_aux_formH0_summable` applies to both), and the current term
`∑_q conj V̂(q) (1 + |q|⁴_M) (∇·j_Ψ)^(q)` converges, including the two inner series of
`divCurrent` at every `q` (for these, `Ψ ∈ H¹` suffices; the outer series uses `⟨𝒫⟩²Ψ ∈ L²`,
Lemma 3.3 with `s = 0` and `(s₁, s₂) = (0, 2)`, `(2, 0)`). (statement pending approval) -/
theorem paper_lemma_3_8_full_wd (hD : D ≤ 3) (M : ℝ) {V : Fn D} (hV : MemHs 2 V) {Ψ : Wf N D}
    (hΨ : MemHsN 1 Ψ) (hP : MemL2N (rgMul (fun P => 1 + kSq P) Ψ)) :
    (∀ p (j : Fin N), Summable fun q => V q * Ψ (Function.update p j (p j - q))) ∧
      MemHsN 1 (potAct V Ψ) ∧ MemHsN 1 (rgMul (rgB M) Ψ) ∧
      MemHsN 1 (rgMul (rgB M) (potAct V Ψ)) ∧
      (∀ m, Summable fun p => conj (Ψ p) * lapOne Ψ (Function.update p 0 (p 0 + m))) ∧
      (∀ m, Summable fun p => conj (lapOne Ψ p) * Ψ (Function.update p 0 (p 0 + m))) ∧
      Summable (fun q => conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q) := by
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → Mom D) → ℝ, ∀ p, r p = √(kSq (p 0)) * ‖Ψ p‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (Fin N → Mom D) → ℝ, ∀ p, u p = ‖Ψ p‖ := ⟨_, fun _ => rfl⟩
  have hV2 : Summable fun q => ‖V q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => le_mul_of_one_le_left
      (sq_nonneg _) (by have := sq_nonneg (kSq q); linarith)) hV
  obtain ⟨Cp, -, hp⟩ := nx_potAct_H1 (N := N) hD
  have hY := (hp V Ψ hV hΨ).1
  have hdd := fun m => paper_aux_div_dom hr hu hΨ (fun p => le_rfl) m
  refine ⟨fun p j => ?_, hY, rg_memHsN_rgMul_b 1 M hΨ, rg_memHsN_rgMul_b 1 M hY,
    fun m => (hdd m).1, fun m => (hdd m).2.1, ?_⟩
  · exact Summable.of_norm ((ne_slice_summable (fun q => norm_nonneg (V q))
      (fun p => norm_nonneg (Ψ p)) hV2 (paper_aux_memL2N_of_H1 hΨ) j p).congr
      fun q => (norm_mul _ _).symm)
  · exact Summable.of_norm_bounded (paper_aux_current_outer hD M hV hr hu hΨ hP)
      fun q => paper_aux_current_term_le M V q (hdd q).2.2.2.2

/-- `formH0` is the inner product `⟨Φ, (H₀ + K) Y⟩` when `Y ∈ H²` (and `Φ ∈ L²`). -/
theorem paper_aux_formH0_eq_inner_hamK {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ)
    {Φ Y : Wf N D} (hΦ : MemL2N Φ) (hY : MemHsN 2 Y) :
    formH0 Vee K Φ Y = innerN Φ (hamK Vee K Y) := by
  obtain ⟨_, -, hH⟩ := rg_hamK_bound (N := N) hVee K
  obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hT := ne_summable_inner hΦ (hH Y hY).1
  have hV := ne_summable_inner hΦ (hv Y (ne_memHsN_one hY).1).1
  have key : ∀ p, conj (Φ p) * hamK Vee K Y p
      = conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p + conj (Φ p) * veeAct Vee Y p := by
    intro p
    rw [rg_hamK_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kinAct]
    push_cast; ring
  have h1 : Summable fun p => conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p :=
    (hT.sub hV).congr fun p => by rw [key]; ring
  unfold formH0 innerN
  rw [tsum_congr key, Summable.tsum_add h1 hV]

/-- `formH0` is the inner product `⟨(H₀ + K) Φ, Y⟩` when `Φ ∈ H²` (and `Y ∈ L²`); the form is
symmetric because `V_ee` is (`ne_veeAct_sym`). -/
theorem paper_aux_formH0_eq_inner_hamK_left {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ)
    {Φ Y : Wf N D} (hΦ : MemHsN 2 Φ) (hY : MemL2N Y) :
    formH0 Vee K Φ Y = innerN (hamK Vee K Φ) Y := by
  obtain ⟨_, -, hH⟩ := rg_hamK_bound (N := N) hVee K
  obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hT := ne_summable_inner (hH Φ hΦ).1 hY
  have hV := ne_summable_inner (hv Φ (ne_memHsN_one hΦ).1).1 hY
  have key : ∀ p, conj (hamK Vee K Φ p) * Y p
      = conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p + conj (veeAct Vee Φ p) * Y p := by
    intro p
    rw [rg_hamK_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kinAct, map_add, map_mul,
      Complex.conj_ofReal]
    push_cast; ring
  have h1 : Summable fun p => conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p :=
    (hT.sub hV).congr fun p => by rw [key]; ring
  unfold formH0
  rw [ne_veeAct_sym hVee (ne_memHsN_one hΦ).1 hY]
  unfold innerN
  rw [tsum_congr key, Summable.tsum_add h1 hV]

/-- On `H²` the form reading of the left side is the operator reading of `paper_lemma_3_8`:
`rgDForm = rgD` (`V_ee` is symmetric, `ne_veeAct_sym`, and `|p⃗|² + K` is real). -/
theorem paper_aux_rgDForm_eq_rgD (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K M : ℝ)
    {V : Fn D} (hV : MemHs 2 V) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    rgDForm Vee K M V Ψ = rgD Vee K M V Ψ := by
  have hY := rg_potAct_memL2N hD hV hΨ
  have hb := rg_memHsN_rgMul_b 2 M hΨ
  have hbY := rg_memL2N_rgMul_b M hY
  unfold rgDForm rgD
  rw [paper_aux_formH0_eq_inner_hamK_left hVee K hΨ hY,
    paper_aux_formH0_eq_inner_hamK_left hVee K hb hbY]

omit [NeZero N] in
/-- Differences of `H¹` sequences stay in `H¹`. -/
theorem paper_aux_memH1_sub {a b : Wf N D} (ha : MemHsN 1 a) (hb : MemHsN 1 b) :
    MemHsN 1 (a - b) :=
  summable_weighted_sub (fun p => by have := kSqN_nonneg p; positivity) ha hb

omit [NeZero N] in
theorem paper_aux_normH1_nonneg (a : Wf N D) : 0 ≤ normHsSqN 1 a :=
  tsum_nonneg fun p => mul_nonneg (by have := kSqN_nonneg p; positivity) (sq_nonneg _)

omit [NeZero N] in
/-- The cutoffs `P_{S_k} Ψ` (`S_k = {|p⃗|² ≤ k}`) exhaust the momenta. -/
theorem paper_aux_nxS_eventually (p : Fin N → Mom D) :
    ∀ᶠ k in atTop, p ∈ nxS (N := N) (D := D) k := by
  filter_upwards [eventually_ge_atTop ⌈kSqN p⌉₊] with k hk
  refine nx_mem_nxS.2 ?_
  have h2 : kSqN p ≤ (⌈kSqN p⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (⌈kSqN p⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
  linarith

omit [NeZero N] in
/-- The cutoff converges in `H¹`: `‖P_{S_k} Ψ - Ψ‖_{H¹} → 0`. -/
theorem paper_aux_proj_tendsto_H1 {Ψ : Wf N D} (hΨ : MemHsN 1 Ψ) :
    Tendsto (fun k => normHsSqN 1 (nxProj (nxS k) Ψ - Ψ)) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun k p => (1 + kSqN p ^ 1) * ‖(nxProj (nxS k) Ψ - Ψ) p‖ ^ 2) (g := fun _ => (0 : ℝ))
    (bound := fun p => (1 + kSqN p ^ 1) * ‖Ψ p‖ ^ 2) hΨ (fun p => ?_) ?_
  · simpa [normHsSqN] using h
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [paper_aux_nxS_eventually p] with k hk
    simp [nxProj, hk]
  · refine Eventually.of_forall fun k p => ?_
    have hw : 0 ≤ 1 + kSqN p ^ 1 := by have := kSqN_nonneg p; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases hp : p ∈ nxS k <;> simp [nxProj, hp]

/-- `formH0` is bounded on `H¹ × H¹`. -/
theorem paper_aux_formH0_bound {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ Φ Y : Wf N D, MemHsN 1 Φ → MemHsN 1 Y →
      ‖formH0 Vee K Φ Y‖ ≤ C * (√(normHsSqN 1 Φ) * √(normHsSqN 1 Y)) := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨(1 + |K|) + √Cv, by positivity, fun Φ Y hΦ hY => ?_⟩
  obtain ⟨hs, hpt, hcs⟩ := paper_aux_formH0_kin K hΦ hY
  obtain ⟨hk, -, -, -⟩ := paper_aux_formH0_summable hVee K hΦ hY
  have hΦ0 := paper_aux_normH1_nonneg Φ
  have hY0 := paper_aux_normH1_nonneg Y
  set F := ∑' p, (√(1 + kSqN p) * ‖Φ p‖) * (√(1 + kSqN p) * ‖Y p‖)
  have hF : F ≤ √(normHsSqN 1 Φ) * √(normHsSqN 1 Y) := by
    rw [← Real.sqrt_mul hΦ0]
    exact (le_abs_self F).trans (Real.abs_le_sqrt hcs)
  have h1 : ‖∑' p, conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p‖
      ≤ (1 + |K|) * (√(normHsSqN 1 Φ) * √(normHsSqN 1 Y)) := by
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hs hpt).norm).trans ?_
    refine (Summable.tsum_le_tsum hpt (Summable.of_norm_bounded hs hpt).norm hs).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have hVY := hv Y hY
  have h2 : ‖innerN Φ (veeAct Vee Y)‖ ≤ √Cv * (√(normHsSqN 1 Φ) * √(normHsSqN 1 Y)) := by
    refine (ne_norm_inner_le (paper_aux_memL2N_of_H1 hΦ) hVY.1).trans ?_
    have a := Real.sqrt_le_sqrt (nx_L2_le_H1 hΦ)
    have b : √(normL2SqN (veeAct Vee Y)) ≤ √Cv * √(normHsSqN 1 Y) := by
      rw [← Real.sqrt_mul hCv]; exact Real.sqrt_le_sqrt hVY.2
    calc √(normL2SqN Φ) * √(normL2SqN (veeAct Vee Y))
        ≤ √(normHsSqN 1 Φ) * (√Cv * √(normHsSqN 1 Y)) :=
          mul_le_mul a b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  unfold formH0
  refine (norm_add_le _ _).trans ?_
  linarith

omit [NeZero N] in
/-- `formH0` is additive in the left argument (on `H¹`). -/
theorem paper_aux_formH0_sub_left {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ)
    {A B Y : Wf N D} (hA : MemHsN 1 A) (hB : MemHsN 1 B) (hY : MemHsN 1 Y) :
    formH0 Vee K A Y - formH0 Vee K B Y = formH0 Vee K (A - B) Y := by
  obtain ⟨k1, -, -, i1⟩ := paper_aux_formH0_summable hVee K hA hY
  obtain ⟨k2, -, -, i2⟩ := paper_aux_formH0_summable hVee K hB hY
  unfold formH0 innerN
  rw [tsum_congr (fun p => show conj ((A - B) p) * ((kSqN p + K : ℝ) : ℂ) * Y p
      = conj (A p) * ((kSqN p + K : ℝ) : ℂ) * Y p - conj (B p) * ((kSqN p + K : ℝ) : ℂ) * Y p by
        simp only [Pi.sub_apply, map_sub]; ring),
    tsum_congr (fun p => show conj ((A - B) p) * veeAct Vee Y p
      = conj (A p) * veeAct Vee Y p - conj (B p) * veeAct Vee Y p by
        simp only [Pi.sub_apply, map_sub]; ring),
    Summable.tsum_sub k1 k2, Summable.tsum_sub i1 i2]
  ring

omit [NeZero N] in
/-- `formH0` is additive in the right argument (on `H¹`). -/
theorem paper_aux_formH0_sub_right {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ)
    {Φ Y Z : Wf N D} (hΦ : MemHsN 1 Φ) (hY : MemHsN 1 Y) (hZ : MemHsN 1 Z) :
    formH0 Vee K Φ Y - formH0 Vee K Φ Z = formH0 Vee K Φ (Y - Z) := by
  obtain ⟨k1, -, -, i1⟩ := paper_aux_formH0_summable hVee K hΦ hY
  obtain ⟨k2, -, -, i2⟩ := paper_aux_formH0_summable hVee K hΦ hZ
  have hv := veeAct_sub hVee.summable_sq (paper_aux_memL2N_of_H1 hY) (paper_aux_memL2N_of_H1 hZ)
  unfold formH0 innerN
  rw [hv, tsum_congr (fun p => show conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * (Y - Z) p
      = conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Y p - conj (Φ p) * ((kSqN p + K : ℝ) : ℂ) * Z p by
        simp only [Pi.sub_apply]; ring),
    tsum_congr (fun p => show conj (Φ p) * (veeAct Vee Y - veeAct Vee Z) p
      = conj (Φ p) * veeAct Vee Y p - conj (Φ p) * veeAct Vee Z p by
        simp only [Pi.sub_apply]; ring),
    Summable.tsum_sub k1 k2, Summable.tsum_sub i1 i2]
  ring

/-- `formH0` is continuous on `H¹ × H¹`. -/
theorem paper_aux_formH0_tendsto {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ)
    {Φs Ys : ℕ → Wf N D} {Φ Y : Wf N D} (hΦs : ∀ n, MemHsN 1 (Φs n))
    (hYs : ∀ n, MemHsN 1 (Ys n)) (hΦ : MemHsN 1 Φ) (hY : MemHsN 1 Y)
    (h1 : Tendsto (fun n => normHsSqN 1 (Φs n - Φ)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => normHsSqN 1 (Ys n - Y)) atTop (𝓝 0)) :
    Tendsto (fun n => formH0 Vee K (Φs n) (Ys n)) atTop (𝓝 (formH0 Vee K Φ Y)) := by
  obtain ⟨C, hC, hb⟩ := paper_aux_formH0_bound (N := N) hVee K
  have ha : Tendsto (fun n => √(normHsSqN 1 (Φs n - Φ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  have hb' : Tendsto (fun n => √(normHsSqN 1 (Ys n - Y))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h2
  set α := √(normHsSqN 1 Φ)
  set β := √(normHsSqN 1 Y)
  have hlim : Tendsto (fun n => C * (√(normHsSqN 1 (Φs n - Φ)) * √(normHsSqN 1 (Ys n - Y))
      + √(normHsSqN 1 (Φs n - Φ)) * β + α * √(normHsSqN 1 (Ys n - Y)))) atTop (𝓝 0) := by
    simpa using (((ha.mul hb').add (ha.mul_const β)).add (hb'.const_mul α)).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) hlim)
  have hdA := paper_aux_memH1_sub (hΦs n) hΦ
  have hdY := paper_aux_memH1_sub (hYs n) hY
  have e1 := paper_aux_formH0_sub_left hVee K (hΦs n) hΦ (hYs n)
  have e2 := paper_aux_formH0_sub_right hVee K hdA (hYs n) hY
  have e3 := paper_aux_formH0_sub_right hVee K hΦ (hYs n) hY
  have e : formH0 Vee K (Φs n) (Ys n) - formH0 Vee K Φ Y
      = formH0 Vee K (Φs n - Φ) (Ys n - Y) + formH0 Vee K (Φs n - Φ) Y
        + formH0 Vee K Φ (Ys n - Y) := by
    linear_combination e1 + e3 + e2
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have b1 := hb _ _ hdA hdY
  have b2 := hb _ _ hdA hY
  have b3 := hb _ _ hΦ hdY
  nlinarith

/-- **Lemma 3.8 (paper l.851–866), for every `Ψ` with finite right side.** Let `V_ee` satisfy
Assumption 2.1 and write `|p|_M = min(|p|, M)` for `M > 0`. Then, for any real-valued `V ∈ H²` and
any symmetric or antisymmetric `Ψ`, uniformly in `M`,
`|2 Im⟨Ψ, H₀ 𝒱Ψ⟩ + 2 Im⟨|𝒫|²_M Ψ, H₀ |𝒫|²_M 𝒱Ψ⟩ - ∫ V (1 + |∇|⁴_M) ∇·j_Ψ|
  ≤ C ‖V‖_{H²} (‖⟨|𝒫|_M⟩² Ψ‖²_{H¹} + ‖⟨𝒫⟩² Ψ‖²₂)`.

Domain: the paper says `Ψ ∈ L²_a`; the right side is finite exactly when `Ψ ∈ H¹`
(`paper_aux_rhs_finite_iff`) and `⟨𝒫⟩²Ψ ∈ L²`, the two membership hypotheses below; otherwise the
inequality is empty (right side `+∞`). On this set `H₀ 𝒱Ψ` need not be in `L²`, and the paper's
`⟨Ψ, H₀ 𝒱Ψ⟩` is read as the form value `formH0` (via `rgDForm`); all series of the statement
converge (`paper_lemma_3_8_full_wd`, `paper_aux_formH0_summable`), and on `H²` the left side is
the one of `paper_lemma_3_8` (`paper_aux_rgDForm_eq_rgD`).

Encoding otherwise as in `paper_lemma_3_8`: `H₀ + K` for every real shift `K` (`C` depends on
`K`); the current term is `∑_q conj V̂(q) (1 + |q|⁴_M) (∇·j_Ψ)^(q)` (Parseval on `Λ = [0,1)^D`,
`|q|⁴_M = (rgB M q)²`, `(∇·j_Ψ)^ = divCurrent Ψ`), typed as a real number by its real part;
`⟨|𝒫|_M⟩² = 1 + |𝒫|²_M` and `⟨𝒫⟩² = 1 + |𝒫|²` are multipliers in the total momentum (`rgMul`).
Both statistics are allowed (the paper's `L²_a` is a simplification, D33). (statement pending
approval) -/
theorem paper_lemma_3_8_full (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (M : ℝ) (V : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 < M → IsReal V →
      MemHs 2 V → MemHsN 1 Ψ → MemL2N (rgMul (fun P => 1 + kSq P) Ψ) → IsSymm fermionic Ψ →
      |rgDForm Vee K M V Ψ
          - (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q).re|
        ≤ C * √(normHsSq 2 V) * (normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
          + normL2SqN (rgMul (fun P => 1 + kSq P) Ψ)) := by
  obtain ⟨C, hC, h38⟩ := paper_lemma_3_8 (N := N) hD hVee K
  obtain ⟨Cp, hCp, hpot⟩ := nx_potAct_H1 (N := N) hD
  refine ⟨C, hC, fun M V Ψ fermionic hM hVr hV hΨ hP hsym => ?_⟩
  -- the approximants `Ψₖ = P_{S_k} Ψ` (finite support, symmetric, dominated by `Ψ`)
  set Ψs : ℕ → Wf N D := fun k => nxProj (nxS k) Ψ with hΨs
  have hdom : ∀ k p, ‖Ψs k p‖ ≤ ‖Ψ p‖ := fun k p => by
    by_cases hp : p ∈ nxS k <;> simp [Ψs, nxProj, hp]
  have hev : ∀ p, ∀ᶠ k in atTop, Ψs k p = Ψ p := fun p =>
    (paper_aux_nxS_eventually p).mono fun k hk => by simp [Ψs, nxProj, hk]
  have h2k : ∀ k, MemHsN 2 (Ψs k) := fun k =>
    summable_of_ne_finset_zero (s := nxS k) fun p hp => by simp [Ψs, nxProj, hp]
  have h1k : ∀ k, MemHsN 1 (Ψs k) := fun k => (ne_memHsN_one (h2k k)).1
  have hV2 : Summable fun q => ‖V q‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => le_mul_of_one_le_left
      (sq_nonneg _) (by have := sq_nonneg (kSq q); linarith)) hV
  -- (1) Lemma 3.8 on `H²` at `Ψₖ`, with the right side of `Ψ`
  have hk : ∀ k, |rgDForm Vee K M V (Ψs k)
      - (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent (Ψs k) q).re|
      ≤ C * √(normHsSq 2 V) * (normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
        + normL2SqN (rgMul (fun P => 1 + kSq P) Ψ)) := by
    intro k
    have h := h38 M V (Ψs k) fermionic hM hVr hV (h2k k)
      (nx_isSymm_proj (nx_permInv_nxS k) hsym)
    rw [← paper_aux_rgDForm_eq_rgD hD hVee K M hV (h2k k)] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hle : ∀ (g : Mom D → ℝ) p, ‖rgMul g (Ψs k) p‖ ^ 2 ≤ ‖rgMul g Ψ p‖ ^ 2 := fun g p => by
      simp only [rgMul, norm_mul]; gcongr; exact hdom k p
    have hw : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p ^ 1 := fun p => by
      have := kSqN_nonneg p; positivity
    have hR1 := (paper_aux_rhs_finite_iff M Ψ).2 hΨ
    have hle1 := fun p => mul_le_mul_of_nonneg_left (hle (fun P => 1 + rgB M P) p) (hw p)
    unfold normHsSqN normL2SqN
    exact add_le_add (Summable.tsum_le_tsum hle1 (Summable.of_nonneg_of_le
      (fun p => mul_nonneg (hw p) (sq_nonneg _)) hle1 hR1) hR1)
      (Summable.tsum_le_tsum (hle _) (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (hle _) hP) hP)
  -- (2) the form terms converge (continuity of `formH0` on `H¹`)
  have hδ : Tendsto (fun k => normHsSqN 1 (Ψs k - Ψ)) atTop (𝓝 0) :=
    paper_aux_proj_tendsto_H1 hΨ
  have hdk : ∀ k, MemHsN 1 (Ψs k - Ψ) := fun k => paper_aux_memH1_sub (h1k k) hΨ
  have hY1 := (hpot V Ψ hV hΨ).1
  have hYk : ∀ k, MemHsN 1 (potAct V (Ψs k)) := fun k => (hpot V _ hV (h1k k)).1
  have hYsub : ∀ k, potAct V (Ψs k) - potAct V Ψ = potAct V (Ψs k - Ψ) := fun k =>
    (potAct_sub hV2 (paper_aux_memL2N_of_H1 (h1k k)) (paper_aux_memL2N_of_H1 hΨ)).symm
  have hYδ : Tendsto (fun k => normHsSqN 1 (potAct V (Ψs k) - potAct V Ψ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => paper_aux_normH1_nonneg _) (fun k => ?_)
      (by simpa using hδ.const_mul (Cp * normHsSq 2 V))
    rw [hYsub]
    exact (hpot V _ hV (hdk k)).2
  have hbsub : ∀ X Y' : Wf N D,
      rgMul (rgB M) X - rgMul (rgB M) Y' = rgMul (rgB M) (X - Y') := fun X Y' => by
    funext p; simp only [rgMul, Pi.sub_apply]; ring
  have hbb : ∀ X : Wf N D, MemHsN 1 X →
      normHsSqN 1 (rgMul (rgB M) X) ≤ (M ^ 2) ^ 2 * normHsSqN 1 X := fun X hX =>
    (rg_rgMul_weighted (rg_rgB_abs_le M) (fun p => by have := kSqN_nonneg p; positivity) hX).2
  have hbδ : Tendsto (fun k => normHsSqN 1 (rgMul (rgB M) (Ψs k) - rgMul (rgB M) Ψ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k => paper_aux_normH1_nonneg _) (fun k => ?_)
      (by simpa using hδ.const_mul ((M ^ 2) ^ 2))
    rw [hbsub]
    exact hbb _ (hdk k)
  have hbYδ : Tendsto (fun k => normHsSqN 1 (rgMul (rgB M) (potAct V (Ψs k))
      - rgMul (rgB M) (potAct V Ψ))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => paper_aux_normH1_nonneg _) (fun k => ?_)
      (by simpa using hYδ.const_mul ((M ^ 2) ^ 2))
    rw [hbsub]
    exact hbb _ (paper_aux_memH1_sub (hYk k) hY1)
  have t1 := paper_aux_formH0_tendsto hVee K h1k hYk hΨ hY1 hδ hYδ
  have t2 := paper_aux_formH0_tendsto hVee K (fun k => rg_memHsN_rgMul_b 1 M (h1k k))
    (fun k => rg_memHsN_rgMul_b 1 M (hYk k)) (rg_memHsN_rgMul_b 1 M hΨ)
    (rg_memHsN_rgMul_b 1 M hY1) hbδ hbYδ
  have hL : Tendsto (fun k => rgDForm Vee K M V (Ψs k)) atTop (𝓝 (rgDForm Vee K M V Ψ)) := by
    unfold rgDForm
    exact (((Complex.continuous_im.tendsto _).comp t1).const_mul 2).add
      (((Complex.continuous_im.tendsto _).comp t2).const_mul 2)
  -- (3) the current term converges (dominated convergence, twice)
  obtain ⟨r, hr⟩ : ∃ r : (Fin N → Mom D) → ℝ, ∀ p, r p = √(kSq (p 0)) * ‖Ψ p‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (Fin N → Mom D) → ℝ, ∀ p, u p = ‖Ψ p‖ := ⟨_, fun _ => rfl⟩
  have hddk := fun k q => paper_aux_div_dom hr hu hΨ (hdom k) q
  have hdd := fun q => paper_aux_div_dom hr hu hΨ (fun p => le_rfl) q
  have hdiv : ∀ q, Tendsto (fun k => divCurrent (Ψs k) q) atTop (𝓝 (divCurrent Ψ q)) := by
    intro q
    rw [divCurrent_eq Ψ q (hdd q).1 (hdd q).2.1]
    refine Tendsto.congr (fun k => (divCurrent_eq _ q (hddk k q).1 (hddk k q).2.1).symm)
      (Tendsto.const_mul _ ?_)
    refine tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun k p => ((kDot q (p 0) + kDot q (p 0 + q) : ℝ) : ℂ)
        * (conj (Ψs k p) * Ψs k (Function.update p 0 (p 0 + q))))
      (hdd q).2.2.1 (fun p => ?_) (Eventually.of_forall fun k p => (hddk k q).2.2.2.1 p)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hev p, hev (Function.update p 0 (p 0 + q))] with k h1 h2
    rw [h1, h2]
  have hJ : Tendsto (fun k => ∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ)
      * divCurrent (Ψs k) q) atTop
      (𝓝 (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q)) :=
    tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun k q => conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent (Ψs k) q)
      (paper_aux_current_outer hD M hV hr hu hΨ hP) (fun q => (hdiv q).const_mul _)
      (Eventually.of_forall fun k q => paper_aux_current_term_le M V q (hddk k q).2.2.2.2)
  -- (4) pass to the limit
  have hlim := (continuous_abs.tendsto _).comp
    (hL.sub ((Complex.continuous_re.tendsto _).comp hJ))
  exact le_of_tendsto' hlim hk

omit [NeZero N] in
/-- `Ψ ∈ H²` gives `⟨𝒫⟩² Ψ ∈ L²` (`|P|² ≤ N |p⃗|²`). -/
theorem paper_aux_bracketP_of_H2 {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    MemL2N (rgMul (fun P => 1 + kSq P) Ψ) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    (hΨ.mul_left (2 * (1 + (N : ℝ) ^ 2)))
  have h0 := kSq_nonneg (totalMom p)
  have h1 := kSq_totalMom_le p
  have hk := kSqN_nonneg p
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + kSq (totalMom p)), mul_pow]
  have a : (1 + kSq (totalMom p)) ^ 2 ≤ (1 + N * kSqN p) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b : (1 + N * kSqN p) ^ 2 ≤ 2 * (1 + (N : ℝ) ^ 2) * (1 + kSqN p ^ 2) := by
    nlinarith [sq_nonneg (1 - N * kSqN p), sq_nonneg (kSqN p), sq_nonneg (N : ℝ)]
  have := mul_le_mul_of_nonneg_right (a.trans b) (sq_nonneg ‖Ψ p‖)
  linarith

/-- **`paper_lemma_3_8_full` contains `paper_lemma_3_8`**: the statement of Lemma 3.8 on `H²`
(`rgD`, `Ψ ∈ H²`), derived from the full lemma via `paper_aux_rgDForm_eq_rgD`, `H² ⊂ H¹` and
`paper_aux_bracketP_of_H2`. A check of statement strength, not an independent proof (the full lemma
is itself proved from `paper_lemma_3_8`). (statement pending approval) -/
theorem paper_lemma_3_8_of_full (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (M : ℝ) (V : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 < M → IsReal V →
      MemHs 2 V → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |rgD Vee K M V Ψ
          - (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q).re|
        ≤ C * √(normHsSq 2 V) * (normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
          + normL2SqN (rgMul (fun P => 1 + kSq P) Ψ)) := by
  obtain ⟨C, hC, h⟩ := paper_lemma_3_8_full (N := N) hD hVee K
  refine ⟨C, hC, fun M V Ψ fermionic hM hVr hV hΨ hsym => ?_⟩
  rw [← paper_aux_rgDForm_eq_rgD hD hVee K M hV hΨ]
  exact h M V Ψ fermionic hM hVr hV (ne_memHsN_one hΨ).1 (paper_aux_bracketP_of_H2 hΨ) hsym

end Energy

end DFT.Continuum.Torus.TimeDependent.Density
