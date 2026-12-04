/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Energy
import QM.ManyBody.Torus.Position.Sobolev
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The paper's space `H¹₂` and the coefficient condition `MemH12`

The paper (arXiv:2611.22942, Definition 2.5) defines, under the normalization `H₀ ≥ 1`,
`E₂(Ψ) = ⟨Ψ, H₀ Ψ⟩ + ⟨|𝒫|²Ψ, H₀ |𝒫|²Ψ⟩`, `‖Ψ‖_{H¹₂} = E₂(Ψ)^{1/2}` and
`H¹₂ = {Ψ ∈ L²(Λ^N) : ‖Ψ‖_{H¹₂} < ∞} = D(H₀^{1/2} (1 + |𝒫|)²)`, adding that this norm is
equivalent to `‖(1 + |𝒫|²) ·‖_{H¹}`. The formalization uses that equivalent norm as its definition
(`MemH12`, `normH12Sq`: `∑ (1 + |P|⁴)(1 + |p⃗|²) |Ψ̂(p⃗)|²`) and drops `H₀ ≥ 1` (decision D15;
for `N = 1` no shift of `V_ee` achieves it).

**Primary match: the boxed domain form** (approved by the user, step 19). `memH12_iff_domain`
states `MemH12 Ψ ↔ (1 + |𝒫|)²Ψ ∈ H¹`, the paper's `D(H₀^{1/2}(1 + |𝒫|)²)` with the form domain
`D((H₀ + K)^{1/2}) = H¹`; this identification of the form domain is part (a) of
`memH12_iff_paper` (`⟨Φ, (H₀ + K) Φ⟩ ≍ ‖Φ‖²_{H¹}` on `H¹`). The other statements are equivalent
forms: `memH12_iff_memHsN_one` (`Ψ` and `|𝒫|²Ψ` in the form domain `H¹`) and the energy form
`memH12_iff_paper` (b)–(d).

**Without `H₀ ≥ 1`.** The paper obtains `H₀ ≥ 1` "without loss of generality" by shifting by a
constant. Here the constant is added to `H₀` directly: for a constant `K`,
`Q_K(Φ) = ⟨Φ, (H₀ + K) Φ⟩ = ∑ (|p⃗|² + K) |Φ̂|² + Re ⟨Φ, V_ee Φ⟩` (`rgQf`, on the form domain
`H¹`), and `E_{2,K}(Φ) = Q_K(Φ) + Q_K(|𝒫|²Φ)` (`energyTwo`) is the paper's `E₂` for the
Hamiltonian `H₀ + K` (for `N ≥ 2` this is the paper's shift of `V_ee` by `2K / (N(N-1))`). For
`K ≥ K₀` the paper's normalization holds (`Q_K(Φ) ≥ ‖Φ‖²` on `H¹`, `memH12_iff_paper` (a)).

**The energy form.** To read "`E₂(Ψ) < ∞`" for an arbitrary `Ψ ∈ L²` without presupposing the form
domain, the energy is evaluated on the Fourier truncations `Π_M Ψ` (`truncN`, keep `|p⃗|² ≤ M`:
trigonometric polynomials, on which every term is a finite sum), and `E₂(Ψ) < ∞` is taken to mean
`sup_M E_{2,K}(Π_M Ψ) < ∞`. Since `Q_K ≍ ‖·‖²_{H¹}` (part (a)) and `Π_M` commutes with `|𝒫|²`,
this supremum is finite exactly when `Ψ` and `|𝒫|²Ψ` lie in the form domain `H¹`, i.e. it agrees
with the closed-form convention `E₂(Ψ) = +∞` off the form domain; for `Ψ ∈ H¹₂` the truncated
energies converge to `E_{2,K}(Ψ)` (part (c)).

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main definitions and results

* `pSqAct`: `|𝒫|²`; `energyTwo Vee K`: `E₂` for `H₀ + K`; `truncN M`: Fourier truncation.
* `memH12_iff_domain`: the paper's boxed `D(H₀^{1/2}(1 + |𝒫|)²)` (primary match).
* `memH12_iff_paper`: for `K ≥ K₀`, (a) `H₀ + K ≥ 1` and `Q_K ≍ ‖·‖²_{H¹}` on the form domain `H¹`;
  (b) `MemH12 Ψ ↔ sup_M E_{2,K}(Π_M Ψ) < ∞`;
  (c) `E_{2,K}(Π_M Ψ) → E_{2,K}(Ψ)` on `H¹₂`; (d) `E_{2,K} ≍ normH12Sq` on `H¹₂`.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Topology

variable {N D : ℕ}

/-- `|𝒫|²Ψ`, the square of the total momentum `𝒫 = ∑ⱼ -i∇_{x_j}`: multiplication of `Ψ̂(p⃗)` by
`|P|² = kSq (totalMom p⃗)`. -/
noncomputable def pSqAct (Ψ : Wf N D) : Wf N D := rgMul (fun P => kSq P) Ψ

/-- The sharp Fourier truncation `Π_M Ψ`: keep the coefficients with `|p⃗|² ≤ M`. -/
noncomputable def truncN (M : ℕ) (Ψ : Wf N D) : Wf N D := fun pv =>
  if kSqN pv ≤ M then Ψ pv else 0

/-- `Π_M Ψ` is a trigonometric polynomial. -/
theorem finite_support_truncN (M : ℕ) (Ψ : Wf N D) : (Function.support (truncN M Ψ)).Finite := by
  have hsub : Function.support (truncN M Ψ) ⊆
      Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin D => Set.Icc (-(M : ℤ)) M := by
    intro pv hpv
    have hle : kSqN pv ≤ M := by
      by_contra h
      exact hpv (by simp [truncN, h])
    intro j _ a _
    have h1 : ((pv j a : ℤ) : ℝ) ^ 2 ≤ kSqN pv :=
      (sq_le_kSq (pv j) a).trans (Finset.single_le_sum (f := fun i => kSq (pv i))
        (fun i _ => kSq_nonneg _) (Finset.mem_univ j))
    have h2 : ((pv j a : ℤ) : ℝ) ^ 2 ≤ M := h1.trans hle
    have h3 : (pv j a) ^ 2 ≤ (M : ℤ) := by exact_mod_cast h2
    have h4 : |pv j a| ≤ (pv j a) ^ 2 := by
      rcases eq_or_ne (pv j a) 0 with h0 | h0
      · simp [h0]
      · rw [sq, ← abs_mul_abs_self]
        exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h0)
    exact abs_le.mp (h4.trans h3)
  exact (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub

/-- Equivalent form of `H¹₂`: `Ψ ∈ H¹` and `|𝒫|²Ψ ∈ H¹` (both in the form domain `H¹` of
`H₀`). -/
theorem memH12_iff_memHsN_one (Ψ : Wf N D) : MemH12 Ψ ↔ MemHsN 1 Ψ ∧ MemHsN 1 (pSqAct Ψ) := by
  exact memH12_iff_memHsN_one_pSqN Ψ

/-- **The paper's boxed definition of `H¹₂`** (primary match, approved by the user):
`Ψ ∈ H¹₂` iff `(1 + |𝒫|)²Ψ ∈ H¹`, i.e. `Ψ ∈ D(H₀^{1/2}(1 + |𝒫|)²)` with the form domain
`D((H₀ + K)^{1/2}) = H¹` (`memH12_iff_paper` (a)). -/
theorem memH12_iff_domain (Ψ : Wf N D) :
    MemH12 Ψ ↔ MemHsN 1 (rgMul (fun P => (1 + √(kSq P)) ^ 2) Ψ) := by
  have h0 : ∀ pv : Fin N → Mom D, 0 ≤ kSqN pv := fun pv =>
    Finset.sum_nonneg fun j _ => kSq_nonneg (pv j)
  have hnorm : ∀ pv : Fin N → Mom D, ‖rgMul (fun P => (1 + √(kSq P)) ^ 2) Ψ pv‖ ^ 2 =
      (1 + √(kSq (totalMom pv))) ^ 4 * ‖Ψ pv‖ ^ 2 := fun pv => by
    simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hs : ∀ pv : Fin N → Mom D, √(kSq (totalMom pv)) ^ 4 = kSq (totalMom pv) ^ 2 := fun pv => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (kSq_nonneg _)]
  have hup : ∀ pv : Fin N → Mom D,
      (1 + √(kSq (totalMom pv))) ^ 4 ≤ 8 * (1 + kSq (totalMom pv) ^ 2) := by
    intro pv
    have := Real.sqrt_nonneg (kSq (totalMom pv))
    rw [← hs pv]
    nlinarith [sq_nonneg (√(kSq (totalMom pv)) - 1), sq_nonneg (√(kSq (totalMom pv)) + 1),
      mul_nonneg this this, sq_nonneg (√(kSq (totalMom pv)) ^ 2 - 1)]
  have hlo : ∀ pv : Fin N → Mom D, 1 + kSq (totalMom pv) ^ 2 ≤ (1 + √(kSq (totalMom pv))) ^ 4 := by
    intro pv
    have := Real.sqrt_nonneg (kSq (totalMom pv))
    rw [← hs pv]
    nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]
  unfold MemH12 MemHsN
  simp only [hnorm, pow_one]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun pv => by have := h0 pv; positivity)
      (fun pv => ?_) (h.mul_left 8)
    have := h0 pv
    calc (1 + kSqN pv) * ((1 + √(kSq (totalMom pv))) ^ 4 * ‖Ψ pv‖ ^ 2)
        ≤ (1 + kSqN pv) * ((8 * (1 + kSq (totalMom pv) ^ 2)) * ‖Ψ pv‖ ^ 2) := by
          gcongr
          exact hup pv
      _ = 8 * ((1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2) := by ring
  · intro h
    refine Summable.of_nonneg_of_le (fun pv => by have := h0 pv; positivity)
      (fun pv => ?_) h
    have := h0 pv
    calc (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2
        ≤ (1 + √(kSq (totalMom pv))) ^ 4 * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2 := by
          gcongr
          exact hlo pv
      _ = (1 + kSqN pv) * ((1 + √(kSq (totalMom pv))) ^ 4 * ‖Ψ pv‖ ^ 2) := by ring

/-! ## Truncations -/

/-- Finitely supported coefficient functions lie in every `H^s`. -/
theorem memHsN_of_finite_support {Φ : Wf N D} (h : (Function.support Φ).Finite) (s : ℕ) :
    MemHsN s Φ := by
  classical
  refine summable_of_ne_finset_zero (s := h.toFinset) fun pv hpv => ?_
  have : Φ pv = 0 := by simpa using hpv
  simp [this]

/-- `Π_M` commutes with `|𝒫|²`. -/
theorem pSqAct_truncN (M : ℕ) (Ψ : Wf N D) : pSqAct (truncN M Ψ) = truncN M (pSqAct Ψ) := by
  funext pv
  simp only [pSqAct, rgMul, truncN]
  split_ifs <;> simp

/-- `‖Π_M Φ‖_{H^s} ≤ ‖Φ‖_{H^s}`. -/
theorem normHsSqN_truncN_le {s : ℕ} {Φ : Wf N D} (hΦ : MemHsN s Φ) (M : ℕ) :
    normHsSqN s (truncN M Φ) ≤ normHsSqN s Φ := by
  have hw : ∀ pv : Fin N → Mom D, 0 ≤ 1 + kSqN pv ^ s := fun pv => by
    have := kSqN_nonneg pv; positivity
  refine (memHsN_of_finite_support (finite_support_truncN M Φ) s).tsum_le_tsum (fun pv => ?_) hΦ
  simp only [truncN]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (hw pv) (sq_nonneg _)

/-- For each label, `Π_M` eventually does nothing. -/
theorem eventually_truncN_eq (Φ : Wf N D) (pv : Fin N → Mom D) :
    ∀ᶠ M : ℕ in atTop, truncN M Φ pv = Φ pv := by
  filter_upwards [eventually_ge_atTop ⌈kSqN pv⌉₊] with M hM
  have : kSqN pv ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
  simp [truncN, this]

/-- `Π_M Φ → Φ` in `H^s`. -/
theorem tendsto_normHsSqN_truncN_sub {s : ℕ} {Φ : Wf N D} (hΦ : MemHsN s Φ) :
    Tendsto (fun M : ℕ => normHsSqN s (truncN M Φ - Φ)) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun M pv => (1 + kSqN pv ^ s) * ‖(truncN M Φ - Φ) pv‖ ^ 2)
    (g := fun _ => (0 : ℝ)) hΦ (fun pv => ?_) (Eventually.of_forall fun M pv => ?_)
  · simpa [normHsSqN] using h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_truncN_eq Φ pv] with M hM
    simp [hM]
  · have hw : 0 ≤ 1 + kSqN pv ^ s := by have := kSqN_nonneg pv; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hw
    simp only [truncN, Pi.sub_apply]
    split_ifs
    · simp
    · simp

/-- `‖Φ‖²_{L²} ≤ ‖Φ‖²_{H¹}`. -/
theorem normL2SqN_le_normHsSqN_one {Φ : Wf N D} (hΦ : MemHsN 1 Φ) :
    normL2SqN Φ ≤ normHsSqN 1 Φ :=
  (memL2N_of_memHsN hΦ).tsum_le_tsum (fun pv => le_mul_of_one_le_left (sq_nonneg _)
    (by have := kSqN_nonneg pv; simp only [pow_one]; linarith)) hΦ

/-- `normH12Sq = ‖Ψ‖²_{H¹} + ‖|𝒫|²Ψ‖²_{H¹}`. -/
theorem normH12Sq_eq {Ψ : Wf N D} (h : MemH12 Ψ) :
    normH12Sq Ψ = normHsSqN 1 Ψ + normHsSqN 1 (pSqAct Ψ) := by
  obtain ⟨h1, h2⟩ := (memH12_iff_memHsN_one Ψ).1 h
  rw [normH12Sq, normHsSqN, normHsSqN, ← h1.tsum_add h2]
  refine tsum_congr fun pv => ?_
  simp only [pSqAct, rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    pow_one]
  ring

variable [NeZero N]

/-- The paper's energy `E₂` for the Hamiltonian `H₀ + K`:
`E_{2,K}(Φ) = ⟨Φ, (H₀ + K) Φ⟩ + ⟨|𝒫|²Φ, (H₀ + K) |𝒫|²Φ⟩`, the forms taken as `rgQf` (real parts;
the forms are real on `H¹`). -/
noncomputable def energyTwo (Vee : Fn D) (K : ℝ) (Φ : Wf N D) : ℝ :=
  rgQf Vee K Φ + rgQf Vee K (pSqAct Φ)

/-- Shifting the constant: `Q_K(Φ) = Q_{K'}(Φ) + (K - K') ‖Φ‖²`. -/
theorem rgQf_shift {Vee : Fn D} {Φ : Wf N D} (hΦ : MemHsN 1 Φ) (K K' : ℝ) :
    rgQf Vee K Φ = rgQf Vee K' Φ + (K - K') * normL2SqN Φ := by
  have hΦ2 := memL2N_of_memHsN hΦ
  have hks : Summable fun p => (kSqN p + K') * ‖Φ p‖ ^ 2 := by
    refine Summable.of_norm_bounded ((hΦ.mul_left (1 + |K'|))) fun p => ?_
    have h0 := kSqN_nonneg p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖Φ p‖), pow_one, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg K', le_abs_self K', neg_abs_le K']
  rw [rgQf, rgQf, show (fun p => (kSqN p + K) * ‖Φ p‖ ^ 2) =
    fun p => (kSqN p + K') * ‖Φ p‖ ^ 2 + (K - K') * ‖Φ p‖ ^ 2 from funext fun p => by ring,
    hks.tsum_add (hΦ2.mul_left _), tsum_mul_left]
  rw [normL2SqN]
  ring

/-- **Continuity of the form along truncations**: `Q_K(Π_M Φ) → Q_K(Φ)` for `Φ ∈ H¹`. -/
theorem tendsto_rgQf_truncN {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) {Φ : Wf N D}
    (hΦ : MemHsN 1 Φ) :
    Tendsto (fun M : ℕ => rgQf Vee K (truncN M Φ)) atTop (𝓝 (rgQf Vee K Φ)) := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hΦ2 := memL2N_of_memHsN hΦ
  have hT : ∀ M, MemHsN 1 (truncN M Φ) := fun M =>
    memHsN_of_finite_support (finite_support_truncN M Φ) 1
  -- kinetic part, by dominated convergence
  have hA : Tendsto (fun M : ℕ => ∑' p, (kSqN p + K) * ‖truncN M Φ p‖ ^ 2) atTop
      (𝓝 (∑' p, (kSqN p + K) * ‖Φ p‖ ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun p => (1 + |K|) *
      ((1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2)) (hΦ.mul_left _) (fun p => ?_)
      (Eventually.of_forall fun M p => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_truncN_eq Φ p] with M hM
      rw [hM]
    · have h0 := kSqN_nonneg p
      have hle : ‖truncN M Φ p‖ ≤ ‖Φ p‖ := by
        simp only [truncN]
        split_ifs <;> simp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖truncN M Φ p‖), pow_one,
        ← mul_assoc]
      refine mul_le_mul (?_ : |kSqN p + K| ≤ (1 + |K|) * (1 + kSqN p))
        (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _) (by positivity)
      rw [abs_le]
      constructor <;> nlinarith [abs_nonneg K, le_abs_self K, neg_abs_le K]
  -- interaction part
  set δ : ℕ → Wf N D := fun M => truncN M Φ - Φ with hδdef
  have hδ1 : ∀ M, MemHsN 1 (δ M) := fun M => ne_memHsN_sub (hT M) hΦ
  have hR : ∀ M, |(innerN (truncN M Φ) (veeAct Vee (truncN M Φ))).re -
      (innerN Φ (veeAct Vee Φ)).re| ≤
      √(normHsSqN 1 (δ M)) * √(Cv * normHsSqN 1 Φ) +
        √(normL2SqN Φ) * √(Cv * normHsSqN 1 (δ M)) := by
    intro M
    have hTM := hT M
    have hTM2 := memL2N_of_memHsN hTM
    have hδ2 := memL2N_of_memHsN (hδ1 M)
    obtain ⟨hvT, hvTle⟩ := hv _ hTM
    obtain ⟨hvΦ, -⟩ := hv _ hΦ
    obtain ⟨hvδ, hvδle⟩ := hv _ (hδ1 M)
    have e1 : innerN (δ M) (veeAct Vee (truncN M Φ)) =
        innerN (truncN M Φ) (veeAct Vee (truncN M Φ)) - innerN Φ (veeAct Vee (truncN M Φ)) :=
      ne_inner_sub_left (ne_summable_inner hTM2 hvT) (ne_summable_inner hΦ2 hvT)
    have e2 : innerN Φ (veeAct Vee (δ M)) =
        innerN Φ (veeAct Vee (truncN M Φ)) - innerN Φ (veeAct Vee Φ) := by
      rw [hδdef, veeAct_sub hVee.summable_sq hTM2 hΦ2]
      exact ne_inner_sub_right (ne_summable_inner hΦ2 hvT) (ne_summable_inner hΦ2 hvΦ)
    have hsum : (innerN (truncN M Φ) (veeAct Vee (truncN M Φ))).re -
        (innerN Φ (veeAct Vee Φ)).re =
        (innerN (δ M) (veeAct Vee (truncN M Φ))).re + (innerN Φ (veeAct Vee (δ M))).re := by
      rw [e1, e2, Complex.sub_re, Complex.sub_re]
      ring
    rw [hsum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ne_abs_re_inner_le hδ2 hvT).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
      · exact Real.sqrt_le_sqrt (normL2SqN_le_normHsSqN_one (hδ1 M))
      · exact Real.sqrt_le_sqrt (hvTle.trans (mul_le_mul_of_nonneg_left
          (normHsSqN_truncN_le hΦ M) hCv))
    · exact (ne_abs_re_inner_le hΦ2 hvδ).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hvδle) (Real.sqrt_nonneg _))
  have hδlim : Tendsto (fun M => normHsSqN 1 (δ M)) atTop (𝓝 0) :=
    tendsto_normHsSqN_truncN_sub hΦ
  have hbound : Tendsto (fun M => √(normHsSqN 1 (δ M)) * √(Cv * normHsSqN 1 Φ) +
      √(normL2SqN Φ) * √(Cv * normHsSqN 1 (δ M))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M => √(normHsSqN 1 (δ M))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hδlim
      rw [Real.sqrt_zero] at this
      exact this
    have h2 : Tendsto (fun M => √(Cv * normHsSqN 1 (δ M))) atTop (𝓝 0) := by
      have h3 := hδlim.const_mul Cv
      rw [mul_zero] at h3
      have := (Real.continuous_sqrt.tendsto 0).comp h3
      rw [Real.sqrt_zero] at this
      exact this
    simpa using (h1.mul_const _).add (h2.const_mul _)
  have hRlim : Tendsto (fun M : ℕ => (innerN (truncN M Φ) (veeAct Vee (truncN M Φ))).re)
      atTop (𝓝 (innerN Φ (veeAct Vee Φ)).re) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun M => norm_nonneg _) (fun M => by
      rw [Real.norm_eq_abs]; exact hR M) hbound
  exact hA.add hRlim

/-- **The paper's `H¹₂`** (Definition 2.5), without `H₀ ≥ 1`: there is `K₀ ≥ 0` such that for every
`K ≥ K₀`
* (a) `H₀ + K ≥ 1` on its form domain, `‖Φ‖² ≤ ⟨Φ, (H₀ + K) Φ⟩` for `Φ ∈ H¹`, and the form
  domain is `H¹`: there are `c, C > 0` with `c ‖Φ‖²_{H¹} ≤ ⟨Φ, (H₀ + K) Φ⟩ ≤ C ‖Φ‖²_{H¹}`;
* (b) for `Ψ ∈ L²`: `MemH12 Ψ` iff `E_{2,K}(Ψ) < ∞`, read as `sup_M E_{2,K}(Π_M Ψ) < ∞`;
* (c) for `Ψ ∈ H¹₂`: `E_{2,K}(Π_M Ψ) → E_{2,K}(Ψ)`;
* (d) `‖Ψ‖²_{H¹₂} = E_{2,K}(Ψ)` is equivalent to `normH12Sq Ψ` on `H¹₂`. -/
theorem memH12_iff_paper {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ K₀ ≥ (0 : ℝ), ∀ K ≥ K₀,
      (∀ Φ : Wf N D, MemHsN 1 Φ → normL2SqN Φ ≤ rgQf Vee K Φ) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Φ : Wf N D, MemHsN 1 Φ →
        c * normHsSqN 1 Φ ≤ rgQf Vee K Φ ∧ rgQf Vee K Φ ≤ C * normHsSqN 1 Φ) ∧
      (∀ Ψ : Wf N D, MemL2N Ψ →
        (MemH12 Ψ ↔ BddAbove (Set.range fun M : ℕ => energyTwo Vee K (truncN M Ψ)))) ∧
      (∀ Ψ : Wf N D, MemH12 Ψ →
        Tendsto (fun M : ℕ => energyTwo Vee K (truncN M Ψ)) atTop (𝓝 (energyTwo Vee K Ψ))) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Ψ : Wf N D, MemH12 Ψ →
        c * normH12Sq Ψ ≤ energyTwo Vee K Ψ ∧ energyTwo Vee K Ψ ≤ C * normH12Sq Ψ := by
  obtain ⟨K₀, hK₀, hb⟩ := rg_Qf_bounds (N := N) hVee
  refine ⟨K₀ + 1, by linarith, fun K hK => ?_⟩
  have hKK₀ : K₀ ≤ K := by linarith
  set C : ℝ := 2 + K + K₀ with hC
  have hCpos : 0 < C := by rw [hC]; linarith
  have hQ : ∀ Φ : Wf N D, MemHsN 1 Φ →
      normHsSqN 1 Φ / 2 ≤ rgQf Vee K Φ ∧ rgQf Vee K Φ ≤ C * normHsSqN 1 Φ :=
    hb K hKK₀
  -- (a)
  have ha1 : ∀ Φ : Wf N D, MemHsN 1 Φ → normL2SqN Φ ≤ rgQf Vee K Φ := by
    intro Φ hΦ
    rw [rgQf_shift hΦ K K₀]
    have h1 := (hb K₀ le_rfl Φ hΦ).1
    have h2 := ne_normHsSqN_nonneg 1 Φ
    have h3 := ne_normL2SqN_nonneg Φ
    nlinarith
  have ha2 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Φ : Wf N D, MemHsN 1 Φ →
      c * normHsSqN 1 Φ ≤ rgQf Vee K Φ ∧ rgQf Vee K Φ ≤ C * normHsSqN 1 Φ :=
    ⟨1 / 2, C, by norm_num, hCpos, fun Φ hΦ => ⟨by linarith [(hQ Φ hΦ).1], (hQ Φ hΦ).2⟩⟩
  -- energies of truncations
  have hTE : ∀ (Ψ : Wf N D) (M : ℕ),
      (normHsSqN 1 (truncN M Ψ) + normHsSqN 1 (pSqAct (truncN M Ψ))) / 2 ≤
        energyTwo Vee K (truncN M Ψ) ∧
      energyTwo Vee K (truncN M Ψ) ≤
        C * (normHsSqN 1 (truncN M Ψ) + normHsSqN 1 (pSqAct (truncN M Ψ))) := by
    intro Ψ M
    have h1 := memHsN_of_finite_support (finite_support_truncN M Ψ) 1
    have h2 : MemHsN 1 (pSqAct (truncN M Ψ)) := by
      rw [pSqAct_truncN]
      exact memHsN_of_finite_support (finite_support_truncN M _) 1
    have q1 := hQ _ h1
    have q2 := hQ _ h2
    constructor <;> rw [energyTwo] <;> nlinarith [q1.1, q1.2, q2.1, q2.2]
  refine ⟨ha1, ha2, fun Ψ hΨ2 => ?_, fun Ψ hΨ => ?_, ?_⟩
  -- (b)
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := (memH12_iff_memHsN_one Ψ).1 h
      refine ⟨C * (normHsSqN 1 Ψ + normHsSqN 1 (pSqAct Ψ)), ?_⟩
      rintro _ ⟨M, rfl⟩
      refine (hTE Ψ M).2.trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
      rw [pSqAct_truncN]
      exact add_le_add (normHsSqN_truncN_le h1 M) (normHsSqN_truncN_le h2 M)
    · rintro ⟨B, hB⟩
      have hW : ∀ M : ℕ, normHsSqN 1 (truncN M Ψ) + normHsSqN 1 (truncN M (pSqAct Ψ)) ≤
          2 * B := by
        intro M
        have := (hTE Ψ M).1.trans (hB ⟨M, rfl⟩)
        rw [pSqAct_truncN] at this
        linarith
      have hsum : ∀ Φ : Wf N D, (∀ M : ℕ, normHsSqN 1 (truncN M Φ) ≤ 2 * B) → MemHsN 1 Φ := by
        intro Φ hΦB
        refine summable_of_sum_le (fun pv => mul_nonneg (by have := kSqN_nonneg pv; positivity)
          (sq_nonneg _)) (c := 2 * B) fun t => ?_
        obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ pv ∈ t, kSqN pv ≤ M := by
          refine ⟨⌈∑ pv ∈ t, kSqN pv⌉₊, fun pv hpv => ?_⟩
          exact (Finset.single_le_sum (fun q _ => kSqN_nonneg q) hpv).trans (Nat.le_ceil _)
        have hT1 := memHsN_of_finite_support (finite_support_truncN M Φ) 1
        calc ∑ pv ∈ t, (1 + kSqN pv ^ 1) * ‖Φ pv‖ ^ 2
            = ∑ pv ∈ t, (1 + kSqN pv ^ 1) * ‖truncN M Φ pv‖ ^ 2 := by
              refine Finset.sum_congr rfl fun pv hpv => ?_
              simp [truncN, hM pv hpv]
          _ ≤ normHsSqN 1 (truncN M Φ) := hT1.sum_le_tsum t fun pv _ =>
              mul_nonneg (by have := kSqN_nonneg pv; positivity) (sq_nonneg _)
          _ ≤ 2 * B := hΦB M
      have h1 : MemHsN 1 Ψ := hsum Ψ fun M => by
        have := hW M
        have := ne_normHsSqN_nonneg 1 (truncN M (pSqAct Ψ))
        linarith
      have h2 : MemHsN 1 (pSqAct Ψ) := hsum _ fun M => by
        have := hW M
        have := ne_normHsSqN_nonneg 1 (truncN M Ψ)
        linarith
      exact (memH12_iff_memHsN_one Ψ).2 ⟨h1, h2⟩
  -- (c)
  · obtain ⟨h1, h2⟩ := (memH12_iff_memHsN_one Ψ).1 hΨ
    have hc1 := tendsto_rgQf_truncN hVee K h1
    have hc2 := tendsto_rgQf_truncN hVee K h2
    simp only [energyTwo, pSqAct_truncN]
    exact hc1.add hc2
  -- (d)
  · refine ⟨1 / 2, C, by norm_num, hCpos, fun Ψ hΨ => ?_⟩
    obtain ⟨h1, h2⟩ := (memH12_iff_memHsN_one Ψ).1 hΨ
    have q1 := hQ _ h1
    have q2 := hQ _ h2
    rw [normH12Sq_eq hΨ, energyTwo]
    constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]

/-- A coercive shifted form controls the mixed Sobolev norm and the unshifted energy. -/
theorem energyTwo_compare {Vee : Fn D} {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ a : Wf N D, MemHsN 1 a → normHsSqN 1 a / 2 ≤ rgQf Vee K a)
    {a : Wf N D} (ha : MemH12 a) :
    0 ≤ energyTwo Vee K a ∧ normH12Sq a ≤ 2 * energyTwo Vee K a ∧
      energyTwo Vee 0 a ≤ energyTwo Vee K a := by
  obtain ⟨ha1, haP⟩ := (memH12_iff_memHsN_one a).1 ha
  have h1 := hc _ ha1
  have h2 := hc _ haP
  rw [normH12Sq_eq ha, energyTwo, energyTwo]
  refine ⟨by linarith [ne_normHsSqN_nonneg 1 a, ne_normHsSqN_nonneg 1 (pSqAct a)],
    by linarith, ?_⟩
  rw [rgQf_shift (Vee := Vee) ha1 0 K, rgQf_shift (Vee := Vee) haP 0 K]
  nlinarith [mul_nonneg hK (ne_normL2SqN_nonneg a), mul_nonneg hK (ne_normL2SqN_nonneg (pSqAct a))]

end DFT.Continuum.Torus.TimeDependent.Density
