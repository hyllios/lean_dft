/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The continuity equation `∂ₜρ_Ψ = -∇·j_Ψ`

For a solution `Ψ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` of `i∂ₜΨ = H_W Ψ` with `W(t)` real in `L²`, the
density coefficient `ρ̂(t)(m) = N ⟨Ψ(t), S Ψ(t)⟩` (with the shift `(SΦ)(p⃗) = Φ(p⃗ + m e₁)`) is
differentiable with derivative `-∇·j_Ψ(m)`.

The proof has three steps.
1. *Product rule.* `ρ̂(m) = N ⟨Ψ, SΨ⟩` is a bounded sesquilinear expression in `Ψ ∈ L²`, so
   `∂ₜρ̂ = N (⟨Ψ', SΨ⟩ + ⟨Ψ, SΨ'⟩)`; the difference quotient is controlled by Cauchy–Schwarz.
2. *Multiplication operators cancel.* For `(MΨ)(p⃗) = ∑_q V̂(q) Ψ̂(p⃗ - L q)` with `V` real
   (`V̂(-q) = conj V̂(q)`) and `L` additive, `⟨MΨ, SΨ⟩ = ⟨Ψ, S MΨ⟩`. This is a rearrangement of an
   absolutely convergent double series: with `ω = ⟨(p⃗ - L q)_j⟩⁴`,
   `|V̂(q)| |Ψ̂(p⃗ - L q)| |Ψ̂(p⃗ + s)| ≤ ω |V̂(q)|² |Ψ̂(p⃗ - L q)|² + ω⁻¹ |Ψ̂(p⃗ + s)|²`, and both
   terms are summable over `(p⃗, q)`: the first since `Ψ ∈ H²`, `V̂ ∈ ℓ²`; the second since
   `∑_q ⟨q⟩⁻⁴ < ∞` for `D ≤ 3`. This covers `∑ⱼ W(x_j)` (`L q = q e_j`) and
   `∑_{j<k} V_ee(x_j - x_k)` (`L q = q e_j - q e_k`).
3. *Kinetic commutator.* `|p⃗ + m e₁|² - |p⃗|² = |p₁ + m|² - |p₁|²`, which gives exactly `-∇·j_Ψ`.

## Main results

* `hasDerivWithinAt_pairS`: the product rule for `⟨Ψ(t), S Ψ(t)⟩`.
* `shiftSymm_conv`: multiplication by a real `L²` function commutes with the shift in the pairing.
* `neg_divCurrent_eq_pairS`: `-∇·j_Ψ = N (⟨Ψ', SΨ⟩ + ⟨Ψ, SΨ'⟩)` when `iΨ' = H_W Ψ`.
* `continuity_equation`: the continuity equation (2.3), coefficientwise.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## The shifted `ℓ²` pairing -/

/-- `⟨a, S_s b⟩ = ∑_{p⃗} conj â(p⃗) b̂(p⃗ + s)`, the `ℓ²` pairing against a shifted function. -/
noncomputable def pairS (s : Fin N → Mom D) (a b : Wf N D) : ℂ := ∑' p, conj (a p) * b (p + s)

theorem MemL2N.shift {b : Wf N D} (hb : MemL2N b) (s : Fin N → Mom D) :
    Summable fun p => ‖b (p + s)‖ ^ 2 :=
  (Equiv.addRight s).summable_iff.mpr hb

theorem tsum_norm_sq_shift (b : Wf N D) (s : Fin N → Mom D) :
    ∑' p, ‖b (p + s)‖ ^ 2 = normL2SqN b :=
  (Equiv.addRight s).tsum_eq (fun p => ‖b p‖ ^ 2)

theorem MemL2N.sub {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) : MemL2N (a - b) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => norm_sub_sq_le (a p) (b p))
    ((ha.mul_left 2).add (hb.mul_left 2))

theorem MemL2N.add {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) : MemL2N (a + b) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => norm_add_sq_le (a p) (b p))
    ((ha.mul_left 2).add (hb.mul_left 2))

theorem MemL2N.smul {a : Wf N D} (r : ℝ) (ha : MemL2N a) : MemL2N (r • a) :=
  (ha.mul_left (r ^ 2)).congr fun p => by
    simp [mul_pow]

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²` in `L²(Λ^N)`. -/
theorem normL2SqN_add_le {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) :
    normL2SqN (a + b) ≤ 2 * normL2SqN a + 2 * normL2SqN b := by
  unfold normL2SqN
  rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  exact Summable.tsum_le_tsum (fun p => norm_add_sq_le (a p) (b p)) (ha.add hb)
    ((ha.mul_left 2).add (hb.mul_left 2))

theorem summable_norm_mul_shift {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b)
    (s : Fin N → Mom D) : Summable fun p => ‖a p‖ * ‖b (p + s)‖ :=
  (ForMathlib.summable_mul_and_tsum_mul_sq_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ha (hb.shift s)).1

theorem summable_pairS {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) (s : Fin N → Mom D) :
    Summable fun p => conj (a p) * b (p + s) :=
  Summable.of_norm ((summable_norm_mul_shift ha hb s).congr fun p => by simp)

/-- Cauchy–Schwarz for the shifted pairing: `|⟨a, S_s b⟩| ≤ ‖a‖ ‖b‖`. -/
theorem norm_pairS_le {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) (s : Fin N → Mom D) :
    ‖pairS s a b‖ ≤ √(normL2SqN a) * √(normL2SqN b) := by
  obtain ⟨-, hle⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le (f := fun p => ‖a p‖)
    (g := fun p => ‖b (p + s)‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ha (hb.shift s)
  rw [tsum_norm_sq_shift] at hle
  change _ ≤ normL2SqN a * normL2SqN b at hle
  have h1 : ‖pairS s a b‖ ≤ ∑' p, ‖a p‖ * ‖b (p + s)‖ := by
    refine (norm_tsum_le_tsum_norm ((summable_norm_mul_shift ha hb s).congr fun p => by
      simp)).trans (le_of_eq ?_)
    congr 1; funext p; simp
  rw [← Real.sqrt_mul (show 0 ≤ normL2SqN a from tsum_nonneg fun _ => sq_nonneg _)]
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt hle))

/-! ## The product rule -/

/-- The algebra of the difference quotient: with `d = h⁻¹(b - a)` and `e = d - a'`,
`h⁻¹(⟨b, Sb⟩ - ⟨a, Sa⟩) - (⟨a', Sa⟩ + ⟨a, Sa'⟩) = ⟨e, Sa⟩ + ⟨a, Se⟩ + h ⟨d, Sd⟩`. -/
theorem pairS_slope_eq (s : Fin N → Mom D) {a b a' d e : Wf N D} (ha : MemL2N a)
    (hb : MemL2N b) (ha' : MemL2N a') {h : ℝ} (hh : h ≠ 0) (hd : d = h⁻¹ • (b - a))
    (he : e = d - a') :
    h⁻¹ • (pairS s b b - pairS s a a) - (pairS s a' a + pairS s a a')
      = pairS s e a + pairS s a e + h * pairS s d d := by
  have hdm : MemL2N d := hd ▸ (hb.sub ha).smul _
  have hem : MemL2N e := he ▸ hdm.sub ha'
  have H1 := (((summable_pairS hb hb s).hasSum.sub (summable_pairS ha ha s).hasSum).const_smul
    h⁻¹).sub ((summable_pairS ha' ha s).hasSum.add (summable_pairS ha ha' s).hasSum)
  have H2 := ((summable_pairS hem ha s).hasSum.add (summable_pairS ha hem s).hasSum).add
    ((summable_pairS hdm hdm s).hasSum.mul_left (h : ℂ))
  refine H1.unique (H2.congr_fun fun p => ?_)
  subst hd he
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, map_sub, map_mul,
    Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp
  ring

/-- **Product rule** for `t ↦ ⟨Ψ(t), S_s Ψ(t)⟩` when `Ψ` is differentiable in `L²` at `t`. -/
theorem hasDerivWithinAt_pairS (s : Fin N → Mom D) {Ψ : ℝ → Wf N D} {Ψ' : Wf N D}
    {S : Set ℝ} {t : ℝ} (hΨ : ∀ u ∈ S, MemL2N (Ψ u)) (ht : t ∈ S) (hΨ' : MemL2N Ψ')
    (hd : Tendsto (fun u => normL2SqN ((u - t)⁻¹ • (Ψ u - Ψ t) - Ψ')) (𝓝[S \ {t}] t) (𝓝 0)) :
    HasDerivWithinAt (fun u => pairS s (Ψ u) (Ψ u)) (pairS s Ψ' (Ψ t) + pairS s (Ψ t) Ψ') S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  set Ne : ℝ → ℝ := fun u => normL2SqN ((u - t)⁻¹ • (Ψ u - Ψ t) - Ψ') with hNe
  have hbound : ∀ᶠ u in 𝓝[S \ {t}] t,
      ‖slope (fun u => pairS s (Ψ u) (Ψ u)) t u - (pairS s Ψ' (Ψ t) + pairS s (Ψ t) Ψ')‖
        ≤ 2 * (√(Ne u) * √(normL2SqN (Ψ t))) + |u - t| * (2 * normL2SqN Ψ' + 2 * Ne u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hh : u - t ≠ 0 := sub_ne_zero.mpr hu.2
    have hat := hΨ t ht
    have hau := hΨ u hu.1
    set d := (u - t)⁻¹ • (Ψ u - Ψ t) with hd_def
    set e := d - Ψ' with he_def
    have hdm : MemL2N d := (hau.sub hat).smul _
    have hem : MemL2N e := hdm.sub hΨ'
    rw [slope_def_module, pairS_slope_eq s hat hau hΨ' hh rfl rfl]
    have hNd : normL2SqN d ≤ 2 * normL2SqN Ψ' + 2 * Ne u := by
      have hde : d = Ψ' + e := by rw [he_def]; abel
      rw [hde]
      have := normL2SqN_add_le hΨ' hem
      exact this
    have h1 := norm_pairS_le hem hat s
    have h2 := norm_pairS_le hat hem s
    have h3 := norm_pairS_le hdm hdm s
    have hsq : √(normL2SqN d) * √(normL2SqN d) = normL2SqN d :=
      Real.mul_self_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    calc ‖pairS s e (Ψ t) + pairS s (Ψ t) e + ((u - t : ℝ) : ℂ) * pairS s d d‖
        ≤ ‖pairS s e (Ψ t)‖ + ‖pairS s (Ψ t) e‖ + |u - t| * ‖pairS s d d‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact norm_add_le _ _
      _ ≤ √(Ne u) * √(normL2SqN (Ψ t)) + √(normL2SqN (Ψ t)) * √(Ne u)
            + |u - t| * (2 * normL2SqN Ψ' + 2 * Ne u) := by
          gcongr
          exact h3.trans (hsq.le.trans hNd)
      _ = _ := by ring
  have h1 : Tendsto (fun u => |u - t|) (𝓝[S \ {t}] t) (𝓝 0) := by
    have : Tendsto (fun u => |u - t|) (𝓝 t) (𝓝 (|t - t|)) :=
      ((continuous_sub_right t).abs).tendsto t
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u => √(Ne u)) (𝓝[S \ {t}] t) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hd
    rw [Real.sqrt_zero] at this
    exact this
  have hlim : Tendsto (fun u => 2 * (√(Ne u) * √(normL2SqN (Ψ t)))
      + |u - t| * (2 * normL2SqN Ψ' + 2 * Ne u)) (𝓝[S \ {t}] t) (𝓝 0) := by
    simpa using ((h2.mul_const _).const_mul 2).add (h1.mul ((hd.const_mul 2).const_add _))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-! ## Multiplication operators cancel in the pairing -/

/-- `Φ` is symmetric against the shift `S_s`, relative to `Ψ`:
`∑_{p⃗} (conj Φ̂(p⃗) Ψ̂(p⃗ + s) - conj Ψ̂(p⃗) Φ̂(p⃗ + s)) = 0` (with summable terms). For `Φ = MΨ`
this is `⟨MΨ, SΨ⟩ = ⟨Ψ, SMΨ⟩`. -/
def ShiftSymm (Ψ : Wf N D) (s : Fin N → Mom D) (Φ : Wf N D) : Prop :=
  HasSum (fun p => conj (Φ p) * Ψ (p + s) - conj (Ψ p) * Φ (p + s)) 0

theorem ShiftSymm.zero (Ψ : Wf N D) (s : Fin N → Mom D) : ShiftSymm Ψ s 0 := by
  simp [ShiftSymm]

theorem ShiftSymm.add {Ψ Φ₁ Φ₂ : Wf N D} {s : Fin N → Mom D} (h₁ : ShiftSymm Ψ s Φ₁)
    (h₂ : ShiftSymm Ψ s Φ₂) : ShiftSymm Ψ s (Φ₁ + Φ₂) := by
  have := (HasSum.add h₁ h₂).congr_fun (g := fun p => conj ((Φ₁ + Φ₂) p) * Ψ (p + s)
    - conj (Ψ p) * (Φ₁ + Φ₂) (p + s)) fun p => by simp only [Pi.add_apply, map_add]; ring
  rw [add_zero] at this
  exact this

theorem ShiftSymm.sum {ι : Type*} (I : Finset ι) {Ψ : Wf N D} {s : Fin N → Mom D}
    {Φ : ι → Wf N D} (h : ∀ i ∈ I, ShiftSymm Ψ s (Φ i)) : ShiftSymm Ψ s (∑ i ∈ I, Φ i) :=
  Finset.sum_induction Φ (ShiftSymm Ψ s) (fun _ _ => ShiftSymm.add) (ShiftSymm.zero Ψ s) h

/-- The summand `conj (V̂(q) Ψ̂(p⃗ - L q)) Ψ̂(p⃗ + s)` of `⟨MΨ, S_s Ψ⟩`, as a double series. -/
noncomputable def convTriple (V : Fn D) (Ψ : Wf N D) (L : Mom D → (Fin N → Mom D))
    (s : Fin N → Mom D) (x : (Fin N → Mom D) × Mom D) : ℂ :=
  conj (V x.2 * Ψ (x.1 - L x.2)) * Ψ (x.1 + s)

/-- **Absolute convergence** of the double series for `⟨MΨ, S_s Ψ⟩`: with `ω = ⟨p_j - q⟩⁴`,
`|V̂(q)| |Ψ̂(p⃗ - L q)| |Ψ̂(p⃗ + s)| ≤ ω |V̂(q)|² |Ψ̂(p⃗ - L q)|² + ω⁻¹ |Ψ̂(p⃗ + s)|²`, and both
terms are summable over `(p⃗, q)` (the second by `∑_q ⟨q⟩⁻⁴ < ∞`, which needs `D ≤ 3`). -/
theorem summable_convTriple (hD : D ≤ 3) {V : Fn D} (hV2 : Summable fun q => ‖V q‖ ^ 2)
    {Ψ : Wf N D} (hΨ : MemL2N Ψ) (j : Fin N)
    (hw : Summable fun p => (1 + kSq (p j)) ^ 2 * ‖Ψ p‖ ^ 2) (L : Mom D → (Fin N → Mom D))
    (hL : ∀ q, L q j = q) (s : Fin N → Mom D) : Summable (convTriple V Ψ L s) := by
  have hDr : (D : ℝ) < 2 * 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  have hsg₁ : Summable fun x : (Fin N → Mom D) × Mom D =>
      (1 + kSq (x.1 j)) ^ 2 * ‖Ψ x.1‖ ^ 2 * ‖V x.2‖ ^ 2 :=
    Summable.mul_of_nonneg (f := fun p => (1 + kSq (p j)) ^ 2 * ‖Ψ p‖ ^ 2)
      (g := fun q => ‖V q‖ ^ 2) hw hV2
      (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => sq_nonneg _)
  have hsg₂ : Summable fun x : (Fin N → Mom D) × Mom D =>
      ‖Ψ (x.1 + s)‖ ^ 2 * (1 + kSq x.2) ^ (-(2 : ℝ)) :=
    Summable.mul_of_nonneg (f := fun p => ‖Ψ (p + s)‖ ^ 2)
      (g := fun q : Mom D => (1 + kSq q) ^ (-(2 : ℝ))) (hΨ.shift s)
      (summable_bracket_rpow_neg hDr)
      (fun _ => sq_nonneg _) (fun q => Real.rpow_nonneg (bracket_pos q).le _)
  have hG₁ := (shearEquiv L).summable_iff.mpr hsg₁
  have hG₂ := (diagEquiv j).summable_iff.mpr hsg₂
  refine Summable.of_norm_bounded (hG₁.add hG₂) fun x => ?_
  obtain ⟨p, q⟩ := x
  have hj : (p - L q) j = p j - q := by simp [hL]
  have hω : 0 < (1 + kSq (p j - q)) ^ 2 := by have := bracket_pos (p j - q); positivity
  have hrp : (1 + kSq (p j - q)) ^ (-(2 : ℝ)) = 1 / (1 + kSq (p j - q)) ^ 2 := by
    rw [Real.rpow_neg (bracket_pos _).le, Real.rpow_two, one_div]
  have key := mul_le_weighted hω (mul_nonneg (norm_nonneg (V q))
    (norm_nonneg (Ψ (p - L q)))) (norm_nonneg (Ψ (p + s)))
  simp only [Function.comp_apply, shearEquiv_apply, diagEquiv_apply, convTriple,
    hj, hrp, norm_mul, Complex.norm_conj]
  calc ‖V q‖ * ‖Ψ (p - L q)‖ * ‖Ψ (p + s)‖
      ≤ (1 + kSq (p j - q)) ^ 2 * (‖V q‖ * ‖Ψ (p - L q)‖) ^ 2
        + ‖Ψ (p + s)‖ ^ 2 / (1 + kSq (p j - q)) ^ 2 := key
    _ = _ := by ring

/-- **Rearrangement**: an absolutely convergent double series for `⟨MΨ, S_s Ψ⟩` with `V` real
and `L` odd gives `⟨MΨ, S_s Ψ⟩ = ⟨Ψ, S_s MΨ⟩` (substitute `(p⃗, q) ↦ (p⃗ - L q, -q)`). -/
theorem shiftSymm_of_summable {V : Fn D} (hV : ∀ q, V (-q) = conj (V q)) {Ψ : Wf N D}
    {L : Mom D → (Fin N → Mom D)} (hLneg : ∀ q, L (-q) = -L q) {s : Fin N → Mom D}
    (hS : Summable (convTriple V Ψ L s)) :
    ShiftSymm Ψ s (fun p => ∑' q, V q * Ψ (p - L q)) := by
  let F₂ : (Fin N → Mom D) × Mom D → ℂ :=
    fun x => conj (Ψ x.1) * (V x.2 * Ψ (x.1 + s - L x.2))
  have hF : F₂ ∘ reflEquiv L hLneg = convTriple V Ψ L s := by
    funext x
    obtain ⟨p, q⟩ := x
    simp only [F₂, Function.comp_apply, reflEquiv_apply, convTriple, hV, hLneg, map_mul]
    rw [show p - L q + s - -L q = p + s by abel]
    ring
  have hS₂' : Summable (F₂ ∘ reflEquiv L hLneg) := by rw [hF]; exact hS
  have hS₂ : Summable F₂ := (reflEquiv L hLneg).summable_iff.mp hS₂'
  have htsum : ∑' x, convTriple V Ψ L s x = ∑' x, F₂ x := by
    rw [← hF]; exact (reflEquiv L hLneg).tsum_eq F₂
  have H₁ : HasSum (fun p => conj (∑' q, V q * Ψ (p - L q)) * Ψ (p + s))
      (∑' x, convTriple V Ψ L s x) := by
    rw [hS.tsum_prod]
    refine hS.prod.hasSum.congr_fun fun p => ?_
    simp only [convTriple]
    rw [Complex.conj_tsum, ← tsum_mul_right]
  have H₂ : HasSum (fun p => conj (Ψ p) * ∑' q, V q * Ψ (p + s - L q)) (∑' x, F₂ x) := by
    rw [hS₂.tsum_prod]
    refine hS₂.prod.hasSum.congr_fun fun p => ?_
    simp only [F₂]
    rw [← tsum_mul_left]
  have := H₁.sub H₂
  rw [htsum, sub_self] at this
  exact this

/-- **Cancellation of a multiplication operator.** For `(MΨ)(p⃗) = ∑_q V̂(q) Ψ̂(p⃗ - L q)` with
`V` real (`V̂(-q) = conj V̂(q)`) in `L²`, `L` odd with `(L q)_j = q`, and `Ψ` with
`∑ ⟨p_j⟩⁴ |Ψ̂|² < ∞`, `⟨MΨ, S_s Ψ⟩ = ⟨Ψ, S_s MΨ⟩` (needs `D ≤ 3`). -/
theorem shiftSymm_conv (hD : D ≤ 3) {V : Fn D} (hV : ∀ q, V (-q) = conj (V q))
    (hV2 : Summable fun q => ‖V q‖ ^ 2) {Ψ : Wf N D} (hΨ : MemL2N Ψ) (j : Fin N)
    (hw : Summable fun p => (1 + kSq (p j)) ^ 2 * ‖Ψ p‖ ^ 2) (L : Mom D → (Fin N → Mom D))
    (hLneg : ∀ q, L (-q) = -L q) (hL : ∀ q, L q j = q) (s : Fin N → Mom D) :
    ShiftSymm Ψ s (fun p => ∑' q, V q * Ψ (p - L q)) := by
  exact shiftSymm_of_summable hV hLneg (summable_convTriple hD hV2 hΨ j hw L hL s)

/-- The external potential as a sum of one-particle multiplication operators. -/
theorem potAct_eq_sum (V : Fn D) (Ψ : Wf N D) :
    potAct V Ψ = ∑ j, fun p => ∑' q, V q * Ψ (p - Pi.single j q) := by
  funext p
  simp only [potAct, Finset.sum_apply, update_sub_eq]

/-- The interaction as a sum of two-particle multiplication operators. -/
theorem veeAct_eq_sum (Vee : Fn D) (Ψ : Wf N D) :
    veeAct Vee Ψ = ∑ j, ∑ k, if j < k then
      (fun p => ∑' q, Vee q * Ψ (p - (Pi.single j q - Pi.single k q))) else 0 := by
  funext p
  simp only [veeAct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · simp only [update_update_eq p (ne_of_lt hjk)]
  · rfl

/-! ## Sobolev facts used for the cancellation -/

theorem MemHsN.memL2N {Ψ : Wf N D} (h : MemHsN 2 Ψ) : MemL2N Ψ :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => le_mul_of_one_le_left (sq_nonneg _) (by have := sq_nonneg (kSqN p); linarith)) h

theorem MemHsN.weight {Ψ : Wf N D} (h : MemHsN 2 Ψ) (j : Fin N) :
    Summable fun p => (1 + kSq (p j)) ^ 2 * ‖Ψ p‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun p => ?_) (h.mul_left 2)
  have h0 := kSq_nonneg (p j)
  have h1 := kSq_le_kSqN p j
  have h2 : (1 + kSq (p j)) ^ 2 ≤ 2 * (1 + kSqN p ^ 2) := by
    nlinarith [sq_nonneg (kSqN p - 1), mul_le_mul h1 h1 h0 (h0.trans h1)]
  calc (1 + kSq (p j)) ^ 2 * ‖Ψ p‖ ^ 2 ≤ 2 * (1 + kSqN p ^ 2) * ‖Ψ p‖ ^ 2 := by gcongr
    _ = _ := by ring

theorem VeeAssumption.summable_sq {Vee : Fn D} (h : VeeAssumption Vee) :
    Summable fun q => ‖Vee q‖ ^ 2 := by
  obtain ⟨C, hC⟩ := h.form_bound
  have hfin : (Function.support (Pi.single (M := fun _ : Mom D => ℂ) 0 (1 : ℂ))).Finite :=
    (Set.finite_singleton 0).subset (Pi.support_single_subset)
  refine (hC _ hfin).1.congr fun m => ?_
  rw [tsum_eq_single m]
  · simp
  · intro b hb
    have : m - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    simp [Pi.single_eq_of_ne this]

/-- The multiplication operators of `H_V` are symmetric against the shift. -/
theorem shiftSymm_pot_vee (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {V : Fn D}
    (hV : IsReal V) (hV2 : MemHs 0 V) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) (s : Fin N → Mom D) :
    ShiftSymm Ψ s (potAct V Ψ + veeAct Vee Ψ) := by
  refine ShiftSymm.add ?_ ?_
  · rw [potAct_eq_sum]
    refine ShiftSymm.sum _ fun j _ => ?_
    have hLneg : ∀ q : Mom D, Pi.single (M := fun _ : Fin N => Mom D) j (-q)
        = -Pi.single j q := fun q => by rw [Pi.single_neg]
    have hL : ∀ q : Mom D, Pi.single (M := fun _ : Fin N => Mom D) j q j = q := fun q => by simp
    exact shiftSymm_conv hD hV hV2.summable_sq hΨ.memL2N j (hΨ.weight j)
      (L := fun q => Pi.single j q) hLneg hL s
  · rw [veeAct_eq_sum]
    refine ShiftSymm.sum _ fun j _ => ShiftSymm.sum _ fun k _ => ?_
    split_ifs with hjk
    · have hVr : ∀ q, Vee (-q) = conj (Vee q) := fun q => by rw [hVee.even, hVee.real]
      let L : Mom D → Fin N → Mom D := fun q => Pi.single j q - Pi.single k q
      have hLneg : ∀ q, L (-q) = -L q := fun q => by
        simp only [L]; rw [Pi.single_neg, Pi.single_neg]; abel
      have hL : ∀ q, L q j = q := fun q => by simp [L, Pi.single_eq_of_ne (ne_of_lt hjk)]
      have := shiftSymm_conv hD hVr hVee.summable_sq hΨ.memL2N j (hΨ.weight j) L hLneg hL s
      exact this
    · exact ShiftSymm.zero Ψ s

/-! ## The kinetic commutator -/

section NeZero

variable [NeZero N]

/-- `|p⃗ + m e₁|² = |p⃗|² + (|p₁ + m|² - |p₁|²)`. -/
theorem kSqN_add_single (pv : Fin N → Mom D) (m : Mom D) :
    kSqN (pv + Pi.single 0 m) = kSqN pv + (kSq (pv 0 + m) - kSq (pv 0)) := by
  have h : ∀ j, kSq ((pv + Pi.single 0 m : Fin N → Mom D) j)
      = kSq (pv j) + Pi.single (M := fun _ => ℝ) 0 (kSq (pv 0 + m) - kSq (pv 0)) j := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  simp only [kSqN, h, Finset.sum_add_distrib]
  simp

theorem MemHsN.lapOne {Ψ : Wf N D} (h : MemHsN 2 Ψ) : MemL2N (lapOne Ψ) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) h
  simp only [QM.ManyBody.Torus.lapOne, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  have h0 := kSq_nonneg (p 0)
  have h1 := kSq_le_kSqN p 0
  have : kSq (p 0) ^ 2 ≤ 1 + kSqN p ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- **The identity behind the continuity equation**: if `iΦ' = H_V Φ` with `V` real in `L²` and
`Φ ∈ H²`, then `-∇·j_Φ(m) = N (⟨Φ', SΦ⟩ + ⟨Φ, SΦ'⟩)` for the shift `S` by `m e₁`. -/
theorem neg_divCurrent_eq_pairS (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {V : Fn D} (hV : IsReal V) (hV2 : MemHs 0 V) {Φ Φ' : Wf N D} (hΦ : MemHsN 2 Φ)
    (hΦ' : MemL2N Φ') (heq : I • Φ' = hamAct Vee V Φ) (m : Mom D) :
    -divCurrent Φ m
      = N * (pairS (Pi.single 0 m) Φ' Φ + pairS (Pi.single 0 m) Φ Φ') := by
  set s : Fin N → Mom D := Pi.single 0 m with hs
  have hΦ2 := hΦ.memL2N
  -- the kinetic sum `K = ⟨Φ, S Δ₁Φ⟩ - ⟨Δ₁Φ, SΦ⟩`
  have hK := (summable_pairS hΦ2 hΦ.lapOne s).hasSum.sub (summable_pairS hΦ.lapOne hΦ2 s).hasSum
  set K := pairS s Φ (lapOne Φ) - pairS s (lapOne Φ) Φ with hK_def
  have hdiv : -divCurrent Φ m = I * N * K := by
    simp only [divCurrent, rhoBil, update_zero_add, hK_def, pairS, ← hs]
    ring
  rw [hdiv]
  -- the time derivative: `Φ' = -i H_V Φ`
  have hΦ'p : ∀ p, Φ' p = -I * hamAct Vee V Φ p := fun p => by
    rw [← heq]; simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc]; simp
  have hM := shiftSymm_pot_vee hD hVee hV hV2 hΦ s
  have H₁ := (summable_pairS hΦ' hΦ2 s).hasSum.add (summable_pairS hΦ2 hΦ' s).hasSum
  have H₂ := (hK.add hM).mul_left I
  have hval : pairS s Φ' Φ + pairS s Φ Φ' = I * (K + 0) := by
    refine H₁.unique (H₂.congr_fun fun p => ?_)
    have hk := kSqN_add_single p m
    simp only [hΦ'p, hamAct, kinAct, QM.ManyBody.Torus.lapOne, Pi.add_apply, map_mul, map_add, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    have hk' : ((kSqN (p + s) : ℝ) : ℂ) = (kSqN p : ℂ) + ((kSq (p 0 + m) : ℂ) - kSq (p 0)) := by
      rw [hs, hk]; push_cast; ring
    have hp0 : s 0 = m := by simp [hs]
    rw [hk', hp0]
    ring
  rw [hval]
  ring

end NeZero

/-! ## The continuity equation -/

/-- **The continuity equation (2.3)**, coefficientwise: for a solution of `i∂ₜΨ = H_W Ψ` in
`C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` with `W(t)` real in `L²` (and `V_ee` as in Assumption 2.1,
`D ≤ 3`), `∂ₜρ̂_Ψ(m) = -∇·j_Ψ(m)` on `[0,T]` (one-sided at the endpoints). -/
theorem continuity_equation [NeZero N] (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {W : ℝ → Fn D} {Ψ₀ : Wf N D} {Ψ : ℝ → Wf N D} {T : ℝ}
    (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t)) (hsol : IsSolution Vee W Ψ₀ T Ψ)
    (m : Mom D) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u => density (Ψ u) m) (-divCurrent (Ψ t) m) (Icc 0 T) t := by
  intro t ht
  obtain ⟨⟨hH2, -⟩, -, Ψ', ⟨hΨ'L2, hderiv⟩, -, heq⟩ := hsol
  have hfun : (fun u => density (Ψ u) m)
      = fun u => (N : ℂ) * pairS (Pi.single 0 m) (Ψ u) (Ψ u) := by
    funext u
    simp only [density, rhoBil, pairS, update_zero_add]
  rw [hfun, neg_divCurrent_eq_pairS hD hVee (hW t ht).1 (hW t ht).2 (hH2 t ht) (hΨ'L2 t ht)
    (heq t ht) m]
  exact (hasDerivWithinAt_pairS (Pi.single 0 m) (fun u hu => (hH2 u hu).memL2N) ht
    (hΨ'L2 t ht) (hderiv t ht)).const_mul (N : ℂ)

end QM.ManyBody.Torus
