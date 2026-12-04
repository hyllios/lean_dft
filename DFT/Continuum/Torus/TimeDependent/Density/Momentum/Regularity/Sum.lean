/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Symbol
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# Summation bounds for Lemma 3.8

Double sums `∑_{p⃗,q} f(q) a(p⃗) b(p⃗ - q e₁)` of nonnegative sequences, as they appear after the
pointwise bounds of `Symbol.lean`:

* Lemma 3.3 as a trilinear bound
  `(∑ a · ∑_q f(q) b(p⃗ - q e_j))² ≤ C ‖⟨𝒫⟩^{s₁} a‖² ‖f‖² ‖⟨𝒫⟩^{s₂} b‖²`, `s₁ + s₂ > D/2`, is
  `ne_rhoJ_bound` (`QM/ManyBody/Torus/Operators.lean`);
* `rg_tri_l1`: `∑ a · ∑_q f(q) b(p⃗ - q e₁) ≤ ‖f‖₁ ‖a‖₂ ‖b‖₂`;
* `rg_tri_sum`: the sum bounding the term `A₁₂` of Lemma 3.8,
  `∑_{p⃗,q} |Ŵ(q)| α(p⃗) α(p⃗') (1 + ⟨q⟩²/⟨P⟩² + ⟨q⟩²/⟨P - q⟩²) ≤ C ‖W‖_{H²} ‖α‖²₂` (`D ≤ 3`);
* `rg_comm_bound`: `‖[b_M(𝒫), W(x₁)] Ψ‖²₂ ≤ C ‖W‖²_{H²} ‖Ψ‖²_{H²}`, uniformly in `M`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

section NeZero

variable [NeZero N]

/-! ## Double sums with an `ℓ¹` kernel -/

/-- `p⃗ ↦ p⃗ - q e₁` is the shift `shiftFirst (-q)`. -/
theorem rg_update_eq_shift (p : Fin N → Mom D) (q : Mom D) :
    Function.update p 0 (p 0 - q) = shiftFirst (-q) p := by
  simp [shiftFirst, sub_eq_add_neg]

theorem rg_summable_shift {b : (Fin N → Mom D) → ℝ} (hb : Summable fun p => b p ^ 2) (q : Mom D) :
    Summable (fun p => b (Function.update p 0 (p 0 - q)) ^ 2) ∧
      ∑' p, b (Function.update p 0 (p 0 - q)) ^ 2 = ∑' p, b p ^ 2 := by
  simp only [rg_update_eq_shift]
  exact ⟨(shiftFirst (-q)).summable_iff.mpr hb, (shiftFirst (-q)).tsum_eq (fun p => b p ^ 2)⟩

/-- **Young with an `ℓ¹` kernel**: `∑_{p⃗,q} f(q) a(p⃗) b(p⃗ - q e₁) ≤ ‖f‖₁ ‖a‖₂ ‖b‖₂`. -/
theorem rg_tri_l1 {f : Mom D → ℝ} {a b : (Fin N → Mom D) → ℝ} (hf0 : ∀ q, 0 ≤ f q)
    (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p) (hf : Summable f)
    (ha : Summable fun p => a p ^ 2) (hb : Summable fun p => b p ^ 2) :
    Summable (fun x : (Fin N → Mom D) × Mom D =>
        f x.2 * (a x.1 * b (Function.update x.1 0 (x.1 0 - x.2)))) ∧
      ∑' x : (Fin N → Mom D) × Mom D, f x.2 * (a x.1 * b (Function.update x.1 0 (x.1 0 - x.2)))
        ≤ (∑' q, f q) * (√(∑' p, a p ^ 2) * √(∑' p, b p ^ 2)) := by
  set A := √(∑' p, a p ^ 2)
  set B := √(∑' p, b p ^ 2)
  have hrow : ∀ q, Summable (fun p => a p * b (Function.update p 0 (p 0 - q))) ∧
      ∑' p, a p * b (Function.update p 0 (p 0 - q)) ≤ A * B := by
    intro q
    obtain ⟨hs2, hsum2⟩ := rg_summable_shift hb q
    obtain ⟨hs, hle⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le ha0 (fun p => hb0 _) ha hs2
    refine ⟨hs, ?_⟩
    rw [hsum2] at hle
    have h0 : 0 ≤ ∑' p, a p * b (Function.update p 0 (p 0 - q)) :=
      tsum_nonneg fun p => mul_nonneg (ha0 _) (hb0 _)
    calc _ = √((∑' p, a p * b (Function.update p 0 (p 0 - q))) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ √((∑' p, a p ^ 2) * ∑' p, b p ^ 2) := Real.sqrt_le_sqrt hle
      _ = A * B := Real.sqrt_mul (tsum_nonneg fun p => sq_nonneg _) _
  let G : Mom D × (Fin N → Mom D) → ℝ := fun x =>
    f x.1 * (a x.2 * b (Function.update x.2 0 (x.2 0 - x.1)))
  have hG0 : 0 ≤ G := fun x => mul_nonneg (hf0 _) (mul_nonneg (ha0 _) (hb0 _))
  have hcol : ∀ q, ∑' p, G (q, p) = f q * ∑' p, a p * b (Function.update p 0 (p 0 - q)) :=
    fun q => by
      change ∑' p, f q * (a p * b (Function.update p 0 (p 0 - q))) = _
      exact tsum_mul_left
  have hcolle : ∀ q, f q * ∑' p, a p * b (Function.update p 0 (p 0 - q)) ≤ f q * (A * B) :=
    fun q => mul_le_mul_of_nonneg_left (hrow q).2 (hf0 q)
  have hcols : Summable fun q => f q * ∑' p, a p * b (Function.update p 0 (p 0 - q)) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (hf0 q) (tsum_nonneg fun p =>
      mul_nonneg (ha0 _) (hb0 _))) hcolle (hf.mul_right _)
  have hG : Summable G := (summable_prod_of_nonneg hG0).mpr
    ⟨fun q => (hrow q).1.mul_left (f q), hcols.congr fun q => (hcol q).symm⟩
  let e := Equiv.prodComm (Fin N → Mom D) (Mom D)
  have hfun : (fun x : (Fin N → Mom D) × Mom D =>
      f x.2 * (a x.1 * b (Function.update x.1 0 (x.1 0 - x.2)))) = G ∘ e := by
    funext x; rfl
  have hG' : Summable (G ∘ e) := e.summable_iff.mpr hG
  have he : ∑' x, (G ∘ e) x = ∑' x, G x := e.tsum_eq G
  rw [hfun]
  refine ⟨hG', ?_⟩
  rw [he]
  rw [hG.tsum_prod, tsum_congr hcol, ← tsum_mul_right]
  exact Summable.tsum_le_tsum hcolle hcols (hf.mul_right _)

/-! ## The sum for `A₁₂` -/

omit [NeZero N] in
theorem rg_totWeight_two_eq (p : Fin N → Mom D) :
    totWeight 2 p = (1 + kSq (totalMom p)) ^ 2 := by
  rw [totWeight, Real.rpow_two]

/-- Lemma 3.3 for a weighted kernel, in product form: for `f, a, b ≥ 0`,
`∑_{p⃗,q} f(q) a(p⃗) b(p⃗ - q e₁) ≤ √(C ‖⟨𝒫⟩^{s₁} a‖² ‖f‖² ‖⟨𝒫⟩^{s₂} b‖²)`. -/
theorem rg_tri_rho {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ (a : (Fin N → Mom D) → ℝ) (f : Mom D → ℝ) (b : (Fin N → Mom D) → ℝ),
      (∀ p, 0 ≤ a p) → (∀ q, 0 ≤ f q) → (∀ p, 0 ≤ b p) →
      Summable (fun p => totWeight s₁ p * a p ^ 2) → Summable (fun q => f q ^ 2) →
      Summable (fun p => totWeight s₂ p * b p ^ 2) →
      Summable (fun x : (Fin N → Mom D) × Mom D =>
        f x.2 * (a x.1 * b (Function.update x.1 0 (x.1 0 - x.2)))) ∧
      ∑' x : (Fin N → Mom D) × Mom D, f x.2 * (a x.1 * b (Function.update x.1 0 (x.1 0 - x.2)))
        ≤ √(C * totNormSq s₁ a * (∑' q, f q ^ 2) * totNormSq s₂ b) := by
  obtain ⟨C, hC, hr⟩ := ne_rhoJ_bound (N := N) (D := D) h₁ h₂ hsum
  refine ⟨C, hC, fun a f b ha0 hf0 hb0 hA hF hB => ?_⟩
  obtain ⟨hpt, hsm, hle⟩ := hr 0 a f b ha0 hf0 hb0 hA hF hB
  have hrow : ∀ p, ∑' q, f q * (a p * b (Function.update p 0 (p 0 - q)))
      = a p * neMulJ 0 f b p := fun p => by
    rw [neMulJ, ← tsum_mul_left]; exact tsum_congr fun q => by ring
  obtain ⟨hG, hsum'⟩ := rg_prod_of_rows (G := fun x : (Fin N → Mom D) × Mom D =>
      f x.2 * (a x.1 * b (Function.update x.1 0 (x.1 0 - x.2))))
    (fun x => mul_nonneg (hf0 _) (mul_nonneg (ha0 _) (hb0 _)))
    (fun p => ((hpt p).mul_left (a p)).congr fun q => by ring)
    (hsm.congr fun p => (hrow p).symm)
  refine ⟨hG, ?_⟩
  rw [hsum', tsum_congr hrow]
  have h0 : 0 ≤ ∑' p, a p * neMulJ 0 f b p :=
    tsum_nonneg fun p => mul_nonneg (ha0 p) (ne_neMulJ_nonneg 0 hf0 hb0 p)
  rw [← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt hle

/-- **The sum bounding `A₁₂`** (`D ≤ 3`): for `α ≥ 0` in `ℓ²` and `W ∈ H²`,
`∑_{p⃗,q} |Ŵ(q)| α(p⃗) α(p⃗ - q e₁) (1 + ⟨q⟩²/⟨P⟩² + ⟨q⟩²/⟨P - q⟩²) ≤ C ‖W‖_{H²} ‖α‖²₂`. -/
theorem rg_tri_sum (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (α : (Fin N → Mom D) → ℝ), MemHs 2 W → (∀ p, 0 ≤ α p) →
      Summable (fun p => α p ^ 2) →
      Summable (fun x : (Fin N → Mom D) × Mom D =>
        ‖W x.2‖ * (α x.1 * α (Function.update x.1 0 (x.1 0 - x.2)))
          * (1 + (1 + kSq x.2) / (1 + kSq (totalMom x.1))
            + (1 + kSq x.2) / (1 + kSq (totalMom x.1 - x.2)))) ∧
      ∑' x : (Fin N → Mom D) × Mom D,
        ‖W x.2‖ * (α x.1 * α (Function.update x.1 0 (x.1 0 - x.2)))
          * (1 + (1 + kSq x.2) / (1 + kSq (totalMom x.1))
            + (1 + kSq x.2) / (1 + kSq (totalMom x.1 - x.2)))
        ≤ C * √(normHsSq 2 W) * ∑' p, α p ^ 2 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C₁, hC₁, h1⟩ := du_l1_le_H2 hD
  obtain ⟨C₂, hC₂, h2⟩ := rg_tri_rho (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num) le_rfl
    (by linarith)
  obtain ⟨C₃, hC₃, h3⟩ := rg_tri_rho (N := N) (D := D) (s₁ := 0) (s₂ := 2) le_rfl (by norm_num)
    (by linarith)
  refine ⟨√C₁ + √(2 * C₂) + √(2 * C₃), by positivity, fun W α hW hα0 hα => ?_⟩
  set A := ∑' p, α p ^ 2 with hAdef
  have hA0 : 0 ≤ A := tsum_nonneg fun p => sq_nonneg _
  set nW := normHsSq 2 W with hnW
  have hnW0 : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by positivity) (sq_nonneg _)
  -- the three pieces
  set f₂ : Mom D → ℝ := fun q => (1 + kSq q) * ‖W q‖ with hf₂
  set a₂ : (Fin N → Mom D) → ℝ := fun p => α p / (1 + kSq (totalMom p)) with ha₂
  have hf₂0 : ∀ q, 0 ≤ f₂ q := fun q => mul_nonneg (bracket_pos q).le (norm_nonneg _)
  have ha₂0 : ∀ p, 0 ≤ a₂ p := fun p => div_nonneg (hα0 p) (bracket_pos _).le
  have hF₂ : Summable fun q => f₂ q ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => ?_) (hW.mul_left 2)
    simp only [hf₂, mul_pow]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hF₂le : ∑' q, f₂ q ^ 2 ≤ 2 * nW := by
    rw [hnW, normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hF₂ (hW.mul_left 2)
    simp only [hf₂, mul_pow]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hwa₂ : ∀ p, totWeight 2 p * a₂ p ^ 2 = α p ^ 2 := fun p => by
    rw [rg_totWeight_two_eq, ha₂, div_pow]
    have := bracket_pos (totalMom p)
    field_simp
  have hw0 : ∀ p, totWeight 0 p * α p ^ 2 = α p ^ 2 := fun p => by rw [ne_totWeight_zero, one_mul]
  have hA₂ : Summable fun p => totWeight 2 p * a₂ p ^ 2 := hα.congr fun p => (hwa₂ p).symm
  have hA₀ : Summable fun p => totWeight 0 p * α p ^ 2 := hα.congr fun p => (hw0 p).symm
  have nA₂ : totNormSq 2 a₂ = A := by rw [totNormSq]; exact tsum_congr hwa₂
  have nA₀ : totNormSq 0 α = A := by rw [totNormSq]; exact tsum_congr hw0
  obtain ⟨hl1, hl1le⟩ := h1 W hW
  obtain ⟨s1, b1⟩ := rg_tri_l1 (fun q => norm_nonneg (W q)) hα0 hα0 hl1 hα hα
  obtain ⟨s2, b2⟩ := h2 a₂ f₂ α ha₂0 hf₂0 hα0 hA₂ hF₂ hA₀
  obtain ⟨s3, b3⟩ := h3 α f₂ a₂ hα0 hf₂0 ha₂0 hA₀ hF₂ hA₂
  rw [nA₂, nA₀] at b2
  rw [nA₂, nA₀] at b3
  -- the pointwise splitting
  have hsplit : ∀ x : (Fin N → Mom D) × Mom D,
      ‖W x.2‖ * (α x.1 * α (Function.update x.1 0 (x.1 0 - x.2)))
          * (1 + (1 + kSq x.2) / (1 + kSq (totalMom x.1))
            + (1 + kSq x.2) / (1 + kSq (totalMom x.1 - x.2)))
        = ‖W x.2‖ * (α x.1 * α (Function.update x.1 0 (x.1 0 - x.2)))
          + f₂ x.2 * (a₂ x.1 * α (Function.update x.1 0 (x.1 0 - x.2)))
          + f₂ x.2 * (α x.1 * a₂ (Function.update x.1 0 (x.1 0 - x.2))) := by
    intro x
    simp only [hf₂, ha₂, rg_totalMom_update]
    ring
  have hs := (s1.add s2).add s3
  refine ⟨hs.congr fun x => (hsplit x).symm, ?_⟩
  rw [tsum_congr hsplit, (s1.add s2).tsum_add s3, s1.tsum_add s2]
  have hl1' : ∑' q, ‖W q‖ ≤ √C₁ * √nW := by
    rw [← Real.sqrt_mul hC₁]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hl1le)
  have hAA : √A * √A = A := Real.mul_self_sqrt hA0
  have e1 : (∑' q, ‖W q‖) * (√A * √A) ≤ √C₁ * √nW * A := by
    rw [hAA]; exact mul_le_mul_of_nonneg_right hl1' hA0
  have key : ∀ C : ℝ, 0 ≤ C → √(C * A * (∑' q, f₂ q ^ 2) * A) ≤ √(2 * C) * √nW * A := by
    intro C hC
    have h : C * A * (∑' q, f₂ q ^ 2) * A ≤ (√(2 * C) * √nW * A) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnW0]
      have := mul_le_mul_of_nonneg_left hF₂le (by positivity : 0 ≤ C * A * A)
      nlinarith [this]
    calc _ ≤ √((√(2 * C) * √nW * A) ^ 2) := Real.sqrt_le_sqrt h
      _ = _ := Real.sqrt_sq (by positivity)
  have e2 := b2.trans (key C₂ hC₂)
  have e3 := b3.trans (key C₃ hC₃)
  calc _ ≤ √C₁ * √nW * A + √(2 * C₂) * √nW * A + √(2 * C₃) * √nW * A :=
        add_le_add (add_le_add (b1.trans e1) e2) e3
    _ = _ := by ring

/-! ## The commutator `[b_M(𝒫), W(x₁)]` -/

/-- The commutator `[b_M(𝒫), W(x₁)] Ψ = b_M (W(x₁) Ψ) - W(x₁)(b_M Ψ)`. -/
noncomputable def rgComm (M : ℝ) (W : Fn D) (Ψ : Wf N D) : Wf N D :=
  rgMul (rgB M) (mulOne W Ψ) - mulOne W (rgMul (rgB M) Ψ)

/-- The commutator in momentum space:
`([b_M, W(x₁)] Ψ)(p⃗) = ∑_q Ŵ(q) (b_M(P) - b_M(P - q)) Ψ̂(p⃗ - q e₁)`. -/
theorem rgComm_eq {M : ℝ} {W : Fn D} {Ψ : Wf N D} (hW : MemL2 W) (hΨ : MemL2N Ψ)
    (hbΨ : MemL2N (rgMul (rgB M) Ψ)) (p : Fin N → Mom D) :
    rgComm M W Ψ p = ∑' q, W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
      * Ψ (Function.update p 0 (p 0 - q))) := by
  have s1 := (summable_mulOne hW hΨ p).of_norm
  have s2 : Summable fun q => W q * (((rgB M (totalMom (Function.update p 0 (p 0 - q))) : ℝ) : ℂ)
      * Ψ (Function.update p 0 (p 0 - q))) := (summable_mulOne hW hbΨ p).of_norm
  simp only [rgComm, Pi.sub_apply, rgMul, mulOne]
  rw [← tsum_mul_left, ← (s1.mul_left _).tsum_sub s2]
  refine tsum_congr fun q => ?_
  rw [rg_totalMom_update]
  push_cast
  ring

/-- **The commutator bound** (`D ≤ 3`): `‖[b_M(𝒫), W(x₁)] Ψ‖²₂ ≤ C ‖W‖²_{H²} ‖Ψ‖²_{H²}`, with `C`
independent of `M`. -/
theorem rg_comm_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), MemHs 2 W → MemHsN 2 Ψ →
      MemL2N (rgComm M W Ψ) ∧ normL2SqN (rgComm M W Ψ) ≤ C * normHsSq 2 W * normHsSqN 2 Ψ := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C₁, hC₁, h1⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 0) (s₂ := 2)
    (by norm_num) (by norm_num) (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 2) (s₂ := 0)
    (by norm_num) (by norm_num) (by linarith)
  set c := 2 * (N : ℝ) ^ 2 with hc
  refine ⟨C₁ * 4 * (2 * c) + C₂ * 2 * (2 * c), by positivity,
    fun M W Ψ hW hΨ => ?_⟩
  have hW2 := hW.summable_sq
  have hΨ2 := hΨ.memL2N
  obtain ⟨hT, hTle⟩ := ne_totWeight_two_summable hΨ
  have hbΨ : MemL2N (rgMul (rgB M) Ψ) := by
    have h := rg_rgMul_weighted (g := rgB M) (G := M ^ 2)
      (fun P => by rw [abs_of_nonneg (rgB_nonneg M P)]; exact rgB_le_sq M P)
      (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (Φ := Ψ)
      (Summable.congr hΨ2 fun p => (one_mul _).symm)
    exact Summable.congr h.1 fun p => one_mul _
  -- the two majorants
  set a₁ : Mom D → ℝ := fun q => 2 * kSq q * ‖W q‖ with ha₁
  set b₂ : (Fin N → Mom D) → ℝ := fun p => kSq (totalMom p) * ‖Ψ p‖ with hb₂
  have ha₁0 : ∀ q, 0 ≤ a₁ q := fun q => by have := kSq_nonneg q; positivity
  have hb₂0 : ∀ p, 0 ≤ b₂ p := fun p => by have := kSq_nonneg (totalMom p); positivity
  have hA₁ : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 4)
    simp only [Real.rpow_zero, one_mul, ha₁, mul_pow]
    have := kSq_nonneg q
    nlinarith [sq_nonneg ‖W q‖, sq_nonneg (kSq q)]
  have hA₁le : ∑' q, (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 ≤ 4 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hA₁ (hW.mul_left 4)
    simp only [Real.rpow_zero, one_mul, ha₁, mul_pow]
    nlinarith [sq_nonneg ‖W q‖, sq_nonneg (kSq q)]
  have hB₁ : Summable fun p => (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2 :=
    (hT.mul_left 2).congr fun p => by simp only [pow_zero]; ring
  have hB₁le : ∑' p, (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2 ≤ 2 * c * normHsSqN 2 Ψ := by
    rw [show (fun p => (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2)
      = fun p => 2 * (totWeight 2 p * ‖Ψ p‖ ^ 2) from funext fun p => by simp only [pow_zero]; ring,
      tsum_mul_left]
    linarith
  have hA₂ : Summable fun q => (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hA₂le : ∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hA₂ (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hb₂le : ∀ p, (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2
      ≤ 2 * (totWeight 2 p * ‖Ψ p‖ ^ 2) := fun p => by
    simp only [pow_zero, ne_totWeight_zero, rg_totWeight_two_eq, hb₂, mul_pow]
    have := kSq_nonneg (totalMom p)
    nlinarith [sq_nonneg ‖Ψ p‖]
  have hB₂ : Summable fun p => (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2 :=
    Summable.of_nonneg_of_le (fun p => by rw [ne_totWeight_zero]; positivity) hb₂le
      (hT.mul_left 2)
  have hB₂le : ∑' p, (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2 ≤ 2 * c * normHsSqN 2 Ψ := by
    refine (Summable.tsum_le_tsum hb₂le hB₂ (hT.mul_left 2)).trans ?_
    rw [tsum_mul_left]; linarith
  obtain ⟨-, s1, le1⟩ := h1 a₁ (fun p => ‖Ψ p‖) ha₁0 (fun _ => norm_nonneg _) hA₁ hB₁
  obtain ⟨-, s2, le2⟩ := h2 (fun q => ‖W q‖) b₂ (fun _ => norm_nonneg _) hb₂0 hA₂ hB₂
  -- pointwise bound
  have hpt : ∀ p, ‖rgComm M W Ψ p‖
      ≤ mulAbs a₁ (fun p => ‖Ψ p‖) p + mulAbs (fun q => ‖W q‖) b₂ p := by
    intro p
    rw [rgComm_eq hW2 hΨ2 hbΨ p]
    have sm1 : Summable fun q => a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖ :=
      ne_slice_summable ha₁0 (fun _ => norm_nonneg _)
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => by
          simp [Real.rpow_zero]) hA₁) hΨ2 0 p
    have sm2 : Summable fun q => ‖W q‖ * b₂ (Function.update p 0 (p 0 - q)) :=
      ne_slice_summable (fun _ => norm_nonneg _) hb₂0 hW2
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => by
          have := hb₂le p; simp only [pow_zero, ne_totWeight_zero] at this
          linarith [sq_nonneg (b₂ p)])
          (hT.mul_left 2)) 0 p
    have hle : ∀ q, ‖W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
        * Ψ (Function.update p 0 (p 0 - q)))‖
        ≤ a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖
          + ‖W q‖ * b₂ (Function.update p 0 (p 0 - q)) := by
      intro q
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha₁, hb₂, rg_totalMom_update]
      have hc := rg_b_comm M (totalMom p) q
      have h0 := norm_nonneg (W q)
      have h0' := norm_nonneg (Ψ (Function.update p 0 (p 0 - q)))
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg h0 h0')
      nlinarith [this]
    calc _ ≤ ∑' q, ‖W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
          * Ψ (Function.update p 0 (p 0 - q)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            (sm1.add sm2))
      _ ≤ ∑' q, (a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖
          + ‖W q‖ * b₂ (Function.update p 0 (p 0 - q))) :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            (sm1.add sm2)) (sm1.add sm2)
      _ = _ := by rw [sm1.tsum_add sm2]; rfl
  have hsq : ∀ p, ‖rgComm M W Ψ p‖ ^ 2 ≤ (1 + kSqN p ^ 0) * mulAbs a₁ (fun p => ‖Ψ p‖) p ^ 2
      + (1 + kSqN p ^ 0) * mulAbs (fun q => ‖W q‖) b₂ p ^ 2 := by
    intro p
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
    have h' := sq_nonneg (mulAbs a₁ (fun p => ‖Ψ p‖) p - mulAbs (fun q => ‖W q‖) b₂ p)
    simp only [pow_zero]
    nlinarith [h, h']
  have hs := s1.add s2
  have hmem := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hs
  refine ⟨hmem, (Summable.tsum_le_tsum hsq hmem hs).trans ?_⟩
  rw [s1.tsum_add s2]
  have hnW : 0 ≤ normHsSq 2 W := tsum_nonneg fun m => mul_nonneg
    (by have := kSq_nonneg m; positivity) (sq_nonneg ‖W m‖)
  have hnΨ := ne_normHsSqN_nonneg 2 Ψ
  have k1 := le1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₁le hC₁) hB₁le
    (tsum_nonneg fun p => mul_nonneg (mul_nonneg (by norm_num) (ne_totWeight_nonneg 2 p))
      (sq_nonneg _)) (by positivity))
  have k2 := le2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₂le hC₂) hB₂le
    (tsum_nonneg fun p => by rw [ne_totWeight_zero]; positivity) (by positivity))
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  ring

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
