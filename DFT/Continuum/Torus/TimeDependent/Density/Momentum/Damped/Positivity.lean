/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Bounds

/-!
# `K_{ρ_Ψ} ≥ 0`: the damping term of Lemma 3.10 has a sign

The proof of Lemma 3.10 of arXiv:2611.22942 drops the term `4⟨∂ₜh, ∇·(ρ_Ψ ∇∂ₜh)⟩` because
`∇·(ρ_Ψ∇·) = -K_{ρ_Ψ} ≤ 0`. In momentum space this is the identity
`∑_k conj ĝ(k) ∑_q ĝ(q) ρ̂_Ψ(k - q) = N ‖g(x₁) Ψ‖₂²` (`du_tsum_conj_mul_density`), applied to
`g = ∂ₐ f`, `a = 1, …, D`, which gives
`∑_k conj f̂(k) (K_{ρ_Ψ} f)^(k) = N ∑ₐ ‖(∂ₐ f)(x₁) Ψ‖₂² ≥ 0` (`du_re_kAct_density_nonneg`).
The triple series is absolutely convergent by the estimate behind Lemma 3.4 (`mulAbs_bound`),
for `D ≤ 3`, `g ∈ L²` and `⟨𝒫⟩² Ψ ∈ L²`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-- The density as a convolution kernel: for `D ≤ 3`, `G ∈ L²` and `⟨𝒫⟩² Ψ ∈ L²`,
`∑_k conj Ĝ(k) ∑_q Ĝ(q) ρ̂_Ψ(k - q) = N ∑_{p⃗} |(G Ψ)^(p⃗)|²` (the series over `k` converges). -/
theorem du_tsum_conj_mul_density (hD : D ≤ 3) {G : Fn D} (hG : MemL2 G) {Ψ : Wf N D}
    (hΨ : Summable fun pv => totWeight 2 pv * ‖Ψ pv‖ ^ 2) :
    Summable (fun m => conj (G m) * ∑' q, G q * density Ψ (m - q)) ∧
      ∑' m, conj (G m) * ∑' q, G q * density Ψ (m - q)
        = (((N : ℝ) * ∑' r, ‖mulOne G Ψ r‖ ^ 2 : ℝ) : ℂ) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C, -, hb⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 0) (s₂ := 2)
    (by norm_num) (by norm_num) (by linarith)
  set a : Mom D → ℝ := fun q => ‖G q‖ with ha_def
  set b : (Fin N → Mom D) → ℝ := fun pv => ‖Ψ pv‖ with hb_def
  have ha : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * a q ^ 2 := by
    refine hG.congr fun q => ?_
    simp only [Real.rpow_zero, one_mul, ha_def]
  have hbw : Summable fun pv => (1 + kSqN pv ^ 0) * totWeight 2 pv * b pv ^ 2 :=
    (hΨ.mul_left 2).congr fun pv => by simp only [pow_zero, hb_def]; ring
  obtain ⟨hpt, hsm, -⟩ := hb a b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ha hbw
  have hsm' : Summable fun r => mulAbs a b r ^ 2 :=
    (hsm.mul_left (1 / 2)).congr fun r => by simp only [pow_zero]; ring
  -- the triple series in the variables `(r, m, q)`
  set y : (Fin N → Mom D) → Mom D → ℂ := fun r m => G m * Ψ (Function.update r 0 (r 0 - m))
    with hy_def
  have hyn : ∀ r m, ‖y r m‖ = a m * b (Function.update r 0 (r 0 - m)) := fun r m => by
    simp only [hy_def, norm_mul, ha_def, hb_def]
  have hys : ∀ r, Summable fun m => ‖y r m‖ := fun r =>
    (hpt r).congr fun m => (hyn r m).symm
  set F : (Fin N → Mom D) × Mom D × Mom D → ℂ := fun p => conj (y p.1 p.2.1) * y p.1 p.2.2
    with hF_def
  have hFn : ∀ p, ‖F p‖ = ‖y p.1 p.2.1‖ * ‖y p.1 p.2.2‖ := fun p => by
    simp only [hF_def, norm_mul, Complex.norm_conj]
  have hFs : Summable fun p => ‖F p‖ := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hfib : ∀ r, Summable fun mq : Mom D × Mom D => ‖F (r, mq)‖ := fun r =>
      ((hys r).mul_of_nonneg (hys r) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
        fun mq => (hFn (r, mq)).symm
    refine ⟨hfib, hsm'.congr fun r => ?_⟩
    have hsq : mulAbs a b r = ∑' m, ‖y r m‖ := tsum_congr fun m => (hyn r m).symm
    have hyn' : Summable fun m => ‖‖y r m‖‖ := (hys r).congr fun m => (norm_norm _).symm
    rw [hsq, sq, tsum_mul_tsum_of_summable_norm hyn' hyn']
    exact tsum_congr fun mq => (hFn (r, mq)).symm
  have hF := hFs.of_norm
  have hFr : ∀ r, ∑' mq : Mom D × Mom D, F (r, mq) = ((‖mulOne G Ψ r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    have hyc : Summable fun m => ‖conj (y r m)‖ := (hys r).congr fun m => by
      rw [Complex.norm_conj]
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    change _ = conj (∑' m, y r m) * ∑' m, y r m
    rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hyc (hys r)]
  have hsumF : ∑' p, F p = (((∑' r, ‖mulOne G Ψ r‖ ^ 2) : ℝ) : ℂ) := by
    rw [hF.tsum_prod, Complex.ofReal_tsum]
    exact tsum_congr hFr
  -- reindexing `(r, m, q) ↦ (m, q, p)`, `p = r - m e₁`
  let e : (Fin N → Mom D) × Mom D × Mom D ≃ Mom D × Mom D × (Fin N → Mom D) :=
    { toFun := fun p => (p.2.1, p.2.2, Function.update p.1 0 (p.1 0 - p.2.1))
      invFun := fun p => (Function.update p.2.2 0 (p.2.2 0 + p.1), p.1, p.2.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  set F' : Mom D × Mom D × (Fin N → Mom D) → ℂ := fun p =>
    conj (G p.1) * G p.2.1 * (conj (Ψ p.2.2)
      * Ψ (Function.update p.2.2 0 (p.2.2 0 + (p.1 - p.2.1)))) with hF'_def
  have hFF : ∀ p, F (e.symm p) = F' p := fun p => by
    simp only [hF_def, hF'_def, hy_def, e, Equiv.coe_fn_symm_mk, Function.update_self,
      Function.update_idem, add_sub_cancel_right, Function.update_eq_self, map_mul]
    rw [add_sub_assoc]
    ring
  have hF' : Summable F' := by
    have := e.symm.summable_iff.mpr hF
    exact this.congr hFF
  have hsumF' : ∑' p, F' p = ∑' p, F p := by
    rw [← e.symm.tsum_eq F]
    exact tsum_congr fun p => (hFF p).symm
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfib : ∀ m, ∑' qp : Mom D × (Fin N → Mom D), F' (m, qp)
      = conj (G m) * (∑' q, G q * density Ψ (m - q)) / N := by
    intro m
    have hpf := hF'.prod_factor m
    rw [hpf.tsum_prod]
    have hq : ∀ q, ∑' p, F' (m, q, p) = conj (G m) * (G q * density Ψ (m - q)) / N := by
      intro q
      simp only [hF'_def, density, rhoBil]
      rw [tsum_mul_left]
      field_simp
    rw [tsum_congr hq, tsum_div_const, tsum_mul_left]
  have hT : ∀ m, conj (G m) * ∑' q, G q * density Ψ (m - q)
      = N * ∑' qp : Mom D × (Fin N → Mom D), F' (m, qp) := fun m => by
    rw [hfib m]; field_simp
  refine ⟨(hF'.prod.mul_left (N : ℂ)).congr fun m => (hT m).symm, ?_⟩
  rw [tsum_congr hT, tsum_mul_left, ← hF'.tsum_prod, hsumF', hsumF]
  push_cast
  ring

/-- **`K_{ρ_Ψ} ≥ 0`**: for `D ≤ 3`, `Ψ ∈ H¹₂` and `f ∈ H¹`,
`0 ≤ Re ∑_k conj f̂(k) (K_{ρ_Ψ} f)^(k)` (it equals `N ∑ₐ ‖(∂ₐ f)(x₁) Ψ‖₂²`). -/
theorem du_re_kAct_density_nonneg (hD : D ≤ 3) {Ψ : Wf N D} (hΨ : MemH12 Ψ) {f : Fn D}
    (hf : MemHs 1 f) : 0 ≤ (∑' m, conj (f m) * kAct (density Ψ) f m).re := by
  obtain ⟨Cρ, -, hρb⟩ := du_density_bound (N := N) hD
  obtain ⟨Cl, -, hl⟩ := du_l1_le_H2 (D := D) hD
  have hρ : Summable fun m => ‖density Ψ m‖ := (hl _ (hρb Ψ hΨ).1).1
  have hw := summable_totWeight_two hΨ
  set G : Fin D → Fn D := fun a q => (kComp q a : ℂ) * f q with hG_def
  have hG : ∀ a, MemL2 (G a) := fun a => by
    refine (hf.memL2_kGradCoeff a).congr fun q => ?_
    simp only [kGradCoeff, hG_def, norm_mul, Complex.norm_I, one_mul]
  have hcore := fun a => du_tsum_conj_mul_density hD (hG a) hw
  have hqs : ∀ a m, Summable fun q => G a q * density Ψ (m - q) := fun a m => by
    refine Summable.of_norm_bounded
      ((du_summable_sub hρ m).mul_left (1 + ∑' n, ‖G a n‖ ^ 2)) fun q => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_one_add_tsum (hG a) q) (norm_nonneg _)
  have hpt : ∀ m, conj (f m) * kAct (density Ψ) f m
      = ∑ a, conj (G a m) * ∑' q, G a q * density Ψ (m - q) := by
    intro m
    have h1 : ∀ a, conj (G a m) * ∑' q, G a q * density Ψ (m - q)
        = ∑' q, conj (f m) * ((kComp m a * kComp q a : ℝ) : ℂ) * density Ψ (m - q) * f q :=
      fun a => by
        rw [← tsum_mul_left]
        refine tsum_congr fun q => ?_
        simp only [hG_def, map_mul, Complex.conj_ofReal]
        push_cast
        ring
    have h1s : ∀ a, Summable fun q =>
        conj (f m) * ((kComp m a * kComp q a : ℝ) : ℂ) * density Ψ (m - q) * f q := fun a =>
      ((hqs a m).mul_left (conj (G a m))).congr fun q => by
        simp only [hG_def, map_mul, Complex.conj_ofReal]
        push_cast
        ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Summable.tsum_finsetSum fun a _ => h1s a,
      kAct, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [← sum_kComp_mul]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [tsum_congr hpt, Summable.tsum_finsetSum fun a _ => (hcore a).1, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [(hcore a).2, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun r => sq_nonneg _)

end DFT.Continuum.Torus.TimeDependent.Density
