/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.H2
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Energy
import ForMathlib.Analysis.Normed.WeightedL2
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Fixed-time rate bounds for the regularized solutions (for Lemma 3.7)

For a finitely supported `Φ` (support in the cutoff set `S`) we bound the quantities that enter
the time derivatives of the energies `E = E^M(Φ)` (`rgEM`) and `G = ‖P(H₀+K)Φ‖²` along the
truncated equations of `Galerkin.lean`:

* `nx_H2_le_G`: `‖Φ‖²_{H²} ≤ C (G + ‖Φ‖²₂)`, uniformly in `S` (the cutoff `P` commutes with
  `-Δ`, and `V_ee` is form bounded, with the interpolation `H¹ ≤ ε H² + C_ε L²`);
* `nx_G_rate`: `|Im nxGR| ≤ C ‖W‖_{H²} (G + ‖Φ‖²₂)`, so `|G'| ≤ 2 C ‖W‖_{H²} (G + ‖Φ‖²₂)`;
* `DensityData.nx_rates`: for the potential `W = U_Φ(t) = V_Φ(t) - ∇·j_Φ - ∂ₜρ(t)` of the
  regularized equation, with `S = S_n`, `M = M_n = √((N+4) n)`, `R = 1 + E + G` and
  `x = ‖∇·j_Φ‖_{H²}`: `E' = D - err ≤ -x² + C R x + C R²`, `‖W‖_{H²} ≤ C R + 2x`,
  `‖W‖²₂ ≤ C R²`, `‖Φ‖²_{H²} ≤ C R` and `‖Φ‖²_{H¹₂} ≤ C R`, uniformly in `n` and `t`.

The cutoff radius `M_n` is chosen so large that the regularization `b_M(𝒫)` of Lemma 3.8 is
inactive on `S_n`: `b_M(P) = |P|²` there, hence `Ē = ‖Φ‖²_{H¹₂}` (`nx_rgEbar_eq`), and
`b_M(q) = |q|²` on the support of `∇·j_Φ` (`nx_rgB_divCurrent`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Elementary inequalities -/

/-- `‖a - b - c‖²₂ ≤ 3 (‖a‖²₂ + ‖b‖²₂ + ‖c‖²₂)` on `L²(Λ^N)`. -/
theorem nx_normL2SqN_three {a b c : Wf N D} (ha : MemL2N a) (hb : MemL2N b) (hc : MemL2N c) :
    MemL2N (a - b - c) ∧
      normL2SqN (a - b - c) ≤ 3 * (normL2SqN a + normL2SqN b + normL2SqN c) := by
  have h := nx_weighted_three (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (ha.congr fun _ => (one_mul _).symm) (hb.congr fun _ => (one_mul _).symm)
    (hc.congr fun _ => (one_mul _).symm)
  simp only [one_mul] at h
  exact h

/-! ## `H²` through `G = ‖P(H₀+K)Φ‖²` -/

/-- `-Δ` preserves the support. -/
theorem NxSupp.kin {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ) :
    NxSupp S (kinAct Φ) := fun p hp => by simp [kinAct, h p hp]

/-- `‖Φ‖²_{H²} = ‖Φ‖²₂ + ‖-ΔΦ‖²₂`. -/
theorem nx_H2_eq' {Φ : Wf N D} (h : MemHsN 2 Φ) :
    MemL2N (kinAct Φ) ∧ normHsSqN 2 Φ = normL2SqN Φ + normL2SqN (kinAct Φ) := by
  have hk : MemL2N (kinAct Φ) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) h
    simp only [kinAct, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have := sq_nonneg ‖Φ p‖
    nlinarith
  refine ⟨hk, ?_⟩
  rw [normHsSqN, normL2SqN, normL2SqN, ← h.memL2N.tsum_add hk]
  refine tsum_congr fun p => ?_
  simp only [kinAct, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- `‖Φ‖²_{H²} = ‖Φ‖²₂ + ‖-ΔΦ‖²₂` for finitely supported `Φ`. -/
theorem nx_H2_eq {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ) :
    normHsSqN 2 Φ = normL2SqN Φ + normL2SqN (kinAct Φ) :=
  (nx_H2_eq' (h.memHsN 2)).2

/-- Interpolation: `‖Φ‖²_{H¹} ≤ ε ‖Φ‖²_{H²} + (1 + 1/(4ε)) ‖Φ‖²₂`. -/
theorem nx_H1_le_interp {Φ : Wf N D} (hΦ : MemHsN 2 Φ) {ε : ℝ} (hε : 0 < ε) :
    normHsSqN 1 Φ ≤ ε * normHsSqN 2 Φ + (1 + 1 / (4 * ε)) * normL2SqN Φ := by
  have hle : ∀ p, (1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2
      ≤ ε * ((1 + kSqN p ^ 2) * ‖Φ p‖ ^ 2) + (1 + 1 / (4 * ε)) * ‖Φ p‖ ^ 2 := by
    intro p
    set k := kSqN p
    have hk : k ≤ ε * k ^ 2 + 1 / (4 * ε) := by
      have h : ε * k ^ 2 + 1 / (4 * ε) - k = (2 * ε * k - 1) ^ 2 / (4 * ε) := by
        field_simp; ring
      have : 0 ≤ (2 * ε * k - 1) ^ 2 / (4 * ε) := by positivity
      linarith
    have h2 := sq_nonneg ‖Φ p‖
    simp only [pow_one]
    nlinarith
  rw [normHsSqN, normHsSqN, normL2SqN, ← tsum_mul_left, ← tsum_mul_left,
    ← (hΦ.mul_left ε).tsum_add (hΦ.memL2N.mul_left _)]
  exact Summable.tsum_le_tsum hle (ne_memHsN_one hΦ).1
    ((hΦ.mul_left ε).add (hΦ.memL2N.mul_left _))

/-! ## The cutoff radius `M_n` -/

variable [NeZero N]

omit [NeZero N] in
/-- `P(H₀+K)Φ = -ΔΦ + KΦ + P V_ee Φ` for `Φ` supported in `S`. -/
theorem nx_proj_hamK {Vee : Fn D} (K : ℝ) {S : Finset (Fin N → Mom D)} {Φ : Wf N D}
    (h : NxSupp S Φ) :
    nxProj S (hamK Vee K Φ) = kinAct Φ + (K : ℂ) • Φ + nxProj S (veeAct Vee Φ) := by
  funext p
  by_cases hp : p ∈ S
  · simp only [nxProj, hp, ite_true, hamK, hamAct, potAct, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, zero_mul, tsum_zero, Finset.sum_const_zero, smul_eq_mul]
    ring
  · simp [nxProj, hp, kinAct, h p hp]

omit [NeZero N] in
/-- `‖(K : ℂ) • Φ‖²₂ = K² ‖Φ‖²₂`. -/
theorem nx_normL2SqN_smul_real (K : ℝ) (Φ : Wf N D) :
    normL2SqN ((K : ℂ) • Φ) = K ^ 2 * normL2SqN Φ := by
  rw [normL2SqN, normL2SqN, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp [mul_pow, sq_abs]

/-- **`H²` from `G`**: `‖Φ‖²_{H²} ≤ C (‖P(H₀+K)Φ‖²₂ + ‖Φ‖²₂)`, uniformly in `S`. -/
theorem nx_H2_le_G {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (Φ : Wf N D), NxSupp S Φ →
      normHsSqN 2 Φ ≤ C * (normL2SqN (nxProj S (hamK Vee K Φ)) + normL2SqN Φ) := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  set ε : ℝ := 1 / (6 * Cv + 6) with hεd
  have hε : 0 < ε := by positivity
  set A : ℝ := 1 + 1 / (4 * ε) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨6 + 2 * (1 + 3 * K ^ 2 + 3 * Cv * A), by positivity, fun S Φ h => ?_⟩
  have hk := nx_H2_eq h
  set g := normL2SqN (nxProj S (hamK Vee K Φ))
  set l := normL2SqN Φ
  set h2 := normHsSqN 2 Φ
  have hg0 : 0 ≤ g := ne_normL2SqN_nonneg _
  have hl0 : 0 ≤ l := ne_normL2SqN_nonneg _
  have h20 : 0 ≤ h2 := ne_normHsSqN_nonneg _ _
  have hkin : kinAct Φ
      = nxProj S (hamK Vee K Φ) - (K : ℂ) • Φ - nxProj S (veeAct Vee Φ) := by
    rw [nx_proj_hamK K h]; abel
  obtain ⟨hvm, hvle⟩ := hv Φ (h.memHsN 1)
  have hpv := nx_normL2SqN_proj_le S hvm
  have h3 := (nx_normL2SqN_three (nx_supp_proj S (hamK Vee K Φ)).memL2N
    (h.smul (K : ℂ)).memL2N (nx_supp_proj S (veeAct Vee Φ)).memL2N).2
  rw [← hkin, nx_normL2SqN_smul_real] at h3
  have hi := nx_H1_le_interp (h.memHsN 2) hε
  have hεC : 3 * Cv * ε ≤ 1 / 2 := by
    rw [hεd, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h4 : 3 * Cv * (ε * h2) ≤ h2 / 2 := by
    have := mul_le_mul_of_nonneg_right hεC h20
    linarith
  have h5 : 3 * Cv * normHsSqN 1 Φ ≤ 3 * Cv * (ε * h2) + 3 * Cv * A * l := by
    have := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3 * Cv)
    linarith
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hfin : h2 ≤ 6 * g + 2 * (1 + 3 * K ^ 2 + 3 * Cv * A) * l := by
    have : 3 * Cv * A * l = 3 * (Cv * A * l) := by ring
    have : K ^ 2 * l * 3 = 3 * (K ^ 2 * l) := by ring
    nlinarith
  have hc0 : 0 ≤ 2 * (1 + 3 * K ^ 2 + 3 * Cv * A) := by positivity
  nlinarith [mul_nonneg hc0 hg0]

/-- **The `G` rate**: `|Im nxGR| ≤ C ‖W‖_{H²} (G + ‖Φ‖²₂)`, uniformly in `S`. -/
theorem nx_G_rate (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (W : Fn D) (Φ : Wf N D), NxSupp S Φ → MemHs 2 W →
      |(nxGR Vee S K W Φ).im|
        ≤ C * √(normHsSq 2 W) * (normL2SqN (nxProj S (hamK Vee K Φ)) + normL2SqN Φ) := by
  obtain ⟨C0, hC0, hG⟩ := nx_GR_bound (N := N) hD hVee K
  obtain ⟨CH, hCH, hH⟩ := nx_H2_le_G (N := N) hVee K
  refine ⟨C0 * (1 + 2 * CH), by positivity, fun S W Φ h hW => ?_⟩
  refine (hG S W Φ h hW).trans ?_
  set g := normL2SqN (nxProj S (hamK Vee K Φ))
  set l := normL2SqN Φ
  set h2 := normHsSqN 2 Φ
  set h1 := normHsSqN 1 Φ
  have hg0 : 0 ≤ g := ne_normL2SqN_nonneg _
  have hl0 : 0 ≤ l := ne_normL2SqN_nonneg _
  have h20 : 0 ≤ h2 := ne_normHsSqN_nonneg _ _
  have h10 : 0 ≤ h1 := ne_normHsSqN_nonneg _ _
  have h12 : h1 ≤ 2 * h2 := (ne_memHsN_one (h.memHsN 2)).2
  have hH2 : h2 ≤ CH * (g + l) := hH S Φ h
  have e1 := nx_sqrt_mul_le hg0 h20
  have e2 := nx_sqrt_mul_le hg0 h10
  have key : √g * (√h2 + √h1) ≤ (1 + 2 * CH) * (g + l) := by nlinarith
  have hw := Real.sqrt_nonneg (normHsSq 2 W)
  calc C0 * √(normHsSq 2 W) * √g * (√h2 + √h1)
      = C0 * √(normHsSq 2 W) * (√g * (√h2 + √h1)) := by ring
    _ ≤ C0 * √(normHsSq 2 W) * ((1 + 2 * CH) * (g + l)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = C0 * (1 + 2 * CH) * √(normHsSq 2 W) * (g + l) := by ring

omit [NeZero N] in
/-- `b_M(P) = |P|²` on `S_n`. -/
theorem nx_rgB_totalMom {n : ℕ} {p : Fin N → Mom D} (hp : p ∈ nxS n) :
    rgB (nxM N n) (totalMom p) = kSq (totalMom p) := by
  refine min_eq_left ?_
  rw [nxM_sq]
  have h1 := kSq_totalMom_le p
  have h2 : kSqN p ≤ n := nx_mem_nxS.1 hp
  have h3 : (N : ℝ) * kSqN p ≤ N * n := mul_le_mul_of_nonneg_left h2 (by positivity)
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

omit [NeZero N] in
/-- `Ē = ‖Φ‖²_{H¹₂}` for `Φ` supported in `S_n` and `M = M_n`. -/
theorem nx_rgEbar_eq {n : ℕ} {Φ : Wf N D} (h : NxSupp (nxS n) Φ) :
    rgEbar (nxM N n) Φ = normH12Sq Φ := by
  rw [rg_rgEbar_eq _ (h.memHsN 1), normH12Sq]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ nxS n
  · rw [nx_rgB_totalMom hp]; ring
  · simp [h p hp]

/-- `b_M(q) = |q|²` on the support of `∇·j_Φ`, for `Φ` supported in `S_n` and `M = M_n`. -/
theorem nx_rgB_divCurrent {n : ℕ} {Φ : Wf N D} (h : NxSupp (nxS n) Φ) (q : Mom D)
    (hq : divCurrent Φ q ≠ 0) : rgB (nxM N n) q = kSq q := by
  have hmem : q ∈ nxMS (nxS (N := N) (D := D) n) := by
    by_contra hc; exact hq (nx_divCurrent_supp h q hc)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hmem
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
  refine min_eq_left ?_
  rw [nxM_sq]
  have a1 := (kSq_le_kSqN x.2 0).trans (nx_mem_nxS.1 h2)
  have a2 := (kSq_le_kSqN x.1 0).trans (nx_mem_nxS.1 h1)
  have a3 := kSq_sub_le (x.2 0) (x.1 0)
  have : (0 : ℝ) ≤ N := by positivity
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-! ## The rates along the regularized equation -/

/-- `R = 1 + E^M(Φ) + ‖P(H₀+K)Φ‖²₂`, with `S = S_n`, `M = M_n`. -/
noncomputable def nxR (Vee : Fn D) (K : ℝ) (n : ℕ) (Φ : Wf N D) : ℝ :=
  1 + rgEM Vee K (nxM N n) Φ + normL2SqN (nxProj (nxS n) (hamK Vee K Φ))

variable {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- `0 ≤ Ē ≤ 2 E^M` when `K` makes the form coercive. -/
theorem nx_rgEbar_le_EM (hVee : VeeAssumption Vee) {K : ℝ}
    (hK : ∀ Φ : Wf N D, MemHsN 1 Φ → normHsSqN 1 Φ / 2 ≤ rgQf Vee K Φ) (M : ℝ)
    {Φ : Wf N D} (hΦ : MemHsN 2 Φ) : rgEbar M Φ ≤ 2 * rgEM Vee K M Φ := by
  rw [rg_EM_eq hVee K M hΦ, rgEbar]
  have h1 := hK Φ (ne_memHsN_one hΦ).1
  have h2 := hK _ (rg_memHsN_rgMul_b 1 M (ne_memHsN_one hΦ).1)
  linarith

/-- **The fixed-time rates of Lemma 3.7** along the regularized equation (see the module
docstring), uniformly in `n` and `t ∈ [0,T]`, for symmetric `Φ` supported in `S_n` with
`‖Φ‖₂ ≤ 1`. -/
theorem DensityData.nx_rates (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ Φ : Wf N D, MemHsN 1 Φ → normHsSqN 1 Φ / 2 ≤ rgQf Vee K Φ) :
    ∃ C ≥ 0, ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ Φ : Wf N D, NxSupp (nxS n) Φ → IsSymm fermionic Φ →
      normL2SqN Φ ≤ 1 →
      0 ≤ rgEM Vee K (nxM N n) Φ ∧ normHsSqN 2 Φ ≤ C * nxR Vee K n Φ ∧
      normH12Sq Φ ≤ C * nxR Vee K n Φ ∧
      normL2Sq (nxU Vee ρ ρ' ρ'' T t Φ) ≤ C * nxR Vee K n Φ ^ 2 ∧
      √(normHsSq 2 (nxU Vee ρ ρ' ρ'' T t Φ))
        ≤ C * nxR Vee K n Φ + 2 * √(normHsSq 2 (divCurrent Φ)) ∧
      rgD Vee K (nxM N n) (nxU Vee ρ ρ' ρ'' T t Φ) Φ
          - nxErr Vee (nxS n) (nxM N n) (nxU Vee ρ ρ' ρ'' T t Φ) Φ
        ≤ -normHsSq 2 (divCurrent Φ) + C * nxR Vee K n Φ * √(normHsSq 2 (divCurrent Φ))
          + C * nxR Vee K n Φ ^ 2 := by
  obtain ⟨CV, hCV, hV⟩ := hdata.nx_V_spec (Vee := Vee) hD
  obtain ⟨CQ, hCQ, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨C1, hC1, hsplit⟩ := nx_rgD_split (N := N) hD hVee hK0
  obtain ⟨C2, hC2, herr⟩ := nx_err_bound (N := N) hD hVee
  obtain ⟨CH, hCH, hH⟩ := nx_H2_le_G (N := N) hVee K
  obtain ⟨Cd, hCd, hdjb⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨-, -, hc2, -, -⟩ := hdata.mem_D
  obtain ⟨Bρ, hBρ⟩ := hc2.bdd
  set Br := max Bρ 0 with hBr
  have hBr0 : 0 ≤ Br := le_max_right _ _
  set c2 : ℝ := 2 * CV * (1 + 4 * CQ) + 2 * Br with hc2d
  have hc20 : 0 ≤ c2 := by positivity
  set c1 : ℝ := CH + 6 with hc1d
  set k1 : ℝ := √c2 + 2 * (C1 + C2) * c1 with hk1
  set k2 : ℝ := (C1 + C2) * c1 * √(2 * c2) with hk2
  set k3 : ℝ := 3 * (CV * (1 + 4 * CQ) + 4 * Cd + Br) with hk3
  have hk10 : 0 ≤ k1 := by positivity
  have hk20 : 0 ≤ k2 := by positivity
  have hk30 : 0 ≤ k3 := by positivity
  refine ⟨CH + 2 + k3 + √(2 * c2) + k1 + k2, by positivity,
    fun n t ht Φ h hsym hl => ?_⟩
  set Cf := CH + 2 + k3 + √(2 * c2) + k1 + k2 with hCf
  set M := nxM N n with hM
  set S := nxS (N := N) (D := D) n with hS
  set E := rgEM Vee K M Φ with hE
  set g := normL2SqN (nxProj S (hamK Vee K Φ)) with hg
  set l := normL2SqN Φ with hld
  set R := nxR Vee K n Φ with hR
  have hRd : R = 1 + E + g := rfl
  set eb := rgEbar M Φ with heb
  set h2 := normHsSqN 2 Φ with hh2
  have hg0 : 0 ≤ g := ne_normL2SqN_nonneg _
  have hl0 : 0 ≤ l := ne_normL2SqN_nonneg _
  have h20 : 0 ≤ h2 := ne_normHsSqN_nonneg _ _
  have heb0 : 0 ≤ eb := rg_rgEbar_nonneg _ _
  have hebE : eb ≤ 2 * E := nx_rgEbar_le_EM hVee hK M (h.memHsN 2)
  have hE0 : 0 ≤ E := by linarith
  have hR1 : 1 ≤ R := by rw [hRd]; linarith
  have hR0 : 0 ≤ R := by linarith
  have hebR : eb ≤ 2 * R := by rw [hRd]; linarith
  have h12 : normH12Sq Φ = eb := (nx_rgEbar_eq h).symm
  have h2R : h2 ≤ CH * R := by
    have := hH S Φ h
    have hgl : g + l ≤ R := by rw [hRd]; linarith
    exact this.trans (mul_le_mul_of_nonneg_left hgl hCH)
  -- the potential `W = V - ∇·j - ∂ₜρ`
  obtain ⟨hQm, hQle⟩ := hQ Φ h.memH12
  obtain ⟨hVr, hVv, hVle⟩ := hV t ht Φ h.memH12 hQm (nx_isReal_qPsi hVee h)
  set V := nxV Vee ρ ρ'' t Φ with hVd
  set dj := divCurrent Φ with hdj
  set r := ρ' t with hrd
  have hU : nxU Vee ρ ρ' ρ'' T t Φ = (V - r) - dj := by
    rw [nxU, nx_clamp_of_mem ht, sub_right_comm]
  rw [hU]
  have hVm : MemHs 2 V := hVv.1
  have hrm : MemHs 2 r := (hBρ t ht).1
  have hr : normHsSq 2 r ≤ Br := (hBρ t ht).2.trans (le_max_left _ _)
  have hdjm : MemHs 2 dj := nx_divCurrent_memHs h 2
  have hdjr : IsReal dj := isReal_divCurrent Φ
  have hdj0 : 0 ≤ normHsSq 2 dj := nx_normHsSq_nonneg 2 dj
  obtain ⟨x, hx⟩ : ∃ x, √(normHsSq 2 dj) = x := ⟨_, rfl⟩
  rw [hx]
  have hx0 : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
  have hx2 : x ^ 2 = normHsSq 2 dj := hx ▸ Real.sq_sqrt hdj0
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  have heb2 : eb ^ 2 ≤ 4 * R ^ 2 := by
    have := pow_le_pow_left₀ heb0 hebR 2
    have e : (2 * R) ^ 2 = 4 * R ^ 2 := by ring
    linarith
  have hQR : normL2Sq (qPsi Vee Φ) ≤ 4 * CQ * R ^ 2 := by
    rw [h12] at hQle
    have := mul_le_mul_of_nonneg_left heb2 hCQ
    have e : CQ * (4 * R ^ 2) = 4 * CQ * R ^ 2 := by ring
    linarith
  have hvR : normHsSq 2 V ≤ CV * (1 + 4 * CQ) * R ^ 2 := by
    have h1 : 1 + normL2Sq (qPsi Vee Φ) ≤ (1 + 4 * CQ) * R ^ 2 := by
      have e : (1 + 4 * CQ) * R ^ 2 = R ^ 2 + 4 * CQ * R ^ 2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 hCV
    have e : CV * ((1 + 4 * CQ) * R ^ 2) = CV * (1 + 4 * CQ) * R ^ 2 := by ring
    linarith
  have hV'm : MemHs 2 (V - r) := hVm.sub hrm
  have hBrR : Br ≤ Br * R ^ 2 := le_mul_of_one_le_right hBr0 hR2
  have hV'R : normHsSq 2 (V - r) ≤ c2 * R ^ 2 := by
    have := du_normHsSq_sub_le hVm hrm
    have e : c2 * R ^ 2 = 2 * (CV * (1 + 4 * CQ) * R ^ 2) + 2 * (Br * R ^ 2) := by
      rw [hc2d]; ring
    linarith
  have hsV' : √(normHsSq 2 (V - r)) ≤ √c2 * R := by
    rw [← nx_sqrt_mul_sq hc20 hR0]; exact Real.sqrt_le_sqrt hV'R
  have hWm : MemHs 2 (V - r - dj) := hV'm.sub hdjm
  have hWr : IsReal (V - r - dj) :=
    (hVr.sub ((InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real t ht).1)).sub hdjr
  obtain ⟨sW, hsWd⟩ : ∃ s, √(normHsSq 2 (V - r - dj)) = s := ⟨_, rfl⟩
  rw [hsWd]
  have hsW0 : 0 ≤ sW := hsWd ▸ Real.sqrt_nonneg _
  have hsW : sW ≤ √(2 * c2) * R + 2 * x := by
    rw [← hsWd]
    have h1 := du_normHsSq_sub_le hV'm hdjm
    have h2' : √(normHsSq 2 (V - r - dj)) ≤ √(2 * normHsSq 2 (V - r)) + √(2 * normHsSq 2 dj) :=
      (Real.sqrt_le_sqrt h1).trans (nx_sqrt_add_le (mul_nonneg zero_le_two (nx_normHsSq_nonneg 2 _))
        (mul_nonneg zero_le_two hdj0))
    have h3 : √(2 * normHsSq 2 (V - r)) ≤ √(2 * c2) * R := by
      rw [← nx_sqrt_mul_sq (by positivity) hR0]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 : √(2 * normHsSq 2 dj) ≤ 2 * x := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have e : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
      linarith
    linarith
  -- the bracket `Ē + ‖Φ‖_{H²} Ē^{1/2}`
  have hP : eb + √h2 * √eb ≤ c1 * R := by
    have := nx_sqrt_mul_le h20 heb0
    have e : c1 * R = CH * R + 6 * R := by rw [hc1d]; ring
    have : 0 ≤ CH * R := mul_nonneg hCH hR0
    linarith
  have hP' : √h2 * √eb + eb ≤ c1 * R := by linarith
  have hsq : 0 ≤ √(2 * c2) := Real.sqrt_nonneg _
  have hCfR : CH + 2 ≤ Cf := by rw [hCf]; linarith
  refine ⟨hE0, ?_, ?_, ?_, ?_, ?_⟩
  · exact h2R.trans (mul_le_mul_of_nonneg_right (by linarith) hR0)
  · rw [h12]; exact hebR.trans (mul_le_mul_of_nonneg_right (by linarith) hR0)
  · -- `‖W‖²₂`
    obtain ⟨-, h3⟩ := nx_normL2Sq_three hVm.memL2 hrm.memL2 hdjm.memL2
    have a1 := (nx_normL2Sq_le_H2 hVm).trans hvR
    have a2 := ((nx_normL2Sq_le_H2 hrm).trans hr).trans hBrR
    obtain ⟨hdj1, hdj1le⟩ := hdjb Φ h.memH12
    have a3 : normL2Sq dj ≤ 4 * Cd * R ^ 2 := by
      refine (nx_normL2Sq_le_H1 hdj1).trans (hdj1le.trans ?_)
      rw [h12]
      have := mul_le_mul_of_nonneg_left heb2 hCd
      have e : Cd * (4 * R ^ 2) = 4 * Cd * R ^ 2 := by ring
      linarith
    have hk3C : k3 * R ^ 2 ≤ Cf * R ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith : k3 ≤ Cf) (by positivity)
    have e : k3 * R ^ 2 = 3 * (CV * (1 + 4 * CQ) * R ^ 2 + Br * R ^ 2 + 4 * Cd * R ^ 2) := by
      rw [hk3]; ring
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : √(2 * c2) ≤ Cf) hR0
    linarith
  · -- the energy rate
    have hs := hsplit M (V - r - dj) Φ fermionic (nxM_nonneg N n) hWr hWm (h.memHsN 2) hsym
    have he := herr S M (V - r - dj) Φ fermionic (nx_permInv_nxS n) hWr hWm (h.memHsN 2) hsym
    have hA := nx_A11_le (N := N) M hV'm hdjm hdjr (nx_rgB_divCurrent h)
    rw [hsWd] at hs he
    rw [hx] at hA
    have hs' := (abs_le.1 hs).2
    have he' := (abs_le.1 he).1
    have b1 : C1 * sW * (√h2 * √eb + eb) ≤ C1 * sW * (c1 * R) :=
      mul_le_mul_of_nonneg_left hP' (by positivity)
    have b2 : C2 * sW * (eb + √h2 * √eb) ≤ C2 * sW * (c1 * R) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have b3 : √(normHsSq 2 (V - r)) * x ≤ √c2 * R * x := mul_le_mul_of_nonneg_right hsV' hx0
    have b4 : (C1 + C2) * c1 * R * sW ≤ (C1 + C2) * c1 * R * (√(2 * c2) * R + 2 * x) :=
      mul_le_mul_of_nonneg_left hsW (by positivity)
    have hRx : 0 ≤ R * x := mul_nonneg hR0 hx0
    have b5 : k1 * (R * x) ≤ Cf * (R * x) :=
      mul_le_mul_of_nonneg_right (by linarith : k1 ≤ Cf) hRx
    have b6 : k2 * R ^ 2 ≤ Cf * R ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith : k2 ≤ Cf) (by positivity)
    have hkk : √c2 * R * x + (C1 + C2) * c1 * R * (√(2 * c2) * R + 2 * x)
        = k1 * (R * x) + k2 * R ^ 2 := by rw [hk1, hk2]; ring
    have e1 : C1 * sW * (c1 * R) + C2 * sW * (c1 * R) = (C1 + C2) * c1 * R * sW := by ring
    have e2 : Cf * R * x = Cf * (R * x) := by ring
    linarith

end DFT.Continuum.Torus.TimeDependent.Density
