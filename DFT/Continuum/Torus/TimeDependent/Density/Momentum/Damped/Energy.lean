/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Positivity
import ForMathlib.Analysis.ODE.DampedGronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Normed.WeightedCompact
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Lemma 3.10, the energy step: the damped equation for the density mismatch has only `h = 0`

For the data of Theorem 2.6 of arXiv:2611.22942 (`D ≤ 3`) and `Ψ` in the solution class, let
`h = ρ_Ψ - ρ` with (coefficientwise) `∂ₜh = g := -∇·j_Ψ - ∂ₜρ`,
`∂ₜg = -Δ²h - 2K_h V - 2K_{ρ_Ψ} g` and `h(0) = g(0) = 0`. Then `h = 0` on `[0, T'']`
(`DensityData.damped_unique`, the former analytic input `damped_unique`).

The proof is the paper's energy argument with `E = ‖h‖²_{H²} + ‖g‖²₂ = ∑ₖ eₖ`,
`eₖ = (1 + |k|⁴)|ĥ(k)|² + |ĝ(k)|²`. Mode by mode the `Δ²` terms cancel:
`eₖ' = 2 Re(conj ĥ ĝ) - 4 Re(conj ĝ (K_h V)^) - 4 Re(conj ĝ (K_{ρ_Ψ} g)^)` (`du_mode_identity`).
Summed over `k`, the last term is `≤ 0` (`du_re_kAct_density_nonneg`) and the others are bounded by
`C E` with `‖K_h V‖₂ ≤ C ‖h‖_{H²} ‖V‖_{H²}` and the bound on `‖V‖_{H²}`. The Lions–Magenes step is
replaced by `du_tsum_eq_zero_of_deriv` (FTC per mode, dominated convergence, Grönwall), which needs
the uniform bound `∑ₖ |eₖ'| ≤ B`; it follows from `ρ_Ψ ∈ L^∞H²`, `g ∈ L^∞H¹` (quantitative
Lemma 3.3 for `Ψ ∈ L^∞H¹₂`), `ρ̂_Ψ ∈ L^∞ℓ¹` and `V ∈ L^∞H²`.

The hypotheses `VeeAssumption Vee` and `IsReal (V t)` of the field are not used.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D}
  {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-! ## The energy inequality at a fixed time -/

/-- The time derivative of the mode energy `(1 + |k|⁴)|ĥ(k)|² + |ĝ(k)|²` after the cancellation of
the `Δ²` terms: `2 Re(conj ĥ ĝ) - 4 Re(conj ĝ (K_h V)^) - 4 Re(conj ĝ (K_{ρ_Ψ} g)^)`. -/
noncomputable def du_rate (Ψ : Wf N D) (h g V : Fn D) (m : Mom D) : ℝ :=
  2 * (conj (h m) * g m).re - 4 * (conj (g m) * kAct h V m).re
    - 4 * (conj (g m) * kAct (density Ψ) g m).re

/-- **The energy inequality at a fixed time** (`D ≤ 3`): for `Ψ ∈ H¹₂`, `h, V ∈ H²`, `g ∈ H¹`, the
mode rates `du_rate` are absolutely summable with a bound depending only on the bounds of the
data, and `∑ₖ eₖ' ≤ (3 + 2 C_K ‖V‖²_{H²}) E`, `E = ∑ₖ (1 + |k|⁴)|ĥ(k)|² + |ĝ(k)|²`. The damping
term is dropped by `du_re_kAct_density_nonneg`. -/
theorem du_energy_step (hD : D ≤ 3) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ h V : Fn D, MemHs 2 h → MemHs 2 V →
      MemL2 (kAct h V) ∧ normL2Sq (kAct h V) ≤ CK * normHsSq 2 h * normHsSq 2 V)
    {Ψ : Wf N D} (hΨ : MemH12 Ψ) {h g V : Fn D} (hh : MemHs 2 h) (hg : MemHs 1 g)
    (hV : MemHs 2 V) {A Bh Bg BV : ℝ} (hρ : Summable fun m => ‖density Ψ m‖)
    (hA : ∑' m, ‖density Ψ m‖ ≤ A) (hBh : normHsSq 2 h ≤ Bh) (hBg : normHsSq 1 g ≤ Bg)
    (hBV0 : 0 ≤ BV) (hBV : normHsSq 2 V ≤ BV) :
    Summable (fun m => ‖du_rate Ψ h g V m‖) ∧
      ∑' m, ‖du_rate Ψ h g V m‖ ≤ Bh + 3 * Bg + 2 * (CK * BV * Bh) + 4 * (A * Bg) ∧
      ∑' m, du_rate Ψ h g V m
        ≤ (3 + 2 * (CK * BV)) * ∑' m, ((1 + kSq m ^ 2) * ‖h m‖ ^ 2 + ‖g m‖ ^ 2) := by
  have hnh : 0 ≤ normHsSq 2 h :=
    tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _)
  obtain ⟨hK1s, hK1le⟩ := hCK h V hh hV
  have hK1b : ∑' m, ‖kAct h V m‖ ^ 2 ≤ CK * BV * normHsSq 2 h := by
    refine hK1le.trans ?_
    have := mul_nonneg hCK0 hnh
    calc CK * normHsSq 2 h * normHsSq 2 V ≤ CK * normHsSq 2 h * BV := by gcongr
      _ = _ := by ring
  obtain ⟨hK2s, hK2le⟩ := du_pair_kAct_bound hρ hg
  have hA0 : 0 ≤ A := (tsum_nonneg fun m => norm_nonneg _).trans hA
  have hK2b : ∑' m, ‖g m‖ * ‖kAct (density Ψ) g m‖ ≤ A * Bg := by
    refine hK2le.trans ?_
    have hk0 : 0 ≤ ∑' m, kSq m * ‖g m‖ ^ 2 :=
      tsum_nonneg fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)
    calc (∑' m, ‖density Ψ m‖) * ∑' m, kSq m * ‖g m‖ ^ 2 ≤ A * normHsSq 1 g := by
          gcongr; exact du_tsum_kSq_le hg
      _ ≤ A * Bg := by gcongr
  have hs1 := hh.summable_sq
  have hs2 := hg.summable_sq
  have hQs : Summable fun m => ‖h m‖ ^ 2 + 3 * ‖g m‖ ^ 2 + 2 * ‖kAct h V m‖ ^ 2
      + 4 * (‖g m‖ * ‖kAct (density Ψ) g m‖) :=
    ((hs1.add (hs2.mul_left 3)).add (hK1s.mul_left 2)).add (hK2s.mul_left 4)
  have hψQ : ∀ m, ‖du_rate Ψ h g V m‖ ≤ ‖h m‖ ^ 2 + 3 * ‖g m‖ ^ 2 + 2 * ‖kAct h V m‖ ^ 2
      + 4 * (‖g m‖ * ‖kAct (density Ψ) g m‖) := by
    intro m
    have h1 := du_abs_re_conj_mul_le (h m) (g m)
    have h2 := du_abs_re_conj_mul_le (g m) (kAct h V m)
    have h3 := du_abs_re_conj_mul_le (g m) (kAct (density Ψ) g m)
    have t1 : |2 * (conj (h m) * g m).re| ≤ ‖h m‖ ^ 2 + ‖g m‖ ^ 2 := by
      rw [abs_mul, abs_two]
      nlinarith [sq_nonneg (‖h m‖ - ‖g m‖)]
    have t2 : |4 * (conj (g m) * kAct h V m).re| ≤ 2 * ‖g m‖ ^ 2 + 2 * ‖kAct h V m‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (‖g m‖ - ‖kAct h V m‖)]
    have t3 : |4 * (conj (g m) * kAct (density Ψ) g m).re|
        ≤ 4 * (‖g m‖ * ‖kAct (density Ψ) g m‖) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have a1 := abs_sub (2 * (conj (h m) * g m).re - 4 * (conj (g m) * kAct h V m).re)
      (4 * (conj (g m) * kAct (density Ψ) g m).re)
    have a2 := abs_sub (2 * (conj (h m) * g m).re) (4 * (conj (g m) * kAct h V m).re)
    rw [Real.norm_eq_abs, du_rate]
    linarith
  have hψs : Summable fun m => ‖du_rate Ψ h g V m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hψQ hQs
  have e1 := du_tsum_sq_le_normHsSq hh
  have e2 := du_tsum_sq_le_normHsSq hg
  refine ⟨hψs, (Summable.tsum_le_tsum hψQ hψs hQs).trans ?_, ?_⟩
  · rw [((hs1.add (hs2.mul_left 3)).add (hK1s.mul_left 2)).tsum_add (hK2s.mul_left 4),
      (hs1.add (hs2.mul_left 3)).tsum_add (hK1s.mul_left 2), hs1.tsum_add (hs2.mul_left 3),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have e3 : CK * BV * normHsSq 2 h ≤ CK * BV * Bh := by
      have := mul_nonneg hCK0 hBV0
      gcongr
    nlinarith
  · have hPs : Summable fun m => ‖h m‖ ^ 2 + 3 * ‖g m‖ ^ 2 + 2 * ‖kAct h V m‖ ^ 2 :=
      (hs1.add (hs2.mul_left 3)).add (hK1s.mul_left 2)
    have hRs : Summable fun m => conj (g m) * kAct (density Ψ) g m :=
      Summable.of_norm_bounded hK2s fun m => by rw [norm_mul, Complex.norm_conj]
    have hRe : Summable fun m => (conj (g m) * kAct (density Ψ) g m).re :=
      hRs.mapL Complex.reCLM
    have hle : ∀ m, du_rate Ψ h g V m ≤ ‖h m‖ ^ 2 + 3 * ‖g m‖ ^ 2 + 2 * ‖kAct h V m‖ ^ 2
        - 4 * (conj (g m) * kAct (density Ψ) g m).re := by
      intro m
      have h1 := Complex.re_le_norm (conj (h m) * g m)
      have h2 := Complex.re_le_norm (-(conj (g m) * kAct h V m))
      rw [norm_mul, Complex.norm_conj] at h1
      rw [norm_neg, norm_mul, Complex.norm_conj, Complex.neg_re] at h2
      rw [du_rate]
      nlinarith [sq_nonneg (‖h m‖ - ‖g m‖), sq_nonneg (‖g m‖ - ‖kAct h V m‖)]
    have hpos : 0 ≤ ∑' m, (conj (g m) * kAct (density Ψ) g m).re := by
      rw [← Complex.re_tsum hRs]
      exact du_re_kAct_density_nonneg hD hΨ hg
    have hsumE : ∑' m, ((1 + kSq m ^ 2) * ‖h m‖ ^ 2 + ‖g m‖ ^ 2)
        = normHsSq 2 h + ∑' m, ‖g m‖ ^ 2 := by
      rw [hh.tsum_add hs2]
      rfl
    have hG0 : 0 ≤ ∑' m, ‖g m‖ ^ 2 := tsum_nonneg fun m => sq_nonneg _
    have hCB : 0 ≤ CK * BV := mul_nonneg hCK0 hBV0
    calc ∑' m, du_rate Ψ h g V m
        ≤ ∑' m, (‖h m‖ ^ 2 + 3 * ‖g m‖ ^ 2 + 2 * ‖kAct h V m‖ ^ 2
          - 4 * (conj (g m) * kAct (density Ψ) g m).re) :=
          Summable.tsum_le_tsum hle hψs.of_norm (hPs.sub (hRe.mul_left 4))
      _ = ∑' m, ‖h m‖ ^ 2 + 3 * ∑' m, ‖g m‖ ^ 2 + 2 * ∑' m, ‖kAct h V m‖ ^ 2
          - 4 * ∑' m, (conj (g m) * kAct (density Ψ) g m).re := by
          rw [hPs.tsum_sub (hRe.mul_left 4), tsum_mul_left,
            (hs1.add (hs2.mul_left 3)).tsum_add (hK1s.mul_left 2),
            hs1.tsum_add (hs2.mul_left 3), tsum_mul_left, tsum_mul_left]
      _ ≤ (3 + 2 * (CK * BV)) * ∑' m, ((1 + kSq m ^ 2) * ‖h m‖ ^ 2 + ‖g m‖ ^ 2) := by
          rw [hsumE]
          nlinarith

/-! ## Uniform bounds along the solution -/

/-- Uniform bounds on `[0, T'']` for `Ψ ∈ L^∞H¹₂` and the data of Theorem 2.6 (`D ≤ 3`):
`h = ρ_Ψ - ρ` in `L^∞H²`, `g = -∇·j_Ψ - ∂ₜρ` in `L^∞H¹` and `ρ̂_Ψ` in `L^∞ℓ¹`. -/
theorem DensityData.du_uniform_bounds (hD : D ≤ 3)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T'' : ℝ} (hT'' : T'' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {B : ℝ} (hB : ∀ t ∈ Icc 0 T'', MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B) :
    ∃ Bh Bg A : ℝ, ∀ t ∈ Icc 0 T'',
      (MemHs 2 (density (Ψ t) - ρ t) ∧ normHsSq 2 (density (Ψ t) - ρ t) ≤ Bh) ∧
      (MemHs 1 (-divCurrent (Ψ t) - ρ' t) ∧ normHsSq 1 (-divCurrent (Ψ t) - ρ' t) ≤ Bg) ∧
      (Summable (fun m => ‖density (Ψ t) m‖) ∧ ∑' m, ‖density (Ψ t) m‖ ≤ A) := by
  have hI : ∀ t ∈ Icc 0 T'', t ∈ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hT''.2⟩
  obtain ⟨hρc, -, hρ'c, -, -⟩ := hdata.mem_D
  obtain ⟨Bρ, hBρ⟩ := hρc.bdd
  obtain ⟨Bρ', hBρ'⟩ := hρ'c.bdd
  obtain ⟨Cd, hCd0, hCd⟩ := du_density_bound (N := N) hD
  obtain ⟨Cj, hCj0, hCj⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨Cl, hCl0, hCl⟩ := du_l1_le_H2 (D := D) hD
  have hH12 : ∀ t ∈ Icc 0 T'', normH12Sq (Ψ t) ^ 2 ≤ B ^ 2 := fun t ht =>
    pow_le_pow_left₀ (du_normH12Sq_nonneg _) (hB t ht).2 2
  refine ⟨2 * (Cd * B ^ 2) + 2 * (2 * Bρ), 2 * (Cj * B ^ 2) + 2 * (2 * Bρ'),
    1 + Cl * (Cd * B ^ 2), fun t ht => ⟨?_, ?_, ?_⟩⟩
  · have h1 := hCd _ (hB t ht).1
    have h2 := hBρ t (hI t ht)
    have h3 : MemHs 2 (ρ t) := memHs_mono (by norm_num) h2.1
    have h4 := du_normHsSq_le_of_le (s := 2) (by norm_num) h2.1
    refine ⟨h1.1.sub h3, (du_normHsSq_sub_le h1.1 h3).trans ?_⟩
    have h5 := mul_le_mul_of_nonneg_left (hH12 t ht) hCd0
    linarith [h1.2, h2.2]
  · have h1 := hCj _ (hB t ht).1
    have h2 := hBρ' t (hI t ht)
    have h3 : MemHs 1 (ρ' t) := memHs_mono (by norm_num) h2.1
    have h4 := du_normHsSq_le_of_le (s := 1) (by norm_num) h2.1
    refine ⟨h1.1.neg.sub h3, (du_normHsSq_sub_le h1.1.neg h3).trans ?_⟩
    rw [du_normHsSq_neg]
    have h5 := mul_le_mul_of_nonneg_left (hH12 t ht) hCj0
    linarith [h1.2, h2.2]
  · have h1 := hCd _ (hB t ht).1
    obtain ⟨hs, hle⟩ := hCl _ h1.1
    refine ⟨hs, ?_⟩
    have h5 := mul_le_mul_of_nonneg_left (hH12 t ht) hCd0
    have h6 : Cl * normHsSq 2 (density (Ψ t)) ≤ Cl * (Cd * B ^ 2) :=
      mul_le_mul_of_nonneg_left (h1.2.trans h5) hCl0
    set x := ∑' m, ‖density (Ψ t) m‖
    nlinarith [sq_nonneg (x - 1)]

/-! ## The energy step of Lemma 3.10 -/

/-- **Lemma 3.10, the energy step, the former input `damped_unique`**: for `D ≤ 3`, Assumption 2.1
and the data of Theorem 2.6, the density mismatch `h = ρ_Ψ - ρ` of `Ψ` in the solution class, with
`∂ₜh = -∇·j_Ψ - ∂ₜρ`, `∂ₜ²h = -Δ²h - 2K_h V - 2K_{ρ_Ψ} ∂ₜh` (coefficientwise) and
`h(0) = ∂ₜh(0) = 0`, vanishes on `[0, T'']`. -/
theorem DensityData.damped_unique (hD : D ≤ 3) (_hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ T'' ∈ Ioc 0 T, ∀ (Ψ : ℝ → Wf N D) (V : ℝ → Fn D),
    InClass Ψ T'' → BddHs 2 V T'' → (∀ t ∈ Icc 0 T'', IsReal (V t)) →
    (∀ m, ∀ t ∈ Icc 0 T'',
      HasDerivWithinAt (fun u => density (Ψ u) m - ρ u m) (-divCurrent (Ψ t) m - ρ' t m)
        (Icc 0 T'') t) →
    (∀ m, ∀ t ∈ Icc 0 T'',
      HasDerivWithinAt (fun u => -divCurrent (Ψ u) m - ρ' u m)
        (-bilap (density (Ψ t) - ρ t) m - 2 * kAct (density (Ψ t) - ρ t) (V t) m
          - 2 * kAct (density (Ψ t)) (-divCurrent (Ψ t) - ρ' t) m)
        (Icc 0 T'') t) →
    density (Ψ 0) = ρ 0 → -divCurrent (Ψ 0) = ρ' 0 →
    ∀ t ∈ Icc 0 T'', density (Ψ t) = ρ t := by
  intro T'' hT'' Ψ V hcl hVb _hVr hd1 hd2 h0 h0'
  obtain ⟨-, ⟨B, hB⟩, -⟩ := hcl
  obtain ⟨BV, hBV⟩ := hVb
  obtain ⟨CK, hCK0, hCK⟩ := du_kAct_bound_H2 (D := D) hD
  obtain ⟨Bh, Bg, A, hbd⟩ := hdata.du_uniform_bounds hD hT'' hB
  have hBV'0 : 0 ≤ max BV 0 := le_max_right _ _
  have hstep : ∀ t ∈ Icc 0 T'', _ := fun t ht =>
    du_energy_step hD hCK0 hCK (hB t ht).1 (hbd t ht).1.1 (hbd t ht).2.1.1 (hBV t ht).1
      (hbd t ht).2.2.1 (hbd t ht).2.2.2 (hbd t ht).1.2 (hbd t ht).2.1.2 hBV'0
      ((hBV t ht).2.trans (le_max_left _ _))
  have hderI : ∀ m, ∀ t ∈ Icc 0 T'', HasDerivWithinAt
      (fun u => (1 + kSq m ^ 2) * ‖(density (Ψ u) - ρ u) m‖ ^ 2
        + ‖(-divCurrent (Ψ u) - ρ' u) m‖ ^ 2)
      (du_rate (Ψ t) (density (Ψ t) - ρ t) (-divCurrent (Ψ t) - ρ' t) (V t) m) (Icc 0 T'') t := by
    intro m t ht
    have hder := ((hd1 m t ht).norm_sq.const_mul (1 + kSq m ^ 2)).add (hd2 m t ht).norm_sq
    refine hder.congr_deriv ?_
    rw [Complex.inner, Complex.inner, du_rate]
    exact du_mode_identity (kSq m ^ 2) _ _ _ _
  have hIoo : ∀ t ∈ Ioo 0 T'', t ∈ Icc 0 T'' := fun t ht => Ioo_subset_Icc_self ht
  have hE := du_tsum_eq_zero_of_deriv
    (e := fun m u => (1 + kSq m ^ 2) * ‖(density (Ψ u) - ρ u) m‖ ^ 2
        + ‖(-divCurrent (Ψ u) - ρ' u) m‖ ^ 2)
    (φ := fun m t => du_rate (Ψ t) (density (Ψ t) - ρ t) (-divCurrent (Ψ t) - ρ' t) (V t) m)
    (fun m t ht => (hderI m t ht).continuousWithinAt)
    (fun m t ht => (hderI m t (hIoo t ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun m => by simp only [h0, h0', sub_self, Pi.zero_apply, norm_zero]; ring)
    (fun m t _ => by positivity)
    (fun t ht => (hstep t (hIoo t ht)).1) (fun t ht => (hstep t (hIoo t ht)).2.1)
    (fun t ht => (hstep t (hIoo t ht)).2.2)
  intro t ht
  funext m
  have hes : Summable fun m => (1 + kSq m ^ 2) * ‖(density (Ψ t) - ρ t) m‖ ^ 2
      + ‖(-divCurrent (Ψ t) - ρ' t) m‖ ^ 2 :=
    Summable.add (hbd t ht).1.1 (hbd t ht).2.1.1.summable_sq
  have hle : (1 + kSq m ^ 2) * ‖(density (Ψ t) - ρ t) m‖ ^ 2
      + ‖(-divCurrent (Ψ t) - ρ' t) m‖ ^ 2 ≤ 0 :=
    (hes.le_tsum m fun j _ => by positivity).trans_eq (hE t ht)
  have hw : 0 < 1 + kSq m ^ 2 := by positivity
  have hb := sq_nonneg ‖(-divCurrent (Ψ t) - ρ' t) m‖
  have ha := sq_nonneg ‖(density (Ψ t) - ρ t) m‖
  have hz : (1 + kSq m ^ 2) * ‖(density (Ψ t) - ρ t) m‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (mul_nonneg hw.le ha)
  have hz2 : ‖(density (Ψ t) - ρ t) m‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hw.ne'
  have hz3 : (density (Ψ t) - ρ t) m = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz2)
  rw [Pi.sub_apply, sub_eq_zero] at hz3
  exact hz3

end DFT.Continuum.Torus.TimeDependent.Density
