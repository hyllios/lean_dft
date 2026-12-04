/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Solution
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Unique
import QM.ManyBody.Torus.ContinuityEq
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.NonlinearPotential
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Energy
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.ForceBalance
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.Energy
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Continuity
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.VPsiCont
import ForMathlib.Analysis.ODE.EnergyBounds

/-!
# Theorem 2.6 of Lauritsen–Lewin–Oldenburg

The logical architecture of the proof of Theorem 2.6 of arXiv:2611.22942 (Sec. 3.5–3.7), from the
hypotheses of the theorem only (`D ≤ 3`, `VeeAssumption Vee`, `DensityData`), using the analytic
results proved in this repository: the uniqueness part of Lemma 3.2, `DensityData.invert_K_unique`,
the continuity equation (2.3), `continuity_equation`, the force balance [LLO26a, Prop. 5.1],
`force_balance_eq`, Lemma 3.5 (3.3)–(3.4), `DensityData.vpsi_continuous`, Lemma 3.9 (with
3.6–3.8), `DensityData.nls_exists`, the energy steps of Lemmas 3.10 and 3.11,
`DensityData.damped_unique` and `DensityData.nls_energy`, and Lemma 3.12,
`DensityData.regularity`:

* `density_eq_of_isNLS` (Lemma 3.10): solutions of the `U_Ψ` equation (2.8) reproduce `ρ`.
  The damped equation for `h = ρ_Ψ - ρ` is derived here from the continuity equation and the force
  balance and the definition of `V_Ψ`; its energy (uniqueness) step is `DensityData.damped_unique`.
* `nlsPot_eq` : along such solutions `U_Ψ = V_Ψ`, so they also solve (2.6) and the linear equation.
* `isNLSV_of_reproduces` (Sec. 3.7, uniqueness): an admissible potential that reproduces `ρ` is
  `V_Ψ̃` for its own solution `Ψ̃`.
* `eq_of_isNLSV` (Lemma 3.11): two solutions of (2.6) with density `ρ` coincide (Grönwall).
* `inverse_problem` (**Theorem 2.6**).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set

variable {D N : ℕ} [NeZero N]

variable {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-! ## Coefficientwise derivatives of the density data -/

private theorem Icc_subset_of_mem_Ioc {T' : ℝ} (hT' : T' ∈ Ioc 0 T) : Icc 0 T' ⊆ Icc 0 T :=
  Icc_subset_Icc le_rfl hT'.2

/-- `∂ₜρ̂(t, k) = ρ̂'(t, k)` on `[0,T']`. -/
theorem DensityData.hasDerivWithinAt_ρ (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {T' : ℝ} (hT' : T' ∈ Ioc 0 T) (m : Mom D) :
    ∀ t ∈ Icc 0 T', HasDerivWithinAt (fun u => ρ u m) (ρ' t m) (Icc 0 T') t := by
  obtain ⟨h4, hd1, -, -, -⟩ := hdata.mem_D
  intro t ht
  exact (hasDerivWithinAt_coeff hd1 (fun u hu => memHs_mono (by norm_num) (h4.1 u hu)) m t
    (Icc_subset_of_mem_Ioc hT' ht)).mono (Icc_subset_of_mem_Ioc hT')

/-- `∂ₜρ̂'(t, k) = ρ̂''(t, k)` on `[0,T']`. -/
theorem DensityData.hasDerivWithinAt_ρ' (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {T' : ℝ} (hT' : T' ∈ Ioc 0 T) (m : Mom D) :
    ∀ t ∈ Icc 0 T', HasDerivWithinAt (fun u => ρ' u m) (ρ'' t m) (Icc 0 T') t := by
  obtain ⟨-, -, hc2, hd2, -⟩ := hdata.mem_D
  intro t ht
  exact (hasDerivWithinAt_coeff hd2 (fun u hu => memHs_mono (by norm_num) (hc2.1 u hu)) m t
    (Icc_subset_of_mem_Ioc hT' ht)).mono (Icc_subset_of_mem_Ioc hT')

/-- Along a solution with real `L²` potential reproducing `ρ` on `[0,T']`, `-∇·j_Ψ = ∂ₜρ`. -/
theorem divCurrent_eq_of_density (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {W : ℝ → Fn D} {Ψ : ℝ → Wf N D} (hW : ∀ t ∈ Icc 0 T', IsReal (W t) ∧ MemHs 0 (W t))
    (hsol : IsSolution Vee W Ψ₀ T' Ψ) (hdens : ∀ t ∈ Icc 0 T', density (Ψ t) = ρ t) :
    ∀ t ∈ Icc 0 T', -divCurrent (Ψ t) = ρ' t := by
  intro t ht
  funext m
  have h1 := continuity_equation hD hVee hW hsol m t ht
  have h2 : HasDerivWithinAt (fun u => density (Ψ u) m) (ρ' t m) (Icc 0 T') t :=
    (hdata.hasDerivWithinAt_ρ hT' m t ht).congr (fun u hu => by rw [hdens u hu])
      (by rw [hdens t ht])
  exact ((uniqueDiffOn_Icc hT'.1) t ht).eq_deriv _ h1 h2

/-- The potential `U_Ψ` of a solution of (2.8) is real and in `L²`. -/
theorem nlsPot_real_memHs (hD : D ≤ 3) (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {T' : ℝ} (hT' : T' ∈ Ioc 0 T) {Ψ : ℝ → Wf N D} {V : ℝ → Fn D}
    (hΨ : IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V) :
    ∀ t ∈ Icc 0 T', IsReal (nlsPot V ρ' Ψ t) ∧ MemHs 0 (nlsPot V ρ' Ψ t) := by
  obtain ⟨⟨-, ⟨B, hB⟩, -⟩, -, hV, -⟩ := hΨ
  intro t ht
  have htT := Icc_subset_of_mem_Ioc hT' ht
  refine ⟨((hV t ht).1.sub (isReal_divCurrent _)).sub
      (InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real t htT).1, ?_⟩
  exact ((memHs_mono (Nat.zero_le _) (hV t ht).2.1).sub
    (divCurrent_memHs_zero hD (hB t ht).1)).sub
    (memHs_mono (Nat.zero_le _) (hdata.mem_D.2.2.1.1 t htT))

/-- **Lemma 3.10**: a solution of (2.8) reproduces the density. -/
theorem density_eq_of_isNLS (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V) :
    ∀ t ∈ Icc 0 T', density (Ψ t) = ρ t := by
  have hW := nlsPot_real_memHs hD hdata hT' hΨ
  obtain ⟨hcl, hbdd, hV, hsol⟩ := hΨ
  obtain ⟨B, hB⟩ := hcl.2.1
  refine hdata.damped_unique hD hVee T' hT' Ψ V hcl hbdd (fun t ht => (hV t ht).1)
    (fun m t ht => (continuity_equation hD hVee hW hsol m t ht).sub
      (hdata.hasDerivWithinAt_ρ hT' m t ht))
    (fun m t ht => ?_) ?_ ?_
  · have htT := Icc_subset_of_mem_Ioc hT' ht
    have hfb := (force_balance_eq hD hVee hdata.symm hW hsol m t ht).sub
      (hdata.hasDerivWithinAt_ρ' hT' m t ht)
    convert hfb using 1
    have hρΨ : MemHs 1 (density (Ψ t)) :=
      memHs_mono (by norm_num) (density_memHs_two hD (hB t ht).1)
    have hρt : MemHs 1 (ρ t) := memHs_mono (by norm_num) (hdata.mem_D.1.1 t htT)
    have hVt : MemHs 0 (V t) := memHs_mono (Nat.zero_le _) (hV t ht).2.1
    have hh' : MemHs 0 (-divCurrent (Ψ t) - ρ' t) :=
      (divCurrent_memHs_zero hD (hB t ht).1).neg.sub
        (memHs_mono (Nat.zero_le _) (hdata.mem_D.2.2.1.1 t htT))
    have hsplit : nlsPot V ρ' Ψ t = V t + (-divCurrent (Ψ t) - ρ' t) := by
      simp only [nlsPot]; abel
    have hK1 := congrFun (kAct_add_right hρΨ hVt hh') m
    have hK2 := congrFun (kAct_sub_left hρΨ hρt hVt) m
    have hvpsi := (hV t ht).2.2.2 m
    rw [hsplit, hK1]
    simp only [Pi.add_apply, Pi.sub_apply] at hK2 ⊢
    rw [← hK2]
    simp only [bilap, Pi.sub_apply] at hvpsi ⊢
    linear_combination hvpsi
  · rw [hsol.2.1, hdata.init_density]
  · rw [hsol.2.1, hdata.init_current]

/-- Along a solution of (2.8), `∇·j_Ψ = -∂ₜρ`, hence `U_Ψ = V_Ψ`. -/
theorem nlsPot_eq (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V) :
    ∀ t ∈ Icc 0 T', nlsPot V ρ' Ψ t = V t := by
  have hfac := divCurrent_eq_of_density hD hVee hdata hT'
    (nlsPot_real_memHs hD hdata hT' hΨ) hΨ.2.2.2 (density_eq_of_isNLS hD hVee hdata hT' hΨ)
  intro t ht
  simp only [nlsPot]
  rw [← hfac t ht]
  abel

/-- **Lemma 3.13**: the solution of (2.8) is in `C⁰H¹₂`, and `V_Ψ` in `C⁰H²`. -/
theorem isNLSV_of_isNLS (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : IsNLS Vee ρ ρ' ρ'' Ψ₀ T' Ψ V) :
    IsNLSV Vee ρ ρ'' Ψ₀ T' Ψ V ∧ ContH12 Ψ T' ∧ ContHs 2 V T' := by
  have heq := nlsPot_eq hD hVee hdata hT' hΨ
  have hdens := density_eq_of_isNLS hD hVee hdata hT' hΨ
  obtain ⟨hcl, hbdd, hV, hsol⟩ := hΨ
  have hsolV : IsSolution Vee V Ψ₀ T' Ψ := hsol.congr heq
  have hreg : ContH12 Ψ T' :=
    hdata.regularity hD hVee T' hT' V Ψ hbdd (fun t ht => (hV t ht).1) hsolV hdens
  exact ⟨⟨hcl, hbdd, hV, hsolV⟩, hreg,
    hdata.vpsi_continuous hD hVee T' hT' Ψ V hreg (fun t ht => (hV t ht).2)⟩

/-- **Sec. 3.7, uniqueness step**: an admissible potential reproducing `ρ` is `V_Ψ̃` for its
solution `Ψ̃`, which therefore solves (2.6). -/
theorem isNLSV_of_reproduces (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {W : ℝ → Fn D} (hW : AdmissiblePot W T') {Ψ : ℝ → Wf N D} (hsol : IsSolution Vee W Ψ₀ T' Ψ)
    (hdens : ∀ t ∈ Icc 0 T', density (Ψ t) = ρ t) :
    IsNLSV Vee ρ ρ'' Ψ₀ T' Ψ W := by
  have hbdd : BddHs 2 W T' := hW.1.bdd
  have hreal : ∀ t ∈ Icc 0 T', IsReal (W t) := fun t ht => (hW.2 t ht).1
  have hreg : ContH12 Ψ T' := hdata.regularity hD hVee T' hT' W Ψ hbdd hreal hsol hdens
  obtain ⟨hc, -, Ψ', hder, hcont, -⟩ := id hsol
  have hcl : InClass Ψ T' := ⟨hc, hreg.bdd, Ψ', hder, hcont⟩
  have hWL2 : ∀ t ∈ Icc 0 T', IsReal (W t) ∧ MemHs 0 (W t) :=
    fun t ht => ⟨hreal t ht, memHs_mono (Nat.zero_le _) (hW.1.1 t ht)⟩
  have hfac := divCurrent_eq_of_density hD hVee hdata hT' hWL2 hsol hdens
  refine ⟨hcl, hbdd, fun t ht => ⟨hreal t ht, hW.1.1 t ht, (hW.2 t ht).2, fun m => ?_⟩, hsol⟩
  have h1 := force_balance_eq hD hVee hdata.symm hWL2 hsol m t ht
  have h2 : HasDerivWithinAt (fun u => -divCurrent (Ψ u) m) (ρ'' t m) (Icc 0 T') t :=
    (hdata.hasDerivWithinAt_ρ' hT' m t ht).congr
      (fun u hu => by rw [← hfac u hu]; rfl) (by rw [← hfac t ht]; rfl)
  have h3 := ((uniqueDiffOn_Icc hT'.1) t ht).eq_deriv _ h1 h2
  rw [hdens t ht] at h3
  linear_combination -h3

/-- **Lemma 3.11**: two solutions of (2.6) reproducing `ρ` coincide. -/
theorem eq_of_isNLSV (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ Ψ' : ℝ → Wf N D} {V V' : ℝ → Fn D} (hΨ : IsNLSV Vee ρ ρ'' Ψ₀ T' Ψ V)
    (hΨ' : IsNLSV Vee ρ ρ'' Ψ₀ T' Ψ' V')
    (hdens : ∀ t ∈ Icc 0 T', density (Ψ t) = ρ t ∧ density (Ψ' t) = ρ t) :
    ∀ t ∈ Icc 0 T', Ψ t = Ψ' t := by
  obtain ⟨C, K, E', -, hrest⟩ := hdata.nls_energy hD hVee T' hT' Ψ Ψ' V V' hΨ hΨ' hdens
  set E : ℝ → ℝ := fun t =>
    (innerN (Ψ t - Ψ' t) (hamAct Vee 0 (Ψ t - Ψ' t))).re + K * normL2SqN (Ψ t - Ψ' t) with hEdef
  obtain ⟨hEc, hE', hbound, hle⟩ := hrest
  have hδ0 : Ψ 0 - Ψ' 0 = 0 := by rw [hΨ.2.2.2.2.1, hΨ'.2.2.2.2.1, sub_self]
  have hE0 : E 0 = 0 := by
    simp only [hEdef, hδ0]
    simp [innerN, normL2SqN]
  have hnonneg : ∀ t ∈ Icc 0 T', 0 ≤ E t :=
    fun t ht => (tsum_nonneg fun _ => sq_nonneg _).trans (hle t ht)
  have hzero := ForMathlib.eq_zero_of_deriv_le_mul hEc hE' hbound hnonneg hE0
  intro t ht
  have h0 : normL2SqN (Ψ t - Ψ' t) = 0 :=
    le_antisymm ((hle t ht).trans (hzero t ht).le) (tsum_nonneg fun _ => sq_nonneg _)
  have hw : ∀ pv : Fin N → Mom D, 0 ≤ 1 + kSqN pv ^ 2 :=
    fun pv => by have := pow_nonneg (kSqN_nonneg pv) 2; linarith
  have hs2 : Summable fun pv => (1 + kSqN pv ^ 2) * ‖(Ψ t - Ψ' t) pv‖ ^ 2 :=
    summable_weighted_sub hw (hΨ.1.1.1 t ht) (hΨ'.1.1.1 t ht)
  have hs : Summable fun pv => ‖(Ψ t - Ψ' t) pv‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun pv => le_mul_of_one_le_left (sq_nonneg _)
        (by have := pow_nonneg (kSqN_nonneg pv) 2; linarith)) hs2
  have hsum : HasSum (fun pv => ‖(Ψ t - Ψ' t) pv‖ ^ 2) 0 := by
    have := hs.hasSum
    rwa [show ∑' pv, ‖(Ψ t - Ψ' t) pv‖ ^ 2 = 0 from h0] at this
  have hz := (hasSum_zero_iff_of_nonneg fun _ => sq_nonneg _).mp hsum
  funext pv
  have := congrFun hz pv
  simp only [Pi.zero_apply, Pi.sub_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, norm_eq_zero] at this
  exact sub_eq_zero.mp this

/-- **Theorem 2.6** (the inverse problem): for `D ≤ 3`, an
interaction satisfying Assumption 2.1 and data as in the theorem, there are `0 < T' ≤ T` and a
unique real, mean-zero `V ∈ C⁰([0,T']; H²)` whose Schrödinger evolution from `Ψ₀` has density
`ρ(t)` on `[0,T']`. -/
theorem inverse_problem (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    InverseProblem Vee Ψ₀ ρ T := by
  obtain ⟨T', hT', Ψ, V, hΨ⟩ := hdata.nls_exists hD hVee
  obtain ⟨hnlsv, -, hcV⟩ := isNLSV_of_isNLS hD hVee hdata hT' hΨ
  have hdens := density_eq_of_isNLS hD hVee hdata hT' hΨ
  refine ⟨T', hT', V, ⟨hcV, fun t ht => ⟨(hnlsv.2.2.1 t ht).1, (hnlsv.2.2.1 t ht).2.2.1⟩⟩,
    ⟨Ψ, hnlsv.2.2.2, hdens⟩, ?_⟩
  rintro V' hV' ⟨Ψ', hsol', hdens'⟩ t ht
  have hnlsv' := isNLSV_of_reproduces hD hVee hdata hT' hV' hsol' hdens'
  have heq := eq_of_isNLSV hD hVee hdata hT' hnlsv hnlsv'
    (fun t ht => ⟨hdens t ht, hdens' t ht⟩) t ht
  have hv1 := (hnlsv.2.2.1 t ht).2
  have hv2 := (hnlsv'.2.2.1 t ht).2
  rw [← heq] at hv2
  have hK : kAct (ρ t) (V' t) = kAct (ρ t) (V t) := by
    funext m
    linear_combination (hv2.2.2 m - hv1.2.2 m) / 2
  exact DensityData.invert_K_unique hD hdata t (Icc_subset_of_mem_Ioc hT' ht) (V' t) (V t) hv2.1
    hv1.1 hv2.2.1 hv1.2.1 hK

end DFT.Continuum.Torus.TimeDependent.Density
