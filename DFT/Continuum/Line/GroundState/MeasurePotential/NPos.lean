/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.MeasurePotential.NUcp
import DFT.Continuum.Line.GroundState.Regularity.Positive

/-!
# Bosonic ground-state densities of measure potentials are positive

For `N` bosons with a measure potential `ν` and a continuous interaction `w`, the continuous density
`ρ̂` of a ground state is positive on `(0, 1)` (**`rhoHat_pos_bos`**).

The argument of `Line/GroundState/Regularity/Positive` (after Corso): if `ρ̂(t₀) = 0`, write `ρ̂ = g²` with `g ∈ H¹₀`;
then `g(t₀) = 0` and `ρ̂(t) = (g(t) - g(t₀))² ≤ |t - t₀| ∫ g'²` (`sq_sub_le_H10`), which is all the
slab estimate needs. So `Ψ_U = 1_U Ψ`, `U = {xᵢ < t₀ ∀ i}`, is an `H¹₀` state; the energy splits
(the mixed density of `Ψ_U` and `Ψ - Ψ_U` vanishes), and one of the two pieces is a ground state
vanishing on a set of positive measure, contradicting unique continuation (`gsN_ne_zero_bos`).
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set SturmLiouville Real Filter Topology

variable {n : ℕ} {w : Cfg n → ℝ}

/-- `(g(b) - g(a))² ≤ |b - a| ∫ g'²` for `g ∈ H¹₀`. -/
lemma sq_sub_le_H10 {g : ℝ → ℝ} (hg : H10 g) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : (g b - g a) ^ 2 ≤ |b - a| * kinM g :=
  sq_sub_le_kinM hg.1 hg.2.2.2 ha hb

/-- The mixed density of states with disjoint supports vanishes. -/
lemma rhoHat2_eq_zero (hw : Continuous w) {τ : Stat} {Φ Ψ : Cfg n → ℝ} (hΦ : Φ ∈ DomW τ n)
    (hΨ : Ψ ∈ DomW τ n) (h : ∀ x, Φ x * Ψ x = 0) : rhoHat2 τ Φ Ψ = 0 :=
  pot_eq_of_integral fun v => by
    rw [int_rhoHat2 hw hΦ hΨ]
    simp [pf, h, SturmLiouville.iccExt]

/-- **Given unique continuation, the density of a ground state of a measure potential is positive
on `(0, 1)`.** -/
theorem rhoHat_pos_of_ucp (hw : Continuous w) {τ : Stat} {ν : PotM}
    (hucp : ∀ Φ : Cfg n → ℝ, IsGSN τ w ν Φ → ∀ᵐ x ∂μN n, Φ x ≠ 0) {Ψ : Cfg n → ℝ}
    (hΨ : IsGSN τ w ν Ψ) {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1) : 0 < iccExt (rhoHat τ Ψ) t0 := by
  have ht0I := Ioo_subset_Icc_self ht0
  set g := gN τ Ψ
  have hg : H10 g := h10_gN Ψ
  set K := iccExt (rhoHat τ Ψ)
  have hKg : ∀ t ∈ Icc (0 : ℝ) 1, K t = g t ^ 2 := fun t ht => ext_rhoHat ht
  have hK0 : 0 ≤ K t0 := by rw [hKg t0 ht0I]; positivity
  by_contra hcon
  have hKt0 : K t0 = 0 := le_antisymm (not_lt.1 hcon) hK0
  have hg0 : g t0 = 0 := by rw [hKg t0 ht0I] at hKt0; exact pow_eq_zero_iff two_ne_zero |>.1 hKt0
  -- `K(t) ≤ L |t - t₀|` near `t₀`
  set η := min t0 (1 - t0)
  have hη : 0 < η := lt_min ht0.1 (by linarith [ht0.2])
  set L := kinM g
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hKle : ∀ t, |t - t0| ≤ η → K t ≤ L * |t - t0| := fun t ht => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rw [abs_le] at ht
      constructor <;> linarith [min_le_left t0 (1 - t0), min_le_right t0 (1 - t0)]
    rw [hKg t htI]
    have := sq_sub_le_H10 hg ht0I htI
    rw [hg0, sub_zero] at this
    linarith [mul_comm L |t - t0|]
  have hρ : ∀ v : C01, dens (settingW τ n w hw) Ψ v = ∫ t, iccExt v t * K t ∂vol01 := fun v =>
    (int_rhoHat hw hΨ.1 v).symm
  have hKi : Integrable K vol01 :=
    (continuous_iccExt _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨hUD, hUV, hcross_h0⟩ := cut_state hw hΨ.1 hρ hKi ht0 hη hL hKle
  set ΨU := (Uset Finset.univ t0).indicator Ψ
  have hVD : Ψ - ΨU ∈ DomW τ n := (DomW τ n).sub_mem hΨ.1 hUD
  have hQ : QMN τ w ν Ψ = QMN τ w ν ΨU + QMN τ w ν (Ψ - ΨU) := by
    rw [congrArg (QMN τ w ν) (show Ψ = ΨU + (1 : ℝ) • (Ψ - ΨU) by simp),
      QMN_expand hw ν hUD hVD, hcross_h0, rhoHat2_eq_zero hw hUD hVD hUV, map_zero]
    ring
  set E := QMN τ w ν Ψ
  have hge : ∀ φ ∈ DomW τ n, E * ∫ x, φ x ^ 2 ∂μN n ≤ QMN τ w ν φ := fun φ hφ =>
    EN_mul_le hw hΨ hφ
  refine false_of_split ht0 hΨ.1 (by rw [hΨ.2.1]; exact one_pos) hUD rfl hQ
    (by rw [hΨ.2.1, mul_one]) hge fun φ hφ hφ0 _ hQφ => ?_
  -- the normalised `φ` is a ground state
  have hpos : 0 < ∫ x, φ x ^ 2 ∂μN n := by
    refine (integral_nonneg fun x => sq_nonneg (φ x)).lt_of_ne fun h => hφ0 ?_
    have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (φ x))
      (by simpa [sq] using int_mul_L2 hφ.1 hφ.1)).1 h.symm
    filter_upwards [this] with x hx
    exact pow_eq_zero_iff two_ne_zero |>.1 hx
  set c := 1 / √(∫ x, φ x ^ 2 ∂μN n)
  have hc2 : c ^ 2 = 1 / ∫ x, φ x ^ 2 ∂μN n := by
    rw [div_pow, Real.sq_sqrt hpos.le, one_pow]
  have hGS : IsGSN τ w ν (c • φ) := by
    refine ⟨Submodule.smul_mem _ c hφ, ?_, fun χ hχ hχn => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [integral_const_mul, hc2, one_div_mul_cancel hpos.ne']
    · rw [QMN_smul hw ν hφ, hQφ, hc2]
      have := hge χ hχ
      rw [hχn, mul_one] at this
      field_simp; linarith
  exact (hucp _ hGS).mono fun x hx h => hx (by simp [h])

/-- **The density of a bosonic ground state of a measure potential is positive on `(0, 1)`.** -/
theorem rhoHat_pos_bos (hw : Continuous w) {ν : PotM} {Ψ : Cfg n → ℝ} (hΨ : IsGSN .bos w ν Ψ)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1) : 0 < iccExt (rhoHat .bos Ψ) t0 :=
  rhoHat_pos_of_ucp hw (fun _ h => gsN_ne_zero_bos hw h) hΨ ht0

end DFT.Continuum.Line.GroundState
