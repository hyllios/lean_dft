/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.MeasurePotential.NUcp
import DFT.Continuum.Line.Regularity.Positive

/-!
# Bosonic ground-state densities of measure potentials are positive

For `N` bosons with a measure potential `ν` and a continuous interaction `w`, the continuous density
`ρ̂` of a ground state is positive on `(0, 1)` (**`rhoHat_pos_bos`**).

The argument of `Line/Positive` (after Corso): if `ρ̂(t₀) = 0`, write `ρ̂ = g²` with `g ∈ H¹₀`;
then `g(t₀) = 0` and `ρ̂(t) = (g(t) - g(t₀))² ≤ |t - t₀| ∫ g'²` (`sq_sub_le_H10`), which is all the
slab estimate needs. So `Ψ_U = 1_U Ψ`, `U = {xᵢ < t₀ ∀ i}`, is an `H¹₀` state; the energy splits
(the mixed density of `Ψ_U` and `Ψ - Ψ_U` vanishes), and one of the two pieces is a ground state
vanishing on a set of positive measure, contradicting unique continuation (`gsN_ne_zero_bos`).
-/

namespace DFT.Continuum.Line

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
  set U := Uset (Finset.univ : Finset (Fin (n + 1))) t0
  have hmemU : ∀ x, x ∈ U ↔ ∀ i, x i < t0 := fun x => by
    simp [U, Uset, HalfT]
  set ΨU := U.indicator Ψ
  set ΨV := Ψ - ΨU
  have hVD : ΨV ∈ DomW τ n := (DomW τ n).sub_mem hΨ.1 hUD
  have hsplit : Ψ = ΨU + (1 : ℝ) • ΨV := by simp [ΨV]
  have hQ : QMN τ w ν Ψ = QMN τ w ν ΨU + QMN τ w ν ΨV := by
    rw [congrArg (QMN τ w ν) hsplit, QMN_expand hw ν hUD hVD, hcross_h0,
      rhoHat2_eq_zero hw hUD hVD hUV, map_zero]
    ring
  have hsq : ∀ (F : Cfg n → ℝ), ∫ x, F x ^ 2 ∂μN n = ip (μ := μN n) F F := fun F => by
    simp only [ip, sq]
  have hip : ip (μ := μN n) Ψ Ψ = ip (μ := μN n) ΨU ΨU + ip (μ := μN n) ΨV ΨV := by
    have hcross_ip : ip (μ := μN n) ΨU ΨV = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun x => by simp [hUV x])
    rw [congrArg (fun φ => ip (μ := μN n) φ φ) hsplit]
    rw [ip_expand (S := settingW τ n w hw) hUD hVD, hcross_ip]; ring
  set E := QMN τ w ν Ψ
  have hge : ∀ φ ∈ DomW τ n, E * ip (μ := μN n) φ φ ≤ QMN τ w ν φ := fun φ hφ => by
    rw [← hsq]; exact EN_mul_le hw hΨ hφ
  have hp1 : ip (μ := μN n) Ψ Ψ = 1 := by rw [← hsq]; exact hΨ.2.1
  have h1 := hge ΨU hUD
  have h2 := hge ΨV hVD
  have hQU : QMN τ w ν ΨU = E * ip (μ := μN n) ΨU ΨU := by
    have : E = E * ip (μ := μN n) Ψ Ψ := by rw [hp1, mul_one]
    rw [hip] at this; linarith
  have hipU0 : 0 ≤ ip (μ := μN n) ΨU ΨU := integral_nonneg fun x => mul_self_nonneg _
  have hPV : 0 < μN n (Set.pi univ fun j : Fin (n + 1) =>
      Ioo (if j = 0 then t0 else 0) 1) :=
    pos_measure_pi (fun j => by split_ifs <;> linarith [ht0.1])
      (fun j => by split_ifs <;> linarith [ht0.2]) (fun _ => le_rfl)
  have hPU : 0 < μN n (Set.pi univ fun _ : Fin (n + 1) => Ioo 0 t0) :=
    pos_measure_pi (fun _ => le_rfl) (fun _ => ht0.1) (fun _ => ht0.2.le)
  rcases hipU0.lt_or_eq with hpos | hzero
  · -- the normalised `Ψ_U` is a ground state vanishing on `{x₀ > t₀}`
    set c := 1 / √(ip (μ := μN n) ΨU ΨU)
    have hc2 : c ^ 2 = 1 / ip (μ := μN n) ΨU ΨU := by
      rw [div_pow, Real.sq_sqrt hpos.le, one_pow]
    have hcD : c • ΨU ∈ DomW τ n := Submodule.smul_mem _ c hUD
    have hcn : ∫ x, (c • ΨU) x ^ 2 ∂μN n = 1 := by
      rw [hsq]; simp only [ip, Pi.smul_apply, smul_eq_mul]
      rw [show (fun x => c * ΨU x * (c * ΨU x)) = fun x => c ^ 2 * (ΨU x * ΨU x) from
        funext fun x => by ring, integral_const_mul, hc2]
      exact one_div_mul_cancel hpos.ne'
    have hGS : IsGSN τ w ν (c • ΨU) := ⟨hcD, hcn, fun φ hφ hφn => by
      rw [QMN_smul hw ν hUD, hQU, hc2]
      have := hge φ hφ
      rw [← hsq, hφn, mul_one] at this
      field_simp; linarith⟩
    refine not_ae_ne_of_zero_on hPV (fun x hx => ?_) (hucp _ hGS)
    have hx0 : ¬ x 0 < t0 := by
      have := hx 0 trivial; simp only [↓reduceIte] at this; exact not_lt.2 this.1.le
    have hxU : x ∉ U := fun h => hx0 ((hmemU x).1 h 0)
    simp [ΨU, hxU]
  · -- `Ψ_U = 0`, so `Ψ = 0` on `U`
    have hz : ΨU =ᵐ[μN n] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (ΨU x))
        (int_mul_L2 hUD.1 hUD.1)).1 hzero.symm
      filter_upwards [this] with x hx
      exact mul_self_eq_zero.1 hx
    have hucp' := hucp _ hΨ
    have hP : μN n (Set.pi univ fun _ : Fin (n + 1) => Ioo 0 t0) = 0 := by
      have : μN n {x | ¬ (Ψ x ≠ 0 ∧ ΨU x = 0)} = 0 := ae_iff.1 (hucp'.and hz)
      refine measure_mono_null (fun x hx => ?_) this
      intro ⟨h1, h2⟩
      have hxU : x ∈ U := (hmemU x).2 fun i => (hx i trivial).2
      simp only [ΨU, indicator_of_mem hxU] at h2
      exact h1 h2
    exact hPU.ne' hP

/-- **The density of a bosonic ground state of a measure potential is positive on `(0, 1)`.** -/
theorem rhoHat_pos_bos (hw : Continuous w) {ν : PotM} {Ψ : Cfg n → ℝ} (hΨ : IsGSN .bos w ν Ψ)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1) : 0 < iccExt (rhoHat .bos Ψ) t0 :=
  rhoHat_pos_of_ucp hw (fun _ h => gsN_ne_zero_bos hw h) hΨ ht0

end DFT.Continuum.Line
