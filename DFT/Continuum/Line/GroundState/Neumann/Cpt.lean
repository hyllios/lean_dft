/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.Neumann.ND

/-!
# The ground-state energy and the converse of Hellmann–Feynman

* `gsEH`: the ground-state energy `E(v)`; `gsEH_le`, `gsEH_of_isGSNH`, `isGSNH_of_le`.
* **`rhoE_eq_of_supergrad`**: if `ρ ∈ H¹` is a supergradient of `E` at `v`, that is
  `E(v') ≤ E(v) + (v' - v)(ρ)` for all `v'`, then `ρ` is the ground-state density of `v`. Along
  `v + t u`, `t → 0`, the ground states converge (up to a subsequence) to a ground state of `v`,
  which is unique, so `u(ρ_GS) ≤ u(ρ)` for every `u`.
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set Box SturmLiouville Real Filter Topology Sine

variable {n : ℕ}

/-! ### The ground-state energy -/

/-- The form-bound constant as a function of `‖v‖`. -/
noncomputable def cHr (R : ℝ) : ℝ := (R + 4 * R ^ 2) * (2 + 4 * (R + 4 * R ^ 2))

lemma cH_le_cHr {v : PotH} {R : ℝ} (h : ‖v‖ ≤ R) : cH v ≤ cHr R := by
  have h0 := norm_nonneg v
  unfold cH cHr
  have h1 : ‖v‖ + 4 * ‖v‖ ^ 2 ≤ R + 4 * R ^ 2 := by nlinarith
  have h2 : 0 ≤ ‖v‖ + 4 * ‖v‖ ^ 2 := by positivity
  exact mul_le_mul h1 (by linarith) (by positivity) (le_trans h2 h1)

variable (τ : Stat) (w : Cfg n → ℝ)

/-- **The ground-state energy** `E(v)`. -/
noncomputable def gsEH (v : PotH) : ℝ :=
  sInf {e | ∃ Φ ∈ DomN τ n, ∫ x, Φ x ^ 2 ∂μN n = 1 ∧ QNH τ w v Φ = e}

variable {τ w}

lemma bddBelow_QNH (hw : Continuous w) (v : PotH) :
    BddBelow {e | ∃ Φ ∈ DomN τ n, ∫ x, Φ x ^ 2 ∂μN n = 1 ∧ QNH τ w v Φ = e} := by
  obtain ⟨C, hC⟩ := QNH_ge (τ := τ) hw v
  exact ⟨-C, fun e ⟨Φ, hΦ, hn, he⟩ => by
    rw [← he]; have := hC Φ hΦ hn; linarith [kinN_nonneg Φ]⟩

lemma gsEH_le (hw : Continuous w) {v : PotH} {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomN τ n)
    (hn : ∫ x, Φ x ^ 2 ∂μN n = 1) : gsEH τ w v ≤ QNH τ w v Φ :=
  csInf_le (bddBelow_QNH hw v) ⟨Φ, hΦ, hn, rfl⟩

lemma gsEH_of_isGSNH (hw : Continuous w) {v : PotH} {Ψ : Cfg n → ℝ} (h : IsGSNH τ w v Ψ) :
    gsEH τ w v = QNH τ w v Ψ :=
  le_antisymm (gsEH_le hw h.1 h.2.1)
    (le_csInf ⟨_, Ψ, h.1, h.2.1, rfl⟩ fun _ ⟨Φ, hΦ, hn, he⟩ => he ▸ h.2.2 Φ hΦ hn)

lemma isGSNH_of_le (hw : Continuous w) {v : PotH} {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomN τ n)
    (hn : ∫ x, Ψ x ^ 2 ∂μN n = 1) (h : QNH τ w v Ψ ≤ gsEH τ w v) : IsGSNH τ w v Ψ :=
  ⟨hΨ, hn, fun _ hΦ hΦn => h.trans (gsEH_le hw hΦ hΦn)⟩

lemma QNH_add_smul (v u : PotH) (t : ℝ) (Φ : Cfg n → ℝ) :
    QNH τ w (v + t • u) Φ = QNH τ w v Φ + t * u (rhoE τ Φ) := by
  simp only [QNH, add_apply, smul_apply, smul_eq_mul]
  ring

/-- A uniform kinetic bound for normalised states below a given energy. -/
lemma kinN_le_of_QNH {v : PotH} {R : ℝ} (hR : ‖v‖ ≤ R) {B : ℝ}
    (hB : ∀ᵐ x ∂μN n, ‖w x‖ ≤ B) {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomN τ n)
    (hn : ∫ x, Φ x ^ 2 ∂μN n = 1) {E : ℝ} (hE : QNH τ w v Φ ≤ E) :
    kinN Φ ≤ 2 * (E + B + cHr R * (n + 1)) := by
  have h1 := abs_v_rhoE_le v hΦ
  rw [hn, mul_one] at h1
  have h2 := abs_int_w_le hB hΦ.1 hn
  have h3 : cH v * (n + 1) ≤ cHr R * (n + 1) :=
    mul_le_mul_of_nonneg_right (cH_le_cHr hR) (by positivity)
  rw [QNH] at hE
  linarith [neg_abs_le (v (rhoE τ Φ)), neg_abs_le (∫ x, w x * (Φ x * Φ x) ∂μN n)]

/-! ### The converse of Hellmann–Feynman -/

/-- **Every supergradient of `E` at `v` is the ground-state density of `v`.** -/
theorem rhoE_eq_of_supergrad (hw : Continuous w) {v : PotH} {ρ : H1E}
    (hsup : ∀ v' : PotH, gsEH τ w v' ≤ gsEH τ w v + (v' - v) ρ) {Ψ : Cfg n → ℝ}
    (hΨ : IsGSNH τ w v Ψ) : rhoE τ Ψ = ρ := by
  obtain ⟨B, hB⟩ := ae_bound_cont (n := n) hw
  have key : ∀ u : PotH, u (rhoE τ Ψ) ≤ u ρ := by
    intro u
    set t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have ht : ∀ k, 0 < t k := fun k => by positivity
    have ht1 : ∀ k, t k ≤ 1 := fun k => by
      simp only [t]; rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose Φ hΦ using fun k => exists_isGSNH τ hw (v + t k • u)
    have hEk : ∀ k, gsEH τ w (v + t k • u) = QNH τ w v (Φ k) + t k * u (rhoE τ (Φ k)) :=
      fun k => by rw [gsEH_of_isGSNH hw (hΦ k), QNH_add_smul]
    have hsupk : ∀ k, gsEH τ w (v + t k • u) ≤ gsEH τ w v + t k * u ρ := fun k => by
      have := hsup (v + t k • u)
      simpa only [add_sub_cancel_left, smul_apply, smul_eq_mul] using this
    have h1 : ∀ k, u (rhoE τ (Φ k)) ≤ u ρ := fun k => by
      have h2 := gsEH_le (v := v) hw (hΦ k).1 (hΦ k).2.1
      have := (hEk k).symm.le.trans (hsupk k)
      have h3 : t k * u (rhoE τ (Φ k)) ≤ t k * u ρ := by linarith
      exact le_of_mul_le_mul_left h3 (ht k)
    -- a uniform kinetic bound
    set E := QNH τ w v Ψ
    have hEv : gsEH τ w v = E := gsEH_of_isGSNH hw hΨ
    have hQk : ∀ k, QNH τ w (v + t k • u) (Φ k) ≤ E + |u (rhoE τ Ψ)| := fun k => by
      have h2 := (hΦ k).2.2 Ψ hΨ.1 hΨ.2.1
      rw [QNH_add_smul v u (t k) Ψ] at h2
      have : t k * u (rhoE τ Ψ) ≤ |u (rhoE τ Ψ)| := by
        calc t k * u (rhoE τ Ψ) ≤ t k * |u (rhoE τ Ψ)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (ht k).le
          _ ≤ 1 * |u (rhoE τ Ψ)| := mul_le_mul_of_nonneg_right (ht1 k) (abs_nonneg _)
          _ = |u (rhoE τ Ψ)| := one_mul _
      linarith
    have hnorm : ∀ k, ‖v + t k • u‖ ≤ ‖v‖ + ‖u‖ := fun k => by
      calc ‖v + t k • u‖ ≤ ‖v‖ + ‖t k • u‖ := norm_add_le _ _
        _ = ‖v‖ + t k * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (ht k).le]
        _ ≤ ‖v‖ + ‖u‖ := by
            have := mul_le_mul_of_nonneg_right (ht1 k) (norm_nonneg u); linarith
    have hkin : ∀ k, kinN (Φ k) ≤ 2 * (E + |u (rhoE τ Ψ)| + B + cHr (‖v‖ + ‖u‖) * (n + 1)) :=
      fun k => kinN_le_of_QNH (hnorm k) hB (hΦ k).1 (hΦ k).2.1 (hQk k)
    obtain ⟨Ψ', χ, hχ, hΨ'D, hΨ'n, hlsc, hW, hU⟩ :=
      compact_states hw (fun k => (hΦ k).1) (fun k => (hΦ k).2.1) hkin
    -- the limit is a ground state of `v`
    set L := gsEH τ w v - ∫ x, w x * (Ψ' x * Ψ' x) ∂μN n - v (rhoE τ Ψ')
    have htχ : Tendsto (fun k => t (χ k)) atTop (𝓝 0) := ht0.comp hχ.tendsto_atTop
    have hRlim : Tendsto (fun k => gsEH τ w v + t (χ k) * u ρ -
        ∫ x, w x * (Φ (χ k) x * Φ (χ k) x) ∂μN n - v (rhoE τ (Φ (χ k))) -
        t (χ k) * u (rhoE τ (Φ (χ k)))) atTop (𝓝 L) := by
      have := ((((tendsto_const_nhds (x := gsEH τ w v)).add (htχ.mul_const (u ρ))).sub hW).sub
        (hU v)).sub (htχ.mul (hU u))
      simpa [L] using this
    have hL : ∀ ε > 0, ∀ᶠ k in atTop, kinN (Φ (χ k)) ≤ L + ε := fun ε hε => by
      filter_upwards [hRlim.eventually_lt_const (lt_add_of_pos_right L hε)] with k hk
      have h2 := (hEk (χ k)).symm.le.trans (hsupk (χ k))
      rw [QNH] at h2
      linarith
    have hkΨ' := hlsc L hL
    have hGS : IsGSNH τ w v Ψ' := isGSNH_of_le hw hΨ'D hΨ'n (by rw [QNH]; linarith)
    have hρ' := rhoE_gsNH_unique hw hΨ hGS
    have hlim := hU u
    rw [hρ'] at hlim
    exact le_of_tendsto' hlim fun k => h1 (χ k)
  set d := rhoE τ Ψ - ρ
  set u : PotH := InnerProductSpace.toDual ℝ H1E d
  have h1 := key u
  have h2 := key (-u)
  simp only [neg_apply, neg_le_neg_iff] at h2
  have h3 : u d = 0 := by
    simp only [d, map_sub]; linarith
  have h4 : inner ℝ d d = 0 := by rw [← InnerProductSpace.toDual_apply_apply]; exact h3
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)

end DFT.Continuum.Line.GroundState
