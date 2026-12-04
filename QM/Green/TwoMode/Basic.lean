/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import QM.Green.TwoMode.Spectrum

/-!
# Two modes: the Hubbard atom

The pole and self-energy formulas are in `QM.Green.TwoMode.Spectrum`. This module uses them
to prove uniqueness of the self-consistent Dyson equation.

Two modes (spin up and down on one site, or two spinless sites) with one particle. The `0`- and
`2`-particle sectors are one-dimensional, so the Green's function of a one-particle eigenstate has
exactly two poles, a hole pole with weight `γᵀ` and a particle pole with weight `1 - γᵀ`.

For the Hubbard atom `H = Σ h_ij c_i† c_j + U n₀ n₁`:

* in a pure one-particle state the self-energy is static and equals the Hartree–Fock self-energy;
* in an ensemble of the degenerate level `h = ε` it is
  `Σ(z) = U (1 - n) + U² n (1 - n) (z - ε - U n)⁻¹`, dynamical unless `n` is a projector;
* for `U ≥ 0` the Green's function of the equal-weight ground-state ensemble determines `h`
  (Hohenberg–Kohn for `G`), so the self-consistent Dyson equation, with the self-energy functional
  restricted to the V-representable Green's functions, has exactly one solution.

## Main definitions

* `oneState u = c†(u)|∅⟩`, `amp Φ`: one-particle states and their amplitudes.
* `hubbardV U`, `hubH h U`: the on-site interaction and the Hubbard-atom Hamiltonian.
* `hubbardReprH`, `hubbardSigma`, `SolvesDyson`: the self-energy functional `S[G] = L[G]⁻¹ - G⁻¹`
  on the representable set and the self-consistent Dyson equation.

## Main results

* `greenMat_two_mode`: `G(z) = γᵀ / (z - (E - E_∅)) + (1 - γᵀ) / (z - (E_{12} - E))`.
* `isNRepGreenPure_two_mode_iff` (**T1**): the pure N-representable Green's functions of two modes
  are exactly `P / (z - a) + (1 - P) / (z - b)` with `P = u u†` a rank-one projector.
* `greenMat_hubH`, `selfEnergy_hubH`, `isNGround_hubH` (**T2(a,b)**): the Green's function of the
  non-degenerate ground state and its static self-energy `U (1 - γᵀ)`.
* `hubH_green_injective` (**T2(c)**, `U ≥ 0`), `exists_hubH_of_two_pole` (**T2(d)**).
* `greenEns_hubH_eps`, `selfEnergy_hubH_eps`, `selfEnergy_hubH_eps_static_iff` (**T3**).
* `vrepEqBy_hubbard_unique`, `vrepEqBy_hubbard_green_unique`, `exists_vrepEqBy_hubbard`,
  `hubbard_dyson_unique` (**T4**).
-/

namespace QM.Green

open Matrix Complex QM.ManyBody

/-! ### T4: uniqueness of the self-consistent Dyson equation on the representable set -/

section T4

/-- The amplitudes of a one-particle state on two modes. -/
def amp (Φ : Fock 2) : Fin 2 → ℂ := fun j => Φ {j}

lemma creV_vac_injective {a b : Fin 2 → ℂ} (h : creV a *ᵥ vac = creV b *ᵥ vac) : a = b := by
  funext i
  have h0 := congrFun h {0}
  have h1 := congrFun h {1}
  rw [oneState_two_mode_apply, oneState_two_mode_apply] at h0 h1
  fin_cases i
  · simpa using h0
  · simpa using h1

lemma amp_unit {Φ : Fock 2} (hΦ : IsNState 1 Φ) : star (amp Φ) ⬝ᵥ amp Φ = 1 := by
  have hΦe : Φ = oneState (amp Φ) := eq_oneState_two_mode hΦ
  have h1 : inner ℂ Φ Φ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΦ.1]; simp
  have := inner_toFockCLM (1 : FockOp 2) Φ
  rw [map_one, _root_.one_apply_eq_self, one_mulVec, h1, hΦe, oneState, oneState_dotProduct] at this
  exact this.symm

lemma amp_eigen {h : Matrix (Fin 2) (Fin 2) ℂ} {U : ℝ} {Φ : Fock 2} (hΦ : IsNState 1 Φ) {E : ℝ}
    (heig : toFockCLM (hubH h U) Φ = (E : ℂ) • Φ) : h *ᵥ amp Φ = (E : ℂ) • amp Φ := by
  rw [eq_oneState_two_mode hΦ] at heig
  change toFockCLM (hubH h U) (WithLp.toLp 2 (creV (amp Φ) *ᵥ vac)) =
    (E : ℂ) • WithLp.toLp 2 (creV (amp Φ) *ᵥ vac) at heig
  rw [toEuclideanCLM_toLp, hubH_mulVec_oneState, ← WithLp.toLp_smul] at heig
  apply creV_vac_injective
  rw [creV_smul, smul_mulVec]
  exact WithLp.toLp_injective 2 heig

lemma rdm1_transpose_eq_amp {Φ : Fock 2} (hΦ : IsNState 1 Φ) :
    (rdm1 Φ)ᵀ = vecMulVec (amp Φ) (star (amp Φ)) := by
  conv_lhs => rw [eq_oneState_two_mode hΦ]
  exact rdm1_oneState_transpose _

/-- An ensemble of one-particle eigenstates of the Hubbard atom with a common energy `E`. -/
theorem greenEns_hubH_of_eigen {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) (U : ℝ)
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 2} (hens : IsNEnsemble 1 w Ψ) {E : ℝ}
    (heig : ∀ k, toFockCLM (hubH h U) (Ψ k) = (E : ℂ) • Ψ k) {z : ℂ} (hz : 0 < z.im) :
    greenEns (hubH h U) w Ψ z =
      (z - E)⁻¹ • (rdm1Ens w Ψ)ᵀ +
        (z - ((h.trace.re - E + U : ℝ) : ℂ))⁻¹ • (1 - (rdm1Ens w Ψ)ᵀ) := by
  have hpure : ∀ k, greenMat (hubH h U) (Ψ k) z = (z - E)⁻¹ • (rdm1 (Ψ k))ᵀ +
      (z - ((h.trace.re - E + U : ℝ) : ℂ))⁻¹ • (1 - (rdm1 (Ψ k))ᵀ) := by
    intro k
    rw [greenMat_two_mode (hubH_isHermitian hh U) (hubH_isNumConserving h U) (hens.2.2 k)
      (heig k) hz, hubH_empty, hubH_univ]
    congr 3
    · simp
    · simp [trace, Fin.sum_univ_two]; ring
  rw [greenEns]
  simp_rw [hpure]
  have hw : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]
  rw [rdm1Ens, transpose_sum]
  simp only [transpose_smul, smul_add, smul_sub, smul_comm (w _ : ℂ) (_ : ℂ)⁻¹,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hw,
    one_smul]

/-- For such an ensemble, `h = E n + (tr h - E)(1 - n)` with `n = γᵀ` of the ensemble. -/
theorem eq_of_eigen_ens {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) (U : ℝ)
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 2} (hens : IsNEnsemble 1 w Ψ) {E : ℝ}
    (heig : ∀ k, toFockCLM (hubH h U) (Ψ k) = (E : ℂ) • Ψ k) :
    h = (E : ℂ) • (rdm1Ens w Ψ)ᵀ + (h.trace - E) • (1 - (rdm1Ens w Ψ)ᵀ) := by
  have hk : ∀ k, h = (E : ℂ) • (rdm1 (Ψ k))ᵀ + (h.trace - E) • (1 - (rdm1 (Ψ k))ᵀ) := by
    intro k
    rw [rdm1_transpose_eq_amp (hens.2.2 k)]
    exact eq_of_eigen_two hh (amp_unit (hens.2.2 k)) (amp_eigen (hens.2.2 k) (heig k))
  have hw : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]
  calc h = ∑ k, (w k : ℂ) • h := by rw [← Finset.sum_smul, hw, one_smul]
    _ = ∑ k, (w k : ℂ) • ((E : ℂ) • (rdm1 (Ψ k))ᵀ + (h.trace - E) • (1 - (rdm1 (Ψ k))ᵀ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hk k]
    _ = _ := by
        rw [rdm1Ens, transpose_sum]
        simp only [transpose_smul, smul_add, smul_sub, smul_comm (w _ : ℂ),
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
          hw, one_smul]

/-- The unit vector orthogonal to `φ` in `ℂ²`. -/
def perp (φ : Fin 2 → ℂ) : Fin 2 → ℂ := ![-star (φ 1), star (φ 0)]

lemma star_dotProduct_perp (φ : Fin 2 → ℂ) : star φ ⬝ᵥ perp φ = 0 := by
  simp [dotProduct, Fin.sum_univ_two, perp]; ring

lemma perp_unit {φ : Fin 2 → ℂ} (hφ : star φ ⬝ᵥ φ = 1) : star (perp φ) ⬝ᵥ perp φ = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hφ
  simp only [dotProduct, Fin.sum_univ_two, perp, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_neg, star_star]
  linear_combination hφ


lemma amp_oneState (x : Fin 2 → ℂ) : amp (oneState x) = x := by
  funext j
  change (creV x *ᵥ vac) {j} = x j
  rw [oneState_two_mode_apply]
  fin_cases j <;> simp

lemma amp_sum {n : ℕ} (c : Fin n → ℂ) (Ψ : Fin n → Fock 2) :
    amp (∑ k, c k • Ψ k) = ∑ k, c k • amp (Ψ k) := by
  funext j
  simp [amp, Finset.sum_apply]

lemma inner_eq_amp {Φ Φ' : Fock 2} (hΦ : IsNState 1 Φ) (hΦ' : IsNState 1 Φ') :
    inner ℂ Φ Φ' = star (amp Φ) ⬝ᵥ amp Φ' := by
  conv_lhs => rw [eq_oneState_two_mode hΦ, eq_oneState_two_mode hΦ']
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, oneState, oneState,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, oneState_dotProduct']
  rfl

lemma ground_le_of_isNGround {h : Matrix (Fin 2) (Fin 2) ℂ} {U : ℝ} {Ψ : Fock 2} {E : ℝ}
    (hg : IsNGround (hubH h U) 1 Ψ E) {φ : Fin 2 → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    E ≤ (star φ ⬝ᵥ (h *ᵥ φ)).re := by
  have hle := hg.2.2 (oneState φ) (isNState_oneState hφ)
  rw [inner_toFockCLM, oneState] at hle
  change E ≤ (star (creV φ *ᵥ vac) ⬝ᵥ (hubH h U *ᵥ (creV φ *ᵥ vac))).re at hle
  rwa [hubH_mulVec_oneState, oneState_dotProduct'] at hle

/-- The data of an equal-weight ground-state ensemble of the Hubbard atom: its Green's function is
`n / (z - E) + (1 - n) / (z - (tr h - E + U))`, with `h = E n + (tr h - E)(1 - n)`, `tr n = 1` and
`E ≤ tr h - E` (`E` is the lowest one-particle level). -/
theorem vrepEqBy_hubbard_form {U : ℝ} {h : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsVRepGreenEqBy (hubbardV U) 1 h G) :
    ∃ (E : ℝ) (N : Matrix (Fin 2) (Fin 2) ℂ), E ≤ h.trace.re - E ∧ N.trace = 1 ∧
      h = (E : ℂ) • N + (h.trace - E) • (1 - N) ∧
      (∀ z : ℂ, 0 < z.im →
        G z = (z - E)⁻¹ • N + (z - ((h.trace.re - E + U : ℝ) : ℂ))⁻¹ • (1 - N)) ∧
      (∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧ h *ᵥ φ = (E : ℂ) • φ) ∧
      (∀ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 → E ≤ (star φ ⬝ᵥ (h *ᵥ φ)).re) ∧
      (E = h.trace.re - E → N = (2 : ℂ)⁻¹ • 1) := by
  obtain ⟨hh, n, Ψ, E, hn, hon, hgr, hspan, hGz⟩ := hG
  have hens : IsNEnsemble 1 (fun _ : Fin n => (n : ℝ)⁻¹) Ψ := by
    refine ⟨fun _ => by positivity, ?_, fun k => (hgr k).1⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have heig : ∀ k, toFockCLM (hubH h U) (Ψ k) = (E : ℂ) • Ψ k := fun k => (hgr k).2.1
  set k0 : Fin n := ⟨0, hn⟩
  have hform := eq_of_eigen_ens hh U hens heig
  have hNtr : (rdm1Ens (fun _ : Fin n => (n : ℝ)⁻¹) Ψ)ᵀ.trace = 1 := by
    rw [trace_transpose, trace_rdm1Ens hens]; simp
  refine ⟨E, (rdm1Ens _ Ψ)ᵀ, ?_, hNtr, hform, fun z hz => ?_,
    ⟨amp (Ψ k0), amp_unit (hens.2.2 k0), amp_eigen (hens.2.2 k0) (heig k0)⟩,
    fun φ hφ => ground_le_of_isNGround (hgr k0) hφ, fun hEq => ?_⟩
  rotate_left
  · rw [hGz z hz]
    exact greenEns_hubH_of_eigen hh U hens heig hz
  · -- degenerate level: the ground space is the whole one-particle sector, so `n = 1/2`
    have htrE : (h.trace - E : ℂ) = E := by
      rw [← trace_eq_re_of_isHermitian hh, show h.trace.re = E + E by linarith]; push_cast; ring
    have hhE : h = (E : ℂ) • 1 := by
      conv_lhs => rw [hform]
      rw [htrE, ← smul_add, add_sub_cancel]
    have hall : ∀ Φ, IsNState 1 Φ → IsNGround (hubH h U) 1 Φ E := by
      rw [hhE]; exact fun Φ hΦ => isNGround_hubH_eps E U hΦ
    set φ : Fin n → Fin 2 → ℂ := fun k => amp (Ψ k)
    have hon' : ∀ k l, star (φ k) ⬝ᵥ φ l = if k = l then 1 else 0 := by
      intro k l
      rw [← inner_eq_amp (hens.2.2 k) (hens.2.2 l), (orthonormal_iff_ite.mp hon) k l]
    have hcol : ∀ j : Fin 2, (∑ k, vecMulVec (φ k) (star (φ k))) *ᵥ Pi.single j 1 =
        Pi.single j 1 := by
      intro j
      have hx : star (Pi.single j (1 : ℂ)) ⬝ᵥ Pi.single j 1 = 1 := by simp
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (hspan _ (hall _ (isNState_oneState hx)))
      have hca := congrArg amp hc
      rw [amp_sum, amp_oneState] at hca
      rw [sum_mulVec]
      simp only [vecMulVec_mulVec_self]
      conv_rhs => rw [← hca]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [← hca, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
      change ∑ x, c x * (star (φ k) ⬝ᵥ φ x) = c k
      simp only [hon', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hS : ∑ k, vecMulVec (φ k) (star (φ k)) = 1 := by
      ext i j
      have := congrFun (hcol j) i
      rw [mulVec_single_one, col_apply] at this
      rw [this]
      simp [Matrix.one_apply, Pi.single_apply]
    have hN : (rdm1Ens (fun _ : Fin n => (n : ℝ)⁻¹) Ψ)ᵀ = ((n : ℂ)⁻¹) • 1 := by
      rw [rdm1Ens, transpose_sum]
      simp only [transpose_smul, rdm1_transpose_eq_amp (hens.2.2 _)]
      rw [← hS, Finset.smul_sum]
      push_cast; rfl
    rw [hN] at hNtr ⊢
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at hNtr
    congr 1
    have : (n : ℂ)⁻¹ * 2 = 1 := by exact_mod_cast hNtr
    linear_combination (1 / 2 : ℂ) * this
  · -- the other level `tr h - E` is above `E`
    set φ := amp (Ψ k0)
    have hφ := amp_unit (hens.2.2 k0)
    have hφe := amp_eigen (hens.2.2 k0) (heig k0)
    have hspec := eq_of_eigen_two hh hφ hφe
    set v := perp φ
    have hv : h *ᵥ v = (h.trace - E) • v := by
      conv_lhs => rw [hspec]
      rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec_self,
        star_dotProduct_perp, zero_smul, smul_zero, zero_add, sub_zero]
    have hle := (hgr k0).2.2 (oneState v) (isNState_oneState (perp_unit hφ))
    rw [inner_toFockCLM, oneState] at hle
    change E ≤ (star (creV v *ᵥ vac) ⬝ᵥ (hubH h U *ᵥ (creV v *ᵥ vac))).re at hle
    rw [hubH_mulVec_oneState, oneState_dotProduct', hv, dotProduct_smul, perp_unit hφ, smul_eq_mul,
      mul_one] at hle
    simpa using hle

lemma two_pole_aux {a a' b' : ℝ} {N N' : Matrix (Fin 2) (Fin 2) ℂ} (hN' : N' ≠ 0) (hQ' : 1 - N' ≠ 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      (z - a)⁻¹ • N + (z - a)⁻¹ • (1 - N) = (z - a')⁻¹ • N' + (z - b')⁻¹ • (1 - N')) :
    a' = a ∧ b' = a := by
  have R := residue_eq_of_two_pole hG
  simp only [res_two] at R
  have one_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := one_ne_zero
  have ha : a' = a := by
    by_contra hne
    have Ra' := R a'
    rw [ite_eq_right (Ne.symm hne), ite_eq_right (Ne.symm hne), add_zero, ite_eq_left rfl] at Ra'
    by_cases hb : b' = a'
    · rw [ite_eq_left hb, add_sub_cancel] at Ra'
      exact one_ne Ra'.symm
    · rw [ite_eq_right hb, add_zero] at Ra'
      exact hN' Ra'.symm
  refine ⟨ha, ?_⟩
  by_contra hne
  have Rb := R b'
  rw [ite_eq_right (Ne.symm hne), ite_eq_right (Ne.symm hne), add_zero, ite_eq_left rfl,
    ite_eq_right (by rw [ha]; exact Ne.symm hne), zero_add] at Rb
  exact hQ' Rb.symm

/-- **Uniqueness of a two-pole representation, poles possibly equal**. -/
theorem two_pole_unique_le {a b a' b' : ℝ} {N N' : Matrix (Fin 2) (Fin 2) ℂ} (hab : a ≤ b)
    (hab' : a' ≤ b') (hN : N ≠ 0) (hQ : 1 - N ≠ 0) (hN' : N' ≠ 0) (hQ' : 1 - N' ≠ 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      (z - a)⁻¹ • N + (z - b)⁻¹ • (1 - N) = (z - a')⁻¹ • N' + (z - b')⁻¹ • (1 - N')) :
    a = a' ∧ b = b' ∧ (a < b → N = N') := by
  rcases hab.lt_or_eq with hlt | heq
  · rcases hab'.lt_or_eq with hlt' | heq'
    · obtain ⟨h1, h2, h3⟩ := two_pole_unique hlt hlt' hN hQ hN' hG
      exact ⟨h1, h2, fun _ => h3⟩
    · subst heq'
      obtain ⟨h1, h2⟩ := two_pole_aux hN hQ fun z hz => (hG z hz).symm
      exact absurd (h1.trans h2.symm) hlt.ne
  · subst heq
    obtain ⟨h1, h2⟩ := two_pole_aux hN' hQ' hG
    exact ⟨h1.symm, h2.symm, fun h => absurd h (lt_irrefl _)⟩

lemma ne_zero_of_trace_one {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.trace = 1) : N ≠ 0 := by
  rintro rfl; rw [trace_zero] at hN; exact zero_ne_one hN

lemma one_sub_ne_zero_of_trace_one {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.trace = 1) :
    1 - N ≠ 0 := by
  intro h0
  rw [← sub_eq_zero.mp h0, trace_one] at hN
  norm_num at hN

/-- **T4(i) (the representing `h` is unique)**: for `U ≥ 0`, a V-representable Green's function of
the Hubbard atom (equal-weight ground-state ensemble) determines the one-body part `h`. -/
theorem vrepEqBy_hubbard_unique {U : ℝ} (hU : 0 ≤ U) {h h' : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsVRepGreenEqBy (hubbardV U) 1 h G)
    (hG' : IsVRepGreenEqBy (hubbardV U) 1 h' G) : h = h' := by
  have hh := hG.1
  have hh' := hG'.1
  obtain ⟨E, N, hE, hN, hform, hGz, -⟩ := vrepEqBy_hubbard_form hG
  obtain ⟨E', N', hE', hN', hform', hGz', -⟩ := vrepEqBy_hubbard_form hG'
  obtain ⟨h1, h2, h3⟩ := two_pole_unique_le (by linarith) (by linarith) (ne_zero_of_trace_one hN)
    (one_sub_ne_zero_of_trace_one hN) (ne_zero_of_trace_one hN') (one_sub_ne_zero_of_trace_one hN')
    (fun z hz => (hGz z hz).symm.trans (hGz' z hz))
  have htr : h.trace = h'.trace := by
    rw [← trace_eq_re_of_isHermitian hh, ← trace_eq_re_of_isHermitian hh']
    congr 1; linarith
  rcases (show E ≤ h.trace.re - E + U by linarith).lt_or_eq with hlt | heq
  · rw [hform, hform', h1, h3 hlt, htr]
  · have hU0 : U = 0 := by linarith
    have ht : h.trace.re = 2 * E := by linarith
    have ht' : h'.trace.re = 2 * E' := by rw [← htr, ← h1]; exact ht
    have hE0 : (h.trace - E : ℂ) = E := by
      rw [← trace_eq_re_of_isHermitian hh, ht]; push_cast; ring
    have hE0' : (h'.trace - E' : ℂ) = E' := by
      rw [← trace_eq_re_of_isHermitian hh', ht']; push_cast; ring
    rw [hform, hform', hE0, hE0', h1, ← smul_add, ← smul_add, add_sub_cancel, add_sub_cancel]

/-- **T4(ii) (the representing `h` determines `G`)**: two equal-weight ground-state ensembles of
the same Hubbard atom have the same Green's function. -/
theorem vrepEqBy_hubbard_green_unique {U : ℝ} {h : Matrix (Fin 2) (Fin 2) ℂ}
    {G G' : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsVRepGreenEqBy (hubbardV U) 1 h G)
    (hG' : IsVRepGreenEqBy (hubbardV U) 1 h G') : ∀ z : ℂ, 0 < z.im → G z = G' z := by
  have hh := hG.1
  obtain ⟨E, N, -, -, hform, hGz, ⟨φ, hφ, hφe⟩, hmin, hdeg⟩ := vrepEqBy_hubbard_form hG
  obtain ⟨E', N', -, -, hform', hGz', ⟨φ', hφ', hφe'⟩, hmin', hdeg'⟩ := vrepEqBy_hubbard_form hG'
  have hval : ∀ (ψ : Fin 2 → ℂ) (e : ℝ), star ψ ⬝ᵥ ψ = 1 → h *ᵥ ψ = (e : ℂ) • ψ →
      (star ψ ⬝ᵥ (h *ᵥ ψ)).re = e := by
    intro ψ e hψ hψe
    rw [hψe, dotProduct_smul, hψ, smul_eq_mul, mul_one, Complex.ofReal_re]
  have h1 := hmin' φ hφ
  have h2 := hmin φ' hφ'
  rw [hval φ E hφ hφe] at h1
  rw [hval φ' E' hφ' hφe'] at h2
  have hEE : E = E' := le_antisymm h2 h1
  subst hEE
  have hNN : N = N' := by
    by_cases hd : E = h.trace.re - E
    · rw [hdeg hd, hdeg' hd]
    · have key : ((E : ℂ) - (h.trace - E)) • (N - N') = 0 := by
        have h3 : (E : ℂ) • N + (h.trace - E) • (1 - N) -
            ((E : ℂ) • N' + (h.trace - E) • (1 - N')) =
            ((E : ℂ) - (h.trace - E)) • (N - N') := by module
        rw [← h3, ← hform, ← hform', sub_self]
      rcases smul_eq_zero.mp key with h0 | h0
      · exfalso; apply hd
        rw [← trace_eq_re_of_isHermitian hh] at h0
        have := congrArg Complex.re h0
        simp at this; linarith
      · exact sub_eq_zero.mp h0
  intro z hz
  rw [hGz z hz, hGz' z hz, hNN]

/-- Completeness of an orthonormal pair in `ℂ²`: `u u† + v v† = 1`. -/
lemma vecMulVec_add_vecMulVec_eq_one {u v : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    vecMulVec u (star u) + vecMulVec v (star v) = 1 := by
  set W : Matrix (Fin 2) (Fin 2) ℂ := of fun i k => ![u, v] k i
  have hvu : star v ⬝ᵥ u = 0 := by
    have := congrArg star huv
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star,
      star_zero] at this ⊢
    linear_combination this
  have hu' := hu; have hv' := hv; have huv' := huv; have hvu' := hvu
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Complex.star_def] at hu' hv' huv' hvu'
  have hWW : Wᴴ * W = 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [W, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hu'
    · linear_combination huv'
    · linear_combination hvu'
    · linear_combination hv'
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hWW
  rw [← hWW']
  ext i j
  simp [W, Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Fin.sum_univ_two]

lemma oneState_smul {M : ℕ} (c : ℂ) (u : Fin M → ℂ) : oneState (c • u) = c • oneState u := by
  rw [oneState, oneState, creV_smul, smul_mulVec, WithLp.toLp_smul]

lemma oneState_add {M : ℕ} (u v : Fin M → ℂ) : oneState (u + v) = oneState u + oneState v := by
  rw [oneState, oneState, oneState, creV_add, add_mulVec, WithLp.toLp_add]

lemma decomp_two {u v : Fin 2 → ℂ} (hcomp : vecMulVec u (star u) + vecMulVec v (star v) = 1)
    (x : Fin 2 → ℂ) : x = (star u ⬝ᵥ x) • u + (star v ⬝ᵥ x) • v := by
  conv_lhs => rw [← one_mulVec x, ← hcomp]
  rw [add_mulVec, vecMulVec_mulVec_self, vecMulVec_mulVec_self]

/-- **Existence of a ground-state ensemble**: every Hermitian `h` has an equal-weight one-particle
ground-state ensemble of the Hubbard atom. -/
theorem exists_vrepEqBy_hubbard (U : ℝ) {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) :
    ∃ G, IsVRepGreenEqBy (hubbardV U) 1 h G := by
  -- two orthonormal eigenvectors, the first with the lower eigenvalue
  have key : ∀ (u v : Fin 2 → ℂ) (e₁ e₂ : ℝ), star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
      star u ⬝ᵥ v = 0 → e₁ ≤ e₂ → h *ᵥ u = (e₁ : ℂ) • u → h *ᵥ v = (e₂ : ℂ) • v →
      ∃ G, IsVRepGreenEqBy (hubbardV U) 1 h G := by
    intro u v e₁ e₂ hu hv huv he hue hve
    have hcomp := vecMulVec_add_vecMulVec_eq_one hu hv huv
    have hvu : star v ⬝ᵥ u = 0 := by
      have := congrArg star huv
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star,
        star_zero] at this ⊢
      linear_combination this
    have hspec : h = (e₁ : ℂ) • vecMulVec u (star u) + (e₂ : ℂ) • vecMulVec v (star v) := by
      calc h = h * (vecMulVec u (star u) + vecMulVec v (star v)) := by rw [hcomp, mul_one]
        _ = _ := by rw [mul_add, mul_vecMulVec, mul_vecMulVec, hue, hve, smul_vecMulVec,
          smul_vecMulVec]
    have htr : h.trace.re - e₁ = e₂ := by
      rw [hspec, trace_add, trace_smul, trace_smul, trace_vecMulVec_self hu,
        trace_vecMulVec_self hv]
      simp
    have hdec := decomp_two hcomp
    have hground_u : IsNGround (hubH h U) 1 (oneState u) e₁ :=
      isNGround_hubH hh hu hue U (by rw [htr]; exact he)
    rcases he.lt_or_eq with hlt | heq
    · -- non-degenerate: the ground space is spanned by `c†(u)|∅⟩`
      refine ⟨fun z => greenEns (ham h (hubbardV U)) (fun _ => ((1 : ℕ) : ℝ)⁻¹)
        (fun _ : Fin 1 => oneState u) z, hh, 1, fun _ => oneState u, e₁, one_pos, ?_,
        fun _ => hground_u, ?_, fun z _ => rfl⟩
      · rw [orthonormal_iff_ite]
        intro k l
        rw [inner_eq_amp (isNState_oneState hu) (isNState_oneState hu), amp_oneState, hu]
        simp [Subsingleton.elim k l]
      · intro Φ hΦ
        set x := amp Φ
        have hx : h *ᵥ x = (e₁ : ℂ) • x := amp_eigen hΦ.1 hΦ.2.1
        have hb : star v ⬝ᵥ x = 0 := by
          have h1 : h *ᵥ x = (e₁ * (star u ⬝ᵥ x)) • u + (e₂ * (star v ⬝ᵥ x)) • v := by
            conv_lhs => rw [hspec]
            rw [add_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec_self,
              vecMulVec_mulVec_self, smul_smul, smul_smul]
          have h2 := congrArg (fun y => star v ⬝ᵥ y) (hx.symm.trans h1)
          conv_lhs at h2 => rw [hdec x]
          simp only [dotProduct_add, dotProduct_smul, hvu, hv, smul_eq_mul, mul_zero, zero_add,
            mul_one] at h2
          have h3 : ((e₂ : ℂ) - e₁) * (star v ⬝ᵥ x) = 0 := by linear_combination -h2
          rcases mul_eq_zero.mp h3 with h0 | h0
          · exfalso; have := congrArg Complex.re h0; simp at this; linarith
          · exact h0
        rw [eq_oneState_two_mode hΦ.1]
        change oneState x ∈ _
        rw [hdec x, hb, zero_smul, add_zero, oneState_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · -- degenerate: the ground space is the whole one-particle sector
      subst heq
      refine ⟨fun z => greenEns (ham h (hubbardV U)) (fun _ => ((2 : ℕ) : ℝ)⁻¹)
        ![oneState u, oneState v] z, hh, 2, ![oneState u, oneState v], e₁, two_pos, ?_, ?_, ?_,
        fun z _ => rfl⟩
      · rw [orthonormal_iff_ite]
        intro k l
        fin_cases k <;> fin_cases l <;>
          simp [inner_eq_amp (isNState_oneState hu) (isNState_oneState hv),
            inner_eq_amp (isNState_oneState hv) (isNState_oneState hu),
            amp_oneState, huv, hvu, (isNState_oneState hu).1, (isNState_oneState hv).1]
      · intro k
        fin_cases k
        · exact hground_u
        · exact isNGround_hubH hh hv hve U (by rw [htr])
      · intro Φ hΦ
        rw [eq_oneState_two_mode hΦ.1]
        change oneState (amp Φ) ∈ _
        rw [hdec (amp Φ), oneState_add, oneState_smul, oneState_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  set b := hh.eigenvectorBasis
  have hon : ∀ i j, star (⇑(b i) : Fin 2 → ℂ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    rw [← (orthonormal_iff_ite.mp b.orthonormal) i j, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have hev : ∀ i, h *ᵥ ⇑(b i) = ((hh.eigenvalues i : ℝ) : ℂ) • ⇑(b i) := by
    intro i; rw [hh.mulVec_eigenvectorBasis i, Complex.coe_smul]
  by_cases hl : hh.eigenvalues 0 ≤ hh.eigenvalues 1
  · exact key _ _ _ _ (by simpa using hon 0 0) (by simpa using hon 1 1) (by simpa using hon 0 1) hl
      (hev 0) (hev 1)
  · exact key _ _ _ _ (by simpa using hon 1 1) (by simpa using hon 0 0) (by simpa using hon 1 0)
      (not_le.mp hl).le (hev 1) (hev 0)
lemma isUnit_of_vrepEqBy {U : ℝ} {h : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsVRepGreenEqBy (hubbardV U) 1 h G) {z : ℂ}
    (hz : 0 < z.im) : IsUnit (G z) := by
  obtain ⟨hh, n, Ψ, E, hn, -, hgr, -, hGz⟩ := hG
  rw [hGz z hz]
  refine isUnit_greenEns (hubH_isHermitian hh U) (fun _ => by positivity) ?_
    (fun k => (hgr k).2.1) (fun k => (hgr k).1.1) hz
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The algebra of Dyson's equation: for invertible `X`, `G₀`, `L`,
`X = G₀ + G₀ (L⁻¹ - X⁻¹) X` iff `L = G₀`. -/
lemma dyson_iff {X G₀ L : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsUnit X) (hL : IsUnit L) :
    X = G₀ + G₀ * (L⁻¹ - X⁻¹) * X ↔ L = G₀ := by
  have hXd : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  have hLd : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hXX : X⁻¹ * X = 1 := nonsing_inv_mul X hXd
  have hXX' : X * X⁻¹ = 1 := mul_nonsing_inv X hXd
  have hLL : L⁻¹ * L = 1 := nonsing_inv_mul L hLd
  have hLL' : L * L⁻¹ = 1 := mul_nonsing_inv L hLd
  have hrhs : G₀ + G₀ * (L⁻¹ - X⁻¹) * X = G₀ * L⁻¹ * X := by
    rw [mul_sub, sub_mul, mul_assoc G₀ X⁻¹ X, hXX, mul_one]; abel
  rw [hrhs]
  constructor
  · intro h
    have h1 : 1 = G₀ * L⁻¹ := by
      have := congrArg (· * X⁻¹) h
      simp only [mul_assoc, hXX'] at this
      rwa [mul_one] at this
    calc L = 1 * L := (one_mul L).symm
      _ = G₀ * L⁻¹ * L := by rw [← h1]
      _ = G₀ := by rw [mul_assoc, hLL, mul_one]
  · intro h
    rw [← h, hLL', one_mul]

open Classical in
/-- The one-body part `h` chosen for a V-representable Green's function of the Hubbard atom
(unique for `U ≥ 0`, `vrepEqBy_hubbard_unique`). -/
noncomputable def hubbardReprH (U : ℝ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if hG : IsVRepGreenEq (hubbardV U) 1 G then Classical.choose hG else 0

/-- The self-energy functional on the V-representable set, `S[G] = L[G]⁻¹ - G⁻¹`, where
`L[G] = (z - h)⁻¹` is the free Green's function of the `h` that represents `G`. -/
noncomputable def hubbardSigma (U : ℝ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (greenFree (hubbardReprH U G) z)⁻¹ - (G z)⁻¹

/-- `G` solves the self-consistent Dyson equation `G = G₀ + G₀ S[G] G` with `G₀ = (z - h₀)⁻¹`. -/
def SolvesDyson (U : ℝ) (h₀ : Matrix (Fin 2) (Fin 2) ℂ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  ∀ z : ℂ, 0 < z.im → G z = greenFree h₀ z + greenFree h₀ z * hubbardSigma U G z * G z

/-- **T4 (uniqueness of the self-consistent Dyson equation on the representable set)**: for the
Hubbard atom with `U ≥ 0` and any Hermitian `h₀`, the self-consistent Dyson equation with the
self-energy functional `S[G] = L[G]⁻¹ - G⁻¹` has, among the V-representable Green's functions
(equal-weight ground-state ensembles), a solution; every solution is represented by `h₀`; and the
Green's function represented by `h₀` is unique. So the equation has exactly one solution in the
representable set, the physical one. -/
theorem hubbard_dyson_unique {U : ℝ} (hU : 0 ≤ U) {h₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hh₀ : h₀.IsHermitian) :
    (∃ G, IsVRepGreenEq (hubbardV U) 1 G ∧ SolvesDyson U h₀ G) ∧
    (∀ G, IsVRepGreenEq (hubbardV U) 1 G → SolvesDyson U h₀ G →
      IsVRepGreenEqBy (hubbardV U) 1 h₀ G) ∧
    (∀ G G', IsVRepGreenEqBy (hubbardV U) 1 h₀ G → IsVRepGreenEqBy (hubbardV U) 1 h₀ G' →
      ∀ z : ℂ, 0 < z.im → G z = G' z) := by
  have hrep : ∀ G, (hG : IsVRepGreenEq (hubbardV U) 1 G) →
      IsVRepGreenEqBy (hubbardV U) 1 (hubbardReprH U G) G := by
    intro G hG
    simp only [hubbardReprH, hG, ↓reduceDIte]
    exact Classical.choose_spec hG
  have hdys : ∀ G h, IsVRepGreenEqBy (hubbardV U) 1 h G → ∀ z : ℂ, 0 < z.im →
      (G z = greenFree h₀ z + greenFree h₀ z * ((greenFree h z)⁻¹ - (G z)⁻¹) * G z ↔
        greenFree h z = greenFree h₀ z) :=
    fun G h hG z hz => dyson_iff (isUnit_of_vrepEqBy hG hz) (isUnit_greenFree hG.1 hz)
  refine ⟨?_, ?_, fun G G' hG hG' => vrepEqBy_hubbard_green_unique hG hG'⟩
  · obtain ⟨G, hG⟩ := exists_vrepEqBy_hubbard U hh₀
    have hrh : hubbardReprH U G = h₀ := vrepEqBy_hubbard_unique hU (hrep G ⟨h₀, hG⟩) hG
    refine ⟨G, ⟨h₀, hG⟩, fun z hz => ?_⟩
    rw [hubbardSigma, hrh]
    exact (hdys G h₀ hG z hz).mpr rfl
  · intro G hG hsol
    have hb := hrep G hG
    have hzI : (0 : ℝ) < I.im := by simp
    have hfree := (hdys G _ hb I hzI).mp (hsol I hzI)
    rwa [greenFree_injective hb.1 hh₀ hzI hfree] at hb

end T4

end QM.Green
