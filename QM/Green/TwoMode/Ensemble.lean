/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.HighFrequency
import QM.Green.TwoMode.Basic

/-!
# Two modes: what representability allows a self-energy to do

Two consequences of the classification of two-mode Green's functions (one particle), which explain
the behaviour of approximations such as self-consistent GW on the Hubbard atom
(`numerics/green/gw_hubbard_atom.py`):

* **Pure states have static self-energies.** If `G` is the Green's function of a one-particle
  eigenstate of any Hermitian number-conserving `H` on two modes, then `Σ(z) = G₀⁻¹ - G⁻¹` does not
  depend on `z`, whatever the reference `h`. So an approximation that produces a frequency-dependent
  self-energy for a pure state cannot be N-representable.
* **Ensembles have at most four poles.** A number-conserving `H` acts on the one-particle sector as
  a `2 × 2` matrix, so the one-particle energies of an ensemble take at most two values, and the
  ensemble Green's function is a sum of at most four simple poles with positive semidefinite weights
  adding up to `1`.

## Main results

* `mulVec_oneState_of_numConserving`: `H c†(u)|∅⟩ = c†(B u)|∅⟩` with `B` the one-particle block.
* `selfEnergy_static_of_pure` (**R3.1**), `not_isNRepGreenPure_of_dynamic`.
* `ens_levels_two_mode`, `isNRepGreen_two_mode_four_poles` (**R3.2**).
* `tendsto_selfEnergy_hubH_eps_second` (**S4**, Hubbard atom): `Σ₂ = U² n (1 - n)`.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody
open scoped ComplexOrder

/-- The one-particle block `B_ij = H_{{i},{j}}` of an operator on the Fock space of two modes. -/
def oneBlock (H : FockOp 2) : Matrix (Fin 2) (Fin 2) ℂ := of fun i j => H {i} {j}

/-- A number-conserving `H` acts on one-particle states through its one-particle block. -/
lemma mulVec_oneState_of_numConserving {H : FockOp 2} (hc : IsNumConserving H)
    (u : Fin 2 → ℂ) : H *ᵥ (creV u *ᵥ vac) = creV (oneBlock H *ᵥ u) *ᵥ vac := by
  have z1 : H ∅ {0} = 0 := apply_eq_zero_of_card_ne hc (by decide)
  have z2 : H ∅ {1} = 0 := apply_eq_zero_of_card_ne hc (by decide)
  have z3 : H Finset.univ {0} = 0 := apply_eq_zero_of_card_ne hc (by decide)
  have z4 : H Finset.univ {1} = 0 := apply_eq_zero_of_card_ne hc (by decide)
  funext s
  rw [oneState_two_mode_apply, mulVec, dotProduct]
  simp only [oneState_two_mode_apply, univ_finset_fin_two]
  rcases finset_fin_two s with rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) [Finset.sum_insert, oneBlock, mulVec, dotProduct,
    Fin.sum_univ_two, z1, z2, z3, z4]

lemma oneBlock_eigen {H : FockOp 2} (hc : IsNumConserving H) {Ψ : Fock 2} (hΨ : IsNState 1 Ψ)
    {E : ℝ} (heig : toFockCLM H Ψ = (E : ℂ) • Ψ) : oneBlock H *ᵥ amp Ψ = (E : ℂ) • amp Ψ := by
  rw [eq_oneState_two_mode hΨ] at heig
  change toFockCLM H (WithLp.toLp 2 (creV (amp Ψ) *ᵥ vac)) =
    (E : ℂ) • WithLp.toLp 2 (creV (amp Ψ) *ᵥ vac) at heig
  rw [toEuclideanCLM_toLp, mulVec_oneState_of_numConserving hc, ← WithLp.toLp_smul] at heig
  apply creV_vac_injective
  rw [creV_smul, smul_mulVec]
  exact WithLp.toLp_injective 2 heig

/-- An eigenvalue of a `2 × 2` matrix is a root of its characteristic polynomial. -/
lemma eigen_root_two {B : Matrix (Fin 2) (Fin 2) ℂ} {φ : Fin 2 → ℂ} (hφ : φ ≠ 0) {E : ℂ}
    (h : B *ᵥ φ = E • φ) :
    E ^ 2 - (B 0 0 + B 1 1) * E + (B 0 0 * B 1 1 - B 0 1 * B 1 0) = 0 := by
  have h0 : (B - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ φ = 0 := by
    rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_self]
  have hd := exists_mulVec_eq_zero_iff.mp ⟨φ, hφ, h0⟩
  rw [det_fin_two] at hd
  simp [Matrix.sub_apply, Matrix.smul_apply] at hd
  linear_combination hd

/-- **R3.1 (pure states have static self-energies)**: for a pure N-representable Green's function
of two modes (one particle) and any reference `h`, the self-energy `Σ(z) = (z - h) - G(z)⁻¹` is
independent of `z`. -/
theorem selfEnergy_static_of_pure {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsNRepGreenPure 1 G) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, ∀ z : ℂ, 0 < z.im → selfEnergy h G z = S := by
  obtain ⟨u, a, b, hu, hGz⟩ := isNRepGreenPure_two_mode_iff.mp hG
  set P := vecMulVec u (star u)
  refine ⟨(a : ℂ) • P + (b : ℂ) • (1 - P) - h, fun z hz => ?_⟩
  have hne : ∀ x : ℝ, z - x ≠ 0 := by
    intro x h0; have := congrArg Complex.im h0; simp at this; linarith
  rw [selfEnergy, hGz z hz, inv_two_pole (vecMulVec_mul_self hu) (hne a) (hne b)]
  have : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) = z • P + z • (1 - P) := by
    rw [← smul_add, add_sub_cancel]
  rw [this]
  module

/-- **A dynamical self-energy is not pure-state representable**: if `S` takes two different values
in the upper half plane, then `G(z) = (z - h - S(z))⁻¹` is not the Green's function of a
one-particle eigenstate of any Hermitian number-conserving `H` on two modes. -/
theorem not_isNRepGreenPure_of_dynamic {h : Matrix (Fin 2) (Fin 2) ℂ}
    {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hinv : ∀ z : ℂ, 0 < z.im → IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - h - S z).det)
    (hdyn : ∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ S z₁ ≠ S z₂) :
    ¬ IsNRepGreenPure 1 (fun z => (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - h - S z)⁻¹) := by
  intro hG
  obtain ⟨S₀, hS₀⟩ := selfEnergy_static_of_pure hG h
  have hS : ∀ z : ℂ, 0 < z.im → S z = S₀ := by
    intro z hz
    rw [← hS₀ z hz, selfEnergy, nonsing_inv_nonsing_inv _ (hinv z hz)]
    abel
  obtain ⟨z₁, z₂, h₁, h₂, hne⟩ := hdyn
  exact hne ((hS z₁ h₁).trans (hS z₂ h₂).symm)

/-- The one-particle energies of an ensemble take at most two values: every `E_k` is `E_{k₀}` or
`tr B - E_{k₀}`, with `B` the one-particle block. -/
lemma ens_levels_two_mode {H : FockOp 2} (hH : H.IsHermitian) (hc : IsNumConserving H) {n : ℕ}
    {w : Fin n → ℝ} {Ψ : Fin n → Fock 2} {E : Fin n → ℝ} (hens : IsNEnsemble 1 w Ψ)
    (heig : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k) (k₀ k : Fin n) :
    E k = E k₀ ∨ E k = ((oneBlock H) 0 0).re + ((oneBlock H) 1 1).re - E k₀ := by
  set B := oneBlock H
  have hBre : ∀ i : Fin 2, ((B i i).re : ℂ) = B i i := fun i => coe_re_of_isHermitian hH {i}
  set t : ℝ := (B 0 0).re + (B 1 1).re
  have ht : (t : ℂ) = B 0 0 + B 1 1 := by simp only [t]; push_cast; rw [hBre, hBre]
  have hroot : ∀ k, (E k : ℂ) ^ 2 - (t : ℂ) * E k + (B 0 0 * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro k
    have hφ : amp (Ψ k) ≠ 0 := by
      intro h0; have := amp_unit (hens.2.2 k); rw [h0] at this; simp at this
    rw [ht]; exact eigen_root_two hφ (oneBlock_eigen hc (hens.2.2 k) (heig k))
  have h := (hroot k).trans (hroot k₀).symm
  have : ((E k : ℂ) - E k₀) * ((E k : ℂ) - (t - E k₀)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h0
  · left; exact_mod_cast sub_eq_zero.mp h0
  · right; exact_mod_cast sub_eq_zero.mp h0

/-- **R3.2 (ensembles of two modes have at most four poles)**: every N-representable Green's
function of two modes with one particle is `Σ_{k=1}^4 W_k / (z - ω_k)` with real `ω_k` and positive
semidefinite `W_k` adding up to `1`. -/
theorem isNRepGreen_two_mode_four_poles {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsNRepGreen 1 G) :
    ∃ (ω : Fin 4 → ℝ) (W : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ), (∀ k, (W k).PosSemidef) ∧
      ∑ k, W k = 1 ∧ ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k := by
  obtain ⟨H, hH, hc, n, w, Ψ, E, hens, heig, hGz⟩ := hG
  set B := oneBlock H
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; have := hens.2.1; simp at this
    · exact h0
  set k₀ : Fin n := ⟨0, hn⟩
  set t : ℝ := (B 0 0).re + (B 1 1).re
  have hlev : ∀ k, E k = E k₀ ∨ E k = t - E k₀ := ens_levels_two_mode hH hc hens heig k₀
  set e₀ : ℝ := (H ∅ ∅).re
  set e₂ : ℝ := (H Finset.univ Finset.univ).re
  set P : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun k => (rdm1 (Ψ k))ᵀ
  set I₁ := Finset.univ.filter fun k : Fin n => E k = E k₀
  set I₂ := Finset.univ.filter fun k : Fin n => ¬E k = E k₀
  have hE₂ : ∀ k ∈ I₂, E k = t - E k₀ := fun k hk =>
    (hlev k).resolve_left (Finset.mem_filter.mp hk).2
  have hE₁ : ∀ k ∈ I₁, E k = E k₀ := fun k hk => (Finset.mem_filter.mp hk).2
  refine ⟨![E k₀ - e₀, t - E k₀ - e₀, e₂ - E k₀, e₂ - (t - E k₀)],
    ![∑ k ∈ I₁, (w k : ℂ) • P k, ∑ k ∈ I₂, (w k : ℂ) • P k,
      ∑ k ∈ I₁, (w k : ℂ) • (1 - P k), ∑ k ∈ I₂, (w k : ℂ) • (1 - P k)], ?_, ?_, ?_⟩
  · have hP : ∀ k, (P k).PosSemidef := fun k => (rdm1_posSemidef _).transpose
    have hQ : ∀ k, (1 - P k).PosSemidef := fun k => by
      have := (one_sub_rdm1_posSemidef (hens.2.2 k).1).transpose
      rwa [transpose_sub, transpose_one] at this
    have hw : ∀ k, (0 : ℂ) ≤ (w k : ℂ) := fun k => by exact_mod_cast hens.1 k
    intro j
    fin_cases j
    · show (∑ k ∈ I₁, (w k : ℂ) • P k).PosSemidef
      exact posSemidef_sum _ fun k _ => (hP k).smul (hw k)
    · show (∑ k ∈ I₂, (w k : ℂ) • P k).PosSemidef
      exact posSemidef_sum _ fun k _ => (hP k).smul (hw k)
    · show (∑ k ∈ I₁, (w k : ℂ) • (1 - P k)).PosSemidef
      exact posSemidef_sum _ fun k _ => (hQ k).smul (hw k)
    · show (∑ k ∈ I₂, (w k : ℂ) • (1 - P k)).PosSemidef
      exact posSemidef_sum _ fun k _ => (hQ k).smul (hw k)
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    rw [Finset.sum_filter_add_sum_filter_not, add_assoc, Finset.sum_filter_add_sum_filter_not,
      ← Finset.sum_add_distrib]
    simp only [← smul_add, add_sub_cancel, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one, one_smul]
  · intro z hz
    rw [hGz z hz, greenEns]
    have hk : ∀ k, (w k : ℂ) • greenMat H (Ψ k) z =
        (w k : ℂ) • ((z - ((E k - e₀ : ℝ) : ℂ))⁻¹ • P k +
          (z - ((e₂ - E k : ℝ) : ℂ))⁻¹ • (1 - P k)) :=
      fun k => by rw [greenMat_two_mode hH hc (hens.2.2 k) (heig k) hz]
    simp_rw [hk]
    have s₁ : ∑ k ∈ I₁, (w k : ℂ) • ((z - ((E k - e₀ : ℝ) : ℂ))⁻¹ • P k +
        (z - ((e₂ - E k : ℝ) : ℂ))⁻¹ • (1 - P k)) = ∑ k ∈ I₁, (w k : ℂ) •
        ((z - ((E k₀ - e₀ : ℝ) : ℂ))⁻¹ • P k + (z - ((e₂ - E k₀ : ℝ) : ℂ))⁻¹ • (1 - P k)) :=
      Finset.sum_congr rfl fun k hk => by rw [hE₁ k hk]
    have s₂ : ∑ k ∈ I₂, (w k : ℂ) • ((z - ((E k - e₀ : ℝ) : ℂ))⁻¹ • P k +
        (z - ((e₂ - E k : ℝ) : ℂ))⁻¹ • (1 - P k)) = ∑ k ∈ I₂, (w k : ℂ) •
        ((z - ((t - E k₀ - e₀ : ℝ) : ℂ))⁻¹ • P k +
          (z - ((e₂ - (t - E k₀) : ℝ) : ℂ))⁻¹ • (1 - P k)) :=
      Finset.sum_congr rfl fun k hk => by rw [hE₂ k hk]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => E k = E k₀)]
    change ∑ k ∈ I₁, _ + ∑ k ∈ I₂, _ = _
    rw [s₁, s₂, Fin.sum_univ_four]
    simp only [Matrix.cons_val, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      smul_comm (w _ : ℂ)]
    abel

open Filter Topology in
/-- **S4 for the Hubbard atom**: for `h = ε` and any one-particle ensemble, with `n = γᵀ`,
`z (Σ(z) - U (1 - n)) → U² n (1 - n)` along `z = iη`: the exact second-order coefficient of the
self-energy is `Σ₂ = U² n (1 - n)`, a necessary condition that depends on the interaction. -/
theorem tendsto_selfEnergy_hubH_eps_second (ε U : ℝ) {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {Ψ : ι → Fock 2} (hens : IsNEnsemble 1 w Ψ) :
    Tendsto (fun η : ℝ => (I * η : ℂ) • (selfEnergy ((ε : ℂ) • 1)
        (greenEns (hubH ((ε : ℂ) • 1) U) w Ψ) (I * η) - (U : ℂ) • (1 - (rdm1Ens w Ψ)ᵀ))) atTop
      (𝓝 (((U : ℂ) ^ 2) • ((rdm1Ens w Ψ)ᵀ * (1 - (rdm1Ens w Ψ)ᵀ)))) := by
  set n := (rdm1Ens w Ψ)ᵀ
  set X := ((U : ℂ) ^ 2) • (n * (1 - n))
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun η =>
    (1 - (ε : ℂ) * ((I * η : ℂ) - (0 : ℝ))⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((U : ℂ) * ((I * η : ℂ) - (0 : ℝ))⁻¹) • n
  have h0 := tendsto_inv_I_mul_sub 0
  have hA : Tendsto A atTop (𝓝 1) := by
    have h1 := ((h0.const_mul (ε : ℂ)).const_sub 1).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have h2 := (h0.const_mul (U : ℂ)).smul_const n
    have := h1.sub h2
    rw [mul_zero, sub_zero, one_smul, mul_zero, zero_smul, sub_zero] at this
    exact this
  have hlim := (tendsto_inv_of_tendsto_one hA).const_mul X
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have hz : 0 < (I * η : ℂ).im := by simpa using hη
  have hz0 : (I * η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hη.ne')
  have hB := isUnit_det_hubB ε U hens hz
  have hAB : A η =
      (I * η : ℂ)⁻¹ • ((I * η - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • n) := by
    simp only [A, Complex.ofReal_zero, sub_zero, smul_sub, smul_smul]
    congr 1
    · congr 1; field_simp
    · rw [mul_comm]
  have := invertibleOfNonzero (inv_ne_zero hz0)
  rw [selfEnergy_hubH_eps ε U hens hz, add_sub_cancel_left, hAB,
    Matrix.inv_smul (A := (I * η - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • n)
      ((I * η : ℂ)⁻¹) hB, invOf_eq_inv, inv_inv, mul_smul_comm]

end QM.Green
