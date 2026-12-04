/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.TwoMode.Ensemble
import QM.Green.Vacuum

/-!
# The complete N-representable set of two modes

For two modes the representable Green's functions can be listed completely.

* **One particle.** `G` is the Green's function of an ensemble of one-particle eigenstates of a
  Hermitian number-conserving `H` iff
  `G(z) = p P₁/(z - a₁) + (1-p) P₂/(z - a₂) + p P₂/(z - b₁) + (1-p) P₁/(z - b₂)`
  for an orthonormal basis `u₁, u₂` (`P_k = u_k u_k†`), `p ∈ [0, 1]` and real poles with
  `a₁ + b₁ = a₂ + b₂` (`a_k = λ_k - E_∅`, `b_k = E₁₂ - λ_k`).
* The generic necessary conditions (Herglotz, at most four poles, positive semidefinite weights
  adding up to `1`) are therefore **not sufficient**: `¼ Σ_{x ∈ {0,1,2,10}} (z - x)⁻¹` satisfies
  them but is not representable.

## Main results

* `isNRepGreen_two_mode_one_iff` (**R5.1**).
* `quarterG_lehmann_not_isNRepGreen` (**R5.2**).

With zero or two particles the N-representable Green's functions are exactly the free
`(z - h')⁻¹`, `h'` Hermitian: these are `isNRepGreen_zero_iff` and `isNRepGreen_full_iff` (any `M`,
in `QM.Green.Vacuum`).
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology
open scoped ComplexOrder

/-! ### Two-by-two helpers -/

lemma oneBlock_isHermitian {H : FockOp 2} (hH : H.IsHermitian) : (oneBlock H).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, oneBlock, of_apply]
  exact hH.apply {i} {j}

/-- In a non-degenerate level the eigenprojector is unique: if `h u = μ u`, `h φ = μ φ` (unit
vectors) and the other eigenvalue `tr h - μ` differs from `μ`, then `φ φ† = u u†`. -/
lemma proj_eq_of_eigen {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) {u φ : Fin 2 → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hφ : star φ ⬝ᵥ φ = 1) {μ : ℝ} (hue : h *ᵥ u = (μ : ℂ) • u)
    (hφe : h *ᵥ φ = (μ : ℂ) • φ) (hne : (μ : ℂ) ≠ h.trace - μ) :
    vecMulVec φ (star φ) = vecMulVec u (star u) := by
  have hspec := eq_of_eigen_two hh hu hue
  have h1 : (h.trace - μ - μ) • ((1 - vecMulVec u (star u)) *ᵥ φ) = 0 := by
    have e := hφe
    conv_lhs at e => rw [hspec]
    rw [add_mulVec, smul_mulVec, smul_mulVec] at e
    have hX : (1 - vecMulVec u (star u)) *ᵥ φ = φ - vecMulVec u (star u) *ᵥ φ := by
      rw [sub_mulVec, one_mulVec]
    rw [hX] at e ⊢
    linear_combination (norm := module) e
  rcases smul_eq_zero.mp h1 with h0 | h0
  · exact absurd (by linear_combination -h0) hne
  have hφu : φ = (star u ⬝ᵥ φ) • u := by
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec_self, sub_eq_zero] at h0
    exact h0
  have hc : star (star u ⬝ᵥ φ) * (star u ⬝ᵥ φ) = 1 := by
    have := hφ
    rw [hφu, star_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul,
      mul_one] at this
    exact this
  rw [hφu, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, hc, one_smul]

/-- An ensemble of one-particle eigenstates with a common energy `E` (general `H`). -/
lemma greenEns_two_mode_common {H : FockOp 2} (hH : H.IsHermitian) (hc : IsNumConserving H)
    {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock 2} (hens : IsNEnsemble 1 w Ψ) {E : ℝ}
    (heig : ∀ k, toFockCLM H (Ψ k) = (E : ℂ) • Ψ k) {z : ℂ} (hz : 0 < z.im) :
    greenEns H w Ψ z = (z - ((E - (H ∅ ∅).re : ℝ) : ℂ))⁻¹ • (rdm1Ens w Ψ)ᵀ +
      (z - (((H Finset.univ Finset.univ).re - E : ℝ) : ℂ))⁻¹ • (1 - (rdm1Ens w Ψ)ᵀ) := by
  rw [greenEns]
  simp_rw [greenMat_two_mode hH hc (hens.2.2 _) (heig _) hz]
  have hw : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]
  rw [rdm1Ens, transpose_sum]
  simp only [transpose_smul, smul_add, smul_sub, smul_comm (w _ : ℂ) (_ : ℂ)⁻¹,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hw,
    one_smul]

/-! ### R5.1: the characterization -/

/-- The Green's functions of the form
`p P₁/(z - a₁) + (1-p) P₂/(z - a₂) + p P₂/(z - b₁) + (1-p) P₁/(z - b₂)` with an orthonormal basis
`u₁, u₂`, `p ∈ [0, 1]` and `a₁ + b₁ = a₂ + b₂`. -/
def IsTwoModeOneForm (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (u₁ u₂ : Fin 2 → ℂ) (p a₁ a₂ b₁ b₂ : ℝ), star u₁ ⬝ᵥ u₁ = 1 ∧ star u₂ ⬝ᵥ u₂ = 1 ∧
    star u₁ ⬝ᵥ u₂ = 0 ∧ 0 ≤ p ∧ p ≤ 1 ∧ a₁ + b₁ = a₂ + b₂ ∧ ∀ z : ℂ, 0 < z.im →
      G z = ((p : ℂ) * (z - a₁)⁻¹) • vecMulVec u₁ (star u₁) +
        ((1 - p : ℝ) * (z - a₂)⁻¹ : ℂ) • vecMulVec u₂ (star u₂) +
        ((p : ℂ) * (z - b₁)⁻¹) • vecMulVec u₂ (star u₂) +
        ((1 - p : ℝ) * (z - b₂)⁻¹ : ℂ) • vecMulVec u₁ (star u₁)

lemma star_dotProduct_swap {u v : Fin 2 → ℂ} (h : star u ⬝ᵥ v = 0) : star v ⬝ᵥ u = 0 := by
  have := congrArg star h
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star,
    star_zero] at this ⊢
  linear_combination this

/-- **R5.1, `⇐`**: every Green's function of this form is N-representable. -/
theorem isNRepGreen_of_twoModeOneForm {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsTwoModeOneForm G) : IsNRepGreen 1 G := by
  obtain ⟨u₁, u₂, p, a₁, a₂, b₁, b₂, hu₁, hu₂, h12, hp0, hp1, hab, hGz⟩ := hG
  have h21 := star_dotProduct_swap h12
  set P₁ := vecMulVec u₁ (star u₁)
  set P₂ := vecMulVec u₂ (star u₂)
  have hcomp : P₁ + P₂ = 1 := vecMulVec_add_vecMulVec_eq_one hu₁ hu₂ h12
  set h : Matrix (Fin 2) (Fin 2) ℂ := (a₁ : ℂ) • P₁ + (a₂ : ℂ) • P₂
  have hP₁H : P₁.IsHermitian := by rw [IsHermitian, conjTranspose_vecMulVec, star_star]
  have hP₂H : P₂.IsHermitian := by rw [IsHermitian, conjTranspose_vecMulVec, star_star]
  have hh : h.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hP₁H.eq,
      hP₂H.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, h]
  have he₁ : h *ᵥ u₁ = (a₁ : ℂ) • u₁ := by
    simp only [h, add_mulVec, smul_mulVec, P₁, P₂, vecMulVec_mulVec_self, hu₁, h21, one_smul,
      zero_smul, smul_zero, add_zero]
  have he₂ : h *ᵥ u₂ = (a₂ : ℂ) • u₂ := by
    simp only [h, add_mulVec, smul_mulVec, P₁, P₂, vecMulVec_mulVec_self, hu₂, h12, one_smul,
      zero_smul, smul_zero, zero_add]
  have htr : h.trace.re = a₁ + a₂ := by
    simp [h, trace_add, trace_smul, P₁, P₂, trace_vecMulVec_self hu₁, trace_vecMulVec_self hu₂]
  set U : ℝ := b₁ - a₂
  refine ⟨hubH h U, hubH_isHermitian hh U, hubH_isNumConserving h U, 2, ![p, 1 - p],
    ![oneState u₁, oneState u₂], ![a₁, a₂], ⟨?_, ?_, ?_⟩, ?_, fun z hz => ?_⟩
  · intro k; fin_cases k <;> simp [hp0, hp1]
  · simp [Fin.sum_univ_two]
  · intro k; fin_cases k
    · exact isNState_oneState hu₁
    · exact isNState_oneState hu₂
  · intro k; fin_cases k
    · exact hubH_oneState_eigen U he₁
    · exact hubH_oneState_eigen U he₂
  rw [hGz z hz, greenEns, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [greenMat_hubH hh hu₁ he₁ U hz, greenMat_hubH hh hu₂ he₂ U hz, htr]
  have e1 : 1 - P₁ = P₂ := by rw [← hcomp]; abel
  have e2 : 1 - P₂ = P₁ := by rw [← hcomp]; abel
  rw [e1, e2]
  have hb1 : ((a₁ + a₂ - a₁ + U : ℝ) : ℂ) = b₁ := by simp only [U]; push_cast; ring
  have hb2 : ((a₁ + a₂ - a₂ + U : ℝ) : ℂ) = b₂ := by
    simp only [U]; push_cast; rw [show (b₂ : ℂ) = a₁ + b₁ - a₂ by exact_mod_cast by linarith]; ring
  rw [hb1, hb2]
  simp only [smul_add, smul_smul]
  push_cast
  abel

/-- **R5.1, `⇒`**: every N-representable Green's function of two modes (one particle) has this
form. -/
theorem twoModeOneForm_of_isNRepGreen {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsNRepGreen 1 G) : IsTwoModeOneForm G := by
  obtain ⟨H, hH, hc, n, w, Ψ, E, hens, heig, hGz⟩ := hG
  set B := oneBlock H
  have hB : B.IsHermitian := oneBlock_isHermitian hH
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; have := hens.2.1; simp at this
    · exact h0
  set k₀ : Fin n := ⟨0, hn⟩
  set r := E k₀
  set t : ℝ := (B 0 0).re + (B 1 1).re
  set e₀ : ℝ := (H ∅ ∅).re
  set e₂ : ℝ := (H Finset.univ Finset.univ).re
  have hlev : ∀ k, E k = r ∨ E k = t - r := ens_levels_two_mode hH hc hens heig k₀
  have hBre : ∀ i : Fin 2, ((B i i).re : ℂ) = B i i := fun i => coe_re_of_isHermitian hH {i}
  have htr : B.trace = (t : ℂ) := by
    simp only [t, trace, Fin.sum_univ_two, diag_apply]; push_cast; rw [hBre, hBre]
  have hφu : ∀ k, star (amp (Ψ k)) ⬝ᵥ amp (Ψ k) = 1 := fun k => amp_unit (hens.2.2 k)
  have hφe : ∀ k, B *ᵥ amp (Ψ k) = (E k : ℂ) • amp (Ψ k) :=
    fun k => oneBlock_eigen hc (hens.2.2 k) (heig k)
  have hPk : ∀ k, (rdm1 (Ψ k))ᵀ = vecMulVec (amp (Ψ k)) (star (amp (Ψ k))) :=
    fun k => rdm1_transpose_eq_amp (hens.2.2 k)
  have hw1 : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]
  by_cases hd : r = t - r
  · -- degenerate level: diagonalize the ensemble's `γᵀ`
    have hall : ∀ k, E k = r := fun k => (hlev k).elim id (fun h => h.trans hd.symm)
    have heig' : ∀ k, toFockCLM H (Ψ k) = (r : ℂ) • Ψ k := fun k => by rw [heig k, hall k]
    set N := (rdm1Ens w Ψ)ᵀ
    have hNpsd : N.PosSemidef := (rdm1Ens_posSemidef hens.1 Ψ).transpose
    have hNH : N.IsHermitian := hNpsd.isHermitian
    set bN := hNH.eigenvectorBasis
    set u₁ : Fin 2 → ℂ := ⇑(bN 0)
    set u₂ : Fin 2 → ℂ := ⇑(bN 1)
    have hon : ∀ i j, star (⇑(bN i) : Fin 2 → ℂ) ⬝ᵥ ⇑(bN j) = if i = j then 1 else 0 := by
      intro i j
      rw [← (orthonormal_iff_ite.mp bN.orthonormal) i j, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
    have hu₁ : star u₁ ⬝ᵥ u₁ = 1 := by simpa using hon 0 0
    have hu₂ : star u₂ ⬝ᵥ u₂ = 1 := by simpa using hon 1 1
    have h12 : star u₁ ⬝ᵥ u₂ = 0 := by simpa using hon 0 1
    set μ := hNH.eigenvalues
    have hcomp := vecMulVec_add_vecMulVec_eq_one hu₁ hu₂ h12
    have hNspec : N = (μ 0 : ℂ) • vecMulVec u₁ (star u₁) + (μ 1 : ℂ) • vecMulVec u₂ (star u₂) := by
      calc N = N * (vecMulVec u₁ (star u₁) + vecMulVec u₂ (star u₂)) := by rw [hcomp, mul_one]
        _ = _ := by
          rw [mul_add, mul_vecMulVec, mul_vecMulVec, hNH.mulVec_eigenvectorBasis,
            hNH.mulVec_eigenvectorBasis, ← Complex.coe_smul, ← Complex.coe_smul, smul_vecMulVec,
            smul_vecMulVec]
    have hNtr : N.trace = 1 := by
      rw [trace_transpose, trace_rdm1Ens hens]; simp
    have hμ : (μ 0 : ℂ) + μ 1 = 1 := by
      rw [← hNtr, hNspec, trace_add, trace_smul, trace_smul, trace_vecMulVec_self hu₁,
        trace_vecMulVec_self hu₂]
      simp
    have hμr : μ 0 + μ 1 = 1 := by exact_mod_cast hμ
    have hμ0 : 0 ≤ μ 0 := hNpsd.eigenvalues_nonneg 0
    have hμ1 : 0 ≤ μ 1 := hNpsd.eigenvalues_nonneg 1
    refine ⟨u₁, u₂, μ 0, r - e₀, r - e₀, e₂ - r, e₂ - r, hu₁, hu₂, h12, hμ0, by linarith,
      rfl, fun z hz => ?_⟩
    rw [hGz z hz, greenEns_two_mode_common hH hc hens heig' hz]
    change (z - ((r - e₀ : ℝ) : ℂ))⁻¹ • N + (z - ((e₂ - r : ℝ) : ℂ))⁻¹ • (1 - N) = _
    have h1μ : ((1 - μ 0 : ℝ) : ℂ) = μ 1 := by push_cast; linear_combination -hμ
    rw [hNspec, ← hcomp, h1μ]
    have hμ1' : (μ 1 : ℂ) = 1 - μ 0 := by linear_combination hμ
    rw [hμ1']
    module
  · -- non-degenerate levels: every state sits on `u₁` or on `u₂ = u₁^⊥`
    set u₁ := amp (Ψ k₀)
    set u₂ := perp u₁
    have hu₁ := hφu k₀
    have hu₂ := perp_unit hu₁
    have h12 := star_dotProduct_perp u₁
    have hspec := eq_of_eigen_two hB hu₁ (hφe k₀)
    have hv : B *ᵥ u₂ = ((t - r : ℝ) : ℂ) • u₂ := by
      conv_lhs => rw [hspec]
      rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec_self,
        h12, zero_smul, smul_zero, zero_add, sub_zero, htr]
      push_cast; rfl
    have hne₁ : (r : ℂ) ≠ B.trace - r := by
      rw [htr]; intro h0; apply hd; exact_mod_cast (by linear_combination h0 : (r : ℂ) = t - r)
    have hne₂ : ((t - r : ℝ) : ℂ) ≠ B.trace - ((t - r : ℝ) : ℂ) := by
      rw [htr]; intro h0; apply hd
      have : ((t - r : ℝ) : ℂ) = (r : ℂ) := by push_cast at h0 ⊢; linear_combination h0
      exact_mod_cast (show (r : ℂ) = ((t - r : ℝ) : ℂ) from this.symm)
    have hP₁ : ∀ k, E k = r → (rdm1 (Ψ k))ᵀ = vecMulVec u₁ (star u₁) := by
      intro k hk
      rw [hPk k]
      exact proj_eq_of_eigen hB hu₁ (hφu k) (hφe k₀) (by rw [hφe k, hk]) hne₁
    have hP₂ : ∀ k, E k = t - r → (rdm1 (Ψ k))ᵀ = vecMulVec u₂ (star u₂) := by
      intro k hk
      rw [hPk k]
      exact proj_eq_of_eigen hB hu₂ (hφu k) hv (by rw [hφe k, hk]) hne₂
    set I₁ := Finset.univ.filter fun k : Fin n => E k = r
    set I₂ := Finset.univ.filter fun k : Fin n => ¬E k = r
    set p : ℝ := ∑ k ∈ I₁, w k
    have hp1 : ∑ k ∈ I₂, w k = 1 - p := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => E k = r) w
      rw [hens.2.1] at this; simp only [p]; linarith
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun k _ => hens.1 k
    have hp1' : p ≤ 1 := by
      have : 0 ≤ ∑ k ∈ I₂, w k := Finset.sum_nonneg fun k _ => hens.1 k
      linarith
    have hcomp := vecMulVec_add_vecMulVec_eq_one hu₁ hu₂ h12
    refine ⟨u₁, u₂, p, r - e₀, t - r - e₀, e₂ - r, e₂ - (t - r), hu₁, hu₂, h12, hp0, hp1',
      by ring, fun z hz => ?_⟩
    rw [hGz z hz, greenEns]
    simp_rw [greenMat_two_mode hH hc (hens.2.2 _) (heig _) hz]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => E k = r)]
    change ∑ k ∈ I₁, _ + ∑ k ∈ I₂, _ = _
    have s₁ : ∑ k ∈ I₁, (w k : ℂ) • ((z - ((E k - e₀ : ℝ) : ℂ))⁻¹ • (rdm1 (Ψ k))ᵀ +
        (z - ((e₂ - E k : ℝ) : ℂ))⁻¹ • (1 - (rdm1 (Ψ k))ᵀ)) =
        (p : ℂ) • ((z - ((r - e₀ : ℝ) : ℂ))⁻¹ • vecMulVec u₁ (star u₁) +
          (z - ((e₂ - r : ℝ) : ℂ))⁻¹ • vecMulVec u₂ (star u₂)) := by
      simp only [p, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      rw [hP₁ k hk', hk', ← hcomp, add_sub_cancel_left]
    have s₂ : ∑ k ∈ I₂, (w k : ℂ) • ((z - ((E k - e₀ : ℝ) : ℂ))⁻¹ • (rdm1 (Ψ k))ᵀ +
        (z - ((e₂ - E k : ℝ) : ℂ))⁻¹ • (1 - (rdm1 (Ψ k))ᵀ)) =
        ((1 - p : ℝ) : ℂ) • ((z - ((t - r - e₀ : ℝ) : ℂ))⁻¹ • vecMulVec u₂ (star u₂) +
          (z - ((e₂ - (t - r) : ℝ) : ℂ))⁻¹ • vecMulVec u₁ (star u₁)) := by
      rw [← hp1]
      simp only [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (hlev k).resolve_left (Finset.mem_filter.mp hk).2
      rw [hP₂ k hk', hk', ← hcomp, add_sub_cancel_right]
    rw [s₁, s₂]
    simp only [smul_add, smul_smul]
    abel

/-- **R5.1 (the complete N-representable set of two modes, one particle)**. -/
theorem isNRepGreen_two_mode_one_iff {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsNRepGreen 1 G ↔ IsTwoModeOneForm G :=
  ⟨twoModeOneForm_of_isNRepGreen, isNRepGreen_of_twoModeOneForm⟩

/-! ### R5.2: the generic conditions are not sufficient -/

/-- The poles `0, 1, 2, 10` of the counterexample. -/
def quarterPoles : Fin 4 → ℝ := ![0, 1, 2, 10]

/-- The counterexample `G(z) = ¼ Σ_{x ∈ {0,1,2,10}} (z - x)⁻¹ · 1`. -/
noncomputable def quarterG (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, (z - quarterPoles k)⁻¹ • ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ))

lemma quarterPoles_injective : Function.Injective quarterPoles := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [quarterPoles] at h

lemma det_smul_vecMulVec (c : ℂ) (u : Fin 2 → ℂ) : (c • vecMulVec u (star u)).det = 0 := by
  rw [det_fin_two]
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- **R5.2**: `quarterG` has the Lehmann form with four poles and positive semidefinite weights
adding up to `1` (so it is Herglotz, S1–S2, and satisfies N1 and the bound of R3.2), yet it is not
N-representable. -/
theorem quarterG_lehmann_not_isNRepGreen :
    (∀ _k : Fin 4, ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) ∧
      ∑ _k : Fin 4, (4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∧
      ¬ IsNRepGreen 1 quarterG := by
  refine ⟨fun _ => PosSemidef.one.smul (by norm_num [Complex.le_def]), ?_, fun hG => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    norm_num
  obtain ⟨u₁, u₂, p, a₁, a₂, b₁, b₂, -, -, -, -, -, -, hGz⟩ := twoModeOneForm_of_isNRepGreen hG
  set ω' : Fin 4 → ℝ := ![a₁, a₂, b₁, b₂]
  set W' : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![(p : ℂ) • vecMulVec u₁ (star u₁),
    ((1 - p : ℝ) : ℂ) • vecMulVec u₂ (star u₂), (p : ℂ) • vecMulVec u₂ (star u₂),
    ((1 - p : ℝ) : ℂ) • vecMulVec u₁ (star u₁)]
  have hdet : ∀ l, (W' l).det = 0 := by
    intro l; fin_cases l <;> exact det_smul_vecMulVec _ _
  have hL : ∀ z : ℂ, 0 < z.im →
      ∑ k, (z - quarterPoles k)⁻¹ • ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ∑ l, (z - ω' l)⁻¹ • W' l := by
    intro z hz
    have := hGz z hz
    rw [quarterG] at this
    rw [this, Fin.sum_univ_four]
    simp only [ω', W', Matrix.cons_val, smul_smul]
    congr 1 <;> [congr 1; skip] <;> [congr 1; skip; skip] <;> congr 1 <;> ring
  have R := residue_eq_of_lehmann hL
  simp only [res] at R
  have hLHS : ∀ k, ∑ j, (if quarterPoles j = quarterPoles k then (1 : ℂ) else 0) •
      ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (4 : ℂ)⁻¹ • 1 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; rw [ite_eq_right (fun h => hj (quarterPoles_injective h)), zero_smul]
    · simp
  have hex : ∀ k, ∃ l, ω' l = quarterPoles k := by
    intro k
    by_contra hno
    rw [not_exists] at hno
    have := R (quarterPoles k)
    rw [hLHS k] at this
    simp only [hno, ite_false, zero_smul, Finset.sum_const_zero] at this
    have h00 := congrFun (congrFun this 0) 0
    norm_num at h00
  choose g hg using hex
  have hginj : Function.Injective g := fun k₁ k₂ h =>
    quarterPoles_injective ((hg k₁).symm.trans (h ▸ hg k₂))
  have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
  have hsingle : ∀ l, ω' l = quarterPoles 0 → l = g 0 := by
    intro l hl
    obtain ⟨k, rfl⟩ := hgsurj l
    rw [hg k] at hl
    rw [quarterPoles_injective hl]
  have h0 := R (quarterPoles 0)
  rw [hLHS 0, Finset.sum_eq_single (g 0), ite_eq_left (hg 0), one_smul] at h0
  · have := congrArg Matrix.det h0
    rw [hdet, det_smul, det_one] at this
    norm_num at this
  · intro l _ hl; rw [ite_eq_right (fun h => hl (hsingle l h)), zero_smul]
  · simp

end QM.Green
