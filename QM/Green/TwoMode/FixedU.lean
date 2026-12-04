/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.TwoMode.Complete
import QM.Green.Uniqueness
import QM.Green.HubbardSigma2

/-!
# Two modes at fixed `U`: the complete V-representable sets

On two modes every interaction acts as `U n₀ n₁`, so V-representability at fixed interaction is
V-representability for the Hubbard atom at fixed `U`. With one particle a Green's function is the
Green's function of a ground-state ensemble of some `h + U n₀ n₁` iff either

* (P) `G = P/(z - a) + (1 - P)/(z - b)` with `P = u u†` and `b - U > a` (non-degenerate `h`), or
* (D) `G = ρ/(z - e) + (1 - ρ)/(z - e - U)` with `ρ` a density matrix (`h = e·1`).

For the equal-weight ensemble (D) is restricted to `ρ = ½`.

## Main results

* `isVRepGreen_hubbard_iff` (**A.1**).
* `isVRepGreenEq_hubbard_iff` (**A.2**).
* `greenMat_hubH_fullState`, `isVRepGreen_hubbard_two_iff` (**A.5**): with two particles the
  Green's function is `(z - h - U)⁻¹`, and every free Green's function occurs.
* `isVRepGreen_pure_iff` (**A.3′(a)**): a pure two-pole `G` with poles `a, b` is V-representable at
  `U` iff `|a - b| ≥ U`.
* `not_isVRepGreen_of_three_poles` (**A.3′(b)**): three or more poles are never V-representable.
* `isVRepGreen_deg_iff` (**A.3′(c)**): a degenerate-level `G` with `ρ` not a projector fixes `|U|`
  but not its sign.
* `hubH_green_not_injective` (**B.3**): with `U ≠ 0` an excited state of `h` and the ground state of
  `h' ≠ h` have the same `G`, so `G` alone does not determine `h` once excited states are allowed.
* `hubbard_green_determines_h_all` (**U.6**): for `U ≥ 0`, the `G` of a strictly unique ground state
  determines `h` against every ground-state ensemble.
* `hubbardV_eq_onsiteV`: `hubbardV` is the on-site interaction `onsiteV` of
  `QM/Green/HubbardSigma2` (pairing the two modes).
-/

namespace QM.Green

open Matrix Complex QM.ManyBody
open scoped ComplexOrder

/-- (P): the Green's function of a non-degenerate one-particle ground state of the Hubbard atom. -/
def IsHubbardPure (U : ℝ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (u : Fin 2 → ℂ) (a b : ℝ), star u ⬝ᵥ u = 1 ∧ a < b - U ∧ ∀ z : ℂ, 0 < z.im →
    G z = (z - a)⁻¹ • vecMulVec u (star u) + (z - b)⁻¹ • (1 - vecMulVec u (star u))

/-- (D): the Green's function of a ground-state ensemble of the Hubbard atom with a degenerate
level `h = e·1`; `ρ = (γ)ᵀ` is any density matrix. -/
def IsHubbardDeg (U : ℝ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ), ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ z : ℂ, 0 < z.im →
    G z = (z - e)⁻¹ • ρ + (z - ((e + U : ℝ) : ℂ))⁻¹ • (1 - ρ)

/-- The one-particle ground energy is at most half the trace. -/
lemma two_mul_le_trace_of_isNGround {h : Matrix (Fin 2) (Fin 2) ℂ} {U : ℝ} {Ψ : Fock 2} {E : ℝ}
    (hg : IsNGround (hubH h U) 1 Ψ E) : 2 * E ≤ h.trace.re := by
  have h0 := ground_le_of_isNGround hg (φ := Pi.single 0 1) (by simp [dotProduct])
  have h1 := ground_le_of_isNGround hg (φ := Pi.single 1 1) (by simp [dotProduct])
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply] at h0 h1
  simp only [trace, Fin.sum_univ_two, diag_apply, add_re]
  norm_num at h0 h1
  linarith

/-- The ensemble `γᵀ` of states on one non-degenerate eigenvector is its projector. -/
lemma rdm1Ens_transpose_of_nondeg {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) {U : ℝ}
    {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock 2} (hens : IsNEnsemble 1 w Ψ) {E : ℝ}
    (heig : ∀ k, toFockCLM (hubH h U) (Ψ k) = (E : ℂ) • Ψ k) {u : Fin 2 → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hue : h *ᵥ u = (E : ℂ) • u) (hne : (E : ℂ) ≠ h.trace - E) :
    (rdm1Ens w Ψ)ᵀ = vecMulVec u (star u) := by
  have hw1 : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]
  rw [rdm1Ens, transpose_sum]
  simp_rw [transpose_smul, rdm1_transpose_eq_amp (hens.2.2 _),
    proj_eq_of_eigen hh hu (amp_unit (hens.2.2 _)) hue (amp_eigen (hens.2.2 _) (heig _)) hne]
  rw [← Finset.sum_smul, hw1, one_smul]

/-- A density matrix of two modes is the `γᵀ` of an ensemble of two orthonormal one-particle
states. -/
lemma exists_ens_of_density {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    ∃ (w : Fin 2 → ℝ) (u : Fin 2 → Fin 2 → ℂ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ k, star (u k) ⬝ᵥ u k = 1) ∧ ρ = ∑ k, (w k : ℂ) • vecMulVec (u k) (star (u k)) := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  set bN := hH.eigenvectorBasis
  set u : Fin 2 → Fin 2 → ℂ := fun k => ⇑(bN k)
  have hon : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    rw [← (orthonormal_iff_ite.mp bN.orthonormal) i j, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have hu₁ : star (u 0) ⬝ᵥ u 0 = 1 := by simpa using hon 0 0
  have hu₂ : star (u 1) ⬝ᵥ u 1 = 1 := by simpa using hon 1 1
  have h12 : star (u 0) ⬝ᵥ u 1 = 0 := by simpa using hon 0 1
  set μ := hH.eigenvalues
  have hcomp := vecMulVec_add_vecMulVec_eq_one hu₁ hu₂ h12
  have hspec : ρ = (μ 0 : ℂ) • vecMulVec (u 0) (star (u 0)) +
      (μ 1 : ℂ) • vecMulVec (u 1) (star (u 1)) := by
    calc ρ = ρ * (vecMulVec (u 0) (star (u 0)) + vecMulVec (u 1) (star (u 1))) := by
          rw [hcomp, mul_one]
      _ = _ := by
          rw [mul_add, mul_vecMulVec, mul_vecMulVec, hH.mulVec_eigenvectorBasis,
            hH.mulVec_eigenvectorBasis, ← Complex.coe_smul, ← Complex.coe_smul, smul_vecMulVec,
            smul_vecMulVec]
  have hμ : (μ 0 : ℂ) + μ 1 = 1 := by
    rw [← htr, hspec, trace_add, trace_smul, trace_smul, trace_vecMulVec_self hu₁,
      trace_vecMulVec_self hu₂]
    simp
  refine ⟨μ, u, fun k => hρ.eigenvalues_nonneg k, ?_, fun k => ?_, ?_⟩
  · rw [Fin.sum_univ_two]; exact_mod_cast hμ
  · fin_cases k
    · exact hu₁
    · exact hu₂
  · rw [Fin.sum_univ_two]; exact hspec

/-- **A.1 (two modes, fixed `U`, any ground-state ensemble)**: `G` is V-representable with one
particle iff it has the form (P) or (D). -/
theorem isVRepGreen_hubbard_iff {U : ℝ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsVRepGreen (hubbardV U) 1 G ↔ IsHubbardPure U G ∨ IsHubbardDeg U G := by
  constructor
  · rintro ⟨h, hh, n, w, Ψ, E, hens, hgr, hGz⟩
    have heig : ∀ k, toFockCLM (hubH h U) (Ψ k) = (E : ℂ) • Ψ k := fun k => (hgr k).2.1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; have := hens.2.1; simp at this
      · exact h0
    set k₀ : Fin n := ⟨0, hn⟩
    have hle := two_mul_le_trace_of_isNGround (hgr k₀)
    have hG : ∀ z : ℂ, 0 < z.im → G z = (z - E)⁻¹ • (rdm1Ens w Ψ)ᵀ +
        (z - ((h.trace.re - E + U : ℝ) : ℂ))⁻¹ • (1 - (rdm1Ens w Ψ)ᵀ) := fun z hz => by
      rw [hGz z hz]; exact greenEns_hubH_of_eigen hh U hens heig hz
    rcases hle.lt_or_eq with hlt | heq
    · left
      set u := amp (Ψ k₀)
      have hne : (E : ℂ) ≠ h.trace - E := by
        rw [← trace_eq_re_of_isHermitian hh]; intro h0
        have h2 : ((2 * E : ℝ) : ℂ) = (h.trace.re : ℂ) := by push_cast; linear_combination h0
        have : (2 * E : ℝ) = h.trace.re := by exact_mod_cast h2
        linarith
      have hρ := rdm1Ens_transpose_of_nondeg hh hens heig (amp_unit (hens.2.2 k₀))
        (amp_eigen (hens.2.2 k₀) (heig k₀)) hne
      refine ⟨u, E, h.trace.re - E + U, amp_unit (hens.2.2 k₀), by linarith, fun z hz => ?_⟩
      rw [hG z hz, hρ]
    · right
      refine ⟨(rdm1Ens w Ψ)ᵀ, E, (rdm1Ens_posSemidef hens.1 Ψ).transpose, ?_, fun z hz => ?_⟩
      · rw [trace_transpose, trace_rdm1Ens hens]; simp
      · rw [hG z hz, show h.trace.re - E + U = E + U by linarith]
  · rintro (⟨u, a, b, hu, hab, hGz⟩ | ⟨ρ, e, hρ, htr, hGz⟩)
    · obtain ⟨h, hh, -, -, hgr, hG⟩ := exists_hubH_of_two_pole U a b hu hab
      exact ⟨h, hh, 1, ![1], ![oneState u], a, isNEnsemble_single (isNState_oneState hu),
        fun k => by fin_cases k; exact hgr,
        fun z hz => by rw [hGz z hz, ← hG z hz]; exact (greenEns_single _ _ z).symm⟩
    · obtain ⟨w, u, hw0, hw1, hu, hρw⟩ := exists_ens_of_density hρ htr
      have hens : IsNEnsemble 1 w (fun k => oneState (u k)) :=
        ⟨hw0, hw1, fun k => isNState_oneState (hu k)⟩
      refine ⟨(e : ℂ) • 1, isHermitian_eps e, 2, w, fun k => oneState (u k), e, hens,
        fun k => isNGround_hubH_eps e U (hens.2.2 k), fun z hz => ?_⟩
      have hT : (rdm1Ens w fun k => oneState (u k))ᵀ = ρ := by
        rw [rdm1Ens, transpose_sum, hρw]
        simp_rw [transpose_smul, rdm1_oneState_transpose]
      rw [hGz z hz]
      have := greenEns_hubH_eps e U hens hz
      rw [hT] at this
      exact this.symm

/-! ### A.2: the equal-weight ensemble -/

/-- (D) at `ρ = ½`: the equal-weight ensemble of a degenerate level. -/
def IsHubbardHalf (U : ℝ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ e : ℝ, ∀ z : ℂ, 0 < z.im →
    G z = (z - e)⁻¹ • ((2 : ℂ)⁻¹ • 1) + (z - ((e + U : ℝ) : ℂ))⁻¹ • (1 - (2 : ℂ)⁻¹ • 1)

/-- If `h = E N + (tr h - E)(1 - N)` and `E ≠ tr h - E` is the eigenvalue of `φ`, then
`N = φ φ†`. -/
lemma eq_proj_of_form {h N : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) {E : ℝ}
    (hform : h = (E : ℂ) • N + (h.trace - E) • (1 - N)) {φ : Fin 2 → ℂ} (hφ : star φ ⬝ᵥ φ = 1)
    (hφe : h *ᵥ φ = (E : ℂ) • φ) (hne : (E : ℂ) ≠ h.trace - E) : N = vecMulVec φ (star φ) := by
  have h2 := eq_of_eigen_two hh hφ hφe
  set P := vecMulVec φ (star φ)
  set c := h.trace - E
  have key : ((E : ℂ) - c) • (N - P) =
      ((E : ℂ) • N + c • (1 - N)) - ((E : ℂ) • P + c • (1 - P)) := by
    module
  rw [← hform, ← h2, sub_self] at key
  exact sub_eq_zero.mp ((smul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr hne))

/-- **A.2 (two modes, fixed `U`, equal-weight ensemble)**: `G` is V-representable by the
zero-temperature limit of the Gibbs state iff it has the form (P), or (D) with `ρ = ½`. -/
theorem isVRepGreenEq_hubbard_iff {U : ℝ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsVRepGreenEq (hubbardV U) 1 G ↔ IsHubbardPure U G ∨ IsHubbardHalf U G := by
  constructor
  · rintro ⟨h, hG⟩
    have hh := hG.1
    obtain ⟨E, N, hle, -, hform, hGz, ⟨φ, hφ, hφe⟩, -, hdeg⟩ := vrepEqBy_hubbard_form hG
    rcases hle.lt_or_eq with hlt | heq
    · left
      have hne : (E : ℂ) ≠ h.trace - E := by
        rw [← trace_eq_re_of_isHermitian hh]; intro h0
        have h2 : (E : ℂ) = ((h.trace.re - E : ℝ) : ℂ) := by push_cast; exact h0
        have : E = h.trace.re - E := by exact_mod_cast h2
        linarith
      refine ⟨φ, E, h.trace.re - E + U, hφ, by linarith, fun z hz => ?_⟩
      rw [hGz z hz, eq_proj_of_form hh hform hφ hφe hne]
    · right
      refine ⟨E, fun z hz => ?_⟩
      rw [hGz z hz, hdeg heq, ← heq]
  · rintro (⟨u, a, b, hu, hab, hGz⟩ | ⟨e, hGz⟩)
    · obtain ⟨h, hh, hue, hlt, hgr, hG⟩ := exists_hubH_of_two_pole U a b hu hab
      obtain ⟨G', hG'⟩ := exists_vrepEqBy_hubbard U hh
      obtain ⟨E, N, -, -, hform, hGz', ⟨φ, hφ, hφe⟩, hmin, -⟩ := vrepEqBy_hubbard_form hG'
      have hEa : E = a := by
        have h1 := hmin u hu
        rw [hue, dotProduct_smul, hu, smul_eq_mul, mul_one] at h1
        have h2 := ground_le_of_isNGround hgr hφ
        rw [hφe, dotProduct_smul, hφ, smul_eq_mul, mul_one] at h2
        simp only [ofReal_re] at h1 h2
        linarith
      subst hEa
      have hne : (E : ℂ) ≠ h.trace - E := by
        rw [← trace_eq_re_of_isHermitian hh]; intro h0
        have h2 : (E : ℂ) = ((h.trace.re - E : ℝ) : ℂ) := by push_cast; exact h0
        have : E = h.trace.re - E := by exact_mod_cast h2
        linarith
      have hN : N = vecMulVec u (star u) := by
        rw [eq_proj_of_form hh hform hφ hφe hne,
          proj_eq_of_eigen hh hu hφ hue hφe hne]
      refine ⟨h, hG'.congr fun z hz => ?_⟩
      rw [hGz' z hz, hGz z hz, ← hG z hz, greenMat_hubH hh hu hue U hz, hN]
    · obtain ⟨G', hG'⟩ := exists_vrepEqBy_hubbard U (isHermitian_eps e)
      obtain ⟨E, N, -, -, -, hGz', ⟨φ, hφ, hφe⟩, -, hdeg⟩ := vrepEqBy_hubbard_form hG'
      have hEe : E = e := by
        rw [smul_mulVec, one_mulVec] at hφe
        have := congrArg (fun v => star φ ⬝ᵥ v) hφe
        simp only [dotProduct_smul, hφ, smul_eq_mul, mul_one] at this
        exact_mod_cast this.symm
      subst hEe
      have htr : ((E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = E + E := by
        simp [trace]; ring
      refine ⟨(E : ℂ) • 1, hG'.congr fun z hz => ?_⟩
      rw [hGz' z hz, hGz z hz, hdeg (by rw [htr]; ring), htr, show E + E - E + U = E + U by ring]

/-! ### A.5: two particles on two modes -/

lemma fockMat_hubbardV_one (h : Matrix (Fin 2) (Fin 2) ℂ) (U : ℝ) :
    fockMat h (hubbardV U) 1 = h + (U : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [fockMat, hubbardV, Fin.sum_univ_two] <;> ring

/-- The Green's function of the doubly occupied state of the Hubbard atom is the free Green's
function of `h + U`. -/
theorem greenMat_hubH_fullState {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) (U : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    greenMat (hubH h U) fullState z = greenFree (h + (U : ℂ) • 1) z := by
  have hH := hubH_isHermitian hh U
  have hc := hubH_isNumConserving h U
  obtain ⟨h'', -, hfree⟩ := greenMat_fullState_free hH hc
  have m1 := hasFirstMoment_greenMat (h := h) (V := hubbardV U) hH (fullState_eigen hH hc)
    isNState_fullState.1
  have m2 := (hasFirstMoment_greenFree h'').congr fun z hz => (hfree z hz).symm
  have hmom := m1.unique m2
  rw [rdm1_fullState, fockMat_hubbardV_one] at hmom
  rw [hfree z hz, hmom]

/-- **A.5 (two particles on two modes, any `U`)**: V-representable = N-representable = the free
Green's functions `(z - h')⁻¹`, `h'` Hermitian (`h' = h + U`). -/
theorem isVRepGreen_hubbard_two_iff {U : ℝ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsVRepGreen (hubbardV U) 2 G ↔
      ∃ h' : Matrix (Fin 2) (Fin 2) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → G z = greenFree h' z := by
  have hU1 : ((U : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := isHermitian_eps U
  constructor
  · rintro ⟨h, hh, n, w, Ψ, E, hens, -, hGz⟩
    refine ⟨h + (U : ℂ) • 1, hh.add hU1, fun z hz => ?_⟩
    rw [hGz z hz]
    change greenEns (hubH h U) w Ψ z = _
    rw [greenEns_of_phases hens.2.1 (fun k => ⟨Ψ k Finset.univ,
      phase_of_unit (hens.2.2 k).1 isNState_fullState.1 (eq_smul_fullState (hens.2.2 k)),
      eq_smul_fullState (hens.2.2 k)⟩), greenMat_hubH_fullState hh U hz]
  · rintro ⟨h', hh', hG⟩
    have hh : (h' - (U : ℂ) • 1).IsHermitian := hh'.sub hU1
    refine ⟨h' - (U : ℂ) • 1, hh, 1, ![1], ![fullState],
      (hubH (h' - (U : ℂ) • 1) U Finset.univ Finset.univ).re,
      isNEnsemble_single isNState_fullState,
      fun k => ?_, fun z hz => ?_⟩
    · fin_cases k
      exact isNGround_fullState (hubH_isHermitian hh U) (hubH_isNumConserving _ U)
    change _ = greenEns (hubH _ U) _ _ z
    rw [greenEns_single, greenMat_hubH_fullState hh U hz, sub_add_cancel, hG z hz]

/-! ### A.3′: what the fixed-`U` sets exclude -/

/-- Every V-representable `G` (one particle, fixed `U`) has at most two poles. -/
lemma two_pole_of_isVRepGreen {U : ℝ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsVRepGreen (hubbardV U) 1 G) :
    ∃ (p q : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      ∀ z : ℂ, 0 < z.im → G z = (z - p)⁻¹ • A + (z - q)⁻¹ • B := by
  rcases isVRepGreen_hubbard_iff.mp hG with ⟨u, a, b, -, -, hGz⟩ | ⟨ρ, e, -, -, hGz⟩
  · exact ⟨a, b, _, _, hGz⟩
  · exact ⟨e, e + U, _, _, hGz⟩

/-- `1 - ρ` is a density matrix with `ρ`. -/
lemma one_sub_posSemidef_of_density {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : (1 - ρ).PosSemidef := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  set bN := hH.eigenvectorBasis
  set u : Fin 2 → Fin 2 → ℂ := fun k => ⇑(bN k)
  have hon : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    rw [← (orthonormal_iff_ite.mp bN.orthonormal) i j, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have hu₁ : star (u 0) ⬝ᵥ u 0 = 1 := by simpa using hon 0 0
  have hu₂ : star (u 1) ⬝ᵥ u 1 = 1 := by simpa using hon 1 1
  have h12 : star (u 0) ⬝ᵥ u 1 = 0 := by simpa using hon 0 1
  set μ := hH.eigenvalues
  have hcomp := vecMulVec_add_vecMulVec_eq_one hu₁ hu₂ h12
  have hspec : ρ = (μ 0 : ℂ) • vecMulVec (u 0) (star (u 0)) +
      (μ 1 : ℂ) • vecMulVec (u 1) (star (u 1)) := by
    calc ρ = ρ * (vecMulVec (u 0) (star (u 0)) + vecMulVec (u 1) (star (u 1))) := by
          rw [hcomp, mul_one]
      _ = _ := by
          rw [mul_add, mul_vecMulVec, mul_vecMulVec, hH.mulVec_eigenvectorBasis,
            hH.mulVec_eigenvectorBasis, ← Complex.coe_smul, ← Complex.coe_smul, smul_vecMulVec,
            smul_vecMulVec]
  have hμ : (μ 0 : ℂ) + μ 1 = 1 := by
    rw [← htr, hspec, trace_add, trace_smul, trace_smul, trace_vecMulVec_self hu₁,
      trace_vecMulVec_self hu₂]
    simp
  have h1 : 1 - ρ = (μ 1 : ℂ) • vecMulVec (u 0) (star (u 0)) +
      (μ 0 : ℂ) • vecMulVec (u 1) (star (u 1)) := by
    rw [hspec, ← hcomp]
    have : (μ 1 : ℂ) = 1 - μ 0 := by linear_combination hμ
    rw [this]; module
  rw [h1]
  exact ((posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast hρ.eigenvalues_nonneg 1)).add
    ((posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast hρ.eigenvalues_nonneg 0))

/-- **A.3′(a)**: a pure two-pole `G = P/(z - a) + (1 - P)/(z - b)` is V-representable at `U` iff
`|a - b| ≥ U`. -/
theorem isVRepGreen_pure_iff {U a b : ℝ} {u : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1) :
    IsVRepGreen (hubbardV U) 1
        (fun z => (z - a)⁻¹ • vecMulVec u (star u) + (z - b)⁻¹ • (1 - vecMulVec u (star u))) ↔
      U ≤ |a - b| := by
  set P := vecMulVec u (star u)
  have hP : P.trace = 1 := trace_vecMulVec_self hu
  have hab := abs_sub_comm a b
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  constructor
  · intro hV
    by_contra hlt
    push Not at hlt
    have hU : 0 < U := lt_of_le_of_lt (abs_nonneg _) hlt
    have hin : ∀ {p q : ℝ} {A B : Matrix (Fin 2) (Fin 2) ℂ},
        (∀ z : ℂ, 0 < z.im → (z - a)⁻¹ • P + (z - b)⁻¹ • (1 - P) = (z - p)⁻¹ • A + (z - q)⁻¹ • B) →
        ∀ x, res ![p, q] ![A, B] x ≠ 0 → x = a ∨ x = b := fun hG x hx =>
      mem_of_res_two_ne (by rwa [residue_eq_of_two_pole hG x])
    rcases isVRepGreen_hubbard_iff.mp hV with ⟨u', a', b', hu', hab', hG'⟩ | ⟨ρ, e, hρ, htr, hG'⟩
    · have hne : a' ≠ b' := by intro h; linarith
      have hP' := trace_vecMulVec_self hu'
      have ha' := hin hG' a' (by rw [res_two_left hne]; exact ne_zero_of_trace_one hP')
      have hb' := hin hG' b' (by rw [res_two_right hne]; exact one_sub_ne_zero_of_trace_one hP')
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first | exact hne rfl | linarith
    · have hne : e ≠ e + U := by intro h; linarith
      have he := hin hG' e (by rw [res_two_left hne]; exact ne_zero_of_trace_one htr)
      have heU := hin hG' (e + U) (by
        rw [res_two_right hne]; exact one_sub_ne_zero_of_trace_one htr)
      rcases he with rfl | rfl <;> rcases heU with h | h <;> linarith
  · intro hle
    have hperp := vecMulVec_add_vecMulVec_eq_one hu (perp_unit hu) (star_dotProduct_perp u)
    have hQ : 1 - P = vecMulVec (perp u) (star (perp u)) := by rw [← hperp]; abel
    apply isVRepGreen_hubbard_iff.mpr
    by_cases hba : U < b - a
    · exact Or.inl ⟨u, a, b, hu, by linarith, fun z _ => rfl⟩
    by_cases hab' : U < a - b
    · refine Or.inl ⟨perp u, b, a, perp_unit hu, by linarith, fun z _ => ?_⟩
      rw [← hQ, sub_sub_cancel, add_comm]
    · right
      rcases abs_cases (a - b) with ⟨habs, -⟩ | ⟨habs, -⟩
      · -- `a - b = U`
        refine ⟨1 - P, b, one_sub_posSemidef_of_density (posSemidef_vecMulVec_self_star u) hP,
          by rw [trace_sub, trace_one, hP]; simp; norm_num, fun z _ => ?_⟩
        rw [sub_sub_cancel, show b + U = a by linarith, add_comm]
      · -- `b - a = U`
        exact ⟨P, a, posSemidef_vecMulVec_self_star u, hP, fun z _ => by
          rw [show a + U = b by linarith]⟩

/-- **A.3′(b)**: a Green's function with more than two distinct poles (nonzero residues at three
distinct points) is V-representable (one particle) for no `U`. -/
theorem not_isVRepGreen_of_three_poles {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    {W : ι → Matrix (Fin 2) (Fin 2) ℂ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k) {x₁ x₂ x₃ : ℝ} (h12 : x₁ ≠ x₂)
    (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hr : ∀ x, x = x₁ ∨ x = x₂ ∨ x = x₃ → ∑ k, (if ω k = x then (1 : ℂ) else 0) • W k ≠ 0)
    (U : ℝ) : ¬ IsVRepGreen (hubbardV U) 1 G := by
  intro hV
  obtain ⟨p, q, A, B, hpq⟩ := two_pole_of_isVRepGreen hV
  have hmem : ∀ x, x = x₁ ∨ x = x₂ ∨ x = x₃ → x = p ∨ x = q := fun x hx =>
    mem_of_res_two_ne (by
      rw [← residue_eq_of_lehmann (ω := ω) (W := W) (ω' := ![p, q]) (W' := ![A, B])
        (fun z hz => by rw [lehmann_two]; exact (hG z hz).symm.trans (hpq z hz)) x]
      exact hr x hx)
  rcases hmem x₁ (Or.inl rfl) with h1 | h1 <;> rcases hmem x₂ (Or.inr (Or.inl rfl)) with h2 | h2 <;>
    rcases hmem x₃ (Or.inr (Or.inr rfl)) with h3 | h3 <;>
    first | exact h12 (h1.trans h2.symm) | exact h13 (h1.trans h3.symm) |
      exact h23 (h2.trans h3.symm)

/-- **A.3′(c)**: if `U ≠ 0` and `ρ` is a density matrix that is not a projector, then
`G = ρ/(z - e) + (1 - ρ)/(z - e - U)` is V-representable at `U'` iff `U' = ±U`: `G` determines
`|U|` but not its sign. -/
theorem isVRepGreen_deg_iff {U e : ℝ} (hU : U ≠ 0) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hproj : ρ * ρ ≠ ρ) (U' : ℝ) :
    IsVRepGreen (hubbardV U') 1 (fun z => (z - e)⁻¹ • ρ + (z - ((e + U : ℝ) : ℂ))⁻¹ • (1 - ρ)) ↔
      U' = U ∨ U' = -U := by
  have hne : e ≠ e + U := by intro h; exact hU (by linarith)
  constructor
  · intro hV
    rcases isVRepGreen_hubbard_iff.mp hV with ⟨u', a', b', hu', -, hG'⟩ | ⟨ρ', e', -, htr', hG'⟩
    · exfalso
      have hres := residue_eq_of_two_pole hG' e
      rw [res_two_left hne] at hres
      apply hproj
      have hP := vecMulVec_mul_self hu'
      rw [hres, res_two]
      split_ifs <;> simp [sub_mul, mul_sub, hP]
    · have hin : ∀ x, res ![e', e' + U'] ![ρ', 1 - ρ'] x ≠ 0 → x = e' ∨ x = e' + U' :=
        fun x hx => mem_of_res_two_ne hx
      have he := hin e (by
        rw [← residue_eq_of_two_pole hG' e, res_two_left hne]; exact ne_zero_of_trace_one htr)
      have heU := hin (e + U) (by
        rw [← residue_eq_of_two_pole hG' (e + U), res_two_right hne]
        exact one_sub_ne_zero_of_trace_one htr)
      rcases he with h | h <;> rcases heU with h' | h'
      · exact absurd (by linarith : U = 0) hU
      · left; linarith
      · right; linarith
      · exact absurd (by linarith : U = 0) hU
  · rintro (rfl | rfl)
    · exact isVRepGreen_hubbard_iff.mpr (Or.inr ⟨ρ, e, hρ, htr, fun z _ => rfl⟩)
    · refine isVRepGreen_hubbard_iff.mpr (Or.inr ⟨1 - ρ, e + U,
        one_sub_posSemidef_of_density hρ htr,
        by rw [trace_sub, trace_one, htr]; simp; norm_num, fun z _ => ?_⟩)
      rw [sub_sub_cancel, show e + U + -U = e by ring]
      exact add_comm _ _

/-! ### B.3: on two modes `G` alone does not determine `h` once excited states are allowed -/

section TwoModeCounterexample

/-- `h = diag(0, A)`. -/
noncomputable def cexH (A : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (A : ℂ)]

/-- `h' = diag(U, A - U)`. -/
noncomputable def cexH' (U A : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(U : ℂ), ((A - U : ℝ) : ℂ)]

lemma cexH_isHermitian (A : ℝ) : (cexH A).IsHermitian := by
  rw [cexH, isHermitian_diagonal_iff]
  intro i; fin_cases i <;> simp [IsSelfAdjoint]

lemma cexH'_isHermitian (U A : ℝ) : (cexH' U A).IsHermitian := by
  rw [cexH', isHermitian_diagonal_iff]
  intro i; fin_cases i <;> simp [IsSelfAdjoint]

lemma one_sub_vecMulVec_single_one :
    1 - vecMulVec ![(0 : ℂ), 1] (star ![(0 : ℂ), 1]) =
      vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]

lemma one_sub_vecMulVec_single_zero :
    1 - vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]) =
      vecMulVec ![(0 : ℂ), 1] (star ![(0 : ℂ), 1]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]

/-- **B.3**: on two modes with `U ≠ 0`, the state `c₁†|∅⟩` of `h = diag(0, A)` and the state
`c₀†|∅⟩` of `h' = diag(U, A - U)` are eigenstates with the same Green's function
`G = P₀/(z - U) + P₁/(z - A)`, but `h ≠ h'` and their density matrices differ. For `2U < A` the
second is the ground state of `h'` (and for `0 < A` the first is an excited state of `h`). -/
theorem hubH_green_not_injective (U A : ℝ) (hU : U ≠ 0) :
    (toFockCLM (hubH (cexH A) U) (oneState ![0, 1]) = (A : ℂ) • oneState ![0, 1]) ∧
    (toFockCLM (hubH (cexH' U A) U) (oneState ![1, 0]) = (U : ℂ) • oneState ![1, 0]) ∧
    (∀ z : ℂ, 0 < z.im →
      greenMat (hubH (cexH A) U) (oneState ![0, 1]) z =
        greenMat (hubH (cexH' U A) U) (oneState ![1, 0]) z) ∧
    cexH A ≠ cexH' U A ∧ rdm1 (oneState ![(0 : ℂ), 1]) ≠ rdm1 (oneState ![1, 0]) ∧
    (2 * U < A → IsNGround (hubH (cexH' U A) U) 1 (oneState ![1, 0]) U) := by
  have hu₁ : star ![(0 : ℂ), 1] ⬝ᵥ ![0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have hu₀ : star ![(1 : ℂ), 0] ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have he₁ : cexH A *ᵥ ![0, 1] = (A : ℂ) • ![0, 1] := by
    ext i; fin_cases i <;> simp [cexH, mulVec_diagonal]
  have he₀ : cexH' U A *ᵥ ![1, 0] = (U : ℂ) • ![1, 0] := by
    ext i; fin_cases i <;> simp [cexH', mulVec_diagonal]
  have htr : (cexH A).trace.re = A := by simp [cexH, trace, Fin.sum_univ_two]
  have htr' : (cexH' U A).trace.re = A := by simp [cexH', trace, Fin.sum_univ_two]
  refine ⟨hubH_oneState_eigen U he₁, hubH_oneState_eigen U he₀, fun z hz => ?_, fun hh => ?_,
    fun hγ => ?_, fun hA => ?_⟩
  · rw [greenMat_hubH (cexH_isHermitian A) hu₁ he₁ U hz,
      greenMat_hubH (cexH'_isHermitian U A) hu₀ he₀ U hz, htr, htr',
      one_sub_vecMulVec_single_one, one_sub_vecMulVec_single_zero]
    have h1 : ((A - A + U : ℝ) : ℂ) = (U : ℂ) := by push_cast; ring
    have h2 : ((A - U + U : ℝ) : ℂ) = (A : ℂ) := by push_cast; ring
    rw [h1, h2, add_comm]
  · have := congrFun (congrFun hh 0) 0
    simp [cexH, cexH'] at this
    exact hU (by exact_mod_cast this.symm)
  · have := congrFun (congrFun (congrArg transpose hγ) 1) 1
    rw [rdm1_oneState_transpose, rdm1_oneState_transpose] at this
    simp [vecMulVec] at this
  · exact isNGround_hubH (cexH'_isHermitian U A) hu₀ he₀ U (by rw [htr']; linarith)

end TwoModeCounterexample

/-! ### U.6: two modes with `U ≥ 0` -/

lemma pairForm_hubbardV (U : ℝ) (η : Matrix (Fin 2) (Fin 2) ℂ) :
    pairForm (hubbardV U) η η = U * (η 0 0 * η 1 1 - η 0 1 * η 1 0) := by
  simp [pairForm, hubbardV, Fin.sum_univ_two]
  ring

lemma re_pairForm_hubbardV_nonpos {U : ℝ} (hU : 0 ≤ U) {η : Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η.IsHermitian) (htr : η.trace = 0) : (pairForm (hubbardV U) η η).re ≤ 0 := by
  have h00 : (starRingEnd ℂ) (η 0 0) = η 0 0 := by simpa using hη.apply 0 0
  have h11 : (starRingEnd ℂ) (η 1 1) = η 1 1 := by simpa using hη.apply 1 1
  have h10 : η 1 0 = (starRingEnd ℂ) (η 0 1) := by simpa using (hη.apply 1 0).symm
  have hsum : η 0 0 + η 1 1 = 0 := by simpa [trace, Fin.sum_univ_two] using htr
  have h11' : η 1 1 = -η 0 0 := by linear_combination hsum
  have him : (η 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00
  rw [pairForm_hubbardV, h11', h10, Complex.re_ofReal_mul]
  have : (η 0 0 * -η 0 0 - η 0 1 * (starRingEnd ℂ) (η 0 1)).re =
      -((η 0 0).re ^ 2 + Complex.normSq (η 0 1)) := by
    rw [Complex.mul_conj, Complex.sub_re, Complex.ofReal_re]
    simp [Complex.mul_re, him]; ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos hU (by nlinarith [Complex.normSq_nonneg (η 0 1)])

/-- **U.6 (two modes, `U ≥ 0`, any `N`)**: the Green's function of a strictly unique `N`-particle
ground state of the Hubbard atom determines `h` against every ground-state ensemble of `h' + U n₀
n₁`, mixed poles included. -/
theorem hubbard_green_determines_h_all {U : ℝ} (hU : 0 ≤ U) {N : ℕ}
    {h h' : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) (hh' : h'.IsHermitian)
    {Ψ₀ : Fock 2} {E : ℝ} (hgr : IsNGround (hubH h U) N Ψ₀ E)
    (huniq : ∀ Φ, IsNState N Φ → (inner ℂ Φ (toFockCLM (hubH h U) Φ)).re ≤ E →
      ∃ c : ℂ, Φ = c • Ψ₀)
    {n' : ℕ} {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock 2} {E' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hgr' : ∀ k, IsNGround (hubH h' U) N (Ψ' k) E')
    (hG : ∀ z : ℂ, 0 < z.im → greenMat (hubH h U) Ψ₀ z = greenEns (hubH h' U) w' Ψ' z) :
    h' = h := by
  refine (eq_of_hk_green (V := hubbardV U) (hubH_isHermitian hh U) (hubH_isHermitian hh' U)
    hgr huniq hens' hgr' ?_ hG).2
  refine re_pairForm_hubbardV_nonpos hU ((rdm1Ens_isHermitian w' Ψ').sub (rdm1_isHermitian Ψ₀)) ?_
  rw [trace_sub, trace_rdm1Ens hens', trace_rdm1 hgr.1, sub_self]

/-- The two-mode Hubbard interaction is the on-site interaction pairing the two modes. -/
lemma hubbardV_eq_onsiteV (U : ℝ) : hubbardV U = onsiteV U ![1, 0] := by
  funext x y
  obtain ⟨a, b⟩ := x
  fin_cases a <;> fin_cases b <;> simp [hubbardV, onsiteV, and_comm]

end QM.Green
