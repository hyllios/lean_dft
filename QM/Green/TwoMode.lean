/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import QM.Green.OneMode

/-!
# Two modes: the Hubbard atom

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

/-! ### One-dimensional sectors -/

/-- In a sector with a single configuration the sector energy is the diagonal entry of `H`. -/
lemma sectorEnergy_of_card_eq_one {M : ℕ} {H : FockOp M} (hH : H.IsHermitian)
    {P : Finset (Fin M) → Prop} [DecidablePred P] (hP : Fintype.card {s // P s} = 1)
    (a : {s // P s}) : sectorEnergy hH P a = (H a.1 a.1).re := by
  have hsub : Subsingleton {s // P s} := Fintype.card_le_one_iff_subsingleton.mp hP.le
  set hS := hH.submatrix (Subtype.val : {s // P s} → Finset (Fin M))
  set v := hS.eigenvectorBasis a
  have hnorm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 a
  have hva : star (v a) * v a = 1 := by
    have := hnorm
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_subsingleton _ a] at this
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, this]
    simp
  rw [sectorEnergy, hS.eigenvalues_eq a]
  simp only [dotProduct, mulVec, submatrix_apply, Fintype.sum_subsingleton _ a, Pi.star_apply]
  rw [show star (v a) * (H a.1 a.1 * v a) = H a.1 a.1 * (star (v a) * v a) by ring, hva, mul_one]
  rfl

/-! ### One-particle states `c†(u)|∅⟩` -/

section OneState

variable {M : ℕ}

/-- The one-particle state `c†(u)|∅⟩ = Σ_i u_i c_i† |∅⟩`. -/
noncomputable def oneState (u : Fin M → ℂ) : Fock M := WithLp.toLp 2 (creV u *ᵥ vac)

lemma annV_mulVec_oneState (χ u : Fin M → ℂ) :
    annV χ *ᵥ (creV u *ᵥ vac) = (star χ ⬝ᵥ u) • (vac : Finset (Fin M) → ℂ) := by
  rw [annV_creV_mulVec, annV_mulVec_vac, mulVec_zero, sub_zero]

lemma star_vac_dotProduct_vac : star (vac : Finset (Fin M) → ℂ) ⬝ᵥ vac = 1 := by
  simp [vac, dotProduct, Pi.single_apply]

lemma ann_mulVec_oneState (j : Fin M) (u : Fin M → ℂ) :
    ann j *ᵥ (creV u *ᵥ vac) = u j • (vac : Finset (Fin M) → ℂ) := by
  rw [ann_eq_annV, annV_mulVec_oneState]
  congr 1
  simp [dotProduct, Pi.single_apply]

/-- `⟨c†(u)∅, c†(u)∅⟩ = ⟨u, u⟩`. -/
lemma oneState_dotProduct (u : Fin M → ℂ) :
    star (creV u *ᵥ vac) ⬝ᵥ (creV u *ᵥ vac) = star u ⬝ᵥ u := by
  rw [← star_dotProduct_conjTranspose_mulVec, ← annV, annV_mulVec_oneState, dotProduct_smul,
    star_vac_dotProduct_vac, smul_eq_mul, mul_one]

lemma isNState_oneState {u : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) : IsNState 1 (oneState u) := by
  refine ⟨?_, ?_⟩
  · have h : inner ℂ (oneState u) (oneState u) = 1 := by
      have := inner_toFockCLM (1 : FockOp M) (oneState u)
      rw [map_one, _root_.one_apply_eq_self, one_mulVec] at this
      rw [this]
      exact (oneState_dotProduct u).trans hu
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖oneState u‖ ^ 2 = 1 := by
      have h' : ((‖oneState u‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
      exact_mod_cast h'
    nlinarith [norm_nonneg (oneState u), sq_nonneg (‖oneState u‖ - 1)]
  · unfold numTotOp oneState
    rw [toEuclideanCLM_toLp]
    have := numTot_mulVec_strV (fun _ : Fin 1 => u)
    rw [strV_succ, strV_zero] at this
    rw [this]
    simp

/-- The one-body matrix of `c†(u)|∅⟩`: `γᵀ = u u†`. -/
lemma rdm1_oneState_transpose (u : Fin M → ℂ) :
    (rdm1 (oneState u))ᵀ = vecMulVec u (star u) := by
  ext i j
  have hc : cre j = (ann j)ᴴ := by rw [ann, conjTranspose_conjTranspose]
  rw [transpose_apply, rdm1, creOp, annOp, ← mul_apply_eq_comp, ← map_mul,
    inner_toFockCLM, oneState, ← mulVec_mulVec, hc, star_dotProduct_conjTranspose_mulVec,
    ann_mulVec_oneState, ann_mulVec_oneState,
    star_smul, smul_dotProduct, dotProduct_smul, star_vac_dotProduct_vac, vecMulVec_apply,
    Pi.star_apply]
  simp [mul_comm]

end OneState

/-! ### The Green's function of a one-particle state on two modes -/

lemma card_two_particle : Fintype.card {s : Finset (Fin 2) // s.card = 1 + 1} = 1 := by
  rw [card_sector]; rfl

lemma card_zero_particle : Fintype.card {s : Finset (Fin 2) // s.card + 1 = 1} = 1 := by
  rw [card_sector_pred le_rfl]; rfl

/-- **The Green's function of a one-particle state on two modes**: for a one-particle eigenstate
`Ψ` with energy `E` of a Hermitian number-conserving `H`,
`G(z) = γᵀ / (z - (E - E_∅)) + (1 - γᵀ) / (z - (E_{12} - E))`, where `E_∅ = H_{∅∅}` and
`E_{12} = H_{12,12}` are the energies of the empty and the doubly occupied configuration. -/
theorem greenMat_two_mode {H : FockOp 2} (hH : H.IsHermitian) (hc : IsNumConserving H)
    {Ψ : Fock 2} (hN : IsNState 1 Ψ) {E : ℝ} (hΨ : toFockCLM H Ψ = (E : ℂ) • Ψ) {z : ℂ}
    (hz : 0 < z.im) :
    greenMat H Ψ z = (z - ((E - (H ∅ ∅).re : ℝ) : ℂ))⁻¹ • (rdm1 Ψ)ᵀ +
      (z - (((H Finset.univ Finset.univ).re - E : ℝ) : ℂ))⁻¹ • (1 - (rdm1 Ψ)ᵀ) := by
  have hp : Subsingleton {s : Finset (Fin 2) // s.card = 1 + 1} :=
    Fintype.card_le_one_iff_subsingleton.mp card_two_particle.le
  have hh : Subsingleton {s : Finset (Fin 2) // s.card + 1 = 1} :=
    Fintype.card_le_one_iff_subsingleton.mp card_zero_particle.le
  set ap : {s : Finset (Fin 2) // s.card = 1 + 1} := ⟨Finset.univ, rfl⟩
  set ah : {s : Finset (Fin 2) // s.card + 1 = 1} := ⟨∅, rfl⟩
  have hsp := sum_particle_weight (hH := hH) hN
  have hsh := sum_hole_weight (hH := hH) hN
  rw [Fintype.sum_subsingleton _ ap] at hsp
  rw [Fintype.sum_subsingleton _ ah] at hsh
  rw [greenMat_eq_sector (hH := hH) hc hN hΨ hz, Fintype.sum_subsingleton _ ap,
    Fintype.sum_subsingleton _ ah, hsp, hsh, sectorEnergy_of_card_eq_one hH card_two_particle,
    sectorEnergy_of_card_eq_one hH card_zero_particle, add_comm]

/-- Conversely to `apply_eq_zero_of_card_ne`: an operator that does not connect different
particle numbers conserves the particle number. -/
lemma isNumConserving_of_apply {M : ℕ} {H : FockOp M}
    (h : ∀ s t : Finset (Fin M), s.card ≠ t.card → H s t = 0) : IsNumConserving H := by
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single t, Finset.sum_eq_single s]
  · rw [numTot_apply, numTot_apply, ite_eq_left rfl, ite_eq_left rfl]
    by_cases hst : s.card = t.card
    · rw [hst, mul_comm]
    · rw [h s t hst]; ring
  · intro b _ hb; rw [numTot_apply, ite_eq_right (Ne.symm hb), zero_mul]
  · simp
  · intro b _ hb; rw [numTot_apply, ite_eq_right hb, mul_zero]
  · simp

/-- The transposed one-body matrix of a one-particle state on two modes is a rank-one projector
`u u†`. -/
lemma exists_rdm1_two_mode {Ψ : Fock 2} (hN : IsNState 1 Ψ) :
    ∃ u : Fin 2 → ℂ, star u ⬝ᵥ u = 1 ∧ (rdm1 Ψ)ᵀ = vecMulVec u (star u) := by
  have h0 : (0 : FockOp 2).IsHermitian := isHermitian_zero
  have hh : Subsingleton {s : Finset (Fin 2) // s.card + 1 = 1} :=
    Fintype.card_le_one_iff_subsingleton.mp card_zero_particle.le
  set ah : {s : Finset (Fin 2) // s.card + 1 = 1} := ⟨∅, rfl⟩
  have hsh := sum_hole_weight (hH := h0) hN
  rw [Fintype.sum_subsingleton _ ah] at hsh
  refine ⟨holeVec h0 1 Ψ ah, ?_, hsh.symm⟩
  have htr := trace_rdm1 hN
  rw [← trace_transpose, ← hsh, Nat.cast_one] at htr
  rw [← htr, trace, dotProduct]
  simp [vecMulVec_apply, mul_comm]

/-- **T1 (pure N-representable Green's functions of two modes)**: `G` is the Green's function of a
one-particle eigenstate of some Hermitian number-conserving `H` on two modes iff
`G(z) = P / (z - a) + (1 - P) / (z - b)` with `P = u u†` a rank-one orthogonal projector and real
`a, b`. -/
theorem isNRepGreenPure_two_mode_iff {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    IsNRepGreenPure 1 G ↔ ∃ (u : Fin 2 → ℂ) (a b : ℝ), star u ⬝ᵥ u = 1 ∧
      ∀ z, 0 < z.im → G z = (z - a)⁻¹ • vecMulVec u (star u) +
        (z - b)⁻¹ • (1 - vecMulVec u (star u)) := by
  constructor
  · rintro ⟨H, hH, hc, Ψ, E, hN, hΨ, hG⟩
    obtain ⟨u, hu, hγ⟩ := exists_rdm1_two_mode hN
    refine ⟨u, E - (H ∅ ∅).re, (H Finset.univ Finset.univ).re - E, hu, fun z hz => ?_⟩
    rw [hG z hz, greenMat_two_mode hH hc hN hΨ hz, hγ]
  · rintro ⟨u, a, b, hu, hG⟩
    set Ψ := oneState u
    set ψ : Finset (Fin 2) → ℂ := Ψ.ofLp
    have hN := isNState_oneState hu
    have hsupp : ∀ s : Finset (Fin 2), s.card ≠ 1 → ψ s = 0 :=
      fun s hs => isNState_apply_eq_zero hN hs
    have hψψ : star ψ ⬝ᵥ ψ = 1 := (oneState_dotProduct u).trans hu
    set H : FockOp 2 := (a : ℂ) • vecMulVec ψ (star ψ) +
      ((a + b : ℝ) : ℂ) • Matrix.single Finset.univ Finset.univ 1
    have hsingle : (Matrix.single Finset.univ Finset.univ (1 : ℂ) : FockOp 2)ᴴ =
        Matrix.single Finset.univ Finset.univ 1 := by
      ext s t
      simp only [conjTranspose_apply, Matrix.single, of_apply]
      by_cases hs : Finset.univ = s <;> by_cases ht : Finset.univ = t <;> simp [hs, ht]
    have hH : H.IsHermitian := by
      rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
        conjTranspose_vecMulVec, star_star, hsingle, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal]
    have hc : IsNumConserving H := by
      refine isNumConserving_of_apply fun s t hst => ?_
      simp only [H, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
        Matrix.single, of_apply, smul_eq_mul]
      have h1 : ψ s * star (ψ t) = 0 := by
        by_cases hs : s.card = 1
        · rw [hsupp t (fun ht => hst (hs.trans ht.symm)), star_zero, mul_zero]
        · rw [hsupp s hs, zero_mul]
      rw [h1, mul_zero, zero_add, ite_eq_right fun h => hst (by rw [← h.1, ← h.2]), mul_zero]
    have hψu : ψ Finset.univ = 0 := hsupp _ (by decide)
    have hψe : ψ ∅ = 0 := hsupp _ (by decide)
    have hv : vecMulVec ψ (star ψ) *ᵥ ψ = ψ := by
      funext s
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, mul_assoc, ← Finset.mul_sum]
      rw [show ∑ x, star (ψ x) * ψ x = star ψ ⬝ᵥ ψ from rfl, hψψ, mul_one]
    have hs : (Matrix.single Finset.univ Finset.univ (1 : ℂ) : FockOp 2) *ᵥ ψ = 0 := by
      rw [single_mulVec, hψu, mul_zero]
      simp
    have hΨ : toFockCLM H Ψ = (a : ℂ) • Ψ := by
      change toFockCLM H (WithLp.toLp 2 ψ) = (a : ℂ) • WithLp.toLp 2 ψ
      rw [toEuclideanCLM_toLp, ← WithLp.toLp_smul, add_mulVec, smul_mulVec, smul_mulVec, hv, hs,
        smul_zero, add_zero]
    refine ⟨H, hH, hc, Ψ, a, hN, hΨ, fun z hz => ?_⟩
    rw [hG z hz, greenMat_two_mode hH hc hN hΨ hz, rdm1_oneState_transpose]
    have h1 : (H ∅ ∅).re = 0 := by
      simp [H, vecMulVec_apply, hψe, Matrix.single,
        show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide]
    have h2 : (H Finset.univ Finset.univ).re = a + b := by
      simp [H, vecMulVec_apply, hψu, Matrix.single]
    rw [h1, h2]
    congr 3 <;> push_cast <;> ring

/-! ### The Hubbard atom: `H = Σ h_ij c_i† c_j + U n₀ n₁` -/

lemma univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide

lemma finset_fin_two (s : Finset (Fin 2)) : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
  revert s; decide

/-- The on-site interaction `U n₀ n₁` as a two-body matrix `V_{ij,kl}`. -/
def hubbardV (U : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p = q ∧ p.1 ≠ p.2 then (U : ℂ) else 0

/-- The Hubbard-atom Hamiltonian `Σ h_ij c_i† c_j + U n₀ n₁`. -/
noncomputable def hubH (h : Matrix (Fin 2) (Fin 2) ℂ) (U : ℝ) : FockOp 2 := ham h (hubbardV U)

lemma twoBody_hubbardV_apply (U : ℝ) (s t : Finset (Fin 2)) :
    twoBody (hubbardV U) s t = if s = Finset.univ ∧ t = Finset.univ then (U : ℂ) else 0 := by
  rcases finset_fin_two s with rfl | rfl | rfl | rfl <;>
  rcases finset_fin_two t with rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) [twoBody, hubbardV, Fin.sum_univ_two, Matrix.mul_apply, cre,
    ann_apply, jwSign, below, univ_finset_fin_two, Finset.sum_insert, Matrix.smul_apply]
  ring

lemma oneBody_two_mode_apply (h : Matrix (Fin 2) (Fin 2) ℂ) (s t : Finset (Fin 2)) :
    oneBody h s t =
      if s = ∅ ∨ t = ∅ then 0 else
      if s = Finset.univ ∧ t = Finset.univ then h 0 0 + h 1 1 else
      if s = Finset.univ ∨ t = Finset.univ then 0 else
      h (if s = {0} then 0 else 1) (if t = {0} then 0 else 1) := by
  rcases finset_fin_two s with rfl | rfl | rfl | rfl <;>
  rcases finset_fin_two t with rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) [oneBody, Fin.sum_univ_two, Matrix.mul_apply, cre, ann_apply,
    jwSign, below, univ_finset_fin_two, Finset.sum_insert]

lemma hubH_empty (h : Matrix (Fin 2) (Fin 2) ℂ) (U : ℝ) : hubH h U ∅ ∅ = 0 := by
  simp (config := {decide := true}) [hubH, ham, oneBody_two_mode_apply, twoBody_hubbardV_apply]

lemma hubH_univ (h : Matrix (Fin 2) (Fin 2) ℂ) (U : ℝ) :
    hubH h U Finset.univ Finset.univ = h 0 0 + h 1 1 + U := by
  simp (config := {decide := true}) [hubH, ham, oneBody_two_mode_apply, twoBody_hubbardV_apply]

lemma hubH_isNumConserving (h : Matrix (Fin 2) (Fin 2) ℂ) (U : ℝ) : IsNumConserving (hubH h U) := by
  refine isNumConserving_of_apply fun s t hst => ?_
  rw [hubH, ham, Matrix.add_apply, oneBody_apply_eq_zero_of_card_ne h hst, twoBody_hubbardV_apply,
    ite_eq_right fun h' => hst (by rw [h'.1, h'.2]), add_zero]

lemma hubH_isHermitian {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) (U : ℝ) :
    (hubH h U).IsHermitian := by
  have h2 : (twoBody (hubbardV U)).IsHermitian := by
    ext s t
    rw [conjTranspose_apply, twoBody_hubbardV_apply, twoBody_hubbardV_apply]
    by_cases hs : s = Finset.univ <;> by_cases ht : t = Finset.univ <;>
      simp [hs, ht, Complex.conj_ofReal]
  exact (oneBody_isHermitian hh).add h2

/-- The amplitudes of `c†(u)|∅⟩` on two modes. -/
lemma oneState_two_mode_apply (u : Fin 2 → ℂ) (s : Finset (Fin 2)) :
    (creV u *ᵥ vac) s = if s = {0} then u 0 else if s = {1} then u 1 else 0 := by
  rcases finset_fin_two s with rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) [creV, cre, vac, mulVec, dotProduct, Fin.sum_univ_two,
    univ_finset_fin_two, jwSign, below, Matrix.sum_apply, Pi.single_apply]

/-- **The Hubbard atom on one-particle states**: `H c†(u)|∅⟩ = c†(h u)|∅⟩`. -/
lemma hubH_mulVec_oneState (h : Matrix (Fin 2) (Fin 2) ℂ) (U : ℝ) (u : Fin 2 → ℂ) :
    hubH h U *ᵥ (creV u *ᵥ vac) = creV (h *ᵥ u) *ᵥ vac := by
  funext s
  rw [oneState_two_mode_apply, mulVec, dotProduct]
  simp only [oneState_two_mode_apply, univ_finset_fin_two]
  rcases finset_fin_two s with rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) [Finset.sum_insert, hubH, ham, oneBody_two_mode_apply,
    twoBody_hubbardV_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- Every one-particle state on two modes is `c†(u)|∅⟩` with `u_j = Ψ_{{j}}`. -/
lemma eq_oneState_two_mode {Ψ : Fock 2} (hN : IsNState 1 Ψ) :
    Ψ = oneState (fun j => Ψ {j}) := by
  ext s
  change Ψ s = (creV _ *ᵥ vac) s
  rw [oneState_two_mode_apply]
  rcases finset_fin_two s with rfl | rfl | rfl | rfl
  · simp [isNState_apply_eq_zero hN (show (∅ : Finset (Fin 2)).card ≠ 1 by decide)]
  · simp
  · simp
  · simp (config := {decide := true})
      [isNState_apply_eq_zero hN (show (Finset.univ : Finset (Fin 2)).card ≠ 1 by decide)]

/-! ### Two-by-two linear algebra -/

/-- `⟨c†(a)∅, c†(b)∅⟩ = ⟨a, b⟩`. -/
lemma oneState_dotProduct' {M : ℕ} (a b : Fin M → ℂ) :
    star (creV a *ᵥ vac) ⬝ᵥ (creV b *ᵥ vac) = star a ⬝ᵥ b := by
  rw [← star_dotProduct_conjTranspose_mulVec, ← annV, annV_mulVec_oneState, dotProduct_smul,
    star_vac_dotProduct_vac, smul_eq_mul, mul_one]

/-- **A Hermitian `2 × 2` matrix from one eigenpair**: if `h u = a u` with `‖u‖ = 1`, then
`h = a u u† + (tr h - a)(1 - u u†)`. -/
theorem eq_of_eigen_two {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) {u : Fin 2 → ℂ}
    (hu : star u ⬝ᵥ u = 1) {a : ℝ} (hua : h *ᵥ u = (a : ℂ) • u) :
    h = (a : ℂ) • vecMulVec u (star u) + (h.trace - a) • (1 - vecMulVec u (star u)) := by
  have e1 := congrFun hua 0
  have e2 := congrFun hua 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2
  have ce1 := congrArg star e1
  have ce2 := congrArg star e2
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at ce1 ce2
  have H00 : (starRingEnd ℂ) (h 0 0) = h 0 0 := by simpa using hh.apply 0 0
  have H11 : (starRingEnd ℂ) (h 1 1) = h 1 1 := by simpa using hh.apply 1 1
  have H10 : (starRingEnd ℂ) (h 1 0) = h 0 1 := by simpa using hh.apply 0 1
  have H01 : (starRingEnd ℂ) (h 0 1) = h 1 0 := by simpa using hh.apply 1 0
  rw [H00, H01] at ce1
  rw [H10, H11] at ce2
  have hN : (starRingEnd ℂ) (u 0) * u 0 + (starRingEnd ℂ) (u 1) * u 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, trace, Fin.sum_univ_two]
  · linear_combination u 0 * ce1 - (starRingEnd ℂ) (u 1) * e2 + (h 1 1 - a) * hN
  · linear_combination (starRingEnd ℂ) (u 1) * e1 + u 0 * ce2 - h 0 1 * hN
  · linear_combination (starRingEnd ℂ) (u 0) * e2 + u 1 * ce1 - h 1 0 * hN
  · linear_combination u 1 * ce2 - (starRingEnd ℂ) (u 0) * e1 + (h 0 0 - a) * hN

lemma vecMulVec_mul_self {M : ℕ} {u : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) :
    vecMulVec u (star u) * vecMulVec u (star u) = vecMulVec u (star u) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [vecMulVec_apply, Pi.star_apply]
  have : ∑ x, u i * star (u x) * (u x * star (u j)) =
      u i * star (u j) * (star u ⬝ᵥ u) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.star_apply]; ring
  rw [this, hu, mul_one]

/-- The inverse of a two-pole matrix: `(α⁻¹ P + β⁻¹ (1 - P))⁻¹ = α P + β (1 - P)` for a projector
`P`. -/
lemma inv_two_pole {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P * P = P) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    (α⁻¹ • P + β⁻¹ • (1 - P))⁻¹ = α • P + β • (1 - P) := by
  apply Matrix.inv_eq_right_inv
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h3 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, h1, sub_zero]
  simp only [add_mul, mul_add, smul_mul_smul_comm, hP, h1, h2, h3, smul_zero, add_zero, zero_add,
    inv_mul_cancel₀ hα, inv_mul_cancel₀ hβ, one_smul]
  abel

/-! ### T2: fixed `U`, non-degenerate ground state -/

section T2

variable {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) {u : Fin 2 → ℂ}
  (hu : star u ⬝ᵥ u = 1) {e₁ : ℝ} (hue : h *ᵥ u = (e₁ : ℂ) • u) (U : ℝ)

include hh hu hue

omit hu hue in
lemma trace_eq_re_of_isHermitian : (h.trace.re : ℂ) = h.trace := by
  have H00 : (starRingEnd ℂ) (h 0 0) = h 0 0 := by simpa using hh.apply 0 0
  have H11 : (starRingEnd ℂ) (h 1 1) = h 1 1 := by simpa using hh.apply 1 1
  rw [trace, Fin.sum_univ_two, diag_apply, diag_apply]
  apply Complex.ext <;> simp [Complex.conj_eq_iff_re.mp H00, Complex.conj_eq_iff_re.mp H11]

omit hh hu hue in
/-- The one-particle eigenstate `c†(u)|∅⟩` of the Hubbard atom. -/
lemma hubH_oneState_eigen (hue : h *ᵥ u = (e₁ : ℂ) • u) :
    toFockCLM (hubH h U) (oneState u) = (e₁ : ℂ) • oneState u := by
  rw [oneState, toEuclideanCLM_toLp, hubH_mulVec_oneState, hue, creV_smul, smul_mulVec,
    WithLp.toLp_smul]

/-- **T2(a)**: with `h u = e₁ u` and `e₂ = tr h - e₁`, the Green's function of `c†(u)|∅⟩` for the
Hubbard atom is `G(z) = P / (z - e₁) + (1 - P) / (z - (e₂ + U))`, `P = u u†`. -/
theorem greenMat_hubH {z : ℂ} (hz : 0 < z.im) :
    greenMat (hubH h U) (oneState u) z =
      (z - e₁)⁻¹ • vecMulVec u (star u) +
        (z - ((h.trace.re - e₁ + U : ℝ) : ℂ))⁻¹ • (1 - vecMulVec u (star u)) := by
  rw [greenMat_two_mode (hubH_isHermitian hh U) (hubH_isNumConserving h U) (isNState_oneState hu)
    (hubH_oneState_eigen U hue) hz, rdm1_oneState_transpose, hubH_empty, hubH_univ]
  congr 3
  · simp
  · simp [trace, Fin.sum_univ_two]; ring

/-- **T2(b)**: the self-energy of the Hubbard atom in the state `c†(u)|∅⟩` is static,
`Σ(z) = U (1 - u u†) = U (1 - γᵀ)`, the Hartree–Fock self-energy of `U n₀ n₁`. -/
theorem selfEnergy_hubH {z : ℂ} (hz : 0 < z.im) :
    selfEnergy h (greenMat (hubH h U) (oneState u)) z = (U : ℂ) • (1 - vecMulVec u (star u)) := by
  set P := vecMulVec u (star u)
  have hP := vecMulVec_mul_self hu
  have hne : ∀ x : ℝ, z - x ≠ 0 := by
    intro x h0; have := congrArg Complex.im h0; simp at this; linarith
  have htr := trace_eq_re_of_isHermitian hh
  have hspec := eq_of_eigen_two hh hu hue
  have hspec' : h = (e₁ : ℂ) • P + ((h.trace.re - e₁ : ℝ) : ℂ) • (1 - P) := by
    conv_lhs => rw [hspec]
    push_cast; rw [htr]
  have hzh : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - h =
      (z - e₁) • P + (z - ((h.trace.re - e₁ : ℝ) : ℂ)) • (1 - P) := by
    conv_lhs => rw [hspec']
    simp only [sub_smul, smul_sub]
    abel
  rw [selfEnergy, greenMat_hubH hh hu hue U hz, inv_two_pole hP (hne _) (hne _), hzh,
    add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  push_cast; ring

end T2

lemma vecMulVec_mulVec_self {M : ℕ} (u φ : Fin M → ℂ) :
    vecMulVec u (star u) *ᵥ φ = (star u ⬝ᵥ φ) • u := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma normSq_dotProduct_le_one {M : ℕ} {u φ : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hφ : star φ ⬝ᵥ φ = 1) : Complex.normSq (star u ⬝ᵥ φ) ≤ 1 := by
  set U' : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 u
  set F : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 φ
  have hin : ∀ x y : Fin M → ℂ, inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))
      (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnU : ‖U'‖ = 1 := by
    have := hin u u
    rw [hu, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖U'‖ ^ 2 = 1 := by
      have h' : ((‖U'‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact this
      exact_mod_cast h'
    nlinarith [norm_nonneg U']
  have hnF : ‖F‖ = 1 := by
    have := hin φ φ
    rw [hφ, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖F‖ ^ 2 = 1 := by
      have h' : ((‖F‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact this
      exact_mod_cast h'
    nlinarith [norm_nonneg F]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) U' F
  rw [hnU, hnF, mul_one, hin] at hcs
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (star u ⬝ᵥ φ)]

/-- **T2 (ground state)**: if `e₁ ≤ e₂ = tr h - e₁`, then `c†(u)|∅⟩` is a one-particle ground
state of the Hubbard atom. -/
theorem isNGround_hubH {h : Matrix (Fin 2) (Fin 2) ℂ} (hh : h.IsHermitian) {u : Fin 2 → ℂ}
    (hu : star u ⬝ᵥ u = 1) {e₁ : ℝ} (hue : h *ᵥ u = (e₁ : ℂ) • u) (U : ℝ)
    (he : e₁ ≤ h.trace.re - e₁) : IsNGround (hubH h U) 1 (oneState u) e₁ := by
  refine ⟨isNState_oneState hu, hubH_oneState_eigen U hue, fun Φ hΦ => ?_⟩
  set φ : Fin 2 → ℂ := fun j => Φ {j}
  have hΦe : Φ = oneState φ := eq_oneState_two_mode hΦ
  have hφ : star φ ⬝ᵥ φ = 1 := by
    have h1 : inner ℂ Φ Φ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hΦ.1]; simp
    have := inner_toFockCLM (1 : FockOp 2) Φ
    rw [map_one, _root_.one_apply_eq_self, one_mulVec, h1, hΦe, oneState,
      oneState_dotProduct] at this
    exact this.symm
  have hexp : inner ℂ Φ (toFockCLM (hubH h U) Φ) = star φ ⬝ᵥ (h *ᵥ φ) := by
    rw [inner_toFockCLM, hΦe, oneState, hubH_mulVec_oneState, oneState_dotProduct']
  rw [hexp]
  have hspec := eq_of_eigen_two hh hu hue
  have htr := trace_eq_re_of_isHermitian hh
  set w := star u ⬝ᵥ φ
  have hw : star φ ⬝ᵥ (vecMulVec u (star u) *ᵥ φ) = (Complex.normSq w : ℂ) := by
    have hc : star φ ⬝ᵥ u = (starRingEnd ℂ) w := by
      simp only [w, dotProduct, map_sum, Pi.star_apply, map_mul, Complex.star_def,
        Complex.conj_conj, mul_comm]
    rw [vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, Complex.normSq_eq_conj_mul_self, hc,
      mul_comm]
  have hval : star φ ⬝ᵥ (h *ᵥ φ) = ((e₁ * Complex.normSq w +
      (h.trace.re - e₁) * (1 - Complex.normSq w) : ℝ) : ℂ) := by
    conv_lhs => rw [hspec]
    rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_sub, hw, hφ, ← htr]
    push_cast; simp only [Complex.ofReal_re]; ring
  rw [hval, Complex.ofReal_re]
  have hn := normSq_dotProduct_le_one hu hφ
  nlinarith [Complex.normSq_nonneg w]

/-! ### Residues: a two-pole Green's function determines its poles and weights -/

open Filter Topology in
lemma tendsto_residue (a x : ℝ) :
    Tendsto (fun η : ℝ => (I * η) * ((x : ℂ) + I * η - a)⁻¹) (𝓝[>] 0)
      (𝓝 (if a = x then 1 else 0)) := by
  by_cases hax : a = x
  · subst hax
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (I * η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hη.ne')
    rw [show (a : ℂ) + I * η - a = I * η by ring, mul_inv_cancel₀ hη0]
  · rw [ite_eq_right hax]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hne : ((x : ℂ) + I * ((0 : ℝ) : ℂ) - a) ≠ 0 := by
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hax)
    have hc : ContinuousAt (fun η : ℝ => (I * η) * ((x : ℂ) + I * η - a)⁻¹) 0 := by
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) hne)
    simpa using hc.tendsto

open Filter Topology in
/-- Two-pole Green's functions that agree on the upper half plane have the same residues. -/
theorem residue_eq_of_two_pole {a b a' b' : ℝ} {P Q P' Q' : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im →
      (z - a)⁻¹ • P + (z - b)⁻¹ • Q = (z - a')⁻¹ • P' + (z - b')⁻¹ • Q') (x : ℝ) :
    (if a = x then (1 : ℂ) else 0) • P + (if b = x then (1 : ℂ) else 0) • Q =
      (if a' = x then (1 : ℂ) else 0) • P' + (if b' = x then (1 : ℂ) else 0) • Q' := by
  have key : ∀ (a b : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℂ),
      Tendsto (fun η : ℝ => (I * η) • (((x : ℂ) + I * η - a)⁻¹ • P +
        ((x : ℂ) + I * η - b)⁻¹ • Q)) (𝓝[>] 0)
        (𝓝 ((if a = x then (1 : ℂ) else 0) • P + (if b = x then (1 : ℂ) else 0) • Q)) := by
    intro a b P Q
    simp only [smul_add, smul_smul]
    exact ((tendsto_residue a x).smul_const P).add ((tendsto_residue b x).smul_const Q)
  refine tendsto_nhds_unique (key a b P Q) ((key a' b' P' Q').congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [hG _ (by simpa using hη)]

lemma trace_vecMulVec_self {M : ℕ} {u : Fin M → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (vecMulVec u (star u)).trace = 1 := by
  rw [← hu, trace, dotProduct]
  simp [vecMulVec_apply, mul_comm]

lemma vecMulVec_ne_zero {u : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1) : vecMulVec u (star u) ≠ 0 := by
  intro h0
  have := trace_vecMulVec_self hu
  rw [h0, trace_zero] at this
  exact zero_ne_one this

lemma one_sub_vecMulVec_ne_zero {u : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - vecMulVec u (star u) ≠ 0 := by
  intro h0
  have := trace_vecMulVec_self hu
  rw [← sub_eq_zero.mp h0, trace_one] at this
  norm_num at this

/-- **Uniqueness of a two-pole representation**: if
`P / (z - a) + (1 - P) / (z - b) = P' / (z - a') + (1 - P') / (z - b')` on the upper half plane,
with `a < b`, `a' < b'` and `P`, `1 - P`, `P'` nonzero, then `a = a'`, `b = b'` and `P = P'`. -/
theorem two_pole_unique {a b a' b' : ℝ} {P P' : Matrix (Fin 2) (Fin 2) ℂ} (hab : a < b)
    (hab' : a' < b') (hP : P ≠ 0) (hQ : 1 - P ≠ 0) (hP' : P' ≠ 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      (z - a)⁻¹ • P + (z - b)⁻¹ • (1 - P) = (z - a')⁻¹ • P' + (z - b')⁻¹ • (1 - P')) :
    a = a' ∧ b = b' ∧ P = P' := by
  have R := residue_eq_of_two_pole hG
  have Ra := R a
  have Ra' := R a'
  have Rb := R b
  rw [ite_eq_left rfl, ite_eq_right hab.ne', one_smul, zero_smul, add_zero] at Ra
  rw [ite_eq_left rfl, one_smul, ite_eq_right hab'.ne', zero_smul, add_zero] at Ra'
  rw [ite_eq_left rfl, ite_eq_right hab.ne, one_smul, zero_smul, zero_add] at Rb
  by_cases haa : a' = a
  · subst haa
    rw [ite_eq_left rfl, one_smul, ite_eq_right hab'.ne', zero_smul, add_zero] at Ra
    refine ⟨rfl, ?_, Ra⟩
    rw [ite_eq_right hab.ne, zero_smul, zero_add] at Rb
    by_contra hbb
    rw [ite_eq_right (Ne.symm hbb), zero_smul] at Rb
    exact hQ Rb
  · exfalso
    rw [ite_eq_right haa, zero_smul, zero_add] at Ra
    have hb' : b' = a := by
      by_contra hb'; rw [ite_eq_right hb', zero_smul] at Ra; exact hP Ra
    rw [ite_eq_right (Ne.symm haa), zero_smul, zero_add] at Ra'
    have hb : b = a' := by
      by_contra hb; rw [ite_eq_right hb, zero_smul] at Ra'; exact hP' Ra'.symm
    linarith

/-- **T2(c) (HK for the Green's function)**: for `U ≥ 0` the map `h ↦ G` is injective on Hermitian
`h` with a non-degenerate one-particle ground state. -/
theorem hubH_green_injective {U : ℝ} (hU : 0 ≤ U) {h h' : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : h.IsHermitian) (hh' : h'.IsHermitian) {u u' : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hu' : star u' ⬝ᵥ u' = 1) {e₁ e₁' : ℝ} (hue : h *ᵥ u = (e₁ : ℂ) • u)
    (hue' : h' *ᵥ u' = (e₁' : ℂ) • u') (hlt : e₁ < h.trace.re - e₁)
    (hlt' : e₁' < h'.trace.re - e₁')
    (hG : ∀ z : ℂ, 0 < z.im →
      greenMat (hubH h U) (oneState u) z = greenMat (hubH h' U) (oneState u') z) :
    h = h' := by
  have hG' : ∀ z : ℂ, 0 < z.im →
      (z - e₁)⁻¹ • vecMulVec u (star u) +
        (z - ((h.trace.re - e₁ + U : ℝ) : ℂ))⁻¹ • (1 - vecMulVec u (star u)) =
      (z - e₁')⁻¹ • vecMulVec u' (star u') +
        (z - ((h'.trace.re - e₁' + U : ℝ) : ℂ))⁻¹ • (1 - vecMulVec u' (star u')) := by
    intro z hz
    rw [← greenMat_hubH hh hu hue U hz, ← greenMat_hubH hh' hu' hue' U hz, hG z hz]
  obtain ⟨he, hb, hP⟩ := two_pole_unique (by linarith) (by linarith) (vecMulVec_ne_zero hu)
    (one_sub_vecMulVec_ne_zero hu) (vecMulVec_ne_zero hu') hG'
  have ht : h.trace = h'.trace := by
    rw [← trace_eq_re_of_isHermitian hh, ← trace_eq_re_of_isHermitian hh']
    congr 1; linarith
  rw [eq_of_eigen_two hh hu hue, eq_of_eigen_two hh' hu' hue', he, hP, ht]

/-- **T2(d) (the V-representable set, non-degenerate part)**: every
`P / (z - a) + (1 - P) / (z - b)` with `P = u u†` and `b - U > a` is the Green's function of the
non-degenerate one-particle ground state of a Hubbard atom with the same `U`. -/
theorem exists_hubH_of_two_pole (U a b : ℝ) {u : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hab : a < b - U) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.IsHermitian ∧ h *ᵥ u = (a : ℂ) • u ∧
      a < h.trace.re - a ∧ IsNGround (hubH h U) 1 (oneState u) a ∧
      ∀ z : ℂ, 0 < z.im → greenMat (hubH h U) (oneState u) z =
        (z - a)⁻¹ • vecMulVec u (star u) + (z - b)⁻¹ • (1 - vecMulVec u (star u)) := by
  set P := vecMulVec u (star u)
  set h : Matrix (Fin 2) (Fin 2) ℂ := (a : ℂ) • P + ((b - U : ℝ) : ℂ) • (1 - P)
  have hPH : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_vecMulVec, star_star]
  have hh : h.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_one, hPH]
    simp [h, Complex.conj_ofReal]
  have hPu : P *ᵥ u = u := by rw [vecMulVec_mulVec_self, hu, one_smul]
  have hue : h *ᵥ u = (a : ℂ) • u := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hPu, sub_self, smul_zero,
      add_zero]
  have htr : h.trace.re = a + (b - U) := by
    have : h.trace = (a : ℂ) + ((b - U : ℝ) : ℂ) := by
      rw [trace_add, trace_smul, trace_smul, trace_sub, trace_one, trace_vecMulVec_self hu]
      simp; ring
    rw [this]; simp
  have hlt : a < h.trace.re - a := by rw [htr]; linarith
  refine ⟨h, hh, hue, hlt, isNGround_hubH hh hu hue U hlt.le, fun z hz => ?_⟩
  rw [greenMat_hubH hh hu hue U hz, htr]
  congr 3
  push_cast; ring

/-! ### T3: the Hubbard atom with a degenerate one-particle level, ensembles -/

section T3

variable (ε U : ℝ)

lemma isHermitian_eps : ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

/-- With `h = ε`, every one-particle state is an eigenstate with energy `ε`. -/
lemma hubH_eps_eigen {Ψ : Fock 2} (hN : IsNState 1 Ψ) :
    toFockCLM (hubH ((ε : ℂ) • 1) U) Ψ = (ε : ℂ) • Ψ := by
  rw [eq_oneState_two_mode hN]
  exact hubH_oneState_eigen U (by rw [smul_mulVec, one_mulVec])

/-- With `h = ε`, every one-particle state is a one-particle ground state. -/
lemma isNGround_hubH_eps {Ψ : Fock 2} (hN : IsNState 1 Ψ) :
    IsNGround (hubH ((ε : ℂ) • 1) U) 1 Ψ ε := by
  refine ⟨hN, hubH_eps_eigen ε U hN, fun Φ hΦ => ?_⟩
  rw [hubH_eps_eigen ε U hΦ, inner_smul_right, inner_self_eq_norm_sq_to_K, hΦ.1]
  simp

lemma greenMat_hubH_eps {Ψ : Fock 2} (hN : IsNState 1 Ψ) {z : ℂ} (hz : 0 < z.im) :
    greenMat (hubH ((ε : ℂ) • 1) U) Ψ z =
      (z - ε)⁻¹ • (rdm1 Ψ)ᵀ + (z - ((ε + U : ℝ) : ℂ))⁻¹ • (1 - (rdm1 Ψ)ᵀ) := by
  rw [greenMat_two_mode (hubH_isHermitian (isHermitian_eps ε) U) (hubH_isNumConserving _ U) hN
    (hubH_eps_eigen ε U hN) hz, hubH_empty, hubH_univ]
  congr 3
  · simp
  · simp [Matrix.smul_apply]; ring

/-- **T3(a)**: for any ensemble of one-particle states of the Hubbard atom with `h = ε` (all of
them ground states), `G(z) = n / (z - ε) + (1 - n) / (z - ε - U)` with `n = γᵀ` of the ensemble. -/
theorem greenEns_hubH_eps {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 2}
    (hens : IsNEnsemble 1 w Ψ) {z : ℂ} (hz : 0 < z.im) :
    greenEns (hubH ((ε : ℂ) • 1) U) w Ψ z =
      (z - ε)⁻¹ • (rdm1Ens w Ψ)ᵀ + (z - ((ε + U : ℝ) : ℂ))⁻¹ • (1 - (rdm1Ens w Ψ)ᵀ) := by
  rw [greenEns]
  simp_rw [greenMat_hubH_eps ε U (hens.2.2 _) hz]
  have hw : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one]
  rw [rdm1Ens, transpose_sum]
  simp only [transpose_smul, smul_add, smul_sub, smul_comm (w _ : ℂ) (_ : ℂ)⁻¹,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hw,
    one_smul]

/-- `z - ε - U n` is invertible for `Im z > 0` (it is a multiple of the Green's function). -/
lemma isUnit_det_hubB {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 2}
    (hens : IsNEnsemble 1 w Ψ) {z : ℂ} (hz : 0 < z.im) :
    IsUnit ((z - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • (rdm1Ens w Ψ)ᵀ).det := by
  set n := (rdm1Ens w Ψ)ᵀ
  set B := (z - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • n
  have hne : ∀ x : ℝ, z - x ≠ 0 := by
    intro x h0; have := congrArg Complex.im h0; simp at this; linarith
  set c : ℂ := ((z - ε) * (z - ((ε + U : ℝ) : ℂ)))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero (hne _) (hne _))
  have hcast : ((ε + U : ℝ) : ℂ) = (ε : ℂ) + U := by push_cast; ring
  have hA : z - (ε : ℂ) ≠ 0 := hne ε
  have hB' : z - ((ε : ℂ) + U) ≠ 0 := by rw [← hcast]; exact hne _
  have e1 : c * (z - ε) = (z - ((ε + U : ℝ) : ℂ))⁻¹ := by
    simp only [c, hcast]; field_simp
  have e2 : c * U = (z - ((ε + U : ℝ) : ℂ))⁻¹ - (z - ε)⁻¹ := by
    simp only [c, hcast]; field_simp; ring
  have hG : greenEns (hubH ((ε : ℂ) • 1) U) w Ψ z = c • B := by
    rw [greenEns_hubH_eps ε U hens hz]
    calc (z - ε)⁻¹ • n + (z - ((ε + U : ℝ) : ℂ))⁻¹ • (1 - n)
        = (z - ((ε + U : ℝ) : ℂ))⁻¹ • 1 - ((z - ((ε + U : ℝ) : ℂ))⁻¹ - (z - ε)⁻¹) • n := by
          rw [smul_sub, sub_smul]; abel
      _ = (c * (z - ε)) • 1 - (c * U) • n := by rw [e1, e2]
      _ = c • B := by rw [smul_sub, smul_smul, smul_smul]
  have hGu : IsUnit (greenEns (hubH ((ε : ℂ) • 1) U) w Ψ z) :=
    isUnit_greenEns (hubH_isHermitian (isHermitian_eps ε) U) hens.1 hens.2.1
      (fun k => hubH_eps_eigen ε U (hens.2.2 k)) (fun k => (hens.2.2 k).1) hz
  have hBdet : IsUnit B.det := by
    rw [hG, isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero] at hGu
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hGu)
  exact hBdet

/-- **T3(b)**: the self-energy of the Hubbard atom in an ensemble,
`Σ(z) = U (1 - n) + U² n (1 - n) (z - ε - U n)⁻¹`. The first term is the Hartree–Fock
self-energy. -/
theorem selfEnergy_hubH_eps {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 2}
    (hens : IsNEnsemble 1 w Ψ) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy ((ε : ℂ) • 1) (greenEns (hubH ((ε : ℂ) • 1) U) w Ψ) z =
      (U : ℂ) • (1 - (rdm1Ens w Ψ)ᵀ) + ((U : ℂ) ^ 2) • ((rdm1Ens w Ψ)ᵀ * (1 - (rdm1Ens w Ψ)ᵀ)) *
        ((z - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • (rdm1Ens w Ψ)ᵀ)⁻¹ := by
  set n := (rdm1Ens w Ψ)ᵀ
  set B := (z - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (U : ℂ) • n
  have hne : ∀ x : ℝ, z - x ≠ 0 := by
    intro x h0; have := congrArg Complex.im h0; simp at this; linarith
  set c : ℂ := ((z - ε) * (z - ((ε + U : ℝ) : ℂ)))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero (hne _) (hne _))
  have hcast : ((ε + U : ℝ) : ℂ) = (ε : ℂ) + U := by push_cast; ring
  have hA : z - (ε : ℂ) ≠ 0 := hne ε
  have hB' : z - ((ε : ℂ) + U) ≠ 0 := by rw [← hcast]; exact hne _
  have e1 : c * (z - ε) = (z - ((ε + U : ℝ) : ℂ))⁻¹ := by
    simp only [c, hcast]; field_simp
  have e2 : c * U = (z - ((ε + U : ℝ) : ℂ))⁻¹ - (z - ε)⁻¹ := by
    simp only [c, hcast]; field_simp; ring
  have hG : greenEns (hubH ((ε : ℂ) • 1) U) w Ψ z = c • B := by
    rw [greenEns_hubH_eps ε U hens hz]
    calc (z - ε)⁻¹ • n + (z - ((ε + U : ℝ) : ℂ))⁻¹ • (1 - n)
        = (z - ((ε + U : ℝ) : ℂ))⁻¹ • 1 - ((z - ((ε + U : ℝ) : ℂ))⁻¹ - (z - ε)⁻¹) • n := by
          rw [smul_sub, sub_smul]; abel
      _ = (c * (z - ε)) • 1 - (c * U) • n := by rw [e1, e2]
      _ = c • B := by rw [smul_sub, smul_smul, smul_smul]
  have hGu : IsUnit (greenEns (hubH ((ε : ℂ) • 1) U) w Ψ z) :=
    isUnit_greenEns (hubH_isHermitian (isHermitian_eps ε) U) hens.1 hens.2.1
      (fun k => hubH_eps_eigen ε U (hens.2.2 k)) (fun k => (hens.2.2 k).1) hz
  have hBdet : IsUnit B.det := by
    rw [hG, isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero] at hGu
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hGu)
  have hcBdet : IsUnit (c • B).det := by
    rw [det_smul]; exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)).mul hBdet
  have hcBB : (c • B)⁻¹ * B = c⁻¹ • 1 := by
    have h0 := nonsing_inv_mul (c • B) hcBdet
    rw [mul_smul_comm] at h0
    rw [← h0, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hBB : B⁻¹ * B = 1 := nonsing_inv_mul B hBdet
  have hcinv : c⁻¹ = (z - ε) * (z - ((ε + U : ℝ) : ℂ)) := by simp [c]
  rw [selfEnergy, hG]
  set Y := (U : ℂ) • (1 - n) + ((U : ℂ) ^ 2) • (n * (1 - n)) * B⁻¹
  have key : ((z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (ε : ℂ) • 1) - (c • B)⁻¹) * B = Y * B := by
    rw [sub_mul, hcBB]
    simp only [Y, add_mul, mul_assoc, hBB, mul_one]
    rw [hcinv, hcast]
    simp only [B, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul]
    module
  calc (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (ε : ℂ) • 1) - (c • B)⁻¹
      = ((z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (ε : ℂ) • 1) - (c • B)⁻¹) * (B * B⁻¹) := by
        rw [mul_nonsing_inv B hBdet, mul_one]
    _ = Y * B * B⁻¹ := by rw [← mul_assoc, key]
    _ = Y := by rw [mul_assoc, mul_nonsing_inv B hBdet, mul_one]

/-- **T3(c)**: for `U ≠ 0` the self-energy of the Hubbard atom is static (equal to its
Hartree–Fock part) iff `n = γᵀ` is a projector, i.e. iff the ensemble has the one-body matrix of a
pure state. -/
theorem selfEnergy_hubH_eps_static_iff (hU : U ≠ 0) {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {Ψ : ι → Fock 2} (hens : IsNEnsemble 1 w Ψ) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy ((ε : ℂ) • 1) (greenEns (hubH ((ε : ℂ) • 1) U) w Ψ) z =
        (U : ℂ) • (1 - (rdm1Ens w Ψ)ᵀ) ↔
      (rdm1Ens w Ψ)ᵀ * (rdm1Ens w Ψ)ᵀ = (rdm1Ens w Ψ)ᵀ := by
  have hBB := nonsing_inv_mul _ (isUnit_det_hubB ε U hens hz)
  have hU2 : (U : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hU)
  rw [selfEnergy_hubH_eps ε U hens hz, add_eq_left]
  have hnn : (rdm1Ens w Ψ)ᵀ * (1 - (rdm1Ens w Ψ)ᵀ) =
      (rdm1Ens w Ψ)ᵀ - (rdm1Ens w Ψ)ᵀ * (rdm1Ens w Ψ)ᵀ := by
    rw [mul_sub, mul_one]
  constructor
  · intro h0
    have h1 := congrArg (· * ((z - ε) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (U : ℂ) • (rdm1Ens w Ψ)ᵀ)) h0
    simp only [mul_assoc, hBB, mul_one, zero_mul] at h1
    rw [smul_eq_zero, hnn, sub_eq_zero] at h1
    exact (h1.resolve_left hU2).symm
  · intro h0
    rw [hnn, h0, sub_self, smul_zero, zero_mul]

end T3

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
  have one_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := one_ne_zero
  have ha : a' = a := by
    by_contra hne
    have Ra' := R a'
    rw [ite_eq_right (Ne.symm hne), zero_smul, zero_smul, add_zero, ite_eq_left rfl,
      one_smul] at Ra'
    by_cases hb : b' = a'
    · rw [ite_eq_left hb, one_smul, add_sub_cancel] at Ra'
      exact one_ne Ra'.symm
    · rw [ite_eq_right hb, zero_smul, add_zero] at Ra'
      exact hN' Ra'.symm
  refine ⟨ha, ?_⟩
  by_contra hne
  have Rb := R b'
  rw [ite_eq_right (Ne.symm hne), zero_smul, zero_smul, add_zero, ite_eq_left rfl, one_smul,
    ite_eq_right (by rw [ha]; exact Ne.symm hne), zero_smul, zero_add] at Rb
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

lemma oneBody_mulVec_vac {M : ℕ} (h : Matrix (Fin M) (Fin M) ℂ) :
    oneBody h *ᵥ (vac : Finset (Fin M) → ℂ) = 0 := by
  simp [oneBody, sum_mulVec, smul_mulVec, ← mulVec_mulVec, ann_mulVec_vac]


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

lemma isUnit_greenFree {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : IsUnit (greenFree h z) := by
  set Ω : Fock M := WithLp.toLp 2 vac
  have hΩ : ‖Ω‖ = 1 := by simp [Ω, vac]
  have hΩe : toFockCLM (oneBody h) Ω = ((0 : ℝ) : ℂ) • Ω := by
    rw [toEuclideanCLM_toLp, oneBody_mulVec_vac]; simp [Ω]
  rw [← greenMat_oneBody hh hΩ hz]
  exact isUnit_greenMat (oneBody_isHermitian hh) hΩe hΩ hz

lemma inv_greenFree {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : (greenFree h z)⁻¹ = z • 1 - h := by
  have hu := isUnit_greenFree hh hz
  rw [greenFree] at hu ⊢
  rw [isUnit_iff_isUnit_det, isUnit_nonsing_inv_det_iff] at hu
  exact nonsing_inv_nonsing_inv _ hu

/-- The free Green's function determines `h`. -/
lemma greenFree_injective {M : ℕ} {h h' : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian)
    (hh' : h'.IsHermitian) {z : ℂ} (hz : 0 < z.im) (heq : greenFree h z = greenFree h' z) :
    h = h' := by
  have := congrArg Inv.inv heq
  rw [inv_greenFree hh hz, inv_greenFree hh' hz] at this
  exact sub_right_injective this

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
