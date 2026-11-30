/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Representability

/-!
# The empty and the filled state

A configuration `s` that is the only one with `|s|` particles (`s = ∅` or `s = univ`) spans its
sector, so every `|s|`-particle state is a phase multiple of `|s⟩`, which is an eigenstate (indeed
the ground state) of every number-conserving Hermitian `H`. The Green's function of the vacuum has
only particle poles, that of the filled state only hole poles, with `M` rank-one weights adding up
to `1`; such a Lehmann sum is free. Hence with zero or `M` particles the N-representable Green's
functions are exactly the free ones.

## Main definitions

* `vacuum`, `fullState`: the empty and the filled configuration.

## Main results

* `eq_smul_single_of_unique`, `single_eigen_of_unique`, `isNGround_single_of_unique`,
  `greenEns_of_unique`: a one-configuration sector.
* `isNRepGreen_iff_of_unique`: in a one-configuration sector whose Green's functions are free, the
  N-representable Green's functions are exactly the free ones.
* `greenMat_vacuum_free`, `isNRepGreen_zero_iff` (**A.4**): no particles, any `M`.
* `greenMat_fullState_free`, `isNRepGreen_full_iff`: `M` particles, any `M`.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody
open scoped ComplexOrder

variable {M : ℕ}

/-! ### A one-configuration sector -/

section Single

variable {s : Finset (Fin M)} (hs : ∀ t : Finset (Fin M), t.card = s.card → t = s)
include hs

/-- Every `|s|`-particle state is a multiple of `|s⟩`. -/
lemma eq_smul_single_of_unique {Ψ : Fock M} (hΨ : IsNState s.card Ψ) :
    Ψ = Ψ s • EuclideanSpace.single s 1 := by
  ext t
  by_cases ht : t = s
  · subst ht; simp
  · rw [isNState_apply_eq_zero hΨ (fun h => ht (hs t h))]
    simp [ht]

/-- `|s⟩` is an eigenstate of any number-conserving Hermitian `H`. -/
lemma single_eigen_of_unique {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    toFockCLM H (EuclideanSpace.single s 1) =
      (((H s s).re : ℝ) : ℂ) • EuclideanSpace.single s 1 := by
  change toFockCLM H (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [toEuclideanCLM_toLp]
  change _ = _ • WithLp.toLp 2 (Pi.single s 1)
  rw [← WithLp.toLp_smul, coe_re_of_isHermitian hH]
  congr 1
  funext t
  rw [mulVec_single_one]
  by_cases ht : t = s
  · subst ht; simp
  · have hcard : t.card ≠ s.card := fun h => ht (hs t h)
    simp [apply_eq_zero_of_card_ne hc hcard, ht]

/-- `|s⟩` is the `|s|`-particle ground state of any number-conserving Hermitian `H`. -/
lemma isNGround_single_of_unique {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    IsNGround H s.card (EuclideanSpace.single s 1) (H s s).re := by
  have hn : IsNState s.card (EuclideanSpace.single s 1 : Fock M) := isNState_single s
  refine ⟨hn, single_eigen_of_unique hs hH hc, fun Φ hΦ => ?_⟩
  have hph := phase_of_unit hΦ.1 hn.1 (eq_smul_single_of_unique hs hΦ)
  rw [eq_smul_single_of_unique hs hΦ, map_smul, single_eigen_of_unique hs hH hc, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn.1]
  have : (starRingEnd ℂ) (Φ s) * (Φ s * (((H s s).re : ℂ) * ((1 : ℝ) : ℂ) ^ 2)) =
      ((H s s).re : ℂ) := by
    rw [← Complex.star_def]; push_cast; linear_combination ((H s s).re : ℂ) * hph
  have h2 := congrArg Complex.re this
  rw [Complex.ofReal_re] at h2
  exact h2.ge

/-- An ensemble of `|s|`-particle states has the Green's function of `|s⟩`. -/
lemma greenEns_of_unique {H : FockOp M} {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    (hens : IsNEnsemble s.card w Ψ) (z : ℂ) :
    greenEns H w Ψ z = greenMat H (EuclideanSpace.single s 1) z :=
  greenEns_of_phases hens.2.1 (fun k => ⟨Ψ k s,
    phase_of_unit (hens.2.2 k).1 (isNState_single s).1 (eq_smul_single_of_unique hs (hens.2.2 k)),
    eq_smul_single_of_unique hs (hens.2.2 k)⟩) z

/-- If the Green's function of `|s⟩` is free for every number-conserving Hermitian `H`, the
N-representable Green's functions with `|s|` particles are exactly the free ones. -/
theorem isNRepGreen_iff_of_unique
    (hfree : ∀ H : FockOp M, H.IsHermitian → IsNumConserving H →
      ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → greenMat H (EuclideanSpace.single s 1) z = greenFree h' z)
    {G : ℂ → Matrix (Fin M) (Fin M) ℂ} :
    IsNRepGreen s.card G ↔
      ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → G z = greenFree h' z := by
  constructor
  · rintro ⟨H, hH, hc, n, w, Ψ, E, hens, -, hGz⟩
    obtain ⟨h', hh', hf⟩ := hfree H hH hc
    exact ⟨h', hh', fun z hz => by rw [hGz z hz, greenEns_of_unique hs hens, hf z hz]⟩
  · rintro ⟨h', hh', hG⟩
    have hH := oneBody_isHermitian hh'
    have hc : IsNumConserving (oneBody h') :=
      isNumConserving_of_apply fun t t' htt => oneBody_apply_eq_zero_of_card_ne h' htt
    refine ⟨oneBody h', hH, hc, 1, ![1], ![EuclideanSpace.single s 1], ![((oneBody h') s s).re],
      isNEnsemble_single (isNState_single s),
      fun k => by fin_cases k; exact single_eigen_of_unique hs hH hc, fun z hz => ?_⟩
    rw [hG z hz, greenEns_single, greenMat_oneBody hh' (isNState_single s).1 hz]

end Single

/-! ### The vacuum -/

/-- The vacuum of `M` modes. -/
noncomputable def vacuum : Fock M := EuclideanSpace.single ∅ 1

lemma card_eq_card_empty {t : Finset (Fin M)} (ht : t.card = (∅ : Finset (Fin M)).card) :
    t = ∅ :=
  Finset.card_eq_zero.mp ht

lemma isNState_vacuum : IsNState 0 (vacuum (M := M)) := isNState_single ∅

lemma eq_smul_vacuum {Ψ : Fock M} (hΨ : IsNState 0 Ψ) : Ψ = Ψ ∅ • vacuum :=
  eq_smul_single_of_unique (fun _ => card_eq_card_empty) hΨ

lemma rdm1_vacuum : rdm1 (vacuum (M := M)) = 0 := by
  ext i j
  have h0 : annOp j (vacuum (M := M)) = 0 := by
    ext t
    exact annOp_apply_eq_zero (fun s hs => isNState_apply_eq_zero isNState_vacuum hs) j
      (by omega)
  simp [rdm1, h0]

/-- The vacuum is an eigenstate of any number-conserving Hermitian `H`. -/
lemma vacuum_eigen {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    toFockCLM H vacuum = (((H ∅ ∅).re : ℝ) : ℂ) • vacuum :=
  single_eigen_of_unique (fun _ => card_eq_card_empty) hH hc

/-- The vacuum is the zero-particle ground state. -/
lemma isNGround_vacuum {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    IsNGround H 0 vacuum (H ∅ ∅).re :=
  isNGround_single_of_unique (fun _ => card_eq_card_empty) hH hc

lemma greenEns_vacuum {H : FockOp M} {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    (hens : IsNEnsemble 0 w Ψ) (z : ℂ) : greenEns H w Ψ z = greenMat H vacuum z :=
  greenEns_of_unique (fun _ => card_eq_card_empty) hens z

/-- The one-particle configurations are the singletons. -/
noncomputable def singletonEquiv : {s : Finset (Fin M) // s.card = 0 + 1} ≃ Fin M :=
  (Equiv.ofBijective (fun i : Fin M => (⟨{i}, by simp⟩ : {s : Finset (Fin M) // s.card = 0 + 1}))
    ⟨fun i j hij => by simpa using congrArg Subtype.val hij, fun s => by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.2
      exact ⟨i, Subtype.ext hi.symm⟩⟩).symm

/-- The Green's function of the vacuum of a number-conserving Hermitian `H` (any `M`) is a free
Green's function. -/
theorem greenMat_vacuum_free {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
      ∀ z : ℂ, 0 < z.im → greenMat H vacuum z = greenFree h' z := by
  have : IsEmpty {s : Finset (Fin M) // s.card + 1 = 0} := ⟨fun s => by have := s.2; omega⟩
  have hsum := sum_particle_weight (hH := hH) (isNState_vacuum (M := M))
  rw [rdm1_vacuum, transpose_zero, sub_zero] at hsum
  set y := fun a => star (partVec hH 0 vacuum a)
  have hsum' : ∑ a, vecMulVec (y a) (star (y a)) = 1 := by simpa [y] using hsum
  set ω := fun a => sectorEnergy hH (fun s => s.card = 0 + 1) a - (H ∅ ∅).re
  obtain ⟨hh', hfree⟩ := lehmann_eq_greenFree (by simp [Fintype.card_congr singletonEquiv]) hsum' ω
  refine ⟨_, hh', fun z hz => ?_⟩
  rw [greenMat_eq_sector (hH := hH) hc isNState_vacuum (vacuum_eigen hH hc) hz, ← hfree z hz,
    Finset.sum_of_isEmpty (Finset.univ : Finset {s : Finset (Fin M) // s.card + 1 = 0}),
    add_zero]
  simp [y, ω]

/-- **A.4 (no particles; any `M`)**: the N-representable Green's functions are exactly the free
ones `(z - h')⁻¹`, `h'` Hermitian. -/
theorem isNRepGreen_zero_iff {G : ℂ → Matrix (Fin M) (Fin M) ℂ} :
    IsNRepGreen 0 G ↔
      ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → G z = greenFree h' z :=
  isNRepGreen_iff_of_unique (s := ∅) (fun _ => card_eq_card_empty)
    fun _ hH hc => greenMat_vacuum_free hH hc

/-! ### The filled state -/

/-- The configuration with all `M` modes occupied. -/
noncomputable def fullState : Fock M := EuclideanSpace.single Finset.univ 1

lemma card_eq_card_univ {t : Finset (Fin M)} (ht : t.card = (Finset.univ : Finset (Fin M)).card) :
    t = Finset.univ :=
  (Finset.card_eq_iff_eq_univ t).mp (ht.trans Finset.card_univ)

lemma isNState_fullState : IsNState M (fullState (M := M)) := by
  have := isNState_single (M := M) Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at this

lemma eq_smul_fullState {Ψ : Fock M} (hΨ : IsNState M Ψ) : Ψ = Ψ Finset.univ • fullState :=
  eq_smul_single_of_unique (fun _ => card_eq_card_univ)
    (by rwa [Finset.card_univ, Fintype.card_fin])

lemma isEmpty_sector_succ : IsEmpty {s : Finset (Fin M) // s.card = M + 1} :=
  ⟨fun s => by have := s.2; have := Finset.card_le_univ s.1; simp at this; omega⟩

/-- The filled state has `γ = 1`. -/
lemma rdm1_fullState : rdm1 (fullState (M := M)) = 1 := by
  have := isEmpty_sector_succ (M := M)
  have hsum := sum_particle_weight (hH := (isHermitian_zero : (0 : FockOp M).IsHermitian))
    (isNState_fullState (M := M))
  rw [Finset.sum_of_isEmpty] at hsum
  rw [← transpose_transpose (rdm1 _), (sub_eq_zero.mp hsum.symm).symm, transpose_one]

/-- The filled state is an eigenstate of any number-conserving Hermitian `H`. -/
lemma fullState_eigen {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    toFockCLM H fullState = (((H Finset.univ Finset.univ).re : ℝ) : ℂ) • fullState :=
  single_eigen_of_unique (fun _ => card_eq_card_univ) hH hc

/-- The filled state is the `M`-particle ground state. -/
lemma isNGround_fullState {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    IsNGround H M fullState (H Finset.univ Finset.univ).re := by
  have := isNGround_single_of_unique (fun _ => card_eq_card_univ) hH hc
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- The Green's function of the filled state of a number-conserving Hermitian `H` (any `M`) is a
free Green's function. -/
theorem greenMat_fullState_free {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
      ∀ z : ℂ, 0 < z.im → greenMat H fullState z = greenFree h' z := by
  have := isEmpty_sector_succ (M := M)
  have hsum := sum_hole_weight (hH := hH) (isNState_fullState (M := M))
  rw [rdm1_fullState, transpose_one] at hsum
  have hcard : Fintype.card {s : Finset (Fin M) // s.card + 1 = M} = M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0; exact Fintype.card_eq_zero_iff.mpr ⟨fun s => by have := s.2; omega⟩
    · rw [card_sector_pred h0, Nat.choose_symm (by omega), Nat.choose_one_right]
  set ω := fun b => (H Finset.univ Finset.univ).re - sectorEnergy hH (fun s => s.card + 1 = M) b
  obtain ⟨hh', hfree⟩ := lehmann_eq_greenFree hcard hsum ω
  refine ⟨_, hh', fun z hz => ?_⟩
  rw [greenMat_eq_sector (hH := hH) hc isNState_fullState (fullState_eigen hH hc) hz, ← hfree z hz,
    Finset.sum_of_isEmpty (Finset.univ : Finset {s : Finset (Fin M) // s.card = M + 1}), zero_add]

/-- **`M` particles (any `M`)**: the N-representable Green's functions are exactly the free ones
`(z - h')⁻¹`, `h'` Hermitian. -/
theorem isNRepGreen_full_iff {G : ℂ → Matrix (Fin M) (Fin M) ℂ} :
    IsNRepGreen M G ↔
      ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → G z = greenFree h' z := by
  have := isNRepGreen_iff_of_unique (s := Finset.univ) (fun _ => card_eq_card_univ)
    (fun _ hH hc => greenMat_fullState_free hH hc) (G := G)
  rwa [Finset.card_univ, Fintype.card_fin] at this

end QM.Green
