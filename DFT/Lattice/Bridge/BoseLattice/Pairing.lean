/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Fields

/-!
# Exact ground-state range for Griffin data at fixed hopping

## Main results

* `ground_range` characterizes all realizable site data with general pairing.
* `linear_range` characterizes the stable range without pairing.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [DecidableEq ι] {v : State ι} {t : ι → ℝ} {φ : ι → ℂ}
  {K T : Matrix ι ι ℂ}

open Matrix Matrix.Spectral

variable [Fintype ι] {H Δ : Matrix ι ι ℂ} {η : ι → ℂ}

/-- Unit minimizer against all vectors in the common ladder domain. -/
def Ground (H Δ : Matrix ι ι ℂ) (η : ι → ℂ) (v : State ι) : Prop :=
  ‖v.x‖ = 1 ∧ ∀ w : State ι, ‖w.x‖ = 1 → energy H Δ η v ≤ energy H Δ η w

/-- Attainment, uniqueness up to phase and the required site observables. -/
def Fits (H Δ : Matrix ι ι ℂ) (η : ι → ℂ) (n : ι → ℝ) (φ : ι → ℂ) : Prop :=
  (∃ v, Ground H Δ η v) ∧
  (∀ v w, Ground H Δ η v → Ground H Δ η w → ∃ a : ℂ, ‖a‖ = 1 ∧ w.x = a • v.x) ∧
  ∀ v, Ground H Δ η v → ∀ i, ⟪v.x, v.y i⟫_ℂ = φ i ∧ ‖v.y i‖ ^ 2 = n i

lemma ground_modes (hk : K.PosDef) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1)
    (φ : ι → ℂ) :
    (∃ v, Ground (normal K t) (pairing K t) (source K t φ) v) ∧
    ∀ w, Ground (normal K t) (pairing K t) (source K t φ) w → ∀ i, mode t φ w i = 0 := by
  obtain ⟨v, hn, hv⟩ := exists_vacuum ht hl φ
  have he := (mode_bound hk _).2.mpr hv
  have hg : Ground (normal K t) (pairing K t) (source K t φ) v := by
    refine ⟨hn, fun w hw ↦ ?_⟩
    have hh := he.le.trans (mode_bound hk (mode t φ w)).1
    rw [expansion hk.isHermitian hn, expansion hk.isHermitian hw] at hh
    exact le_of_add_le_add_right hh
  have hu (w : State ι) (hw : Ground (normal K t) (pairing K t) (source K t φ) w) :
      ∀ i, mode t φ w i = 0 := by
    apply (mode_bound hk _).2.mp
    apply le_antisymm _ (mode_bound hk _).1
    rw [← he, expansion hk.isHermitian hw.1, expansion hk.isHermitian hn]
    exact add_le_add_left (hw.2 v hn) _
  exact ⟨⟨v, hg⟩, hu⟩

lemma factorized (hk : K.PosDef) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1)
    (φ : ι → ℂ) :
    Fits (normal K t) (pairing K t) (source K t φ)
      (fun i ↦ ‖φ i‖ ^ 2 + t i ^ 2 / (1 - t i ^ 2)) φ := by
  obtain ⟨⟨v, hg⟩, hu⟩ := ground_modes hk ht hl φ
  exact ⟨⟨v, hg⟩, fun w a hw ha ↦ unique_vacuum (hu w hw) hw.1 (hu a ha) ha.1,
    fun w hw ↦ vacuum_data ht hl (hu w hw) hw.1⟩

/-- Arbitrary symmetric pairing removes the depletion obstruction, with fixed hopping. -/
theorem ground_range (hT : T.IsHermitian) (n : ι → ℝ) (φ : ι → ℂ) :
    (∃ (u : ι → ℝ) (Δ : Matrix ι ι ℂ) (η : ι → ℂ), Δ.IsSymm ∧
      Fits (field T u) Δ η n φ) ↔ ∀ i, ‖φ i‖ ^ 2 ≤ n i := by
  constructor
  · rintro ⟨u, Δ, η, _, ⟨v, hv⟩, _, hd⟩ i
    obtain ⟨ha, he⟩ := hd v hv i
    have hh := norm_inner_le_norm (𝕜 := ℂ) v.x (v.y i)
    rw [ha, hv.1, one_mul] at hh
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  intro hn
  let t (i : ι) := BoseMode.Squeezed.strength (n i - ‖φ i‖ ^ 2)
  have ht (i : ι) : 0 ≤ t i ∧ t i < 1 ∧ t i ^ 2 / (1 - t i ^ 2) = n i - ‖φ i‖ ^ 2 :=
    BoseMode.Squeezed.inverse_strength (sub_nonneg.mpr (hn i))
  obtain ⟨K, u, hk, hu⟩ := fixed_hopping hT (fun i ↦ (ht i).1) (fun i ↦ (ht i).2.1)
  have hh := factorized hk (fun i ↦ (ht i).1) (fun i ↦ (ht i).2.1) φ
  have he : (fun i ↦ ‖φ i‖ ^ 2 + t i ^ 2 / (1 - t i ^ 2)) = n :=
    funext fun i ↦ by rw [(ht i).2.2, add_sub_cancel]
  rw [hu, he] at hh
  exact ⟨u, pairing K t, _, symmetric K t, hh⟩

lemma linear_fit (hh : H.PosDef) (φ : ι → ℂ) :
    Fits H 0 (H *ᵥ φ) (fun i ↦ ‖φ i‖ ^ 2) φ := by
  have hn : normal H 0 = H := by ext i j; simp [normal]
  have hp : pairing H 0 = 0 := by ext i j; simp [pairing]
  have hs : source H 0 φ = H *ᵥ φ := by
    funext i
    simp [source, bond, offset, mulVec, dotProduct]
  simpa [hn, hp, hs] using
    factorized (t := 0) hh (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) φ

/-- At fixed stable normal matrix the source determines the coherent amplitude. -/
theorem linear_inverse (hh : H.PosDef) (η : ι → ℂ) :
    Fits H 0 η (fun i ↦ ‖(H⁻¹ *ᵥ η) i‖ ^ 2) (H⁻¹ *ᵥ η) := by
  have h := linear_fit hh (H⁻¹ *ᵥ η)
  rwa [mulVec_mulVec, mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hh.isUnit),
    one_mulVec] at h

/-- With only a linear source and a positive normal matrix, all depletions vanish. -/
theorem linear_range (hT : T.IsHermitian) (n : ι → ℝ) (φ : ι → ℂ) :
    (∃ (u : ι → ℝ) (η : ι → ℂ), (field T u).PosDef ∧
      Fits (field T u) 0 η n φ) ↔ ∀ i, n i = ‖φ i‖ ^ 2 := by
  constructor
  · rintro ⟨u, η, hh, ⟨v, hv⟩, _, hd⟩ i
    obtain ⟨ha, he⟩ := hd v hv i
    obtain ⟨hb, hf⟩ := (linear_inverse hh η).2.2 v hv i
    rw [← he, hf, ← ha, hb]
  intro hn
  obtain ⟨K, u, hk, hu⟩ := fixed_hopping (t := 0) hT (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)
  have he : normal K 0 = K := by ext i j; simp [normal]
  rw [he] at hu
  rw [hu] at hk
  rw [show n = fun i ↦ ‖φ i‖ ^ 2 from funext hn]
  exact ⟨u, _, hk, linear_fit hk φ⟩

end
end DFT.Lattice.Bridge.BoseLattice.Paired
