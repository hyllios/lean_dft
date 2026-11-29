/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.FixedInteraction
import QM.Green.TwoModeComplete

/-!
# Uniqueness beyond the gap

C.1 recovers `γ` from the retarded Green's function by cutting its poles at a chemical-potential
gap.
Without a gap the particle and hole poles may interleave, but the residue bookkeeping survives. Call
an ensemble of `N`-particle eigenstates *pole-separated* if no point carries both particle and hole
weight. Then `γᵀ` is the sum of the residues of `G` over the hole points (**U.1**), so with the
interaction fixed `G` determines `h` up to the choice of a set of poles (**U.2**, finitely many
candidates), and two pole-separated ensembles with the same `G` share `γ` and `h` when their hole
sets are nested (**U.3(a)**, which contains C.1) or when the hole set is the only set of poles whose
residues have trace `N` (**U.3(b)**, a condition on `G`).

## Main definitions

* `res ω W x`: the residue at `x` of `Σ_k W_k / (z - ω_k)`.
* `pointSet ω W P`: the points carrying nonzero weight of the kind `P`.
* `IsSeparated ω W P`: no point carries nonzero weight of both kinds.
* `holeSet`, `IsPoleSeparated`: the same for the sector Lehmann form of an ensemble.

## Main results

* `sum_res_pointSet`, `res_ne_zero_of_mem`: the abstract bookkeeping.
* `eq_sum_res_of_nested`, `eq_sum_res_of_unique`: the abstract uniqueness statements.
* `rdm1Ens_eq_sum_res` (**U.1**), `mem_candidates` (**U.2**), `eq_of_pole_separated_nested`,
  `eq_of_pole_separated_unique` (**U.3**).
-/

namespace QM.Green

open Matrix Complex QM.ManyBody
open scoped ComplexOrder

variable {M : ℕ}

/-! ### Residues of Lehmann sums -/

section Abstract

variable {ι : Type*} [Fintype ι]

/-- The residue at `x` of `Σ_k W_k / (z - ω_k)`. -/
noncomputable def res (ω : ι → ℝ) (W : ι → Matrix (Fin M) (Fin M) ℂ) (x : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ k, (if ω k = x then (1 : ℂ) else 0) • W k

lemma posSemidef_res {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ k, (W k).PosSemidef) (x : ℝ) : (res ω W x).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  split_ifs
  · rw [one_smul]; exact hW k
  · rw [zero_smul]; exact PosSemidef.zero

/-- The points carrying nonzero weight of the kind `P`. -/
noncomputable def pointSet (ω : ι → ℝ) (W : ι → Matrix (Fin M) (Fin M) ℂ) (P : ι → Prop)
    [DecidablePred P] : Finset ℝ := by
  classical exact (Finset.univ.filter fun k => P k ∧ W k ≠ 0).image ω

/-- No point carries nonzero weight of both kinds. -/
def IsSeparated (ω : ι → ℝ) (W : ι → Matrix (Fin M) (Fin M) ℂ) (P : ι → Prop) : Prop :=
  ∀ p q, P p → ¬ P q → W p ≠ 0 → W q ≠ 0 → ω p ≠ ω q

/-- Under separation, the residues over the points of kind `P` add up to the weights of kind `P`. -/
lemma sum_res_pointSet {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {P : ι → Prop}
    [DecidablePred P] (hsep : IsSeparated ω W P) :
    ∑ x ∈ pointSet ω W P, res ω W x = ∑ k, (if P k then (1 : ℂ) else 0) • W k := by
  classical
  simp only [res]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, Finset.sum_ite_eq]
  by_cases hW : W k = 0
  · simp [hW]
  by_cases hP : P k
  · have : ω k ∈ pointSet ω W P :=
      Finset.mem_image_of_mem ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hW⟩)
    simp [this, hP]
  · have : ω k ∉ pointSet ω W P := by
      intro hm
      obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hm
      obtain ⟨-, hPp, hWp⟩ := Finset.mem_filter.mp hp
      exact hsep p k hPp hP hWp hW hpk
    simp [this, hP]

/-- A point carrying a nonzero positive semidefinite weight has a nonzero residue. -/
lemma res_ne_zero_of_mem {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {P : ι → Prop}
    [DecidablePred P] (hW : ∀ k, (W k).PosSemidef) {x : ℝ} (hx : x ∈ pointSet ω W P) :
    res ω W x ≠ 0 := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  have hWp : W p ≠ 0 := (Finset.mem_filter.mp hp).2.2
  have htp : 0 < (W p).trace := lt_of_le_of_ne (hW p).trace_nonneg
    (fun h => hWp (((hW p).trace_eq_zero_iff).mp h.symm))
  intro h0
  have htr : (res ω W (ω p)).trace = ∑ k, (if ω k = ω p then (W k).trace else 0) := by
    rw [res, trace_sum]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hle : (W p).trace ≤ ∑ k, (if ω k = ω p then (W k).trace else 0) := by
    have := Finset.single_le_sum (f := fun k => if ω k = ω p then (W k).trace else 0)
      (fun k _ => by split_ifs; exacts [(hW k).trace_nonneg, le_rfl]) (Finset.mem_univ p)
    simpa using this
  rw [← htr, h0, trace_zero] at hle
  exact absurd (lt_of_lt_of_le htp hle) (lt_irrefl 0)

variable {κ : Type*} [Fintype κ]

/-- **Nested hole sets**: two separated Lehmann sums of the same function, with nested point sets of
the kind `P` (resp. `P'`) and equal traces, have equal total weight of that kind. -/
theorem eq_sum_res_of_nested {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {P : ι → Prop}
    {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ} {P' : κ → Prop}
    [DecidablePred P] [DecidablePred P']
    (hW : ∀ k, (W k).PosSemidef)
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l)
    (hsep : IsSeparated ω W P) (hsep' : IsSeparated ω' W' P')
    (hnest : pointSet ω W P ⊆ pointSet ω' W' P' ∨ pointSet ω' W' P' ⊆ pointSet ω W P)
    (htr : (∑ k, (if P k then (1 : ℂ) else 0) • W k).trace =
      (∑ l, (if P' l then (1 : ℂ) else 0) • W' l).trace) :
    ∑ k, (if P k then (1 : ℂ) else 0) • W k = ∑ l, (if P' l then (1 : ℂ) else 0) • W' l := by
  have hres : ∀ x, res ω' W' x = res ω W x := fun x => (residue_eq_of_lehmann hG x).symm
  rw [← sum_res_pointSet hsep, ← sum_res_pointSet hsep'] at htr ⊢
  simp only [hres] at htr ⊢
  set S := pointSet ω W P
  set S' := pointSet ω' W' P'
  have key : ∀ {A B : Finset ℝ}, A ⊆ B → (∑ x ∈ A, res ω W x).trace = (∑ x ∈ B, res ω W x).trace →
      ∑ x ∈ A, res ω W x = ∑ x ∈ B, res ω W x := by
    intro A B hAB htrAB
    have hsplit := Finset.sum_sdiff (f := fun x => res ω W x) hAB
    have hpsd : (∑ x ∈ B \ A, res ω W x).PosSemidef :=
      Matrix.posSemidef_sum _ fun x _ => posSemidef_res hW x
    have h0 : (∑ x ∈ B \ A, res ω W x).trace = 0 := by
      have := congrArg trace hsplit
      rw [trace_add, ← htrAB] at this
      linear_combination this
    rw [← hsplit, (hpsd.trace_eq_zero_iff).mp h0, zero_add]
  rcases hnest with h | h
  · exact key h htr
  · exact (key h htr.symm).symm

/-- **Unique trace-`N` set**: if the point set of kind `P` is the only set of points with nonzero
residues whose residues have its trace, a separated Lehmann sum of the same function has the same
total weight of kind `P'`. -/
theorem eq_sum_res_of_unique {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {P : ι → Prop}
    {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ} {P' : κ → Prop}
    [DecidablePred P] [DecidablePred P']
    (hW' : ∀ l, (W' l).PosSemidef)
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l)
    (hsep : IsSeparated ω W P) (hsep' : IsSeparated ω' W' P')
    (huniq : ∀ T : Finset ℝ, (∀ x ∈ T, res ω W x ≠ 0) →
      (∑ x ∈ T, res ω W x).trace = (∑ x ∈ pointSet ω W P, res ω W x).trace → T = pointSet ω W P)
    (htr : (∑ k, (if P k then (1 : ℂ) else 0) • W k).trace =
      (∑ l, (if P' l then (1 : ℂ) else 0) • W' l).trace) :
    ∑ k, (if P k then (1 : ℂ) else 0) • W k = ∑ l, (if P' l then (1 : ℂ) else 0) • W' l := by
  have hres : ∀ x, res ω' W' x = res ω W x := fun x => (residue_eq_of_lehmann hG x).symm
  rw [← sum_res_pointSet hsep, ← sum_res_pointSet hsep'] at htr ⊢
  have hS' := huniq (pointSet ω' W' P') (fun x hx => by
    rw [← hres]; exact res_ne_zero_of_mem hW' hx) (by simp only [hres] at htr; exact htr.symm)
  simp only [hres, hS']

end Abstract

/-! ### Ensembles -/

section Ensemble

variable {H : FockOp M} (hH : H.IsHermitian) (N : ℕ) {n : ℕ}

/-- A sector Lehmann index is a hole index. -/
def IsHoleIdx (p : Fin n × ({s : Finset (Fin M) // s.card = N + 1} ⊕
    {s : Finset (Fin M) // s.card + 1 = N})) : Prop := p.2.isRight = true

instance : DecidablePred (IsHoleIdx (M := M) N (n := n)) := fun _ => by
  unfold IsHoleIdx; infer_instance

/-- The hole points of an ensemble: the poles carrying nonzero hole weight. -/
noncomputable def holeSet (w : Fin n → ℝ) (Ψ : Fin n → Fock M) (E : Fin n → ℝ) : Finset ℝ :=
  pointSet (ensPole hH N E) (ensWeight hH N w Ψ) (IsHoleIdx N)

/-- **Pole separation**: no point carries both particle and hole weight. -/
def IsPoleSeparated (w : Fin n → ℝ) (Ψ : Fin n → Fock M) (E : Fin n → ℝ) : Prop :=
  IsSeparated (ensPole hH N E) (ensWeight hH N w Ψ) (IsHoleIdx N)

variable {hH N}

/-- The hole weights of an ensemble add up to `γᵀ`. -/
lemma sum_hole_ensWeight {w : Fin n → ℝ} {Ψ : Fin n → Fock M} (hN : ∀ k, IsNState N (Ψ k)) :
    ∑ p, (if IsHoleIdx N p then (1 : ℂ) else 0) • ensWeight hH N w Ψ p = (rdm1Ens w Ψ)ᵀ := by
  rw [rdm1Ens, transpose_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type, transpose_smul, ← sum_hole_weight (hH := hH) (hN k), Finset.smul_sum]
  simp [IsHoleIdx, ensWeight]

/-- **U.1 (the hole set determines `γ`)**: for a pole-separated ensemble of `N`-particle
eigenstates, `γᵀ` is the sum of the residues of `G` over the hole points, and its trace is `N`. -/
theorem rdm1Ens_eq_sum_res {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ}
    (hens : IsNEnsemble N w Ψ) (hsep : IsPoleSeparated hH N w Ψ E) :
    (rdm1Ens w Ψ)ᵀ = ∑ x ∈ holeSet hH N w Ψ E, res (ensPole hH N E) (ensWeight hH N w Ψ) x ∧
      (∑ x ∈ holeSet hH N w Ψ E, res (ensPole hH N E) (ensWeight hH N w Ψ) x).trace = N := by
  have h := (sum_res_pointSet hsep).trans (sum_hole_ensWeight hens.2.2)
  refine ⟨h.symm, ?_⟩
  rw [holeSet, h, trace_transpose, trace_rdm1Ens hens]

/-- **U.1 for a fixed interaction**: with `H = h + V`, `h = M₁[G] - Σ_HF[(Σ_{x ∈ S} R_x)ᵀ]` where
`S` is the hole set. -/
theorem eq_of_pole_separated {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) {w : Fin n → ℝ}
    {Ψ : Fin n → Fock M} {E : Fin n → ℝ} (hens : IsNEnsemble N w Ψ)
    (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hsep : IsPoleSeparated hH N w Ψ E) {M₁ : Matrix (Fin M) (Fin M) ℂ}
    (hM : HasFirstMoment (greenEns (ham h V) w Ψ) M₁) :
    h = M₁ - fockMat 0 V
      (∑ x ∈ holeSet hH N w Ψ E, res (ensPole hH N E) (ensWeight hH N w Ψ) x)ᵀ := by
  rw [← (rdm1Ens_eq_sum_res hens hsep).1, transpose_transpose]
  exact eq_of_hasFirstMoment hH hens.2.1 hΨ (fun k => (hens.2.2 k).1) (fun _ _ => rfl) hM

/-- **U.2 (finite ambiguity)**: let `G` have a Lehmann form with poles `ω₀` and weights `W₀` and
first moment `M₁`. With `V` fixed, every `h` for which a pole-separated ensemble of `N`-particle
eigenstates of `h + V` has Green's function `G` is one of the finitely many matrices `M₁ -
Σ_HF[(Σ_{x ∈ T} R_x)ᵀ]`, `T` a set of poles of `G`. -/
theorem mem_candidates {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {ι : Type*} [Fintype ι] {ω₀ : ι → ℝ} {W₀ : ι → Matrix (Fin M) (Fin M) ℂ}
    {G : ℂ → Matrix (Fin M) (Fin M) ℂ} (hG₀ : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω₀ k)⁻¹ • W₀ k)
    {M₁ : Matrix (Fin M) (Fin M) ℂ} (hM : HasFirstMoment G M₁)
    {h : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) {w : Fin n → ℝ}
    {Ψ : Fin n → Fock M} {E : Fin n → ℝ} (hens : IsNEnsemble N w Ψ)
    (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hsep : IsPoleSeparated hH N w Ψ E)
    (hG : ∀ z : ℂ, 0 < z.im → G z = greenEns (ham h V) w Ψ z) :
    h ∈ (Finset.univ.image ω₀).powerset.image
      (fun T => M₁ - fockMat 0 V (∑ x ∈ T, res ω₀ W₀ x)ᵀ) := by
  have hc := isNumConserving_ham h V
  have hL : ∀ z : ℂ, 0 < z.im → ∑ p, (z - ensPole hH N E p)⁻¹ • ensWeight hH N w Ψ p =
      ∑ k, (z - ω₀ k)⁻¹ • W₀ k := fun z hz => by
    rw [← greenEns_eq_ensSector hc hens.2.2 hΨ hz, ← hG z hz, hG₀ z hz]
  have hres : ∀ x, res (ensPole hH N E) (ensWeight hH N w Ψ) x = res ω₀ W₀ x :=
    fun x => residue_eq_of_lehmann hL x
  refine Finset.mem_image.mpr ⟨holeSet hH N w Ψ E, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro x hx
    have hne := res_ne_zero_of_mem (ensWeight_posSemidef hens.1 Ψ) hx
    rw [hres] at hne
    by_contra hnot
    apply hne
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : ω₀ k ∈ Finset.univ.image ω₀ := Finset.mem_image_of_mem ω₀ (Finset.mem_univ k)
    have hne : ω₀ k ≠ x := fun h' => hnot (h' ▸ hk)
    rw [ite_eq_right hne, zero_smul]
  · have := eq_of_pole_separated hH hens hΨ hsep
      (hM.congr fun z hz => hG z hz)
    simp only [hres] at this
    exact this.symm

/-- **U.3(a) (nested hole sets)**: with `V` fixed, two pole-separated ensembles of `N`-particle
eigenstates of `h + V` and `h' + V` with the same Green's function and nested hole sets have the
same one-body density matrix and `h = h'`. (C.1 is the case of two initial segments.) -/
theorem eq_of_pole_separated_nested {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hsep : IsPoleSeparated hH N w Ψ E)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM (ham h' V) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hsep' : IsPoleSeparated hH' N w' Ψ' E')
    (hnest : holeSet hH N w Ψ E ⊆ holeSet hH' N w' Ψ' E' ∨
      holeSet hH' N w' Ψ' E' ⊆ holeSet hH N w Ψ E)
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z) :
    rdm1Ens w Ψ = rdm1Ens w' Ψ' ∧ h = h' := by
  have hc := isNumConserving_ham h V
  have hc' := isNumConserving_ham h' V
  have hL : ∀ z : ℂ, 0 < z.im → ∑ p, (z - ensPole hH N E p)⁻¹ • ensWeight hH N w Ψ p =
      ∑ p, (z - ensPole hH' N E' p)⁻¹ • ensWeight hH' N w' Ψ' p := fun z hz => by
    rw [← greenEns_eq_ensSector hc hens.2.2 hΨ hz, ← greenEns_eq_ensSector hc' hens'.2.2 hΨ' hz]
    exact hG z hz
  have hT := eq_sum_res_of_nested (ensWeight_posSemidef hens.1 Ψ) hL hsep hsep' hnest
    (by rw [sum_hole_ensWeight hens.2.2, sum_hole_ensWeight hens'.2.2, trace_transpose,
      trace_transpose, trace_rdm1Ens hens, trace_rdm1Ens hens'])
  rw [sum_hole_ensWeight hens.2.2, sum_hole_ensWeight hens'.2.2] at hT
  have hγ := transpose_injective hT
  exact ⟨hγ, eq_of_greenEns_eq hH hH' hens.2.1 hΨ (fun k => (hens.2.2 k).1) hens'.2.1 hΨ'
    (fun k => (hens'.2.2 k).1) hG hγ⟩

/-- **U.3(b) (unique trace-`N` set)**: with `V` fixed, if the hole set of a pole-separated ensemble
is the only set of poles of `G` whose residues have trace `N`, every pole-separated ensemble of
`N`-particle eigenstates of some `h' + V` with the same Green's function has the same one-body
density matrix and `h' = h`. -/
theorem eq_of_pole_separated_unique {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hsep : IsPoleSeparated hH N w Ψ E)
    (huniq : ∀ T : Finset ℝ, (∀ x ∈ T, res (ensPole hH N E) (ensWeight hH N w Ψ) x ≠ 0) →
      (∑ x ∈ T, res (ensPole hH N E) (ensWeight hH N w Ψ) x).trace = N →
        T = holeSet hH N w Ψ E)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM (ham h' V) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hsep' : IsPoleSeparated hH' N w' Ψ' E')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z) :
    rdm1Ens w Ψ = rdm1Ens w' Ψ' ∧ h = h' := by
  have hc := isNumConserving_ham h V
  have hc' := isNumConserving_ham h' V
  have hL : ∀ z : ℂ, 0 < z.im → ∑ p, (z - ensPole hH N E p)⁻¹ • ensWeight hH N w Ψ p =
      ∑ p, (z - ensPole hH' N E' p)⁻¹ • ensWeight hH' N w' Ψ' p := fun z hz => by
    rw [← greenEns_eq_ensSector hc hens.2.2 hΨ hz, ← greenEns_eq_ensSector hc' hens'.2.2 hΨ' hz]
    exact hG z hz
  have hN := (rdm1Ens_eq_sum_res hens hsep).2
  have hT := eq_sum_res_of_unique (ensWeight_posSemidef hens'.1 Ψ') hL hsep hsep'
    (fun T hT htr => huniq T hT (htr.trans hN))
    (by rw [sum_hole_ensWeight hens.2.2, sum_hole_ensWeight hens'.2.2, trace_transpose,
      trace_transpose, trace_rdm1Ens hens, trace_rdm1Ens hens'])
  rw [sum_hole_ensWeight hens.2.2, sum_hole_ensWeight hens'.2.2] at hT
  have hγ := transpose_injective hT
  exact ⟨hγ, eq_of_greenEns_eq hH hH' hens.2.1 hΨ (fun k => (hens.2.2 k).1) hens'.2.1 hΨ'
    (fun k => (hens'.2.2 k).1) hG hγ⟩

end Ensemble

/-! ### U.5: the Hohenberg–Kohn inequality for the Green's function -/

section HK

variable {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {N : ℕ}

/-- The pairing `⟪A, γ⟫ = Σ_ij A_ij γ_ij`. -/
def pairing (A γ : Matrix (Fin M) (Fin M) ℂ) : ℂ := ∑ i, ∑ j, A i j * γ i j

lemma pairing_sub_right (A γ γ' : Matrix (Fin M) (Fin M) ℂ) :
    pairing A (γ - γ') = pairing A γ - pairing A γ' := by
  simp only [pairing, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma pairing_neg_left (A γ : Matrix (Fin M) (Fin M) ℂ) : pairing (-A) γ = -pairing A γ := by
  simp only [pairing, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma pairing_rdm1Ens {ι : Type*} [Fintype ι] (A : Matrix (Fin M) (Fin M) ℂ) (w : ι → ℝ)
    (Ψ : ι → Fock M) : pairing A (rdm1Ens w Ψ) = ∑ k, (w k : ℂ) * pairing A (rdm1 (Ψ k)) := by
  simp only [pairing, rdm1Ens, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma fockMat_zero_sub (A B : Matrix (Fin M) (Fin M) ℂ) :
    fockMat 0 V (A - B) = fockMat 0 V A - fockMat 0 V B := by
  ext a b
  simp only [fockMat, of_apply, Matrix.sub_apply, Matrix.zero_apply, zero_add, mul_sub,
    Finset.sum_sub_distrib]

/-- `⟨Φ, (h + V) Φ⟩ = ⟨Φ, (h' + V) Φ⟩ + ⟪h - h', γ_Φ⟫`. -/
lemma inner_ham_eq (h h' : Matrix (Fin M) (Fin M) ℂ) (Φ : Fock M) :
    inner ℂ Φ (toFockCLM (ham h V) Φ) =
      inner ℂ Φ (toFockCLM (ham h' V) Φ) + pairing (h - h') (rdm1 Φ) := by
  rw [energy_eq_rdm, energy_eq_rdm, pairing]
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The energy of an ensemble of normalized eigenstates of `h' + V` with energy `E'` under `h + V`.
-/
lemma ens_energy_cross {h h' : Matrix (Fin M) (Fin M) ℂ} {n : ℕ} {w : Fin n → ℝ}
    {Ψ : Fin n → Fock M} {E' : ℝ} (hw1 : ∑ k, w k = 1) (hn : ∀ k, ‖Ψ k‖ = 1)
    (hΨ : ∀ k, toFockCLM (ham h' V) (Ψ k) = (E' : ℂ) • Ψ k) :
    ∑ k, w k * (inner ℂ (Ψ k) (toFockCLM (ham h V) (Ψ k))).re =
      E' + (pairing (h - h') (rdm1Ens w Ψ)).re := by
  have hk : ∀ k, (inner ℂ (Ψ k) (toFockCLM (ham h V) (Ψ k))).re =
      E' + (pairing (h - h') (rdm1 (Ψ k))).re := by
    intro k
    rw [inner_ham_eq h h', hΨ, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, add_re]
    simp
  simp only [hk, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul,
    pairing_rdm1Ens, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul]

/-- The ground energy bounds the energy of any normalized ensemble of `N`-particle states. -/
lemma le_ens_energy {h : Matrix (Fin M) (Fin M) ℂ} {E : ℝ} {Φ₀ : Fock M}
    (hgr : IsNGround (ham h V) N Φ₀ E) {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    (hens : IsNEnsemble N w Ψ) :
    E ≤ ∑ k, w k * (inner ℂ (Ψ k) (toFockCLM (ham h V) (Ψ k))).re := by
  calc E = ∑ k, w k * E := by rw [← Finset.sum_mul, hens.2.1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hgr.2.2 _ (hens.2.2 k)) (hens.1 k)

/-- **U.5 (Hohenberg–Kohn inequality for `G`)**: with `V` fixed, ground-state ensembles of `h + V`
(energy `E`) and of `h' + V` (energy `E'`) with the same Green's function satisfy `0 ≤ Re
pairForm(V, η, η)`, `η = γ' - γ`; and if `Re pairForm(V, η, η) ≤ 0`, every state of the second
ensemble with positive weight has energy `E` under `h + V`. No pole separation is assumed. -/
theorem hk_green {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian)
    (hH' : (ham h' V).IsHermitian) {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : ℝ}
    (hens : IsNEnsemble N w Ψ) (hgr : ∀ k, IsNGround (ham h V) N (Ψ k) E)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hgr' : ∀ k, IsNGround (ham h' V) N (Ψ' k) E')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z) :
    0 ≤ (pairForm V (rdm1Ens w' Ψ' - rdm1Ens w Ψ) (rdm1Ens w' Ψ' - rdm1Ens w Ψ)).re ∧
      ((pairForm V (rdm1Ens w' Ψ' - rdm1Ens w Ψ) (rdm1Ens w' Ψ' - rdm1Ens w Ψ)).re ≤ 0 →
        ∀ k, 0 < w' k → (inner ℂ (Ψ' k) (toFockCLM (ham h V) (Ψ' k))).re = E) := by
  have hpos : ∀ {m : ℕ} {v : Fin m → ℝ}, ∑ k, v k = 1 → 0 < m := fun {m} {v} h1 => by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h1
    · exact h0
  set γ := rdm1Ens w Ψ
  set γ' := rdm1Ens w' Ψ'
  set η := γ' - γ
  -- the first moments agree: h - h' = Σ_HF[η]
  have hM := (hasFirstMoment_greenEns hH hens.2.1 (fun k => (hgr k).2.1)
    (fun k => (hens.2.2 k).1)).unique ((hasFirstMoment_greenEns hH' hens'.2.1
      (fun k => (hgr' k).2.1) (fun k => (hens'.2.2 k).1)).congr fun z hz => (hG z hz).symm)
  rw [fockMat_eq_add, fockMat_eq_add (h := h')] at hM
  have hdiff : h - h' = fockMat 0 V η := by
    rw [fockMat_zero_sub, sub_eq_sub_iff_add_eq_add, hM, add_comm]
  -- the two variational inequalities
  have hA := (le_ens_energy (hgr ⟨0, hpos hens.2.1⟩) hens').trans_eq
    (ens_energy_cross hens'.2.1 (fun k => (hens'.2.2 k).1) (fun k => (hgr' k).2.1))
  have hB := (le_ens_energy (hgr' ⟨0, hpos hens'.2.1⟩) hens).trans_eq
    (ens_energy_cross (h := h') hens.2.1 (fun k => (hens.2.2 k).1) (fun k => (hgr k).2.1))
  have hsum : (pairing (h - h') γ').re + (pairing (h' - h) γ).re =
      2 * (pairForm V η η).re := by
    have e : h' - h = -(h - h') := by abel
    rw [e, pairing_neg_left, neg_re, ← sub_eq_add_neg, ← Complex.sub_re, ← pairing_sub_right,
      hdiff]
    have := linear_eq_fockMat 0 V η η
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at this
    rw [pairing, ← this]
    simp [Complex.add_re, two_mul]
  refine ⟨by linarith, fun hneg k hk => ?_⟩
  -- equality in the first variational inequality
  have hE0 : ∑ j, w' j * ((inner ℂ (Ψ' j) (toFockCLM (ham h V) (Ψ' j))).re - E) = 0 := by
    have : ∑ j, w' j * (inner ℂ (Ψ' j) (toFockCLM (ham h V) (Ψ' j))).re = E := by
      have h1 := ens_energy_cross (h := h) hens'.2.1 (fun j => (hens'.2.2 j).1)
        (fun j => (hgr' j).2.1)
      linarith [le_ens_energy (hgr ⟨0, hpos hens.2.1⟩) hens']
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hens'.2.1, one_mul, this,
      sub_self]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ w' j * ((inner ℂ (Ψ' j) (toFockCLM (ham h V) (Ψ' j))).re - E) :=
    fun j _ => mul_nonneg (hens'.1 j)
      (sub_nonneg.mpr ((hgr ⟨0, hpos hens.2.1⟩).2.2 _ (hens'.2.2 j)))
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hE0 k (Finset.mem_univ k)
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hk.ne'
  · linarith

lemma rdm1_smul (c : ℂ) (Ψ : Fock M) : rdm1 (c • Ψ) = (star c * c) • rdm1 Ψ := by
  ext i j
  simp only [rdm1, map_smul, inner_smul_left, inner_smul_right, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def]
  ring

lemma rdm1Ens_single (Ψ : Fock M) : rdm1Ens ![(1 : ℝ)] ![Ψ] = rdm1 Ψ := by
  simp [rdm1Ens]

lemma greenEns_single' (H : FockOp M) (Ψ : Fock M) (z : ℂ) :
    greenEns H ![(1 : ℝ)] ![Ψ] z = greenMat H Ψ z := by
  simp [greenEns]

/-- **U.5 (uniqueness)**: with `V` fixed, let `Ψ₀` be a strictly unique `N`-particle ground state of
`h + V` (every normalized `N`-particle state with energy `≤ E` is a phase multiple of `Ψ₀`). If a
ground-state ensemble of `h' + V` has the same Green's function and `Re pairForm(V, η, η) ≤ 0` with
`η = γ' - γ₀`, then `γ' = γ₀` and `h' = h`. No pole separation is assumed. -/
theorem eq_of_hk_green {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian)
    (hH' : (ham h' V).IsHermitian) {Ψ₀ : Fock M} {E : ℝ} (hgr : IsNGround (ham h V) N Ψ₀ E)
    (huniq : ∀ Φ, IsNState N Φ → (inner ℂ Φ (toFockCLM (ham h V) Φ)).re ≤ E →
      ∃ c : ℂ, Φ = c • Ψ₀)
    {n' : ℕ} {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hgr' : ∀ k, IsNGround (ham h' V) N (Ψ' k) E')
    (hneg : (pairForm V (rdm1Ens w' Ψ' - rdm1 Ψ₀) (rdm1Ens w' Ψ' - rdm1 Ψ₀)).re ≤ 0)
    (hG : ∀ z : ℂ, 0 < z.im → greenMat (ham h V) Ψ₀ z = greenEns (ham h' V) w' Ψ' z) :
    rdm1Ens w' Ψ' = rdm1 Ψ₀ ∧ h' = h := by
  have hens0 : IsNEnsemble N ![(1 : ℝ)] ![Ψ₀] :=
    ⟨fun _ => by simp, by simp, fun k => by fin_cases k; exact hgr.1⟩
  have hgr0 : ∀ k, IsNGround (ham h V) N (![Ψ₀] k) E := fun k => by fin_cases k; exact hgr
  have hG0 : ∀ z : ℂ, 0 < z.im →
      greenEns (ham h V) ![(1 : ℝ)] ![Ψ₀] z = greenEns (ham h' V) w' Ψ' z :=
    fun z hz => by rw [greenEns_single']; exact hG z hz
  have hk := (hk_green hH hH' hens0 hgr0 hens' hgr' hG0).2 (by rwa [rdm1Ens_single])
  have hγ : rdm1Ens w' Ψ' = rdm1 Ψ₀ := by
    have hterm : ∀ k, (w' k : ℂ) • rdm1 (Ψ' k) = (w' k : ℂ) • rdm1 Ψ₀ := by
      intro k
      rcases (hens'.1 k).lt_or_eq with hpos | hzero
      · obtain ⟨c, hc⟩ := huniq _ (hens'.2.2 k) (le_of_eq (hk k hpos))
        rw [hc, rdm1_smul, phase_of_unit (hens'.2.2 k).1 hgr.1.1 hc, one_smul]
      · rw [← hzero]; simp
    rw [rdm1Ens]
    simp only [hterm]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hens'.2.1, Complex.ofReal_one, one_smul]
  refine ⟨hγ, (eq_of_greenEns_eq hH hH' hens0.2.1 (fun k => (hgr0 k).2.1)
    (fun k => (hens0.2.2 k).1) hens'.2.1 (fun k => (hgr' k).2.1) (fun k => (hens'.2.2 k).1) hG0
    (by rw [rdm1Ens_single, hγ])).symm⟩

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

lemma rdm1Ens_isHermitian {ι : Type*} [Fintype ι] (w : ι → ℝ) (Ψ : ι → Fock M) :
    (rdm1Ens w Ψ).IsHermitian := by
  rw [rdm1Ens, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, (rdm1_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal]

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

end HK

end QM.Green
