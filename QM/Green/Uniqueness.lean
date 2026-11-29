/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.FixedInteraction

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

end QM.Green
