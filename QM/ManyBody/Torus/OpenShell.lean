/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import QM.ManyBody.Torus.FilledShell

/-!
# Degeneracy of partially filled Fourier shells

The energy above the minimum counts holes strictly below the Fermi shell
and particles strictly above it.

## Main results

* `groundEnergy` gives the attained variational minimum.
* `hasEnergy_iff_mem_groundSpace` identifies its states with the span of the
  determinants filling the core and choosing the remaining boundary modes.
* `groundSpace_finrank` counts these independent determinants.
-/

public section

namespace QM.ManyBody.Torus.OpenShell

open FilledShell Finset Real

/-- All modes strictly below squared radius q. -/
@[expose] def core (d q : ℕ) := (shell d q).filter (fun k ↦ radiusSq k < q)

/-- Modes on the partially occupied shell itself. -/
@[expose] def boundary (d q : ℕ) := shell d q \ core d q

@[simp] theorem mem_core {d q : ℕ} {k : Mode d} : k ∈ core d q ↔ radiusSq k < q := by
  simp [core, and_iff_right_of_imp le_of_lt]

@[simp] theorem mem_boundary {d q : ℕ} {k : Mode d} : k ∈ boundary d q ↔ radiusSq k = q := by
  simp only [boundary, mem_sdiff, mem_shell, mem_core]
  omega

/-- Fixed particle number for r occupied boundary modes. -/
abbrev Sector (d q r : ℕ) := Configuration d ((core d q).card + r)

/-- Energy of a filled core and r particles of squared momentum q. -/
@[expose] noncomputable def minimumEnergy (d q r : ℕ) : ℝ :=
  4 * π ^ 2 * ↑((∑ k ∈ core d q, radiusSq k) + (r : ℤ) * q)

/-- A choice of r distinct modes on the boundary. -/
abbrev Choice (d q r : ℕ) := ↥((boundary d q).powersetCard r)

private theorem disjoint_choice {d q r : ℕ} (u : Choice d q r) : Disjoint (core d q) u.val :=
  disjoint_left.mpr fun _ hl hu ↦ (mem_sdiff.mp ((mem_powersetCard.mp u.prop).1 hu)).2 hl

/-- Basis configuration associated to a boundary choice. -/
@[expose] def occupation (d q r : ℕ) (u : Choice d q r) : Sector d q r :=
  ⟨core d q ∪ u.val, by rw [card_union_of_disjoint (disjoint_choice u),
    (mem_powersetCard.mp u.prop).2]⟩

private theorem occupation_injective (d q r : ℕ) : Function.Injective (occupation d q r) := by
  intro u v huv
  have he := congrArg (fun s : Sector d q r ↦ s.val \ core d q) huv
  apply Subtype.ext
  simpa only [occupation, union_sdiff_cancel_left (disjoint_choice _)] using he

/-- The selected configurations fill the core and contain no mode above the cutoff. -/
theorem mem_range_occupation {d q r : ℕ} (s : Sector d q r) :
    s ∈ Set.range (occupation d q r) ↔ core d q ⊆ s.val ∧ s.val ⊆ shell d q := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨subset_union_left, union_subset (filter_subset _ _)
      ((mem_powersetCard.mp u.prop).1.trans sdiff_subset)⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨s.val \ core d q, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · exact sdiff_subset_sdiff hhi (by rfl)
    · rw [card_sdiff_of_subset hlo, s.property]
      omega
    · exact Subtype.ext (union_sdiff_of_subset hlo)

-- Center the one-mode energies at q. Missing core terms are strictly negative
-- before subtraction, and all occupied noncore terms are nonnegative.
private theorem comparison {d q r : ℕ} (s : Sector d q r) :
    minimumEnergy d q r ≤ energy s.val ∧
      (energy s.val = minimumEnergy d q r ↔ s ∈ Set.range (occupation d q r)) := by
  let L := core d q
  let above := ∑ k ∈ s.val \ L, (radiusSq k - q)
  let holes := ∑ k ∈ L \ s.val, ((q : ℤ) - radiusSq k)
  have ha k (hk : k ∈ s.val \ L) : 0 ≤ radiusSq k - q :=
    sub_nonneg.mpr (le_of_not_gt (fun h ↦ (mem_sdiff.mp hk).2 (mem_core.mpr h)))
  have hh k (hk : k ∈ L \ s.val) : 0 < (q : ℤ) - radiusSq k :=
    sub_pos.mpr (mem_core.mp (mem_sdiff.mp hk).1)
  have ha₀ : 0 ≤ above := sum_nonneg ha
  have hh₀ : 0 ≤ holes := sum_nonneg fun k hk ↦ (hh k hk).le
  have gap : (∑ k ∈ s.val, radiusSq k) - ((∑ k ∈ L, radiusSq k) + (r : ℤ) * q) =
      above + holes := by
    have h := sum_sdiff_sub_sum_sdiff (s₂ := s.val) (s₁ := L) (f := fun k ↦ radiusSq k - q)
    have hneg : holes = -(∑ k ∈ L \ s.val, (radiusSq k - q)) := by
      simp only [holes, ← sum_neg_distrib, neg_sub]
    rw [hneg, ← sub_eq_add_neg]
    unfold above
    rw [h]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, s.property, Nat.cast_add, L]
    ring
  have hzero : above + holes = 0 ↔ core d q ⊆ s.val ∧ s.val ⊆ shell d q := by
    constructor
    · intro hz
      have az : above = 0 := by omega
      have hz' : holes = 0 := by omega
      constructor
      · intro k hk
        by_contra hn
        have hp := single_le_sum (fun j hj ↦ (hh j hj).le) (mem_sdiff.mpr ⟨hk, hn⟩)
        exact (hh k (mem_sdiff.mpr ⟨hk, hn⟩)).not_ge (hp.trans hz'.le)
      · intro k hk
        by_cases hl : k ∈ L
        · exact mem_shell.mpr (mem_core.mp hl).le
        · have hv := (sum_eq_zero_iff_of_nonneg ha).mp az k (mem_sdiff.mpr ⟨hk, hl⟩)
          exact mem_shell.mpr (by omega)
    · rintro ⟨hl, hs⟩
      have az : above = 0 := sum_eq_zero fun k hk ↦ le_antisymm
        (sub_nonpos.mpr (mem_shell.mp (hs (mem_sdiff.mp hk).1))) (ha k hk)
      rw [az, zero_add]
      simp only [holes, L, sdiff_eq_empty_iff_subset.mpr hl, sum_empty]
  have hpos : 0 < 4 * π ^ 2 := by positivity
  unfold minimumEnergy energy
  rw [mul_le_mul_iff_right₀ hpos, mul_right_inj' hpos.ne', Int.cast_le, Int.cast_inj,
    mem_range_occupation]
  dsimp only [L] at gap
  exact ⟨by omega, by rw [← hzero, ← gap]; omega⟩

/-- Complex span of the minimizing Slater basis determinants. -/
@[expose] noncomputable def groundSpace (d q r : ℕ) : Submodule ℂ (Sector d q r → ℂ) :=
  Submodule.span ℂ (Set.range (fun u : Choice d q r ↦
    (Pi.single (occupation d q r u) 1 : Sector d q r → ℂ)))

/-- The complex dimension equals the number of ways to fill the boundary shell. -/
theorem groundSpace_finrank (d q r : ℕ) :
    Module.finrank ℂ (groundSpace d q r) = (boundary d q).card.choose r := by
  have hi := (Pi.linearIndependent_single_one (Sector d q r) ℂ).comp _
    (occupation_injective d q r)
  calc
    _ = Fintype.card (Choice d q r) := finrank_span_eq_card hi
    _ = _ := by simp [Choice, card_powersetCard]

private theorem mem_groundSpace_iff {d q r : ℕ} (a : Sector d q r → ℂ) :
    a ∈ groundSpace d q r ↔ ∀ s, s ∉ Set.range (occupation d q r) → a s = 0 := by
  classical
  rw [groundSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨b, rfl⟩ s hs
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro u _
    have hne : s ≠ occupation d q r u := fun h ↦ hs ⟨u, h.symm⟩
    simp [Pi.single_eq_of_ne hne]
  · intro h
    refine ⟨fun u ↦ a (occupation d q r u), ?_⟩
    funext s
    rw [Finset.sum_apply]
    by_cases hs : s ∈ Set.range (occupation d q r)
    · obtain ⟨u, rfl⟩ := hs
      rw [sum_eq_single u]
      · simp
      · intro v _ hv
        have hne := (occupation_injective d q r).ne hv.symm
        simp [Pi.single_eq_of_ne hne]
      · simp
    · rw [h s hs]
      exact sum_eq_zero fun u _ ↦ by
        have hne : s ≠ occupation d q r u := fun he ↦ hs ⟨u, he.symm⟩
        simp [Pi.single_eq_of_ne hne]

/-- A normalized state has minimum energy precisely when it is a linear combination
of the Slater determinants filling every core mode and choosing r boundary modes. -/
theorem hasEnergy_iff_mem_groundSpace {d q r : ℕ} (a : Sector d q r → ℂ)
    (hn : HasSum (fun s ↦ ‖a s‖ ^ 2) 1) :
    HasEnergy a (minimumEnergy d q r) ↔ a ∈ groundSpace d q r := by
  rw [mem_groundSpace_iff]
  let E := minimumEnergy d q r
  have hm : HasSum (fun s ↦ E * ‖a s‖ ^ 2) E := by simpa only [mul_one] using hn.mul_left E
  constructor
  · intro he s hs
    change HasSum (fun s ↦ energy s.val * ‖a s‖ ^ 2) E at he
    have hz : HasSum (fun s ↦ (energy s.val - E) * ‖a s‖ ^ 2) 0 := by
      simpa only [Pi.sub_apply, sub_mul, sub_self] using he.sub hm
    have hle := le_hasSum hz s (fun t _ ↦
      mul_nonneg (sub_nonneg.mpr (comparison t).1) (sq_nonneg _))
    have hg : E < energy s.val := lt_of_le_of_ne (comparison s).1
      (fun heq ↦ hs ((comparison s).2.mp heq.symm))
    by_contra hne
    exact (mul_pos (sub_pos.mpr hg) (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge hle
  · intro h
    apply hm.congr_fun
    intro s
    by_cases hs : s ∈ Set.range (occupation d q r)
    · rw [(comparison s).2.mpr hs]
    · simp [h s hs]

/-- The minimum is attained for every filling through the boundary capacity. -/
theorem groundEnergy (d q r : ℕ) (hr : r ≤ (boundary d q).card) :
    IsLeast {E | ∃ a : Sector d q r → ℂ, HasSum (fun s ↦ ‖a s‖ ^ 2) 1 ∧ HasEnergy a E}
      (minimumEnergy d q r) := by
  obtain ⟨u, hu⟩ := powersetCard_nonempty.mpr hr
  let c := occupation d q r ⟨u, hu⟩
  have hc : energy c.val = minimumEnergy d q r :=
    (comparison c).2.mpr ⟨⟨u, hu⟩, rfl⟩
  rw [← hc]
  exact (groundEnergy_of_min c fun s ↦ hc ▸ (comparison s).1).2.2

/-- At q = 1, three fermions fill the zero mode and two of the four axial
modes of the square torus. -/
theorem three_fermions_square :
    (core 2 1).card + 2 = 3 ∧ (boundary 2 1).card = 4 ∧
    IsLeast {E | ∃ a : Sector 2 1 2 → ℂ, HasSum (fun s ↦ ‖a s‖ ^ 2) 1 ∧ HasEnergy a E}
      (8 * π ^ 2) ∧ Module.finrank ℂ (groundSpace 2 1 2) = 6 := by
  have hc : ∑ k ∈ core 2 1, radiusSq k = 0 := by decide
  have he : minimumEnergy 2 1 2 = 8 * π ^ 2 := by simp [minimumEnergy, hc]; ring
  have hb : (boundary 2 1).card = 4 := by decide
  refine ⟨by decide, hb, he ▸ groundEnergy 2 1 2 (by omega), ?_⟩
  rw [groundSpace_finrank, hb]
  decide

end QM.ManyBody.Torus.OpenShell
