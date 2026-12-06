/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Convex.CompactHull
import DFT.Lattice.KohnSham.Aufbau
import DFT.Lattice.KohnSham.Hartree
import Mathlib.Analysis.Convex.Combination

/-!
# Lattice constrained search over all particle numbers

## Main results

* `grandSearch_convex` gives convexity on the full spinless density cube.
* `grandSearch_support` lifts an affine lower bound on sector ground energies to all densities.
-/

noncomputable section

namespace DFT.Lattice.KohnSham

open Matrix Set QM.ManyBody QM.Finite DFT.Lattice.HK

variable {M : ℕ}

/-- A Hamiltonian on each spinless particle-number sector, including the vacuum. -/
abbrev SectorFamily (M : ℕ) :=
  (k : Fin (M + 1)) → Matrix (Conf M k.val) (Conf M k.val) ℝ

private instance sectorNonempty (k : Fin (M + 1)) : Nonempty (Conf M k.val) :=
  conf_nonempty (by omega)

/-- Sector ground levels in a common external site potential. -/
def sectorLevels (H : SectorFamily M) (v : Fin M → ℝ) (k : Fin (M + 1)) : ℝ :=
  Egs (H k) occF v

private def sectorPairs (H : SectorFamily M) : Set ((Fin M → ℝ) × ℝ) :=
  {z | ∃ (k : Fin (M + 1)) (D : Matrix (Conf M k.val) (Conf M k.val) ℝ),
    D ∈ Scope.densMats ∧ z = (ensDens occF D, Scope.trv (H k) D)}

/-- Achievable internal energies at a prescribed density. Convex combinations allow
probability mixtures between distinct particle numbers. -/
def grandEnergies (H : SectorFamily M) (ρ : Fin M → ℝ) : Set ℝ :=
  {e | (ρ, e) ∈ convexHull ℝ (sectorPairs H)}

/-- Grand-canonical ensemble constrained search. -/
def grandSearch (H : SectorFamily M) (ρ : Fin M → ℝ) : ℝ := sInf (grandEnergies H ρ)

lemma sector_mass {k : Fin (M + 1)} {D : Matrix (Conf M k.val) (Conf M k.val) ℝ}
    (hD : D ∈ Scope.densMats) : ∑ i, ensDens occF D i = (k.val : ℝ) := by
  simp only [ensDens]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_occF, ← Finset.mul_sum]
  change (k.val : ℝ) * D.trace = _
  rw [hD.2, mul_one]

lemma sector_box {k : Fin (M + 1)} {D : Matrix (Conf M k.val) (Conf M k.val) ℝ}
    (hD : D ∈ Scope.densMats) : ensDens occF D ∈ Icc 0 1 := by
  constructor
  · intro i
    exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (by unfold occF; split_ifs <;> norm_num) hD.1.diag_nonneg
  · intro i
    calc
      _ ≤ ∑ c, D c c := Finset.sum_le_sum fun c _ => by
        simp only [occF]; split_ifs <;> simp [hD.1.diag_nonneg]
      _ = 1 := hD.2

private lemma sector_trv (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm) (v : Fin M → ℝ)
    (k : Fin (M + 1)) (D : Matrix (Conf M k.val) (Conf M k.val) ℝ) :
    Scope.trv (hamN (H k) occF v) D = Scope.trv (H k) D + v ⬝ᵥ ensDens occF D := by
  simpa only [latticeScope_ham, latticeScope_dens, dotProduct_comm v] using!
    (latticeScope (H k) (hH k) occF).trv_ham v D

lemma grandEnergies_nonempty (H : SectorFamily M) {ρ : Fin M → ℝ} (hb : ρ ∈ Icc 0 1) :
    (grandEnergies H ρ).Nonempty := by
  classical
  let S := {r : Fin M → ℝ | (grandEnergies H r).Nonempty}
  have hS : Convex ℝ S := by
    rintro r ⟨e, he⟩ s ⟨f, hf⟩ a b ha hb hab
    exact ⟨_, (convex_convexHull ℝ (sectorPairs H)) he hf ha hb hab⟩
  refine convexHull_min (t := S) (s := univ.pi (fun _ : Fin M => ({0, 1} : Set ℝ))) ?_ hS ?_
  · intro r hr
    let s := Finset.univ.filter fun i => r i = 1
    let k : Fin (M + 1) := ⟨s.card, by have := Finset.card_le_univ s; simp_all⟩
    let c : Conf M k.val := ⟨s, rfl⟩
    let ψ : Conf M k.val → ℝ := Pi.single c 1
    have hu : ψ ∈ Scope.unitVecs := mem_unitVecs_iff.mpr (by simp [ψ])
    have hd : ensDens occF (vecMulVec ψ (star ψ)) = r := by
      have hstar : star ψ = ψ := by simp
      rw [hstar, ensDens_vecMulVec]
      funext i
      have hh := hr i (mem_univ i)
      change r i = 0 ∨ r i = 1 at hh
      rcases hh with hi | hi <;> simp [dens, ψ, Pi.single_apply, occF, c, s, hi, eq_comm]
    exact ⟨_, subset_convexHull ℝ _ ⟨k, _, Scope.pure_mem_densMats hu, by rw [hd]⟩⟩
  · rw [convexHull_pi]
    intro i _
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
    exact ⟨hb.1 i, hb.2 i⟩

private lemma grand_affine_bound (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm)
    (v : Fin M → ℝ) (a s : ℝ) (hs : ∀ k, a + s * k.val ≤ sectorLevels H v k)
    {ρ : Fin M → ℝ} {e : ℝ} (he : e ∈ grandEnergies H ρ) :
    a + s * (∑ i, ρ i) ≤ e + v ⬝ᵥ ρ := by
  let S : Set ((Fin M → ℝ) × ℝ) := {z | a + s * (∑ i, z.1 i) ≤ z.2 + v ⬝ᵥ z.1}
  apply convexHull_min (t := S) ?_ ?_ he
  · rintro _ ⟨k, D, hD, rfl⟩
    change a + s * (∑ i, ensDens occF D i) ≤ _
    rw [sector_mass hD, ← sector_trv H hH]
    exact (hs k).trans (by simpa only [sectorLevels, latticeScope_E, latticeScope_ham] using!
      (latticeScope (H k) (hH k) occF).E_le_trv v hD)
  · intro x hx y hy b c hb hc hbc
    change a + s * (∑ i, (b • x.1 + c • y.1) i) ≤
      b * x.2 + c * y.2 + v ⬝ᵥ (b • x.1 + c • y.1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      dotProduct_add, dotProduct_smul]
    change a + s * _ ≤ _ at hx hy
    nlinarith only [mul_le_mul_of_nonneg_left hx hb, mul_le_mul_of_nonneg_left hy hc,
      congrArg (fun t => a * t) hbc]

private lemma compact_grandEnergies (H : SectorFamily M) (ρ : Fin M → ℝ) :
    IsCompact (grandEnergies H ρ) := by
  let pairs (k : Fin (M + 1)) (D : Matrix (Conf M k.val) (Conf M k.val) ℝ) :=
    (ensDens occF D, Scope.trv (H k) D)
  have he : sectorPairs H = ⋃ k, pairs k '' Scope.densMats := by
    ext z
    simp [sectorPairs, pairs, eq_comm]
  have hc : IsCompact (convexHull ℝ (sectorPairs H)) := by
    apply ForMathlib.isCompact_convexHull_of_finiteDimensional
    rw [he]
    apply isCompact_iUnion
    intro k
    exact Scope.isCompact_densMats.image
      ((show Continuous (ensDens (occF (M := M) (N := k.val))) by unfold ensDens; fun_prop).prodMk
        (Scope.continuous_trv (H k)))
  have hf : grandEnergies H ρ = Prod.snd '' (convexHull ℝ (sectorPairs H) ∩
      {z | z.1 = ρ}) := by
    ext e
    constructor
    · exact fun hz => ⟨(ρ, e), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨r, t⟩, ⟨ht, rfl : r = ρ⟩, rfl⟩
      exact ht
  rw [hf]
  exact (hc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

/-- A finite ensemble attains the grand constrained search at every feasible density. -/
theorem grandSearch_attained (H : SectorFamily M) {ρ : Fin M → ℝ} (hb : ρ ∈ Icc 0 1) :
    grandSearch H ρ ∈ grandEnergies H ρ :=
  (compact_grandEnergies H ρ).sInf_mem (grandEnergies_nonempty H hb)

/-- The grand constrained-search functional is convex on feasible densities. -/
theorem grandSearch_convex (H : SectorFamily M) :
    ConvexOn ℝ (Icc 0 1) (grandSearch H) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro r hr s hs a b ha hb hab
  exact csInf_le (compact_grandEnergies H _).bddBelow
    ((convex_convexHull ℝ (sectorPairs H))
      (grandSearch_attained H hr) (grandSearch_attained H hs) ha hb hab)

/-- Every supporting sector line bounds the functional at each feasible density. -/
theorem grandSearch_support (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm)
    (v : Fin M → ℝ) (a s : ℝ) (hs : ∀ k, a + s * k.val ≤ sectorLevels H v k)
    {ρ : Fin M → ℝ} (hρ : ρ ∈ Icc 0 1) :
    a + s * (∑ i, ρ i) ≤ grandSearch H ρ + v ⬝ᵥ ρ := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (grandEnergies_nonempty H hρ)
  intro e he
  exact sub_le_iff_le_add.mpr (grand_affine_bound H hH v a s hs he)

lemma grandSearch_trial (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm)
    (v : Fin M → ℝ) (k : Fin (M + 1)) {D : Matrix (Conf M k.val) (Conf M k.val) ℝ}
    (hD : D ∈ Scope.densMats) :
    grandSearch H (ensDens occF D) + v ⬝ᵥ ensDens occF D ≤ Scope.trv (hamN (H k) occF v) D := by
  rw [sector_trv H hH]
  exact add_le_add_left (csInf_le (compact_grandEnergies H _).bddBelow (subset_convexHull ℝ _
    (show (_, _) ∈ sectorPairs H from ⟨k, D, hD, rfl⟩))) _

lemma exists_sector_trial (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm)
    (v : Fin M → ℝ) (k : Fin (M + 1)) :
    ∃ r ∈ Icc 0 1, (∑ i, r i) = (k.val : ℝ) ∧ grandSearch H r + v ⬝ᵥ r ≤ sectorLevels H v k := by
  obtain ⟨ψ, hg, hn⟩ := exists_groundState (hamN_isSymm (hH k) occF v)
  have hp := Scope.pure_mem_densMats (mem_unitVecs_iff.mpr hn)
  refine ⟨_, sector_box hp, sector_mass hp, (grandSearch_trial H hH v k hp).trans_eq ?_⟩
  rw [Scope.trv_pure, expv_eq_qf]
  exact qf_groundState_eq (hamN_isSymm (hH k) occF v) hg hn

end DFT.Lattice.KohnSham
