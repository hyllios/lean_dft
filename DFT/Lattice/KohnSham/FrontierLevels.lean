/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.KohnSham.Aufbau
import DFT.Lattice.Basic.Spectral
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Supporting slopes of the noninteracting sector energies

## Main results

* `frontier_support` shows that each ordered eigenvalue supports the sum of the
  occupied levels across the two adjacent sectors, including at a degenerate Fermi level.
-/

noncomputable section

namespace DFT.Lattice.KohnSham

open Matrix QM.ManyBody QM.Finite Fermions DFT.Lattice.HK

variable {M : ℕ}

/-- An ordered orthonormal eigenbasis, with every orbital counted once. -/
structure OrderedOrbitals (h : Matrix (Fin M) (Fin M) ℝ) where
  levels : Fin M → ℝ
  orbitals : Fin M → Fin M → ℝ
  sorted : Monotone levels
  eigen : ∀ i, h *ᵥ orbitals i = levels i • orbitals i
  orth : ∀ i j, ∑ x, orbitals i x * orbitals j x = if i = j then 1 else 0

def orderedOrbitals (h : Matrix (Fin M) (Fin M) ℝ) (hh : h.IsSymm) : OrderedOrbitals h :=
  let ε := (exists_eigenbasis h hh).choose
  let φ := (exists_eigenbasis h hh).choose_spec.choose
  let σ := Tuple.sort ε
  { levels := ε ∘ σ
    orbitals := φ ∘ σ
    sorted := Tuple.monotone_sort ε
    eigen := fun i => (exists_eigenbasis h hh).choose_spec.choose_spec.1 (σ i)
    orth := fun i j => by simpa [φ, σ] using
      (exists_eigenbasis h hh).choose_spec.choose_spec.2 (σ i) (σ j) }

private def firstSites (k : Fin (M + 1)) : Finset (Fin M) :=
  Finset.univ.map (Fin.castLEEmb (show k.val ≤ M by omega))

private lemma first_mem (k : Fin (M + 1)) (i : Fin M) : i ∈ firstSites k ↔ i.val < k.val := by
  constructor
  · intro hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma first_card (k : Fin (M + 1)) : (firstSites k).card = k.val := by simp [firstSites]

/-- Energy obtained by filling the first `k` ordered orbitals. -/
def filledEnergy (ε : Fin M → ℝ) (k : Fin (M + 1)) := ∑ i ∈ firstSites k, ε i

lemma filledEnergy_step (ε : Fin M → ℝ) (j : Fin M) :
    filledEnergy ε j.succ = filledEnergy ε j.castSucc + ε j := by
  have he : firstSites j.succ = insert j (firstSites j.castSucc) := by
    ext i
    simp only [first_mem, Finset.mem_insert, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  simp [filledEnergy, he, first_mem, add_comm]

lemma filledEnergy_ground {h : Matrix (Fin M) (Fin M) ℝ} (hh : h.IsSymm)
    (b : OrderedOrbitals h) (k : Fin (M + 1)) :
    letI := conf_nonempty (show k.val ≤ M by omega)
    gsEnergy (Γ h : Matrix (Conf M k.val) (Conf M k.val) ℝ) = filledEnergy b.levels k := by
  have := conf_nonempty (show k.val ≤ M by omega)
  let S : Conf M k.val := ⟨firstSites k, first_card k⟩
  let ψ := slaterSub b.orbitals S
  have hn : ψ ⬝ᵥ ψ = 1 := by simpa [ψ, dotProduct] using slater_orthonormal b.orth S S
  have hmin := (aufbau_lowest b.levels S).2 (by
    intro i hi j hj
    apply b.sorted
    change i.val ≤ j.val
    have := (first_mem k i).mp hi
    have := mt (first_mem k j).mpr hj
    omega)
  have he : qf (Γ h) ψ = orbEnergy b.levels S := by
    simp only [qf, ψ, slaterSub_eigen h b.eigen, dotProduct_smul, smul_eq_mul]
    change _ * (ψ ⬝ᵥ ψ) = _
    rw [hn, mul_one]
  obtain ⟨u, hu, hnu⟩ := exists_groundState (gamma_isSymm hh (N := k.val))
  change gsEnergy _ = ∑ i ∈ S.1, b.levels i
  rw [← orbEnergy_eq_sum b.levels S]
  refine le_antisymm ((gsEnergy_le (gamma_isSymm hh) hn).trans he.le) ?_
  simpa only [hnu, mul_one, qf_groundState_eq (gamma_isSymm hh) hu hnu] using
    qf_gamma_ge h b.eigen b.orth hmin u

/-- Each frontier level is a global supporting slope of the filled-sector energies. -/
theorem frontier_support {ε : Fin M → ℝ} (hε : Monotone ε) (j : Fin M) (k : Fin (M + 1)) :
    filledEnergy ε j.castSucc + ε j * ((k.val : ℝ) - j.val) ≤ filledEnergy ε k := by
  let term (l : Fin (M + 1)) (i : Fin M) := if i ∈ firstSites l then ε i - ε j else 0
  have hs (l : Fin (M + 1)) : ∑ i, term l i = filledEnergy ε l - ε j * l.val := by
    simp [term, filledEnergy, Finset.sum_sub_distrib, first_card, mul_comm]
  have hi (i : Fin M) : term j.castSucc i ≤ term k i := by
    simp only [term, first_mem, Fin.val_castSucc]
    split_ifs with h1 h2 h2
    · rfl
    · exact sub_nonpos.mpr (hε (by exact_mod_cast h1.le))
    · exact sub_nonneg.mpr (hε (by exact_mod_cast le_of_not_gt h1))
    · rfl
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [hs, hs] at ht
  simp only [Fin.val_castSucc] at ht
  linarith

end DFT.Lattice.KohnSham
