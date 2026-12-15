/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Aufbau
import DFT.Lattice.KohnSham.ThermalACFD
import DFT.Lattice.KohnSham.ThermalInversion
import QM.ManyBody.Lattice.HubbardSector

/-!
# Thermal Kohn–Sham path on the full spinless sector

Choose the potential at each coupling by canonical density inversion. The
fixed-density adiabatic connection requires no regularity of this choice.

## Main results

* `exists_canonical_path` realizes the target density with a unique mean-zero
  potential at every coupling.
* `canonical_acfd` gives the coupling integral, correlation sign and Matsubara
  formula directly from the kinetic matrix, interaction and interior density.
-/

namespace DFT.Lattice.KohnSham.Thermal

open QM.Finite QM.ManyBody Matrix
noncomputable section

variable {M N : ℕ} {T : Matrix (Conf M N) (Conf M N) ℂ}
  {β : ℝ} {ρ : Fin M → ℝ}

private lemma occ_commute (N : ℕ) (i j : Fin M) : Commute (occMat N i) (occMat N j) := by
  show occMat N i * occMat N j = occMat N j * occMat N i
  simp only [occMat, diagonal_mul_diagonal, mul_comm]

private lemma pair_hermitian (N : ℕ) (U : Fin M → Fin M → ℝ) :
    (interaction (occMat N) U).IsHermitian := by
  unfold IsHermitian interaction
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, Complex.star_def,
    Complex.conj_ofReal, (occMat_isHermitian N _).eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(occ_commute N j i).eq]

private lemma ham_eq (U : Fin M → Fin M → ℝ) (v : ℝ → Fin M → ℝ) (t : ℝ) :
    ham T (occMat N) U v t =
      canonicalHam (T + (t : ℂ) • interaction (occMat N) U) (v t) := by
  unfold ham canonicalHam
  congr 1
  ext s r
  by_cases h : s = r
  · subst r
    simp [Matrix.sum_apply, occMat]
  · simp [Matrix.sum_apply, occMat, h]

/-- At every coupling, including zero and one, the field is unique in the
mean-zero gauge. The values of a path outside the interval are immaterial. -/
theorem exists_canonical_path (hT : T.IsHermitian) (U : Fin M → Fin M → ℝ)
    (hb : 0 < β) (hN : 0 < N) (hM : N < M)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (hs : ∑ i, ρ i = N) :
    ∃ v, Path T (occMat N) U v ρ β ∧ (∀ t, ∑ i, v t i = 0) ∧
      ∀ w, Path T (occMat N) U w ρ β → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∑ i, w t i) = 0 → w t = v t := by
  let : Nonempty (Conf M N) := conf_nonempty hM.le
  let H (t : ℝ) := T + (t : ℂ) • interaction (occMat N) U
  have hh (t) : (H t).IsHermitian :=
    hT.add ((pair_hermitian N U).smul (by simp [IsSelfAdjoint]))
  have h (t) := existsUnique_potential (hh t) hb hN hM hr hs
  choose v hv huniq using h
  refine ⟨v, ⟨hb, occ_commute N, ?_, ?_⟩, fun t => (hv t).1, ?_⟩
  · intro t _
    rw [ham_eq]
    apply (hh t).add
    ext s r
    by_cases he : s = r
    · subst r; simp
    · simp [he, Ne.symm he]
  · intro t _ i
    rw [ham_eq]
    exact (expect_occupation (hh t) β (v t) i).trans
      (congrArg (fun q : Fin M → ℝ => (q i : ℂ)) (hv t).2)
  · intro w hw t ht hzero
    apply huniq t
    refine ⟨hzero, ?_⟩
    funext i
    have e := hw.fixed t ht i
    rw [ham_eq] at e
    exact Complex.ofReal_injective ((expect_occupation (hh t) β (w t) i).symm.trans e)

/-- Canonical adiabatic connection and correlation free energy without an input path. -/
theorem canonical_acfd (hT : T.IsHermitian) (U : Fin M → Fin M → ℝ)
    (hb : 0 < β) (hN : 0 < N) (hM : N < M)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (hs : ∑ i, ρ i = N) :
    let n := occMat (M := M) N
    ∃ v, Path T n U v ρ β ∧ (∀ t, ∑ i, v t i = 0) ∧
      (∫ t in (0 : ℝ)..1, pairEnergy T n U v β t) =
        intrinsic T n U v ρ β 1 - intrinsic T n U v ρ β 0 ∧
      correlation T n U v ρ β ≤ 0 ∧
      correlation T n U v ρ β =
        ∫ t in (0 : ℝ)..1, ∑ x, ∑ y, U x y *
          (modes (ham T n U v t) (n x) (n y) β -
            modes (ham T n U v 0) (n x) (n y) β).re := by
  let : Nonempty (Conf M N) := conf_nonempty hM.le
  obtain ⟨v, p, hv, _⟩ := exists_canonical_path hT U hb hN hM hr hs
  exact ⟨v, p, hv, integral_pairEnergy p, correlation_nonpos p, thermal_acfd p⟩

end
end DFT.Lattice.KohnSham.Thermal
