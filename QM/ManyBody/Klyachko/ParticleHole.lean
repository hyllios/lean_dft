/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import QM.ManyBody.ParticleHole
import QM.ManyBody.Klyachko.OneFermionCriterion
import QM.ManyBody.Klyachko.ParticleHoleTests
import QM.ManyBody.Klyachko.TwoFermionNecessity

/-!
# Complementary fillings for the pure-fermion criterion

## Main results

* `exists_rdm1_particleHole_iff` transfers diagonal pure-state realizations between particles
  and holes, in decreasing occupation order.
* `pureFermionCriterion_iff_remaining` reduces the general problem to three or more
  particles at or below half filling.
* `pureFermionCriterion_two_holes` proves the Schubert criterion for two holes.
-/

namespace QM.ManyBody.Klyachko

open Matrix

private lemma ph_expectation {d : ℕ} (Ψ : Fock d) (A : FockOp d) :
    inner ℂ (phOp Ψ) (toFockCLM A (phOp Ψ)) =
      inner ℂ Ψ (toFockCLM (ph * A * ph) Ψ) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, phOp_isSelfAdjoint.adjoint_eq]
  simp only [map_mul, _root_.mul_apply_eq_comp, phOp]

private lemma ph_state {d N H : ℕ} (ht : N + H = d) {Ψ : Fock d} (h : IsNState N Ψ) :
    IsNState H (phOp Ψ) := by
  have hn : inner ℂ (phOp Ψ) (phOp Ψ) = inner ℂ Ψ Ψ := by
    simpa [ph_mul_ph] using ph_expectation Ψ 1
  refine ⟨?_, ?_⟩
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hn, ← norm_eq_sqrt_re_inner, h.1]
  · have op : (numTot : FockOp d) * ph = ph * ((d : ℂ) • 1 - numTot) := by
      rw [← ph_numTot_ph, ← mul_assoc, ← mul_assoc, ph_mul_ph, one_mul]
    have e := congrArg (fun A : FockOp d => toFockCLM A Ψ) op
    have eig : toFockCLM numTot Ψ = (N : ℂ) • Ψ := h.2
    simp only [map_mul, map_sub, map_smul, map_one, _root_.mul_apply_eq_comp,
      _root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self, eig, ← sub_smul] at e
    have hcast : (d : ℂ) - N = H := by rw [← ht, Nat.cast_add]; ring
    rw [hcast] at e
    exact e

private lemma ph_diagonal {d : ℕ} {Ψ : Fock d} (hnorm : ‖Ψ‖ = 1) {n : Fin d → ℝ}
    (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    rdm1 (phOp Ψ) = diagonal fun i => ((1 - n i : ℝ) : ℂ) := by
  have ent (i j) := congrFun (congrFun hd i) j
  have hop (i j : Fin d) : rdm1 (phOp Ψ) i j =
      inner ℂ Ψ (toFockCLM (ph * (cre i * ann j) * ph) Ψ) := by
    simpa only [rdm1, creOp, annOp, map_mul, _root_.mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply] using ph_expectation Ψ (cre i * ann j)
  ext i j
  rw [hop]
  by_cases hij : i = j
  · subst j
    rw [← num, ph_num_ph, map_sub, map_one, _root_.sub_apply,
      _root_.one_apply_eq_self, inner_sub_right, inner_self_eq_norm_sq_to_K, hnorm]
    have hi := ent i i
    simpa only [diagonal_apply_eq, Complex.ofReal_sub, Complex.ofReal_one, one_pow, map_one,
      sub_right_inj, num, map_mul, _root_.mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      rdm1, creOp, annOp] using congrArg (fun x : ℂ => 1 - x) hi
  · have hij' := Ne.symm hij
    have hcar : ann i * cre j = -(cre j * ann i) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [hij] using ann_mul_cre_add i j
    rw [ph_hop_ph, hcar, map_smul, map_neg, _root_.smul_apply,
      _root_.neg_apply, inner_smul_right, inner_neg_right]
    have hzero : inner ℂ Ψ (toFockCLM (cre j * ann i) Ψ) = 0 := by
      simpa [rdm1, creOp, annOp, diagonal_apply_ne _ hij'] using ent j i
    rw [hzero]
    simp [hij]

private lemma transfer_realization {d N H : ℕ} (ht : N + H = d) {n : Fin d → ℝ}
    (h : ∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    ∃ Ψ : Fock d, IsNState H Ψ ∧ rdm1 Ψ = diagonal fun i => ((1 - n i.rev : ℝ) : ℂ) := by
  obtain ⟨Ψ, hΨ, hd⟩ := h
  let v : Equiv.Perm (Fin d) := Fin.revPerm
  let u := v.permMatrix ℂ
  have hu : u ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff]
    change v.permMatrix ℂ * (v.permMatrix ℂ)ᴴ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  refine ⟨modeRotOp u (phOp Ψ), (ph_state ht hΨ).modeRotOp hu, ?_⟩
  rw [rdm1_modeRotOp hu, ph_diagonal hΨ.1 hd]
  have hbar : u.map star = u := by
    ext i j
    simp [u, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [hbar, show uᵀ = (v⁻¹).permMatrix ℂ from transpose_permMatrix ..,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  change (diagonal (fun k => ((1 - n k : ℝ) : ℂ))) i.rev j.rev = _
  simp [diagonal_apply]

/-- Pure diagonal one-body matrices correspond under particle–hole duality. -/
theorem exists_rdm1_particleHole_iff {d N H : ℕ} (ht : N + H = d) (n : Fin d → ℝ) :
    (∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = diagonal fun i => (n i : ℂ)) ↔
      ∃ Ψ : Fock d, IsNState H Ψ ∧ rdm1 Ψ = diagonal fun i => ((1 - n i.rev : ℝ) : ℂ) := by
  refine ⟨transfer_realization ht, fun h => ?_⟩
  simpa using transfer_realization (N := H) (H := N) (d := d) (by omega) h

private lemma hole_sum {d N H : ℕ} (ht : N + H = d) {n : Fin d → ℝ} (hs : ∑ i, n i = N) :
    ∑ i : Fin d, (1 - n i.rev) = (H : ℝ) := by
  rw [Finset.sum_sub_distrib, show ∑ i : Fin d, n i.rev = _ from Equiv.sum_comp Fin.revPerm n, hs]
  simp [← ht]

/-- In arbitrary orbital dimension the general criterion follows from its restriction to
three or more particles at or below half filling. -/
theorem pureFermionCriterion_iff_remaining :
    PureFermionCriterion ↔ ∀ (d N : ℕ), 3 ≤ N → ∀ h : 2 * N ≤ d, ∀ n : Fin d → ℝ,
      Antitone n → (∀ i, n i ∈ Set.Icc (0 : ℝ) 1) → ∑ i, n i = N →
        ((∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = diagonal fun i => (n i : ℂ)) ↔
          SatisfiesKlyachko (show N ≤ d by omega) n) := by
  refine ⟨fun h d N _hp _hhalf n => h d N (by omega) (by omega) n, ?_⟩
  intro remaining d N hp hN n hn hb hs
  have half (k : ℕ) (hk : 0 < k) (hm : 2 * k ≤ d) (m : Fin d → ℝ)
      (hmn : Antitone m) (hmb : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) (hms : ∑ i, m i = k) :
      (∃ Ψ : Fock d, IsNState k Ψ ∧ rdm1 Ψ = diagonal fun i => (m i : ℂ)) ↔
        SatisfiesKlyachko (show k ≤ d by omega) m := by
    by_cases h : 3 ≤ k
    · exact remaining d k h hm m hmn hmb hms
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact pureFermionCriterion_one_fermion (by omega) m hmn (fun i => (hmb i).1)
        (by simpa using hms)
    · exact pureFermionCriterion_two_fermions (by omega) m hmn (fun i => (hmb i).1)
        (by simpa using hms)
  by_cases h : 2 * N ≤ d
  · exact half N hp h n hn hb hs
  by_cases hfull : N = d
  · subst N
    exact pureFermionCriterion_full (fun i => (hb i).2) hs
  let H := d - N
  have ht : N + H = d := by dsimp [H]; omega
  rw [exists_rdm1_particleHole_iff ht, satisfiesKlyachko_particleHole_iff ht]
  apply half H (by omega) (by omega) _ _ _ (hole_sum ht hs)
  · intro i j hij
    exact sub_le_sub_left (hn (Fin.rev_le_rev.mpr hij)) _
  · intro i
    exact ⟨sub_nonneg.mpr (hb _).2, sub_le_self _ (hb _).1⟩

/-- All Schubert tests characterize pure one-body spectra in the two-hole sector. -/
theorem pureFermionCriterion_two_holes {d N : ℕ} (ht : N + 2 = d) (n : Fin d → ℝ)
    (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = N) :
    (∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = diagonal fun i => (n i : ℂ)) ↔
      SatisfiesKlyachko (show N ≤ d by omega) n := by
  rw [exists_rdm1_particleHole_iff ht, satisfiesKlyachko_particleHole_iff ht]
  exact pureFermionCriterion_two_fermions (by omega) _ (fun _ _ hij =>
    sub_le_sub_left (hn (Fin.rev_le_rev.mpr hij)) _) (fun i => sub_nonneg.mpr (hb i.rev).2)
    (by simpa using hole_sum ht hs)

end QM.ManyBody.Klyachko
