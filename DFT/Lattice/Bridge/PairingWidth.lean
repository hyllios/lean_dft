/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.PairingGap

/-!
# Excitations at fixed hopping

## Main results

* `width_lower` gives a nonzero bandwidth at nonzero hopping for arbitrary pair sources.
* `width_upper` bounds all excitation energies for a fit to the counterexample data.
-/

noncomputable section

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody QM.Finite DFT.Scope
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private abbrev Op := FockOp 4
private abbrev Config := Finset (Fin 4)

private lemma ann_pair_zero (i j k : Fin 4) :
    (ann i * ann j : Op) *ᵥ Pi.single {k} 1 = 0 := by
  rw [← mulVec_mulVec, ann_mulVec_single]
  split
  · rename_i h
    obtain rfl := Finset.mem_singleton.mp h
    rw [mulVec_smul, ann_mulVec_single]; simp
  simp

private lemma col_entry (A : Op) (i j : Fin 4) :
    A {i} {j} = (A *ᵥ Pi.single {j} 1) {i} := by rw [mulVec_single_one]; rfl

private lemma no_source (t : ℝ) (s : Source) :
    (scScope (t • hop) (hopping_hermitian t)).B s {0} {2} = 0 := by
  rcases s with (b | (⟨i, j⟩ | ⟨i, j⟩))
  · cases b
    · change countA {0} {2} = 0
      rw [col_entry countA 0 2]
      simp only [countA, add_mulVec, Pi.add_apply, num_mulVec]
      norm_num [Pi.single_apply]
    · change countB {0} {2} = 0
      rw [col_entry countB 0 2]
      simp only [countB, add_mulVec, Pi.add_apply, num_mulVec]
      norm_num [Pi.single_apply]
  · let A : Op := ann i * ann j
    change (A + Aᴴ) {0} {2} = 0
    rw [Matrix.add_apply, conjTranspose_apply, col_entry A 0 2, col_entry A 2 0]
    simp only [A, ann_pair_zero]; simp
  · let A : Op := (-Complex.I) • (ann i * ann j)
    change (A + Aᴴ) {0} {2} = 0
    rw [Matrix.add_apply, conjTranspose_apply, col_entry A 0 2, col_entry A 2 0]
    simp only [A, smul_mulVec, ann_pair_zero]; simp

private lemma hop_entry : hop {0} {2} = -1 := by
  let L : Op := cre 0 * ann 2 + cre 1 * ann 3
  change (-(L + Lᴴ)) {0} {2} = -1
  rw [Matrix.neg_apply, Matrix.add_apply, conjTranspose_apply, col_entry L 0 2, col_entry L 2 0]
  simp only [L, add_mulVec, ← mulVec_mulVec, ann_mulVec_single]
  norm_num [cre, jwSign, below]

/-- The reference with a prescribed hopping and arbitrary local and pair fields. -/
def fixedScope (t : ℝ) := scScope (t • hop) (hopping_hermitian t)

lemma fixed_entry (t : ℝ) (v : Source → ℝ) :
    ((fixedScope t).ham v) {0} {2} = -(t : ℂ) := by
  rw [ham, pot, Matrix.add_apply, Matrix.sum_apply]
  have hz (s) : ((fixedScope t).B s) {0} {2} = 0 := no_source t s
  simp only [Matrix.smul_apply, hz, smul_zero, Finset.sum_const_zero, add_zero]
  change (t • hop : Op) {0} {2} = _
  rw [Matrix.smul_apply, hop_entry]
  simp

private def order16 : Fin 16 ≃o Fin (Fintype.card Config) :=
  Fin.castOrderIso (by simp [Fintype.card_finset])

/-- Energies in descending order with multiplicities. -/
def levels (t : ℝ) (v : Source → ℝ) (i : Fin 16) :=
  ((fixedScope t).isHermitian_ham v).eigenvalues₀ (order16 i)

/-- Energy difference between highest and lowest levels. -/
def width (t : ℝ) (v : Source → ℝ) := levels t v 0 - levels t v 15

private lemma limits (t : ℝ) (v : Source → ℝ) :
    algebraMap ℝ Op (levels t v 15) ≤ (fixedScope t).ham v ∧
      (fixedScope t).ham v ≤ algebraMap ℝ Op (levels t v 0) := by
  have hh := (fixedScope t).isHermitian_ham v
  rw [algebraMap_le_iff_le_spectrum hh.isSelfAdjoint,
    le_algebraMap_iff_spectrum_le hh.isSelfAdjoint, hh.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro _ ⟨i, rfl⟩
    apply hh.eigenvalues₀_antitone
    have ha (k : Fin (Fintype.card Config)) : k ≤ order16 15 := by
      obtain ⟨j, rfl⟩ := order16.surjective k
      exact order16.monotone (by omega)
    exact ha _
  · rintro _ ⟨i, rfl⟩
    apply hh.eigenvalues₀_antitone
    have ha (k : Fin (Fintype.card Config)) : order16 0 ≤ k := by
      obtain ⟨j, rfl⟩ := order16.surjective k
      exact order16.monotone (by omega)
    exact ha _

private lemma pair_tests {H : Op} (hp : H.PosSemidef) (i j : Config) :
    0 ≤ (H i i).re + (H i j).re + (H j i).re + (H j j).re ∧
    0 ≤ (H i i).re - (H i j).re - (H j i).re + (H j j).re := by
  have ha := hp.re_dotProduct_nonneg (Pi.single i 1 + Pi.single j 1)
  have hb := hp.re_dotProduct_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, single_dotProduct] at ha hb
  constructor <;> linarith

/-- Neither the site potentials nor the pair sources can remove this spectral width. -/
theorem width_lower (t : ℝ) (v : Source → ℝ) : 2 * |t| ≤ width t v := by
  obtain ⟨hl, hh⟩ := limits t v
  have ha := pair_tests (Matrix.le_iff.mp hl) {0} {2}
  have hb := pair_tests (Matrix.le_iff.mp hh) {0} {2}
  have he : (fixedScope t).ham v {2} {0} = -(t : ℂ) := by
    rw [← ((fixedScope t).isHermitian_ham v).apply, fixed_entry]
    simp
  norm_num [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, he, fixed_entry] at ha hb
  unfold width
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    linarith
  rw [abs_of_nonpos h]
  linarith

/-- Some adjacent spacing stays large, with its index allowed to depend on the fit. -/
theorem large_spacing (t : ℝ) (v : Source → ℝ) :
    ∃ i : Fin 15, 2 * |t| / 15 ≤ levels t v i.castSucc - levels t v i.succ := by
  have he : ∑ i : Fin 15, (levels t v i.castSucc - levels t v i.succ) = width t v := by
    have h := Fin.sum_univ_succ (levels t v)
    rw [Fin.sum_univ_castSucc (levels t v)] at h
    rw [Finset.sum_sub_distrib]
    change _ + levels t v 15 = _ at h
    unfold width
    linarith
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [he, Finset.sum_const, nsmul_eq_mul] at hh
  norm_num at hh
  linarith [width_lower t v]

private lemma level_eq (t : ℝ) (v : Source → ℝ) (k : Fin 16) :
    ∃ i, levels t v k = ((fixedScope t).isHermitian_ham v).eigenvalues i := by
  let e : Fin (Fintype.card Config) ≃ Config := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨e (order16 k), ?_⟩
  change _ = ((fixedScope t).isHermitian_ham v).eigenvalues₀ (e.symm (e (order16 k)))
  rw [e.symm_apply_apply]
  rfl

private lemma bottom_upper (t : ℝ) (v : Source → ℝ) :
    (fixedScope t).E v ≤ levels t v 15 := by
  obtain ⟨i, hi⟩ := level_eq t v 15
  have hh := (fixedScope t).isHermitian_ham v
  let u := hh.eigenvectorBasis i
  have hu : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_one_of_norm_eq_one (hh.eigenvectorBasis.orthonormal.norm_eq_one i)]
  refine ((fixedScope t).E_le v (ψ := u.ofLp) hu).trans_eq ?_
  have he : (fixedScope t).ham v *ᵥ u.ofLp = hh.eigenvalues i • u.ofLp :=
    hh.mulVec_eigenvectorBasis i
  rw [expv, he, dotProduct_smul, hu, hi]
  simp

private lemma trace_lower (t : ℝ) (v : Source → ℝ) :
    width t v ≤ ((fixedScope t).ham v - algebraMap ℝ Op (levels t v 15)).trace.re := by
  obtain ⟨i, hi⟩ := level_eq t v 0
  have hh := (fixedScope t).isHermitian_ham v
  have h (j : Config) : levels t v 15 ≤ hh.eigenvalues j :=
    (algebraMap_le_iff_le_spectrum hh.isSelfAdjoint).mp (limits t v).1 _
      (hh.eigenvalues_mem_spectrum_real j)
  have he := Finset.single_le_sum (f := fun j => hh.eigenvalues j - levels t v 15)
    (fun j _ => sub_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at he
  rw [width, hi, trace_sub, hh.trace_eq_sum_eigenvalues]
  simpa [Algebra.algebraMap_eq_smul_one, Complex.re_sum, trace_smul, trace_one,
    mul_comm] using he

private lemma trv_shift (A ρ : Op) (hρ : ρ ∈ densMats) (c : ℝ) :
    trv (A - algebraMap ℝ Op c) ρ = trv A ρ - c := by
  simp [trv, Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, trace_sub,
    trace_smul, hρ.2]

private lemma witness_lower (t : ℝ) (v : Source → ℝ) :
    width t v ≤ 7560 * (trv ((fixedScope t).ham v) witness - levels t v 15) := by
  rw [← trv_shift _ _ full_rank_witness.2.1]
  let A := (fixedScope t).ham v - algebraMap ℝ Op (levels t v 15)
  have hp := (Matrix.le_iff.mp (limits t v).1).re_dotProduct_nonneg z
  change 0 ≤ expv A z at hp
  refine (trace_lower t v).trans ?_
  change A.trace.re ≤ 7560 * trv A witness
  rw [witness, trv_smul_right, trv_add_right, trv_pure]
  have he : trv A 1 = A.trace.re := by simp [trv]
  rw [he]
  linarith

private lemma nonneg_trv {A ρ : Op} (hp : A.PosSemidef) (hr : ρ ∈ densMats) :
    0 ≤ trv A ρ := by
  obtain ⟨p, u, h, _, _, _, he⟩ := exists_decomp hr
  rw [he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hp.re_dotProduct_nonneg _)

private lemma trv_bounds {A ρ : Op} (ha : A.IsHermitian) (hr : ρ ∈ densMats) :
    -‖A‖ ≤ trv A ρ ∧ trv A ρ ≤ ‖A‖ := by
  constructor
  · have hl := ha.isSelfAdjoint.neg_algebraMap_norm_le_self
    rw [← map_neg] at hl
    have h := nonneg_trv (Matrix.le_iff.mp hl) hr
    rw [trv_shift _ _ hr] at h
    exact sub_nonneg.mp h
  · have h := nonneg_trv (Matrix.le_iff.mp ha.isSelfAdjoint.le_algebraMap_norm_self) hr
    simpa [trv, Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, trace_sub, trace_smul,
      hr.2] using h

/-- All excitations of a thermal fit are bounded uniformly on cooling at fixed hopping. -/
theorem width_upper (t : ℝ) (v : Source → ℝ) {β : ℝ} (hb : 0 < β)
    (ht : Matches (gibbs ((fixedScope t).ham v) β)) :
    width t v ≤ 7560 * (2 * |t| * ‖hop‖ + Real.log 16 / β) := by
  let S := fixedScope t
  let Γ := gibbs (S.ham v) β
  have hg : Γ ∈ densMats :=
    ⟨(gibbs_posDef (S.isHermitian_ham v) β).posSemidef, trace_gibbs (S.isHermitian_ham v) β⟩
  have hd : S.dens Γ = S.dens witness :=
    (data_iff _ (hopping_hermitian t) hg).mpr ht
  have he : trv (S.ham v) Γ ≤ S.E v + Real.log 16 / β := by
    simpa [Fintype.card_finset, div_eq_mul_inv, mul_comm, Config] using gibbs_bound S v hb
  have h₁ := (trv_bounds S.isHermitian_H0 hg).1
  have h₂ := (trv_bounds S.isHermitian_H0 full_rank_witness.2.1).2
  have hn : ‖S.H0‖ = |t| * ‖hop‖ := by
    change ‖t • hop‖ = _
    rw [norm_smul, Real.norm_eq_abs]
  have hl : S.E v ≤ levels t v 15 := bottom_upper t v
  refine (witness_lower t v).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change trv (S.ham v) witness - levels t v 15 ≤ _
  rw [S.trv_ham, hd] at he
  rw [S.trv_ham]
  linarith

end DFT.Lattice.Bridge.PairedSites
