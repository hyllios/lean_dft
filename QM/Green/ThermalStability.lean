/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GibbsState
import ForMathlib.Analysis.Normed.AbelSummation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed

/-!
# Reconstruction and stability of the inverse thermal Green-function map

On the ordered union of two finite pole sets, integrate the entrywise maximum norm of the
difference of the cumulative residues. A displaced pole then contributes in proportion to its
displacement. The identity test function recovers the first moment, and the Fermi test function
recovers the transpose of the one-body density matrix.

## Main results

* `IsThermalVRepBy.grid_reconstruction` identifies both spectral observables for an arbitrary
  normalized finite Lehmann representation of a thermal Green function.
* `thermal_round_trip` tests representability by computing the Gibbs Green function at the
  reconstructed Hamiltonian.
* `thermal_inverse_stability` bounds errors in the recovered density and one-body Hamiltonian
  by this cumulative spectral distance at fixed interaction, temperature and chemical potential.
-/

open QM.Finite

namespace QM.Green

open Matrix QM.ManyBody Finset
open scoped Matrix.Norms.Elementwise

variable {M : ℕ}

local notation "Mat" => Matrix (Fin M) (Fin M) ℂ
local notation "Interaction" => Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ

/-- A scalar test function integrated against the residues on the first `n + 1` grid points. -/
noncomputable def gridMoment (n : ℕ) (x : ℕ → ℝ) (R : ℕ → Mat) (f : ℝ → ℝ) : Mat :=
  ∑ j ∈ range (n + 1), (f (x j) : ℂ) • R j

/-- On an increasing energy grid this is the integral of the norm of the cumulative
residue difference. Only the first `n + 1` entries of each input are used. -/
noncomputable def spectralGridDistance (n : ℕ) (x : ℕ → ℝ) (R S : ℕ → Mat) : ℝ :=
  ∑ j ∈ range n, |x (j + 1) - x j| * ‖∑ k ∈ range (j + 1), (R k - S k)‖

/-- The Fermi function has slope at most `β / 4` in absolute value, including at a pole
coinciding with the chemical potential. -/
theorem abs_fermi_sub_le {β : ℝ} (hβ : 0 ≤ β) (μ x y : ℝ) :
    |fermi β μ y - fermi β μ x| ≤ β / 4 * |y - x| := by
  let d t := -(β * Real.exp (β * (t - μ))) / (Real.exp (β * (t - μ)) + 1) ^ 2
  have hd (t : ℝ) : HasDerivAt (fermi β μ) (d t) t := by
    have h := (((hasDerivAt_id' t).sub_const μ).const_mul β).exp.add_const 1
    have hi := h.inv (by positivity)
    change HasDerivAt (fun s : ℝ => (Real.exp (β * (s - μ)) + 1)⁻¹) _ t
    convert hi using 1
    dsimp [d]
    ring
  have bound (t : ℝ) : ‖d t‖ ≤ β / 4 := by
    let a := Real.exp (β * (t - μ))
    have ha : 0 < a := Real.exp_pos _
    change ‖-(β * a) / (a + 1) ^ 2‖ ≤ β / 4
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hβ ha.le),
      abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hβ (sq_nonneg (a - 1))]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => bound t) (Set.mem_univ x) (Set.mem_univ y)

private theorem gridMoment_sub_le (n : ℕ) (x : ℕ → ℝ) (R S : ℕ → Mat)
    (hs : ∑ j ∈ range (n + 1), R j = ∑ j ∈ range (n + 1), S j)
    (f : ℝ → ℝ) (L : ℝ) (hf : ∀ a b, |f b - f a| ≤ L * |b - a|) :
    ‖gridMoment n x R f - gridMoment n x S f‖ ≤ L * spectralGridDistance n x R S := by
  have hz : ∑ j ∈ range (n + 1), (R j - S j) = 0 := by rw [sum_sub_distrib, hs, sub_self]
  simp only [gridMoment, ← sum_sub_distrib, ← smul_sub]
  refine (norm_sum_smul_le_of_sum_eq_zero (fun j => (f (x j) : ℂ)) _ n hz).trans ?_
  rw [spectralGridDistance, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf _ _) (norm_nonneg _)

/-- The absolute row sum bound of the linear Hartree–Fock map in matrix-entry coordinates. -/
noncomputable def hfRowSumBound (V : Interaction) : ℝ :=
  ‖(Matrix.of fun a b => ∑ i, ∑ k, ‖(2 : ℂ)⁻¹ *
    (V (i, a) (k, b) + V (a, i) (b, k) - V (i, a) (b, k) - V (a, i) (k, b))‖ :
    Matrix (Fin M) (Fin M) ℝ)‖

private theorem fockMat_sub_le (V : Interaction) (A B : Mat) :
    ‖fockMat 0 V A - fockMat 0 V B‖ ≤ hfRowSumBound V * ‖A - B‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro a b
  let c i k := (2 : ℂ)⁻¹ *
    (V (i, a) (k, b) + V (a, i) (b, k) - V (i, a) (b, k) - V (a, i) (k, b))
  have entry : (fockMat 0 V A - fockMat 0 V B) a b = ∑ i, ∑ k, c i k * (A i k - B i k) := by
    simp only [fockMat, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, zero_add, mul_sum]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    dsimp [c]
    ring
  have row : (∑ i, ∑ k, ‖c i k‖) ≤ hfRowSumBound V := by
    refine le_trans (le_abs_self _) ?_
    exact Matrix.norm_apply_le_norm (i := a) (j := b) _
  rw [entry]
  calc
    _ ≤ ∑ i, ∑ k, ‖c i k‖ * ‖A - B‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_norm (i := i) (j := k) (A - B))
        (norm_nonneg _)
    _ = (∑ i, ∑ k, ‖c i k‖) * ‖A - B‖ := by simp_rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right row (norm_nonneg _)

/-- A finite Lehmann sum on a common grid, normalized by the equal-time sum rule. -/
def HasLehmannGrid (G : ℂ → Mat) (n : ℕ) (x : ℕ → ℝ) (R : ℕ → Mat) : Prop :=
  (∑ k : Fin (n + 1), R k = 1) ∧ ∀ z : ℂ, 0 < z.im →
    G z = ∑ k : Fin (n + 1), (z - (x k : ℂ))⁻¹ • R k

/-- Merge repeated transition energies into their total residues, padding the spectrum
with zero weights at any extra points in the comparison grid. -/
theorem hasLehmannGrid_of_residues {ι : Type*} [Fintype ι] {ω : ι → ℝ} {W : ι → Mat}
    {G : ℂ → Mat} (hW : ∑ k, W k = 1)
    (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - (ω k : ℂ))⁻¹ • W k)
    {n : ℕ} {x : ℕ → ℝ} (hx : Function.Injective (fun j : Fin (n + 1) => x j))
    (hcover : ∀ t, res ω W t ≠ 0 → ∃ j : Fin (n + 1), x j = t) :
    HasLehmannGrid G n x (fun j => res ω W (x j)) := by
  classical
  let T := univ.image (fun j : Fin (n + 1) => x j)
  have grouped (g : ℝ → ℂ) : ∑ k, g (ω k) • W k = ∑ j : Fin (n + 1), g (x j) • res ω W (x j) := by
    rw [sum_smul_eq_sum_res g ω W (T := T ∪ univ.image ω) (fun k => by simp)]
    calc
      _ = ∑ t ∈ T, g t • res ω W t := by
        symm
        apply sum_subset (subset_union_left)
        intro t _ ht
        have hzero : res ω W t = 0 := by
          by_contra hn
          obtain ⟨j, hj⟩ := hcover t hn
          exact ht (mem_image.mpr ⟨j, mem_univ _, hj⟩)
        rw [hzero, smul_zero]
      _ = _ := sum_image (fun _ _ _ _ he => hx he)
  constructor
  · simpa only [one_smul, hW] using (grouped (fun _ => 1)).symm
  · intro z hz
    exact (hG z hz).trans (grouped fun t => (z - (t : ℂ))⁻¹)

/-- The Fermi moment of any finite spectral representation is the transpose of the actual
Gibbs one-body density matrix, independently of the choice of eigenbasis. -/
theorem thermal_density_on_grid {ι : Type*} [Fintype ι] {H : FockOp M} (hH : H.IsHermitian)
    (b : OrthonormalBasis ι ℂ (Fock M)) {E : ι → ℝ} {N : ι → ℕ}
    (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k) (hN : ∀ k, IsNState (N k) (b k))
    {β μ : ℝ} {n : ℕ} {x : ℕ → ℝ} {R : ℕ → Mat} {G : ℂ → Mat}
    (hGb : ∀ z : ℂ, 0 < z.im → G z = greenEns H (gibbsWeight β μ E N) b z)
    (hR : HasLehmannGrid G n x R) :
    (rdm1Ens (gibbsWeight β μ E N) b)ᵀ = gridMoment n x R (fermi β μ) := by
  rw [rdm1Ens_transpose_eq_fermi b hN, gridMoment, ← Fin.sum_univ_eq_sum_range]
  apply sum_smul_eq_of_lehmann (g := fun t => (fermi β μ t : ℂ))
  intro z hz
  exact ((greenEns_eq_pairs hH b hb _ hz).symm.trans (hGb z hz).symm).trans (hR.2 z hz)

/-- Thermal reconstruction on a supplied spectral grid. The Fermi-weighted matrix is the
transpose of the Gibbs density in any witnessing ensemble, and the first moment minus its
Hartree–Fock correction recovers the representing one-body Hamiltonian. -/
theorem IsThermalVRepBy.grid_reconstruction {V : Interaction} {β μ : ℝ} {h : Mat}
    {G : ℂ → Mat} (hG : IsThermalVRepBy V β μ h G) {n : ℕ} {x : ℕ → ℝ} {R : ℕ → Mat}
    (hR : HasLehmannGrid G n x R) :
    h = gridMoment n x R id - fockMat 0 V (gridMoment n x R (fermi β μ))ᵀ := by
  obtain ⟨hH, b, E, N, hb, hN, hGb⟩ := hG
  let w := gibbsWeight β μ E N
  have hw : ∑ k, w k = 1 := sum_gibbsWeight β μ E N
  have hm := (hasFirstMoment_lehmann hR.1 (ω := fun k : Fin (n + 1) => x k)).congr
    (fun z hz => (hR.2 z hz).symm)
  have heq := eq_of_hasFirstMoment hH hw hb (fun k => b.orthonormal.1 k) hGb hm
  have dens := thermal_density_on_grid hH b hb hN hGb hR
  rw [← dens, transpose_transpose]
  rw [gridMoment, ← Fin.sum_univ_eq_sum_range]
  exact heq

/-- Exact round-trip test for finite thermal spectral data. The moments select the only
possible one-body Hamiltonian. It represents the input precisely when its many-body
Hamiltonian is Hermitian and its Gibbs Green function reproduces the input. -/
theorem thermal_round_trip {V : Interaction} {β μ : ℝ} {G : ℂ → Mat}
    {n : ℕ} {x : ℕ → ℝ} {R : ℕ → Mat} (hR : HasLehmannGrid G n x R) :
    let h := gridMoment n x R id - fockMat 0 V (gridMoment n x R (fermi β μ))ᵀ
    let H := ham h V
    (∃ h', IsThermalVRepBy V β μ h' G) ↔
      H.IsHermitian ∧ ∀ z : ℂ, 0 < z.im →
        G z = greenState H (gibbs (H - (μ : ℂ) • numTot) β) z := by
  dsimp only
  rw [← isThermalVRepBy_iff_greenState_gibbs]
  constructor
  · rintro ⟨h, hG⟩
    exact hG.grid_reconstruction hR ▸ hG
  · exact fun hG => ⟨_, hG⟩

/-- Quantitative thermal uniqueness. We compare normalized Lehmann spectra on the same grid.
For increasing energies the distance is the integrated discrepancy of their cumulative weights.
The first bound controls the Gibbs density matrix in the entrywise maximum norm.
The estimate also holds for a nonmonotone list with its absolute step lengths. -/
theorem thermal_inverse_stability {V : Interaction} {β μ : ℝ} (hβ : 0 ≤ β) {h h' : Mat}
    {G G' : ℂ → Mat} (hG : IsThermalVRepBy V β μ h G) (hG' : IsThermalVRepBy V β μ h' G')
    {n : ℕ} {x : ℕ → ℝ} {R S : ℕ → Mat} (hR : HasLehmannGrid G n x R)
    (hS : HasLehmannGrid G' n x S) :
    ‖(gridMoment n x R (fermi β μ))ᵀ - (gridMoment n x S (fermi β μ))ᵀ‖ ≤
      β / 4 * spectralGridDistance n x R S ∧
    ‖h - h'‖ ≤ (1 + β / 4 * hfRowSumBound V) * spectralGridDistance n x R S := by
  have hs : ∑ j ∈ range (n + 1), R j = ∑ j ∈ range (n + 1), S j := by
    simpa only [Fin.sum_univ_eq_sum_range] using hR.1.trans hS.1.symm
  have hγ := gridMoment_sub_le n x R S hs (fermi β μ) (β / 4) (abs_fermi_sub_le hβ μ)
  refine ⟨by rwa [← transpose_sub, norm_transpose], ?_⟩
  have hm := gridMoment_sub_le n x R S hs id 1 (fun _ _ => by simp)
  rw [one_mul] at hm
  rw [hG.grid_reconstruction hR, hG'.grid_reconstruction hS, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  have hF := fockMat_sub_le V (gridMoment n x R (fermi β μ))ᵀ (gridMoment n x S (fermi β μ))ᵀ
  rw [← transpose_sub, norm_transpose] at hF
  exact (add_le_add hm (hF.trans (mul_le_mul_of_nonneg_left hγ (norm_nonneg _)))).trans_eq (by ring)

end QM.Green
