/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Kernel
import DFT.Lattice.KohnSham.ThermalInversion
import DFT.Lattice.Fermions.SecondQuantization
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Preparing a geometrically regular determinant

A diagonal Gibbs inverse supplies positive row scalings of a matrix of
orbitals. Its maximal minors squared, after normalization, are the Gibbs
probabilities. The orbital basis need not be orthogonal.

## Main results

* `fit` adjusts any full-support configuration vector to prescribed interior
  occupations by a product of strictly positive site factors.
* `regular_slater` realizes them by a full-support Slater determinant.
-/

namespace DFT.Lattice.TDDFT.Geometric

open QM.Finite QM.ManyBody DFT.Lattice.GenericHK DFT.Lattice.Fermions
  DFT.Lattice.KohnSham.Thermal Matrix

noncomputable section

variable {M N : ℕ}

/-- The diagonal field evaluated on a configuration. -/
def energy (w : Fin M → ℝ) (s : Conf M N) := ∑ i, w i * occF i s

/-- Exponential rescaling of the site basis in the configuration sector. -/
def scale (w : Fin M → ℝ) (x : Conf M N → ℝ) (s : Conf M N) :=
  Real.exp (energy w s) * x s

/-- Occupations in a real pure state. -/
def occupations (x : Conf M N → ℝ) : Fin M → ℝ :=
  fun i => ∑ s, x s ^ 2 * occF i s

lemma tdens_real (x : Conf M N → ℝ) :
    tdens occF (x, 0) = occupations x := by
  funext i
  simp only [tdens, Qf, Nmat, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    dotProduct, mulVec_diagonal, occupations]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma normalized_of_occupations {x : Conf M N → ℝ} (hN : 0 < N)
    (hs : ∑ i, occupations x i = N) : ∑ s, x s ^ 2 = 1 := by
  unfold occupations at hs
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.mul_sum, sum_occF, ← Finset.sum_mul] at hs
  exact mul_right_cancel₀ (by positivity : (N : ℝ) ≠ 0) (hs.trans (one_mul _).symm)

private lemma diagonal_herm (d : Conf M N → ℝ) :
    (diagonal fun s => (d s : ℂ)).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  ext; simp

private lemma weight (d : Conf M N → ℝ) (s : Conf M N) :
    let H := diagonal fun t => (d t : ℂ)
    (gibbs H 1 s s).re = Real.exp (-d s) / partitionFn H 1 := by
  let H := diagonal fun t => (d t : ℂ)
  have he : H *ᵥ Pi.single s 1 = (d s : ℂ) • Pi.single s 1 := by
    unfold H
    rw [diagonal_mulVec_single, ← Pi.single_smul]; rfl
  have hc := (diagonal_herm d).cfc_mulVec_of_mulVec_eq (E := d s) he
    (fun z => Real.exp (-1 * z))
  rw [mulVec_single_one] at hc
  have hb : boltzmann H 1 s s = (Real.exp (-d s) : ℂ) := by
    change (boltzmann H 1).col s s = _
    rw [boltzmann, hc]
    simp
  change (gibbs H 1 s s).re = _
  rw [gibbs, Matrix.smul_apply, hb]
  rw [smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_comm, div_eq_mul_inv]

/-- Every full-support starting amplitude admits an exponential tilt. The
normalizing constant is absorbed in a spatially constant site field. -/
theorem fit (hN : 0 < N) (hM : N < M) {r : Fin M → ℝ}
    (hr : ∀ i, 0 < r i ∧ r i < 1) (hs : ∑ i, r i = N)
    {x : Conf M N → ℝ} (hx : ∀ s, x s ≠ 0) :
    ∃ w, occupations (scale w x) = r := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin M))) (n := N) (by simp; omega)
  let : Nonempty (Conf M N) := ⟨⟨A, hA⟩⟩
  let d (s : Conf M N) := -Real.log (x s ^ 2)
  obtain ⟨v, ⟨-, hv⟩, -⟩ := existsUnique_potential (diagonal_herm d)
    (by norm_num : (0 : ℝ) < 1) hN hM hr hs
  let e (s : Conf M N) := d s + energy v s
  let H := diagonal fun s => (e s : ℂ)
  have hh : canonicalHam (diagonal fun s => (d s : ℂ)) v = H := by
    unfold canonicalHam H
    simp only [diagonal_add, e, energy, Complex.ofReal_add]
  let Z := partitionFn H 1
  have hz : 0 < Z := partitionFn_pos (diagonal_herm e) 1
  let w (i : Fin M) := -(v i + Real.log Z / N) / 2
  refine ⟨w, ?_⟩
  rw [← hv]
  funext i
  unfold occupations DFT.Lattice.KohnSham.Thermal.density
  rw [hh]
  apply Finset.sum_congr rfl
  intro s _
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hw : energy w s + energy w s = -energy v s - Real.log Z := by
    rw [energy, ← Finset.sum_add_distrib]
    have h (j : Fin M) : w j * occF j s + w j * occF j s =
        -(v j * occF j s) - (Real.log Z / N) * occF j s := by unfold w; ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, sum_occF, div_mul_cancel₀ _ hn, energy]
  have hg : (gibbs H 1 s s).re = Real.exp (-e s) / Z := weight e s
  have he : -e s = Real.log (x s ^ 2) - energy v s := by unfold e d; ring
  rw [hg, scale, mul_pow, sq (Real.exp _), ← Real.exp_add, hw, he, Real.exp_sub,
    Real.exp_log hz, Real.exp_sub, Real.exp_log (sq_pos_of_ne_zero (hx s)), Real.exp_neg]
  ring

/-- Scaling rows produces precisely the chosen exponential tilt of the minors. -/
theorem scale_slater (w : Fin M → ℝ) (φ : Fin N → Fin M → ℝ) :
    slaterC (fun j i => Real.exp (w i) * φ j i) = scale w (slaterC φ) := by
  funext s
  unfold slaterC scale slater
  rw [show energy w s = ∑ k, w (τs s k) from (sum_tau s w).symm, Real.exp_sum]
  exact det_mul_column (fun k => Real.exp (w (τs s k)))
    (Matrix.of fun k j => φ j (τs s k))

/-- The moment curve yields an explicit full-support Slater determinant. -/
def seed (N M : ℕ) (j : Fin N) (i : Fin M) : ℝ := (i.val : ℝ) ^ j.val

lemma seed_ne (s : Conf M N) : slaterC (seed N M) s ≠ 0 := by
  change (vandermonde fun k => ((τs s k).val : ℝ)).det ≠ 0
  apply det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact τs_injective s (Fin.ext (Nat.cast_injective (R := ℝ) h))

theorem regular_of_full (hN : 0 < N) (hM : N < M)
    {x : Conf M N → ℝ} (hx : ∀ s, x s ≠ 0) :
    (gram occF (x, 0)).det ≠ 0 := by
  apply (regular_iff ..).mpr
  intro w h
  have he (s : Conf M N) := h s (.inl (hx s))
  obtain ⟨k, hk⟩ := rigid_occF hN hM w 0 he
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin M))) (n := N) (by simp; omega)
  have hz := he ⟨A, hA⟩
  simp only [hk, ← Finset.mul_sum, sum_occF] at hz
  have hk0 := (mul_eq_zero.mp hz).resolve_right (by positivity)
  exact funext fun i => (hk i).trans hk0

/-- Every interior density admits a geometrically regular Slater representative. -/
theorem regular_slater (hN : 0 < N) (hM : N < M) {r : Fin M → ℝ}
    (hr : ∀ i, 0 < r i ∧ r i < 1) (hs : ∑ i, r i = N) :
    ∃ φ : Fin N → Fin M → ℝ, (∀ s, slaterC φ s ≠ 0) ∧
      (∑ s, slaterC φ s ^ 2) = 1 ∧ tdens occF (slaterC φ, 0) = r ∧
      (gram occF (slaterC φ, 0)).det ≠ 0 := by
  obtain ⟨w, hw⟩ := fit hN hM hr hs seed_ne
  refine ⟨fun j i => Real.exp (w i) * seed N M j i, ?_⟩
  rw [scale_slater, tdens_real]
  have hx (s : Conf M N) : scale w (slaterC (seed N M)) s ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (seed_ne s)
  exact ⟨hx, normalized_of_occupations hN (by rw [hw, hs]), hw, regular_of_full hN hM hx⟩

end

end DFT.Lattice.TDDFT.Geometric
