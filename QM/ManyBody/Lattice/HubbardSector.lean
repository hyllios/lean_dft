/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import QM.Finite.Gibbs
import QM.ManyBody.Lattice.Hubbard

/-!
# Sector submatrices and matrix-space representation of the Hubbard model

This module provides the spectral and matrix-space infrastructure used in Lieb's proof for the
attractive Hubbard model (`QM.ManyBody.Lattice.LiebReflection`,
`QM.ManyBody.Lattice.LiebAttractive`):

* `hermitian_ground_data` and `sectorSubmatrix_ground`: existence and variational characterization
  of the ground energy on `upDnSector M a b` for any Hermitian operator commuting with `N↑` and
  `N↓`.
* `hopMatC t n` and `occMat n x`: the `n`-particle single-spin hopping matrix and site-occupation
  projectors on `Conf M n`, including nonvanishing of `hopMatC t n β α` on single nearest-neighbour
  hops with `t x y ≠ 0`.
* `fromCoeffMat n` and `liebOp t U n`: the Hilbert–Schmidt isometry between `upDnSector M n n` and
  `Matrix (Conf M n) (Conf M n) ℂ` intertwining `hubbardHam t U` with
  `W ↦ K * W + W * K + Σ_x U_x L_x W L_x`.

## Main definitions

* `QM.ManyBody.sectorSubmatrix H a b`: restriction of `H` to `Conf M a × Conf M b`.
* `QM.ManyBody.hopMatC t n`, `QM.ManyBody.occMat n x`: `n`-particle hopping and occupation matrices.
* `QM.ManyBody.fromCoeffMat n W`, `QM.ManyBody.liebOp t U n`: inverse of `coeffMat n` and
  matrix-space Hubbard operator.

## Main results

* `hermitian_ground_data`, `sectorSubmatrix_ground`: ground energy and variational principle on
  `upDnSector M a b`.
* `hopMatC_swap_ne_zero`: nearest-neighbour hop matrix element is nonzero when `t x y ≠ 0`.
* `coeffMat_hubbardHam`: `coeffMat n (hubbardHam t U Ψ) = liebOp t U n (coeffMat n Ψ)`.
-/

namespace QM.ManyBody

open Matrix Finset QM.Finite
open scoped ComplexOrder MatrixOrder Pointwise

variable {M : ℕ}

/-! ### Ground energy and variational characterization for Hermitian matrices -/

/-- For a Hermitian matrix `K` on a nonempty finite index type, `groundEnergy K` gives a
positive semidefinite shifted matrix, the variational lower bound, equality characterization, and a
nonzero eigenvector. -/
theorem hermitian_ground_data {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {K : Matrix C C ℂ} (hK : K.IsHermitian) :
    let E := groundEnergy K
    (K - (E : ℂ) • (1 : Matrix C C ℂ)).PosSemidef ∧
    (∀ z : C → ℂ, E * (star z ⬝ᵥ z).re ≤ (star z ⬝ᵥ (K *ᵥ z)).re) ∧
    (∀ z : C → ℂ, (star z ⬝ᵥ (K *ᵥ z)).re = E * (star z ⬝ᵥ z).re → K *ᵥ z = (E : ℂ) • z) ∧
    (∃ z : C → ℂ, z ≠ 0 ∧ K *ᵥ z = (E : ℂ) • z) := by
  set E := groundEnergy K
  have hE : E = Finset.univ.inf' Finset.univ_nonempty hK.eigenvalues := groundEnergy_eq hK
  have hl : ∀ x : ℝ, x ∈ spectrum ℝ K → E ≤ x := by
    intro x hx
    rw [hK.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hE]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hps : (K - (E : ℂ) • (1 : Matrix C C ℂ)).PosSemidef := by
    have h := nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr (algebraMap_le_of_le_spectrum hl hK.isSelfAdjoint))
    have halg : algebraMap ℝ (Matrix C C ℂ) E = (E : ℂ) • (1 : Matrix C C ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      simp [Complex.real_smul]
    rwa [halg] at h
  have hreal : ∀ (A : Matrix C C ℂ), A.IsHermitian → ∀ z : C → ℂ,
      (star z ⬝ᵥ (A *ᵥ z)).im = 0 := by
    intro A hA z
    have hconj : star (star z ⬝ᵥ (A *ᵥ z)) = star z ⬝ᵥ (A *ᵥ z) := by
      calc star (star z ⬝ᵥ (A *ᵥ z))
          = star (A *ᵥ z) ⬝ᵥ z := (star_dotProduct (A *ᵥ z) z).symm
        _ = (star z ᵥ* Aᴴ) ⬝ᵥ z := by rw [star_mulVec]
        _ = star z ⬝ᵥ (Aᴴ *ᵥ z) := (dotProduct_mulVec _ _ _).symm
        _ = star z ⬝ᵥ (A *ᵥ z) := by rw [hA.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hre : ∀ z : C → ℂ,
      (star z ⬝ᵥ ((K - (E : ℂ) • (1 : Matrix C C ℂ)) *ᵥ z)).re =
        (star z ⬝ᵥ (K *ᵥ z)).re - E * (star z ⬝ᵥ z).re := by
    intro z
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨hps, ?_, ?_, ?_⟩
  · intro z
    have h := hps.re_dotProduct_nonneg z
    change 0 ≤ (star z ⬝ᵥ ((K - (E : ℂ) • (1 : Matrix C C ℂ)) *ᵥ z)).re at h
    rw [hre] at h
    linarith
  · intro z hz
    have h0 : star z ⬝ᵥ ((K - (E : ℂ) • (1 : Matrix C C ℂ)) *ᵥ z) = 0 := by
      apply Complex.ext
      · rw [hre, hz, sub_self, Complex.zero_re]
      · rw [hreal _ hps.isHermitian z, Complex.zero_im]
    have hmv : (K - (E : ℂ) • (1 : Matrix C C ℂ)) *ᵥ z = 0 :=
      hps.dotProduct_mulVec_zero_iff.mp h0
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmv
    exact hmv
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hK.eigenvalues
    refine ⟨WithLp.ofLp (hK.eigenvectorBasis i), ?_, ?_⟩
    · intro h0
      exact hK.eigenvectorBasis.toBasis.ne_zero i (WithLp.ofLp_injective 2 h0)
    · have hz := mulVec_eigenvectorBasis' hK i
      rw [← hE.trans hi] at hz
      exact hz

/-! ### Sector submatrices and ground energies on `upDnSector` -/

/-- Restriction of a spin Fock operator `H` to the `(a, b)` sector basis `Conf M a × Conf M b`. -/
def sectorSubmatrix (H : FockOp (M + M)) (a b : ℕ) :
    Matrix (Conf M a × Conf M b) (Conf M a × Conf M b) ℂ :=
  fun p q => H (spinConf p.1.1 p.2.1) (spinConf q.1.1 q.2.1)

lemma sectorSubmatrix_isHermitian {H : FockOp (M + M)} (hH : H.IsHermitian) (a b : ℕ) :
    (sectorSubmatrix H a b).IsHermitian := by
  ext p q
  exact hH.apply (spinConf p.1.1 p.2.1) (spinConf q.1.1 q.2.1)

/-- An operator commuting with `N↑` and `N↓` preserves `upDnSector M a b`. -/
lemma mem_upDnSector_of_commute {H : FockOp (M + M)}
    (hu : Commute H numUp) (hd : Commute H numDn) {a b : ℕ} {Ψ : Fock (M + M)}
    (hΨ : Ψ ∈ upDnSector M a b) : toFockCLM H Ψ ∈ upDnSector M a b := by
  rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff] at hΨ ⊢
  have hΨu : toFockCLM numUp Ψ = (a : ℂ) • Ψ := hΨ.1
  have hΨd : toFockCLM numDn Ψ = (b : ℂ) • Ψ := hΨ.2
  constructor
  · have h := congrArg (fun X => toFockCLM X Ψ) hu.eq.symm
    simp only [map_mul, _root_.mul_apply_eq_comp] at h
    change toFockCLM numUp (toFockCLM H Ψ) = (a : ℂ) • toFockCLM H Ψ
    rw [h, hΨu, map_smul]
  · have h := congrArg (fun X => toFockCLM X Ψ) hd.eq.symm
    simp only [map_mul, _root_.mul_apply_eq_comp] at h
    change toFockCLM numDn (toFockCLM H Ψ) = (b : ℂ) • toFockCLM H Ψ
    rw [h, hΨd, map_smul]

/-- Restrict a vector in `upDnSector M a b` to `Conf M a × Conf M b`. -/
def toSectorVec (a b : ℕ) (Φ : Fock (M + M)) : Conf M a × Conf M b → ℂ :=
  fun p => Φ (spinConf p.1.1 p.2.1)

/-- Embed a vector on `Conf M a × Conf M b` into `upDnSector M a b`. -/
noncomputable def ofSectorVec (a b : ℕ) (v : Conf M a × Conf M b → ℂ) : Fock (M + M) :=
  WithLp.toLp 2 fun w =>
    if h : (upPart w).card = a ∧ (dnPart w).card = b then
      v (⟨upPart w, h.1⟩, ⟨dnPart w, h.2⟩)
    else 0

lemma ofSectorVec_mem (a b : ℕ) (v : Conf M a × Conf M b → ℂ) :
    ofSectorVec a b v ∈ upDnSector M a b := by
  rw [mem_upDnSector_iff]
  intro w hw
  by_contra h
  simp [ofSectorVec, h] at hw

lemma toSectorVec_ofSectorVec (a b : ℕ) (v : Conf M a × Conf M b → ℂ) :
    toSectorVec a b (ofSectorVec a b v) = v := by
  funext ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
  simp [toSectorVec, ofSectorVec, hu, hw]

lemma ofSectorVec_toSectorVec {a b : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M a b) :
    ofSectorVec a b (toSectorVec a b Φ) = Φ := by
  apply PiLp.ext
  intro w
  simp only [ofSectorVec, WithLp.ofLp_toLp, toSectorVec]
  split_ifs with h
  · rw [spinConf_parts]
  · symm
    by_contra hw
    exact h (mem_upDnSector_iff.mp hΦ w hw)

private lemma sum_fock_eq_sum_sector {a b : ℕ} {f : Finset (Fin (M + M)) → ℂ}
    (hf : ∀ w, f w ≠ 0 → (upPart w).card = a ∧ (dnPart w).card = b) :
    ∑ w : Finset (Fin (M + M)), f w =
      ∑ p : Conf M a × Conf M b, f (spinConf p.1.1 p.2.1) := by
  let emb : (Conf M a × Conf M b) ↪ Finset (Fin (M + M)) :=
    ⟨fun p => spinConf p.1.1 p.2.1, fun p q hpq => by
      obtain ⟨hu, hv⟩ := spinConf_inj.mp hpq
      exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)⟩
  rw [show ∑ p : Conf M a × Conf M b, f (spinConf p.1.1 p.2.1) =
      ∑ w ∈ Finset.univ.map emb, f w by rw [Finset.sum_map]; rfl]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
  by_contra hfw
  obtain ⟨ha, hb⟩ := hf w hfw
  apply hw
  rw [Finset.mem_map]
  exact ⟨(⟨upPart w, ha⟩, ⟨dnPart w, hb⟩), Finset.mem_univ _, spinConf_parts w⟩

lemma toSectorVec_mulVec {H : FockOp (M + M)} {a b : ℕ} {Φ : Fock (M + M)}
    (hΦ : Φ ∈ upDnSector M a b) :
    toSectorVec a b (toFockCLM H Φ) = sectorSubmatrix H a b *ᵥ toSectorVec a b Φ := by
  funext p
  change (H *ᵥ Φ.ofLp) (spinConf p.1.1 p.2.1) =
    ∑ q : Conf M a × Conf M b, H (spinConf p.1.1 p.2.1) (spinConf q.1.1 q.2.1) *
      Φ (spinConf q.1.1 q.2.1)
  rw [mulVec, dotProduct]
  exact sum_fock_eq_sum_sector (a := a) (b := b) fun w hw =>
    mem_upDnSector_iff.mp hΦ w (right_ne_zero_of_mul hw)

lemma inner_eq_sector_dot {a b : ℕ} {Φ Ψ : Fock (M + M)}
    (hΦ : Φ ∈ upDnSector M a b) :
    inner ℂ Φ Ψ = star (toSectorVec a b Φ) ⬝ᵥ toSectorVec a b Ψ := by
  rw [PiLp.inner_apply, dotProduct]
  simp only [RCLike.inner_apply, Pi.star_apply, mul_comm (Ψ _)]
  exact sum_fock_eq_sum_sector (a := a) (b := b) fun w hw =>
    mem_upDnSector_iff.mp hΦ w (fun h0 => hw (by simp [h0]))

lemma norm_sq_eq_sector_dot {a b : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M a b) :
    ‖Φ‖ ^ 2 = (star (toSectorVec a b Φ) ⬝ᵥ toSectorVec a b Φ).re := by
  rw [← inner_eq_sector_dot hΦ, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Existence of the ground energy and variational characterization on `upDnSector M a b`
for any Hermitian operator commuting with `N↑` and `N↓`, provided `a ≤ M` and `b ≤ M`. -/
theorem sectorSubmatrix_ground {H : FockOp (M + M)} (hH : H.IsHermitian)
    (hu : Commute H numUp) (hd : Commute H numDn) {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    ∃ E : ℝ, IsGroundEnergyOn H (upDnSector M a b) E ∧
      ∀ Φ ∈ upDnSector M a b,
        (inner ℂ Φ (toFockCLM H Φ)).re = E * ‖Φ‖ ^ 2 → toFockCLM H Φ = (E : ℂ) • Φ := by
  have : Nonempty (Conf M a) := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M)))
      (by simpa using ha)
    exact ⟨⟨s, hs⟩⟩
  have : Nonempty (Conf M b) := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M)))
      (by simpa using hb)
    exact ⟨⟨s, hs⟩⟩
  obtain ⟨_, hbound, heq, z, hz0, hzeig⟩ :=
    hermitian_ground_data (sectorSubmatrix_isHermitian hH a b)
  set E := groundEnergy (sectorSubmatrix H a b)
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · intro Φ hΦ
    rw [norm_sq_eq_sector_dot hΦ, inner_eq_sector_dot hΦ, toSectorVec_mulVec hΦ]
    exact hbound (toSectorVec a b Φ)
  · refine ⟨ofSectorVec a b z, ofSectorVec_mem a b z, ?_, ?_⟩
    · intro h0
      apply hz0
      rw [← toSectorVec_ofSectorVec a b z, h0]
      rfl
    · have hmem : toFockCLM H (ofSectorVec a b z) ∈ upDnSector M a b :=
        mem_upDnSector_of_commute hu hd (ofSectorVec_mem a b z)
      rw [← ofSectorVec_toSectorVec hmem, toSectorVec_mulVec (ofSectorVec_mem a b z),
        toSectorVec_ofSectorVec, hzeig]
      apply PiLp.ext; intro w
      simp only [ofSectorVec, PiLp.smul_apply, WithLp.ofLp_toLp, Pi.smul_apply]
      split_ifs <;> simp
  · intro Φ hΦ hEeq
    rw [norm_sq_eq_sector_dot hΦ, inner_eq_sector_dot hΦ, toSectorVec_mulVec hΦ] at hEeq
    have hv := heq (toSectorVec a b Φ) hEeq
    have hmem : toFockCLM H Φ ∈ upDnSector M a b := mem_upDnSector_of_commute hu hd hΦ
    rw [← ofSectorVec_toSectorVec hmem, toSectorVec_mulVec hΦ, hv]
    conv_rhs => rw [← ofSectorVec_toSectorVec hΦ]
    apply PiLp.ext; intro w
    simp only [ofSectorVec, PiLp.smul_apply, WithLp.ofLp_toLp, Pi.smul_apply]
    split_ifs <;> simp

/-! ### The `n`-particle hopping matrix `hopMatC` and occupation projectors `occMat` -/

/-- The `n`-particle matrix of the one-body hopping operator `Σ t_xy c†_x c_y`. -/
noncomputable def hopMatC (t : Matrix (Fin M) (Fin M) ℝ) (n : ℕ) :
    Matrix (Conf M n) (Conf M n) ℂ :=
  fun α β => oneBody (t.map ((↑) : ℝ → ℂ)) α.1 β.1

/-- The site-occupation projector `L_x = diag(occF x)` on `Conf M n`. -/
def occMat (n : ℕ) (x : Fin M) : Matrix (Conf M n) (Conf M n) ℂ :=
  diagonal fun α => (occF x α : ℂ)

lemma occMat_isHermitian (n : ℕ) (x : Fin M) : (occMat n x).IsHermitian := by
  ext α β
  simp only [occMat, conjTranspose_apply, diagonal_apply]
  by_cases h : β = α
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma star_hop_entry (i j : Fin M) (s s' : Finset (Fin M)) :
    star ((cre i * ann j) s s') = (cre i * ann j) s s' := by
  simp only [Matrix.mul_apply, cre, ann_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp [star_jwSign, mul_comm]

private lemma oneBody_real_conj (t : Matrix (Fin M) (Fin M) ℝ) (s s' : Finset (Fin M)) :
    star (oneBody (t.map ((↑) : ℝ → ℂ)) s s') = oneBody (t.map ((↑) : ℝ → ℂ)) s s' := by
  simp only [oneBody, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    star_sum, star_mul', star_hop_entry, Complex.star_def, Complex.conj_ofReal]

private lemma oneBody_isHermitian_of_symm {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) :
    (oneBody (t.map ((↑) : ℝ → ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, oneBody]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, ann,
    conjTranspose_conjTranspose, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht.apply i j]

lemma hopMatC_isHermitian {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (n : ℕ) :
    (hopMatC t n).IsHermitian := by
  ext α β
  exact (oneBody_isHermitian_of_symm ht).apply α.1 β.1

lemma hopMatC_isSymm {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (n : ℕ) :
    (hopMatC t n).IsSymm := by
  ext α β
  have h1 : star (hopMatC t n β α) = hopMatC t n α β := (hopMatC_isHermitian ht n).apply α β
  have h2 : star (hopMatC t n β α) = hopMatC t n β α := oneBody_real_conj t β.1 α.1
  exact h2.symm.trans h1

/-- On a nontrivial nearest-neighbour swap `β = swap x y • α`, `hopMatC t n β α` is `± t_xy`, hence
nonzero whenever `t x y ≠ 0`. -/
lemma hopMatC_swap_ne_zero {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) {n : ℕ}
    {x y : Fin M} (htxy : t x y ≠ 0) (α β : Conf M n)
    (hswap : β.1 = Equiv.swap x y • α.1) (hne : β ≠ α) :
    hopMatC t n β α ≠ 0 := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [Equiv.swap_self, show Equiv.refl (Fin M) = (1 : Equiv.Perm (Fin M)) from rfl,
      one_smul] at hswap
    exact hne (Subtype.ext hswap)
  have hmem_iff : ∀ k : Fin M, k ∈ β.1 ↔ Equiv.swap x y k ∈ α.1 := by
    intro k
    rw [hswap]
    simpa [Equiv.swap_inv, Equiv.Perm.smul_def] using
      (mem_inv_smul_finset_iff (a := Equiv.swap x y) (b := k) (s := α.1))
  have hdiff : ¬ (x ∈ α.1 ↔ y ∈ α.1) := by
    intro he
    apply hne
    apply Subtype.ext
    ext k
    rw [hmem_iff]
    by_cases hkx : k = x
    · simpa [hkx] using he.symm
    by_cases hky : k = y
    · simpa [hky] using he
    rw [Equiv.swap_apply_of_ne_of_ne hkx hky]
  suffices key : ∀ a b : Fin M, a ≠ b → t b a ≠ 0 → a ∈ α.1 → b ∉ α.1 →
      β.1 = insert b (α.1.erase a) → hopMatC t n β α ≠ 0 by
    by_cases hx : x ∈ α.1
    · have hy : y ∉ α.1 := fun h => hdiff (iff_of_true hx h)
      refine key x y hxy (by rwa [ht.apply x y]) hx hy ?_
      ext k
      rw [hmem_iff, mem_insert, mem_erase]
      by_cases hkx : k = x
      · subst hkx; simp [hy, hxy]
      by_cases hky : k = y
      · subst hky; simp [hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hkx hky, hkx, hky]
    · have hy : y ∈ α.1 := by by_contra h; exact hdiff (iff_of_false hx h)
      refine key y x hxy.symm htxy hy hx ?_
      ext k
      rw [hmem_iff, mem_insert, mem_erase]
      by_cases hkx : k = x
      · subst hkx; simp [hy]
      by_cases hky : k = y
      · subst hky; simp [hx, hxy.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hkx hky, hkx, hky]
  intro a b hab htba ha hb hβ
  have hba : (cre b * ann a) β.1 α.1 = jwSign b (α.1.erase a) * jwSign a (α.1.erase a) := by
    simp only [Matrix.mul_apply, cre, ann_apply]
    rw [Finset.sum_eq_single (α.1.erase a)]
    · have hb' : b ∉ α.1.erase a := fun h => hb (mem_of_mem_erase h)
      have ha' : a ∉ α.1.erase a := notMem_erase a α.1
      rw [ite_eq_left ⟨hb', hβ⟩, ite_eq_left ⟨ha', (insert_erase ha).symm⟩]
    · intro u _ hu
      split_ifs with h1 h2
      · exfalso; apply hu
        rw [h2.2, erase_insert h2.1]
      all_goals simp
    · simp
  have hother : ∀ i j : Fin M, (i, j) ≠ (b, a) → (cre i * ann j) β.1 α.1 = 0 := by
    intro i j hij
    simp only [Matrix.mul_apply, cre, ann_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso
      have hneij : i ≠ j := by
        rintro rfl
        exact hne (Subtype.ext (h1.2.trans h2.2.symm))
      have hiβ : i ∈ β.1 := h1.2 ▸ mem_insert_self i u
      have hiα : i ∉ α.1 := by
        rw [h2.2, mem_insert]
        push Not
        exact ⟨hneij, h1.1⟩
      have hjα : j ∈ α.1 := h2.2 ▸ mem_insert_self j u
      have hjβ : j ∉ β.1 := by
        rw [h1.2, mem_insert]
        push Not
        exact ⟨hneij.symm, h2.1⟩
      have hi_eq : i = b := by
        rw [hβ, mem_insert, mem_erase] at hiβ
        rcases hiβ with rfl | ⟨_, hia⟩
        · rfl
        · exact absurd hia hiα
      have hj_eq : j = a := by
        by_contra hja
        exact hjβ (hβ ▸ mem_insert_of_mem (mem_erase.mpr ⟨hja, hjα⟩))
      exact hij (Prod.ext hi_eq hj_eq)
    all_goals simp
  have heval : hopMatC t n β α =
      (t b a : ℂ) * (jwSign b (α.1.erase a) * jwSign a (α.1.erase a)) := by
    simp only [hopMatC, oneBody, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · rw [hba]
      · intro j _ hja; rw [hother b j (fun h => hja (congrArg Prod.snd h)), mul_zero]
      · simp
    · intro i _ hib
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hother i j (fun h => hib (congrArg Prod.fst h)), mul_zero]
    · simp
  rw [heval]
  have hjw_ne : ∀ (i : Fin M) (s : Finset (Fin M)), jwSign i s ≠ 0 := fun i s h => by
    have := jwSign_mul_self i s
    rw [h, zero_mul] at this
    exact zero_ne_one this
  exact mul_ne_zero (by exact_mod_cast htba) (mul_ne_zero (hjw_ne _ _) (hjw_ne _ _))

/-! ### The matrix-space operator `liebOp` on `upDnSector M n n` -/

/-- Inverse of `coeffMat n`: embeds a `Conf M n × Conf M n` matrix into `upDnSector M n n`. -/
noncomputable def fromCoeffMat (n : ℕ) (W : Matrix (Conf M n) (Conf M n) ℂ) : Fock (M + M) :=
  WithLp.toLp 2 fun w =>
    if h : (upPart w).card = n ∧ (dnPart w).card = n then
      W ⟨upPart w, h.1⟩ ⟨dnPart w, h.2⟩
    else 0

/-- Matrix-space action of `hubbardHam t U` on `upDnSector M n n`:
`W ↦ K W + W K + Σ_x U_x L_x W L_x`. -/
noncomputable def liebOp (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) (n : ℕ)
    (W : Matrix (Conf M n) (Conf M n) ℂ) : Matrix (Conf M n) (Conf M n) ℂ :=
  hopMatC t n * W + W * hopMatC t n +
    ∑ x, (U x : ℂ) • (occMat n x * W * occMat n x)

lemma fromCoeffMat_mem (n : ℕ) (W : Matrix (Conf M n) (Conf M n) ℂ) :
    fromCoeffMat n W ∈ upDnSector M n n := by
  rw [mem_upDnSector_iff]
  intro w hw
  by_contra h
  simp [fromCoeffMat, h] at hw

lemma coeffMat_fromCoeffMat (n : ℕ) (W : Matrix (Conf M n) (Conf M n) ℂ) :
    coeffMat n (fromCoeffMat n W) = W := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [coeffMat, fromCoeffMat, hu, hv]

lemma fromCoeffMat_coeffMat {n : ℕ} {Ψ : Fock (M + M)} (hΨ : Ψ ∈ upDnSector M n n) :
    fromCoeffMat n (coeffMat n Ψ) = Ψ := by
  apply PiLp.ext
  intro w
  simp only [fromCoeffMat, WithLp.ofLp_toLp, coeffMat]
  split_ifs with h
  · rw [spinConf_parts]
  · symm
    by_contra hw
    exact h (mem_upDnSector_iff.mp hΨ w hw)

lemma coeffMat_smul (n : ℕ) (c : ℂ) (Ψ : Fock (M + M)) :
    coeffMat n (c • Ψ) = c • coeffMat n Ψ := rfl

lemma fromCoeffMat_smul (n : ℕ) (c : ℂ) (W : Matrix (Conf M n) (Conf M n) ℂ) :
    fromCoeffMat n (c • W) = c • fromCoeffMat n W := by
  apply PiLp.ext; intro w
  simp only [fromCoeffMat, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.smul_apply]
  split_ifs <;> simp

lemma liebOp_add (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) (n : ℕ)
    (W₁ W₂ : Matrix (Conf M n) (Conf M n) ℂ) :
    liebOp t U n (W₁ + W₂) = liebOp t U n W₁ + liebOp t U n W₂ := by
  simp only [liebOp, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  abel

lemma liebOp_sub (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) (n : ℕ)
    (W₁ W₂ : Matrix (Conf M n) (Conf M n) ℂ) :
    liebOp t U n (W₁ - W₂) = liebOp t U n W₁ - liebOp t U n W₂ := by
  simp only [liebOp, mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]
  abel

lemma liebOp_smul (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) (n : ℕ)
    (c : ℂ) (W : Matrix (Conf M n) (Conf M n) ℂ) :
    liebOp t U n (c • W) = c • liebOp t U n W := by
  simp only [liebOp, Matrix.mul_smul, Matrix.smul_mul, smul_comm (U _ : ℂ) c, Finset.smul_sum,
    smul_add]

lemma liebOp_conjTranspose {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (U : Fin M → ℝ)
    (n : ℕ) (W : Matrix (Conf M n) (Conf M n) ℂ) :
    liebOp t U n Wᴴ = (liebOp t U n W)ᴴ := by
  simp only [liebOp, conjTranspose_add, conjTranspose_mul, conjTranspose_sum, conjTranspose_smul,
    (hopMatC_isHermitian ht n).eq, (occMat_isHermitian n _).eq, Complex.star_def,
    Complex.conj_ofReal, mul_assoc]
  abel

/-- On `upDnSector M n n`, the Fock inner product is `Tr(Φ† Ψ)`. -/
lemma inner_eq_trace_coeffMat {n : ℕ} {Φ Ψ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M n n) :
    inner ℂ Φ Ψ = ((coeffMat n Φ)ᴴ * coeffMat n Ψ).trace := by
  rw [inner_eq_sector_dot hΦ, dotProduct, Fintype.sum_prod_type, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, toSectorVec, coeffMat,
    Pi.star_apply]
  rw [Finset.sum_comm]

lemma norm_sq_eq_trace_coeffMat {n : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M n n) :
    ‖Φ‖ ^ 2 = ((coeffMat n Φ)ᴴ * coeffMat n Φ).trace.re := by
  rw [← inner_eq_trace_coeffMat hΦ, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma spinOneBody_apply_spinConf (h : Matrix (Fin M) (Fin M) ℂ)
    (u v u' v' : Finset (Fin M)) :
    spinOneBody h h (spinConf u v) (spinConf u' v') =
      oneBody h u u' * (if v = v' then 1 else 0) +
        (if u = u' then 1 else 0) * oneBody h v v' := by
  have hm := congrFun (spinOneBody_mulVec_tens h h (Pi.single u' 1) (Pi.single v' 1))
    (spinConf u v)
  rw [tens_single] at hm
  simp only [Matrix.mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_one, Pi.add_apply, tens_spinConf, Pi.single_apply] at hm
  exact hm

/-- **Sector form**: `coeffMat n (hubbardHam t U Ψ) = liebOp t U n (coeffMat n Ψ)` for symmetric
`t` and every `Ψ : Fock (M + M)`. -/
theorem coeffMat_hubbardHam {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (U : Fin M → ℝ)
    (n : ℕ) (Ψ : Fock (M + M)) :
    coeffMat n (toFockCLM (hubbardHam t U) Ψ) = liebOp t U n (coeffMat n Ψ) := by
  ext α β
  change ((hubbardHam t U) *ᵥ Ψ.ofLp) (spinConf α.1 β.1) = _
  rw [hubbardHam, Matrix.add_mulVec, Pi.add_apply, liebOp, Matrix.add_apply, Matrix.add_apply]
  set h : Matrix (Fin M) (Fin M) ℂ := t.map ((↑) : ℝ → ℂ)
  congr 1
  · rw [mulVec, dotProduct]
    let e : (Finset (Fin M) × Finset (Fin M)) ≃ Finset (Fin (M + M)) :=
      ⟨fun p => spinConf p.1 p.2, fun w => (upPart w, dnPart w),
        fun p => by simp, spinConf_parts⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ u' v' : Finset (Fin M),
        spinOneBody h h (spinConf α.1 β.1) (spinConf u' v') * Ψ (spinConf u' v') =
          oneBody h α.1 u' * (if β.1 = v' then (1 : ℂ) else 0) * Ψ (spinConf u' v') +
          (if α.1 = u' then (1 : ℂ) else 0) * oneBody h β.1 v' * Ψ (spinConf u' v') := by
      intro u' v'; rw [spinOneBody_apply_spinConf, add_mul]
    simp only [e, Equiv.coe_fn_mk]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ u' : Finset (Fin M),
          (∑ v' : Finset (Fin M),
            oneBody h α.1 u' * (if β.1 = v' then (1 : ℂ) else 0) * Ψ (spinConf u' v')) =
          oneBody h α.1 u' * Ψ (spinConf u' β.1) := by
        intro u'
        rw [Finset.sum_eq_single β.1]
        · simp only [ite_true, mul_one]
        · intro v' _ hv'; simp only [Ne.symm hv', ite_false, mul_zero, zero_mul]
        · intro hnot; exact absurd (mem_univ β.1) hnot
      simp_rw [h1]
      have hsupp : ∀ u' : Finset (Fin M),
          oneBody h α.1 u' * Ψ (spinConf u' β.1) ≠ 0 → u'.card = n := by
        intro u' hu'
        by_contra hne
        exact hu' (by rw [oneBody_apply_eq_zero_of_card_ne h (by rw [α.2]; exact Ne.symm hne),
          zero_mul])
      let emb : Conf M n ↪ Finset (Fin M) := ⟨Subtype.val, Subtype.val_injective⟩
      have hsum : ∑ u' : Finset (Fin M), oneBody h α.1 u' * Ψ (spinConf u' β.1) =
          ∑ α' : Conf M n, oneBody h α.1 α'.1 * Ψ (spinConf α'.1 β.1) := by
        rw [show ∑ α' : Conf M n, oneBody h α.1 α'.1 * Ψ (spinConf α'.1 β.1) =
            ∑ u' ∈ Finset.univ.map emb, oneBody h α.1 u' * Ψ (spinConf u' β.1) by
          rw [Finset.sum_map]; rfl]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u' _ hu' => ?_
        by_contra h0
        apply hu'
        rw [Finset.mem_map]
        exact ⟨⟨u', hsupp u' h0⟩, Finset.mem_univ _, rfl⟩
      rw [hsum, Matrix.mul_apply]
      rfl
    · rw [Finset.sum_comm]
      have h2 : ∀ v' : Finset (Fin M),
          (∑ u' : Finset (Fin M),
            (if α.1 = u' then (1 : ℂ) else 0) * oneBody h β.1 v' * Ψ (spinConf u' v')) =
          oneBody h β.1 v' * Ψ (spinConf α.1 v') := by
        intro v'
        rw [Finset.sum_eq_single α.1]
        · simp only [ite_true, one_mul]
        · intro u' _ hu'; simp only [Ne.symm hu', ite_false, zero_mul]
        · intro hnot; exact absurd (mem_univ α.1) hnot
      simp_rw [h2]
      have hsupp : ∀ v' : Finset (Fin M),
          oneBody h β.1 v' * Ψ (spinConf α.1 v') ≠ 0 → v'.card = n := by
        intro v' hv'
        by_contra hne
        exact hv' (by rw [oneBody_apply_eq_zero_of_card_ne h (by rw [β.2]; exact Ne.symm hne),
          zero_mul])
      let emb : Conf M n ↪ Finset (Fin M) := ⟨Subtype.val, Subtype.val_injective⟩
      have hsum : ∑ v' : Finset (Fin M), oneBody h β.1 v' * Ψ (spinConf α.1 v') =
          ∑ β' : Conf M n, oneBody h β.1 β'.1 * Ψ (spinConf α.1 β'.1) := by
        rw [show ∑ β' : Conf M n, oneBody h β.1 β'.1 * Ψ (spinConf α.1 β'.1) =
            ∑ v' ∈ Finset.univ.map emb, oneBody h β.1 v' * Ψ (spinConf α.1 v') by
          rw [Finset.sum_map]; rfl]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v' _ hv' => ?_
        by_contra h0
        apply hv'
        rw [Finset.mem_map]
        exact ⟨⟨v', hsupp v' h0⟩, Finset.mem_univ _, rfl⟩
      rw [hsum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun β' _ => ?_
      have hsymm : hopMatC t n β' β = hopMatC t n β β' := (hopMatC_isSymm ht n).apply β β'
      rw [hsymm]
      change hopMatC t n β β' * coeffMat n Ψ α β' = coeffMat n Ψ α β' * hopMatC t n β β'
      ring
  · rw [Matrix.sum_mulVec, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec, num_mulVec, num_mulVec,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [upM_mem_spinConf, dnM_mem_spinConf, occMat, Matrix.mul_diagonal,
      Matrix.diagonal_mul, occF, coeffMat]
    split_ifs <;> simp

end QM.ManyBody
