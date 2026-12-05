/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.InnerProductSpace.GramIsometry
import ForMathlib.Analysis.Matrix.HermitianCFC
import QM.Green.Representability

/-!
# Realizing prescribed spectral coordinates by particle-number sectors

## Main results

* `exists_sectorFrame_of_gram` realizes joint Gram data by independent sector bases.
* `SectorFrame.hamiltonian_spec` assigns arbitrary real energies to the rows of the frame.
-/

namespace QM.Green

open Complex Matrix QM.ManyBody

variable {M : ℕ}

/-- Determinant indices in the sector of particle number `q`. -/
abbrev SectorIndex (M q : ℕ) := {s : Finset (Fin M) // s.card = q}

/-- Restriction to one particle-number sector, in determinant coordinates. -/
noncomputable def sectorRestrict (q : ℕ) (v : Fock M) : EuclideanSpace ℂ (SectorIndex M q) :=
  WithLp.toLp 2 fun a => v a.val

/-- A choice of orthonormal coordinates in every particle-number sector. -/
abbrev SectorFrame (M : ℕ) :=
  ∀ q, OrthonormalBasis (SectorIndex M q) ℂ (EuclideanSpace ℂ (SectorIndex M q))

namespace SectorFrame

/-- A row of a sector basis, extended by zero to Fock space. -/
noncomputable def row (B : SectorFrame M) (s : Finset (Fin M)) : Fock M :=
  sectorVec (fun t => t.card = s.card) (B s.card ⟨s, rfl⟩)

private theorem inner_lift {q : ℕ} (u : EuclideanSpace ℂ (SectorIndex M q)) (v : Fock M) :
    inner ℂ (sectorVec (fun t => t.card = q) u) v = inner ℂ u (sectorRestrict q v) := by
  rw [inner_sectorVec, PiLp.inner_apply]
  simp [sectorRestrict, mul_comm]

private theorem inner_rows (B : SectorFrame M) {q r : ℕ} (a : SectorIndex M q)
    (b : SectorIndex M r) :
    inner ℂ (sectorVec (fun t => t.card = q) (B q a))
      (sectorVec (fun t => t.card = r) (B r b)) = if a.val = b.val then 1 else 0 := by
  by_cases h : q = r
  · subst r
    rw [inner_lift]
    have eq : sectorRestrict q (sectorVec (fun t => t.card = q) (B q b)) = B q b := by
      ext c
      simp [sectorRestrict, sectorVec_apply, c.property]
    rw [eq, (orthonormal_iff_ite.mp (B q).orthonormal) a b]
    simp [Subtype.ext_iff]
  · have ne : a.val ≠ b.val := fun e =>
      h (a.property.symm.trans ((congrArg Finset.card e).trans b.property))
    simp [inner_sectorVec, sectorVec_apply, ne, fun c : SectorIndex M q => c.property.trans_ne h]

/-- The assembled basis of Fock space. -/
noncomputable def basis (B : SectorFrame M) :
    OrthonormalBasis (Finset (Fin M)) ℂ (Fock M) := by
  have hon : Orthonormal ℂ B.row := orthonormal_iff_ite.mpr fun s t =>
    inner_rows B (⟨s, rfl⟩ : SectorIndex M s.card) (⟨t, rfl⟩ : SectorIndex M t.card)
  exact OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    simp [Fock])).ge

@[simp] theorem basis_apply (B : SectorFrame M) (s : Finset (Fin M)) : B.basis s = B.row s := by
  simp [basis]

theorem repr_local (B : SectorFrame M) (v : Fock M) (q : ℕ) :
    sectorRestrict q (B.basis.repr v) = (B q).repr (sectorRestrict q v) := by
  ext ⟨s, hs⟩
  subst q
  change B.basis.repr v s = _
  rw [OrthonormalBasis.repr_apply_apply, basis_apply, row, inner_lift,
    OrthonormalBasis.repr_apply_apply]

/-- The spectral synthesis of a Hamiltonian from a frame and its row energies. -/
noncomputable def hamiltonian (B : SectorFrame M) (ε : Finset (Fin M) → ℝ) : FockOp M :=
  ∑ s, (ε s : ℂ) • vecMulVec (B.row s).ofLp (star (B.row s).ofLp)

theorem hamiltonian_spec (B : SectorFrame M) (ε : Finset (Fin M) → ℝ) :
    (B.hamiltonian ε).IsHermitian ∧ IsNumConserving (B.hamiltonian ε) ∧
    ∀ s, toFockCLM (B.hamiltonian ε) (B.basis s) = (ε s : ℂ) • B.basis s := by
  classical
  refine ⟨?_, isNumConserving_of_apply fun s t hst => ?_, fun s => ?_⟩
  · simp [IsHermitian, hamiltonian, conjTranspose_sum, conjTranspose_smul]
  · rw [hamiltonian, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : s.card = a.card
    · have ht : t.card ≠ a.card := fun e => hst (h.trans e.symm)
      simp [Matrix.smul_apply, row, vecMulVec_apply, sectorVec_apply, ht]
    · simp [Matrix.smul_apply, row, vecMulVec_apply, sectorVec_apply, h]
  · apply WithLp.ofLp_injective
    change (B.hamiltonian ε) *ᵥ (B.basis s).ofLp = _
    rw [hamiltonian, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.IsHermitian.vecMulVec_star_mulVec,
      ← basis_apply, orthonormal_iff_ite.mp B.basis.orthonormal]
    simp [ite_smul]

end SectorFrame

/-- Every number-conserving Hermitian Hamiltonian has a frame with one energy per row. -/
theorem exists_sectorFrame_eigen {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    ∃ (B : SectorFrame M) (ε : Finset (Fin M) → ℝ), ∀ s,
      toFockCLM H (B.basis s) = (ε s : ℂ) • B.basis s := by
  let B : SectorFrame M := fun q =>
    (hH.submatrix (Subtype.val : SectorIndex M q → _)).eigenvectorBasis
  let ε (s : Finset (Fin M)) := sectorEnergy hH (fun t => t.card = s.card) ⟨s, rfl⟩
  refine ⟨B, ε, fun s => ?_⟩
  simp only [SectorFrame.basis_apply]
  have eig := toFockCLM_sectorBasis (M := M) (H := H) (P := fun t => t.card = s.card)
    hH (blk_card hc s.card) (⟨s, rfl⟩ : SectorIndex M s.card)
  change toFockCLM H (B.row s) = (ε s : ℂ) • B.row s
  simpa only [SectorFrame.row, B, ε, sectorBasis] using eig

/-- One basis simultaneously realizes every column when the Gram matrices agree in each sector. -/
theorem exists_sectorFrame_of_gram {ι : Type*} [Finite ι] (x y : ι → Fock M)
    (h : ∀ q, gram ℂ (fun i => sectorRestrict q (x i)) = gram ℂ (fun i => sectorRestrict q (y i))) :
    ∃ B : SectorFrame M, ∀ i, B.basis.repr (x i) = y i := by
  choose U hu using fun q => exists_linearIsometryEquiv_of_gram_eq _ _ (h q)
  let B : SectorFrame M := fun q => OrthonormalBasis.ofRepr (U q)
  refine ⟨B, fun i => ?_⟩
  ext s
  have eq := (B.repr_local (x i) s.card).trans (hu s.card i)
  exact congrArg (fun v : EuclideanSpace ℂ (SectorIndex M s.card) => v ⟨s, rfl⟩) eq

end QM.Green
