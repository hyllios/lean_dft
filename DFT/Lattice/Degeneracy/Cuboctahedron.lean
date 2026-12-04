/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Degeneracy.CuboctahedronOrbitals
import DFT.Scope.Degeneracy

/-!
# Two spinless fermions on the cuboctahedron

In the orthonormal Slater basis indexed by increasing pairs of energy modes, the
free Hamiltonian is diagonal and a site potential acts on both occupied orbitals.
The three lowest determinants share orbital zero. Their compressed site occupations
are a constant diagonal plus the outer products of the vertex coordinates.

## Main results

* `uniform_exclusion`: the uniform density and a neighbourhood in the degeneracy
  region admit ensemble ground states and no pure ground state at any potential.
-/

namespace DFT.Lattice.Degeneracy.Cuboctahedron

open Matrix Set DFT.Scope
open scoped ComplexOrder
noncomputable section

/-- Two distinct orbitals in increasing order, with the usual determinant orientation. -/
abbrev Pair := {p : Fin 12 × Fin 12 // p.1 < p.2}

private def low (a : Fin 3) : Pair := ⟨(0, excited a), by change 0 < a.val + 1; omega⟩
instance : Nonempty Pair := ⟨low 0⟩

private def energy (p : Pair) : ℕ := level p.val.1 + level p.val.2

private lemma spectrum : ∀ p : Pair, 2 ≤ energy p ∧ (energy p = 2 ↔ ∃ a, p = low a) := by
  decide +kernel

private lemma low_inj : Function.Injective low := by
  intro a b h
  have h' := congrArg (fun p : Pair => p.val.2.val) h
  apply Fin.ext
  change a.val + 1 = b.val + 1 at h'
  omega

private def term (i a b x y : Fin 12) : ℝ :=
  if a = b then orbital i x * orbital i y else 0

/-- Slater matrix element of the occupation of site i, with both exchange terms. -/
private def site (i : Fin 12) (p q : Pair) : ℝ :=
  term i p.val.1 q.val.1 p.val.2 q.val.2 + term i p.val.2 q.val.2 p.val.1 q.val.1 -
    (term i p.val.1 q.val.2 p.val.2 q.val.1 + term i p.val.2 q.val.1 p.val.1 q.val.2)

private lemma site_symm (i : Fin 12) (p q : Pair) : site i p q = site i q p := by
  have swap (a b x y : Fin 12) : term i a b x y = term i b a y x := by
    by_cases h : a = b
    · subst b; simp [term, mul_comm]
    · simp [term, h, Ne.symm h]
  unfold site
  rw [swap p.val.1 q.val.1, swap p.val.2 q.val.2, swap p.val.1 q.val.2, swap p.val.2 q.val.1]
  ring

/-- The noninteracting two-particle graph Laplacian with arbitrary on-site potentials. -/
def system : Scope ℂ Pair (Fin 12) where
  H0 := diagonal fun p => (energy p : ℂ)
  isHermitian_H0 := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  B i := of fun p q => (site i p q : ℂ)
  isHermitian_B i := by ext p q; simp [conjTranspose_apply, site_symm i q p]

/-- Annihilating at site i in an oriented two-orbital determinant leaves one orbital. -/
def annihilation (i : Fin 12) : Matrix (Fin 12) Pair ℂ := of fun k p =>
  (if p.val.2 = k then (orbital i p.val.1 : ℂ) else 0) -
  (if p.val.1 = k then (orbital i p.val.2 : ℂ) else 0)

/-- The site observable used in the scope is the number operator on the two-particle sector. -/
theorem site_number (i : Fin 12) : system.B i = (annihilation i)ᴴ * annihilation i := by
  ext p q
  rw [Matrix.mul_apply]
  have pair (a b : Fin 12) (s t : ℂ) :
      (∑ k : Fin 12, (if a = k then s else 0) * (if b = k then t else 0)) =
        if a = b then s * t else 0 := by
    simp [ite_mul, mul_ite]
  have conjEntry (a k : Fin 12) (r : ℝ) :
      star (if a = k then (r : ℂ) else 0) = if a = k then (r : ℂ) else 0 := by
    by_cases h : a = k <;> simp [h]
  change ((site i p q : ℝ) : ℂ) = _
  simp only [annihilation, conjTranspose_apply, of_apply, star_sub, conjEntry,
    sub_mul, mul_sub, Finset.sum_sub_distrib, pair]
  have castTerm (a b x y : Fin 12) : (term i a b x y : ℂ) =
      if a = b then (orbital i x : ℂ) * (orbital i y : ℂ) else 0 := by
    by_cases h : a = b <;> simp [term, h]
  simp only [site, Complex.ofReal_sub, Complex.ofReal_add, castTerm]
  ring

private lemma ham_zero : system.ham 0 = diagonal fun p => (energy p : ℂ) := by
  simp [Scope.ham, system]

private lemma ground_energy : system.E 0 = 2 := by
  let k := low 0
  let ψ : Pair → ℂ := Pi.single k 1
  have hk : energy k = 2 := (spectrum k).2.mpr ⟨0, rfl⟩
  have lower : (system.ham 0 - ((2 : ℝ) : ℂ) • 1).PosSemidef := by
    rw [ham_zero, show (diagonal (fun p => (energy p : ℂ)) - ((2 : ℝ) : ℂ) • 1) =
        diagonal (fun p => ((energy p : ℝ) - 2 : ℝ) : Pair → ℂ) from ?_]
    · apply PosSemidef.diagonal
      intro p
      apply Complex.zero_le_real.mpr
      exact sub_nonneg.mpr (by exact_mod_cast (spectrum p).1)
    · ext p q
      by_cases h : p = q <;> simp [h]
  have hev : system.ham 0 *ᵥ ψ = ((2 : ℝ) : ℂ) • ψ := by
    funext p
    rw [ham_zero, mulVec_diagonal]
    by_cases h : p = k <;> simp [ψ, h, hk]
  exact (system.isEnsGS_of_matrix_certificate lower (pure_mem_densMats (single_mem_unitVecs k))
    (by rw [mul_vecMulVec, hev, smul_vecMulVec]; rfl)).1

private def U : Matrix Pair (Fin 3) ℂ := of fun p a => if low a = p then 1 else 0

private lemma compress (B : Matrix Pair Pair ℂ) (a b : Fin 3) :
    (Uᴴ * B * U) a b = B (low a) (low b) := by
  simp [U, Matrix.mul_apply, conjTranspose_apply, mul_ite, ite_mul]

private lemma orth : Uᴴ * U = 1 := by
  ext a b
  simpa [Matrix.one_apply, low_inj.eq_iff] using compress (1 : Matrix Pair Pair ℂ) a b

private lemma ground_columns : system.ham 0 * U = (system.E 0 : ℂ) • U := by
  ext p a
  rw [ham_zero, diagonal_mul, ground_energy]
  by_cases h : low a = p
  · subst p
    simp [U, (spectrum (low a)).2.mpr ⟨a, rfl⟩]
  · simp [U, h]

private lemma ground_span (ψ : Pair → ℂ) (hg : system.IsGS 0 ψ) : ∃ c, U *ᵥ c = ψ := by
  refine ⟨fun a => ψ (low a), ?_⟩
  funext p
  by_cases h : ∃ a, p = low a
  · obtain ⟨a, rfl⟩ := h
    simp [U, mulVec, dotProduct, ite_mul, low_inj.eq_iff]
  · have hn (a) : low a ≠ p := fun he => h ⟨a, he.symm⟩
    simp [U, mulVec, dotProduct, hn]
    have he := congrFun hg.mulVec_eq p
    rw [ham_zero, mulVec_diagonal, ground_energy] at he
    change (energy p : ℂ) * ψ p = (2 : ℂ) * ψ p at he
    by_contra hp
    have hc := mul_right_cancel₀ (Ne.symm hp) he
    exact h ((spectrum p).2.mp (by exact_mod_cast hc))

private def T (i : Fin 12) : Matrix (Fin 3) (Fin 3) ℝ := of fun a b =>
  (if a = b then 1 / 12 else 0) + (vertex i a : ℝ) * (vertex i b : ℝ) / 8

private lemma compressed_site (i : Fin 12) : Uᴴ * system.B i * U = (T i).map Complex.ofReal := by
  ext a b
  rw [compress]
  change ((site i (low a) (low b) : ℝ) : ℂ) = ((T i a b : ℝ) : ℂ)
  congr 1
  have hn (a : Fin 3) : excited a ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [excited] at this
  have hi : Function.Injective excited := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simpa [excited] using this)
  simp only [site, term, low, hn, Ne.symm (hn _), ite_false, ite_true, hi.eq_iff, add_zero,
    sub_zero, (orbital_low i a).1, (orbital_low i a).2, (orbital_low i b).2,
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 8),
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 12), T, of_apply, one_mul]
  ring

private lemma separates : InjOn (fun A : Matrix (Fin 3) (Fin 3) ℝ => fun i => trv (T i) A)
    {A | A.IsSymm} := by
  intro A hA B hB he
  have obs (i : Fin 12) := congrFun he i
  have e0 := obs 0
  have e1 := obs 1
  have e4 := obs 4
  have e5 := obs 5
  have e8 := obs 8
  have e9 := obs 9
  change A.IsSymm at hA
  change B.IsSymm at hB
  simp [trv, trace, diag, Matrix.mul_apply, Fin.sum_univ_three, T, vertex,
    hA.apply 0 1, hA.apply 0 2, hA.apply 1 2, hB.apply 0 1, hB.apply 0 2, hB.apply 1 2]
    at e0 e1 e4 e5 e8 e9
  ext a b
  have cases3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases3 a with rfl | rfl | rfl <;> rcases cases3 b with rfl | rfl | rfl <;>
    linarith only [e0, e1, e4, e5, e8, e9, hA.apply 0 1, hA.apply 0 2, hA.apply 1 2,
      hB.apply 0 1, hB.apply 0 2, hB.apply 1 2]

private lemma central (i : Fin 12) : system.dens ((3 : ℂ)⁻¹ • (U * Uᴴ)) i = 1 / 6 := by
  change trv (system.B i) _ = _
  unfold trv
  rw [Matrix.smul_mul, trace_smul, Matrix.mul_assoc,
    trace_mul_comm U (Uᴴ * system.B i), compressed_site i]
  fin_cases i <;> norm_num [trace, diag, Fin.sum_univ_three, T, vertex, Complex.mul_re,
    Complex.inv_re, Complex.normSq_apply, RCLike.re_to_complex]

/-- Two electrons on the twelve-site graph have ensemble-only uniform density one sixth,
with exclusion throughout a neighbourhood within the zero-potential degeneracy region. -/
theorem uniform_exclusion :
    let ρ : Fin 12 → ℝ := fun _ => 1 / 6
    system.IsEnsVRep ρ ∧ ¬ system.IsPureVRep ρ ∧
      ∃ ε > 0, ∀ σ ∈ system.dens '' {Γ | system.IsEnsGS 0 Γ},
        ‖σ - ρ‖ < ε → ¬ system.IsPureVRep σ := by
  have h := system.centralDensity_not_isPureVRep_of_real (by decide : 3 ≤ 3) U orth
    ground_columns ground_span T compressed_site separates
  simpa only [Fintype.card_fin, show ((3 : ℕ) : ℂ) = 3 by norm_num, funext central] using h

end
end DFT.Lattice.Degeneracy.Cuboctahedron
