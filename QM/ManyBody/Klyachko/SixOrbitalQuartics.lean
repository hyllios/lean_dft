/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.RowWeight
import QM.ManyBody.Klyachko.SixOrbitalCriterion

/-!
# Quartic weight polynomials for the three-form in six orbitals

The quadratic matrix of a three-form `z` has entries obtained from
`(ιᵢ z) ∧ z` by taking the coefficient complementary to `j`, with its orientation
sign. The leading two rows and last two columns give a quartic minor. A diagonal
entry of the square of the matrix gives the uniform quartic.

## Main results

* `sixOrbital_quartics_spec` verifies the explicit quartics and their orbital weights.
* `threeParticle_six_weights` realizes every rational admissible weight at filling $(3,6)$.
-/

namespace QM.ManyBody.Klyachko
open SixOrbital MvPolynomial

private def pf {R : Type*} [CommRing R] (x : Fin 20 → R) (a b c d e f : Fin 20) :=
  x a * x b - x c * x d + x e * x f

-- The leading two-by-two minor of the last two columns, after dividing the entries by two.
private def middle {R : Type*} [CommRing R] (x : Fin 20 → R) : R :=
  pf x 0 11 1 6 3 4 * (-pf x 0 13 1 8 2 7) +
    pf x 0 10 1 5 2 4 * pf x 0 14 1 9 3 7

private def diagonalEntry {R : Type*} [CommRing R] (x : Fin 20 → R) : R :=
  x 0*x 19 - x 1*x 18 + x 10*x 9 - x 11*x 8 + x 12*x 7 + x 13*x 6 -
    x 14*x 5 + x 15*x 4 - x 16*x 3 + x 17*x 2

private def uniform {R : Type*} [CommRing R] (x : Fin 20 → R) : R :=
  diagonalEntry x ^ 2 + 4 * (
    -(pf x 10 6 11 5 12 4 * pf x 13 9 14 8 15 7) +
    pf x 1 12 11 2 10 3 * pf x 16 9 17 8 18 7 +
    pf x 0 12 2 6 3 5 * (x 13*x 17 - x 14*x 16 - x 19*x 7) +
    pf x 0 11 1 6 3 4 * (x 15*x 16 - x 13*x 18 + x 19*x 8) +
    pf x 0 10 1 5 2 4 * (x 14*x 18 - x 15*x 17 - x 19*x 9))

private def middleWeight : Fin 6 → ℕ := ![3,3,2,2,1,1]

set_option maxHeartbeats 6000000 in -- Expand twenty exterior minors for each symbolic row.
private lemma middle_transform (r : Fin 6) (v : Fin 6 → ℂ) (x : Fin 20 → ℂ) :
    middle (rowAction r v x) = v r ^ middleWeight r * middle x := by
  fin_cases r <;>
    norm_num [middle, pf, rowAction, evaluate, lowerRow, modes, Fin.sum_univ_succ, middleWeight] <;>
    ring

set_option maxHeartbeats 12000000 in -- Normalize six quartic identities in the twenty amplitudes.
private lemma uniform_transform (r : Fin 6) (v : Fin 6 → ℂ) (x : Fin 20 → ℂ) :
    uniform (rowAction r v x) = v r ^ 2 * uniform x := by
  fin_cases r <;>
    norm_num [uniform, diagonalEntry, pf, rowAction, evaluate, lowerRow, modes,
      Fin.sum_univ_succ] <;>
    ring

private noncomputable abbrev vars (j : Fin 20) : MvPolynomial (Conf 6 3) ℂ := X (config j)

private lemma quartics_homogeneous :
    (middle vars).IsHomogeneous 4 ∧ (uniform vars).IsHomogeneous 4 := by
  have term (a b) : (vars a * vars b).IsHomogeneous 2 :=
    (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  have quad (a b c d e f) : (pf vars a b c d e f).IsHomogeneous 2 :=
    ((term a b).sub (term c d)).add (term e f)
  have product {p q : MvPolynomial (Conf 6 3) ℂ} (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 2) :
      (p * q).IsHomogeneous 4 := hp.mul hq
  have four {p : MvPolynomial (Conf 6 3) ℂ} (hp : p.IsHomogeneous 4) :
      (4 * p).IsHomogeneous 4 := by simpa only [map_ofNat] using hp.C_mul 4
  have diag : (diagonalEntry vars).IsHomogeneous 2 :=
    (((((((((term 0 19).sub (term 1 18)).add (term 10 9)).sub (term 11 8)).add
      (term 12 7)).add (term 13 6)).sub (term 14 5)).add (term 15 4)).sub (term 16 3)).add
      (term 17 2)
  constructor
  · exact (product (quad 0 11 1 6 3 4) (quad 0 13 1 8 2 7).neg).add
      (product (quad 0 10 1 5 2 4) (quad 0 14 1 9 3 7))
  · have a := (product (quad 10 6 11 5 12 4) (quad 13 9 14 8 15 7)).neg
    have b := product (quad 1 12 11 2 10 3) (quad 16 9 17 8 18 7)
    have c := product (quad 0 12 2 6 3 5) (((term 13 17).sub (term 14 16)).sub (term 19 7))
    have d := product (quad 0 11 1 6 3 4) (((term 15 16).sub (term 13 18)).add (term 19 8))
    have e := product (quad 0 10 1 5 2 4) (((term 14 18).sub (term 15 17)).sub (term 19 9))
    exact (diag.pow 2).add (four ((((a.add b).add c).add d).add e))

private lemma quartic_spec (P : MvPolynomial (Conf 6 3) ℂ) (f : (Fin 20 → ℂ) → ℂ)
    (k : Fin 6 → ℕ)
    (value : ∀ a : Conf 6 3 → ℂ, eval a P = f (fun j => a (config j)))
    (nz : ∃ a : Fin 20 → ℂ, f a ≠ 0)
    (row : ∀ r v x, f (rowAction r v x) = v r ^ k r * f x) :
    P ≠ 0 ∧ HasOrbitalWeight P k := by
  obtain ⟨a, ha⟩ := nz
  constructor
  · intro h
    apply ha
    have H := value (a ∘ tripleOrder.symm)
    have inv (j) : tripleOrder.symm (config j) = j := tripleOrder.symm_apply_apply j
    simpa only [h, map_zero, Function.comp_apply, inv] using H.symm
  · apply hasOrbitalWeight_of_rows
    intro r v hv z
    simp only [sectorEval, value, rotated_row_coordinate r v hv]
    exact row r v _

/-- The oriented minor on the first two rows and last two columns of the quadratic matrix,
with its entries divided by two. -/
noncomputable def sixOrbitalMinorQuartic : MvPolynomial (Conf 6 3) ℂ := middle vars

/-- The first diagonal entry of the square of the quadratic matrix of a three-form. -/
noncomputable def sixOrbitalInvariantQuartic : MvPolynomial (Conf 6 3) ℂ := uniform vars

/-- Nonvanishing, exact degree and triangular transformation laws for the two quartics. -/
theorem sixOrbital_quartics_spec :
    (sixOrbitalMinorQuartic ≠ 0 ∧ sixOrbitalMinorQuartic.IsHomogeneous 4 ∧
      HasOrbitalWeight sixOrbitalMinorQuartic ![3,3,2,2,1,1]) ∧
    (sixOrbitalInvariantQuartic ≠ 0 ∧ sixOrbitalInvariantQuartic.IsHomogeneous 4 ∧
      HasOrbitalWeight sixOrbitalInvariantQuartic (fun _ => 2)) := by
  obtain ⟨hm, wm⟩ := quartic_spec (middle vars) middle middleWeight
    (fun a => by simp [vars, middle, pf])
    ⟨fun i => if i = 0 ∨ i = 10 ∨ i = 14 then 1 else 0, by norm_num [middle, pf]⟩ middle_transform
  obtain ⟨hu, wu⟩ := quartic_spec (uniform vars) uniform (fun _ => 2)
    (fun a => by simp [vars, uniform, pf, diagonalEntry])
    ⟨fun i => if i = 0 ∨ i = 19 then 1 else 0, by norm_num [uniform, pf, diagonalEntry]⟩
    uniform_transform
  exact ⟨⟨hm, quartics_homogeneous.1, wm⟩, ⟨hu, quartics_homogeneous.2, wu⟩⟩

/-- The two quartics supply the normalized weights of the third and fourth vertices. -/
theorem sixOrbital_quartic_weights :
    IsPolynomialWeight 6 3 (sixOrbitalVertex ℚ 2) ∧
      IsPolynomialWeight 6 3 (sixOrbitalVertex ℚ 3) := by
  obtain ⟨⟨hm, pm, wm⟩, ⟨hu, pu, wu⟩⟩ := sixOrbital_quartics_spec
  constructor
  · refine ⟨4, middleWeight, sixOrbitalMinorQuartic, by decide, hm, pm, wm, ?_⟩
    intro i; fin_cases i <;> norm_num [sixOrbitalVertex, middleWeight]
  · exact ⟨4, fun _ => 2, sixOrbitalInvariantQuartic, by decide, hu, pu, wu,
      fun i => by norm_num [sixOrbitalVertex]⟩

/-- Every admissible rational spectrum of three fermions in six orbitals is the
normalized weight of a nonzero homogeneous polynomial. -/
theorem threeParticle_six_weights {q : Fin 6 → ℚ}
    (hq : (fun i => (q i : ℝ)) ∈ occupationPolytope (by decide : 3 ≤ 6)) :
    IsPolynomialWeight 6 3 q := sixOrbital_weights_iff.mpr sixOrbital_quartic_weights q hq

end QM.ManyBody.Klyachko
