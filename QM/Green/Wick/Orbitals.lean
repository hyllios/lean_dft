/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Free
import QM.Finite.Matsubara
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Free imaginary-time fermion fields

The imaginary-time evolution multiplies each eigen-orbital field by a real exponential.
The same intertwining identity at inverse temperature gives its Fermi factor.

## Main results

* `orbital_evolution` and `orbital_gibbs` give the time evolution and thermal commutation law.
-/

namespace QM.Green.Wick

open Matrix QM.ManyBody QM.Finite
open scoped Matrix.Norms.L2Operator

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}

/-- Creation or annihilation in an eigen-orbital of the free Hamiltonian. -/
noncomputable def orbital (hh : h.IsHermitian) (c : Bool) (k : Fin M) : FockOp M :=
  if c then creV (hh.eigenvectorBasis k) else annV (hh.eigenvectorBasis k)

/-- Signed one-particle energy, positive for creation and negative for annihilation. -/
noncomputable def energy (hh : h.IsHermitian) (c : Bool) (k : Fin M) : ℝ :=
  if c then hh.eigenvalues k else -hh.eigenvalues k

private lemma orbital_comm (hh : h.IsHermitian) (c : Bool) (k : Fin M) :
    oneBody h * orbital hh c k = orbital hh c k * oneBody h +
      (energy hh c k : ℂ) • orbital hh c k := by
  have he := oneBody_mul_annV_of_eigen hh (QM.Finite.mulVec_eigenvectorBasis' hh k)
  cases c
  · simpa [orbital, energy, sub_eq_add_neg] using he
  · have hc := congrArg Matrix.conjTranspose he
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      annV, Matrix.conjTranspose_conjTranspose, (oneBody_isHermitian hh).eq,
      Complex.star_def, Complex.conj_ofReal] at hc
    exact (eq_sub_iff_add_eq.mp hc).symm

private lemma exp_intertwine {d : Type*} [Fintype d] [DecidableEq d]
    (H X : Matrix d d ℂ) (e : ℂ) (comm : H * X = X * H + e • X) (s : ℂ) :
    X * NormedSpace.exp (s • H) = Complex.exp (-(s * e)) • (NormedSpace.exp (s • H) * X) := by
  have hs : SemiconjBy X H (H + (-e) • 1) := by
    change X * H = (H + (-e) • 1) * X
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, neg_smul, comm, add_neg_cancel_right]
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he := ((hs.smul_right s).exp_right).eq
  have hscalar (z : ℂ) : NormedSpace.exp (z • (1 : Matrix d d ℂ)) = Complex.exp z • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix d d ℂ) z).symm
  rw [smul_add, smul_smul, mul_neg, NormedSpace.exp_add_of_commute
    (((Commute.one_right _).smul_right (-(s * e)))), hscalar, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul] at he
  exact he

/-- Imaginary-time evolution of a free eigen-orbital field. -/
theorem orbital_evolution (hh : h.IsHermitian) (c : Bool) (k : Fin M) (t : ℝ) :
    heisIm (oneBody h) t (orbital hh c k) =
      (Real.exp (t * energy hh c k) : ℂ) • orbital hh c k := by
  rw [heisIm_eq_exp, Matrix.mul_assoc,
    exp_intertwine _ _ _ (orbital_comm hh c k), Matrix.mul_smul, ← Matrix.mul_assoc,
    exp_smul_mul_exp_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  simp [Complex.ofReal_exp]

/-- Moving a free eigen-orbital through the grand canonical Gibbs density. -/
theorem orbital_gibbs (hh : h.IsHermitian) (c : Bool) (k : Fin M) (β : ℝ) :
    orbital hh c k * gibbs (oneBody h) β =
      (Real.exp (β * energy hh c k) : ℂ) • (gibbs (oneBody h) β * orbital hh c k) := by
  rw [gibbs_eq_exp (oneBody_isHermitian hh), Matrix.mul_smul, Matrix.smul_mul,
    exp_intertwine _ _ _ (orbital_comm hh c k), smul_comm]
  simp [Complex.ofReal_exp]

/-- Site field in the original one-particle basis. -/
noncomputable def site (c : Bool) (i : Fin M) : FockOp M := if c then cre i else ann i

private noncomputable def component (hh : h.IsHermitian) (c : Bool) (i k : Fin M) : ℂ :=
  if c then star (hh.eigenvectorBasis k i) else hh.eigenvectorBasis k i

private lemma site_expansion (hh : h.IsHermitian) (c : Bool) (i : Fin M) :
    site c i = ∑ k, component hh c i k • orbital hh c k := by
  cases c
  · exact ann_eq_sum_annV hh i
  · have he := congrArg Matrix.conjTranspose (ann_eq_sum_annV hh i)
    simpa [site, orbital, component, annV, ann, conjTranspose_sum, conjTranspose_smul] using he

/-- Coefficient of a time-evolved site field in an eigen-orbital. -/
noncomputable def amplitude (hh : h.IsHermitian) (c : Bool) (i : Fin M) (t : ℝ) (k : Fin M) :
    ℂ := component hh c i k * (Real.exp (t * energy hh c k) : ℂ)

theorem site_evolution (hh : h.IsHermitian) (c : Bool) (i : Fin M) (t : ℝ) :
    heisIm (oneBody h) t (site c i) = ∑ k, amplitude hh c i t k • orbital hh c k := by
  rw [site_expansion hh, heisIm_eq_exp, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← heisIm_eq_exp, orbital_evolution, smul_smul]
  rfl

/-- Occupation for a creator and vacancy for an annihilator. -/
noncomputable def thermalWeight (hh : h.IsHermitian) (β : ℝ) (c : Bool) (k : Fin M) : ℂ :=
  ((1 + Real.exp (β * energy hh c k) : ℝ)⁻¹ : ℝ)

/-- The split field used to move the leading field around a thermal trace. -/
noncomputable def splitField (hh : h.IsHermitian) (β : ℝ) (c : Bool) (i : Fin M) (t : ℝ) :=
  ∑ k, (amplitude hh c i t k * thermalWeight hh β c k) • orbital hh c k

theorem site_gibbs_split (hh : h.IsHermitian) (β : ℝ) (c : Bool) (i : Fin M) (t : ℝ) :
    gibbs (oneBody h) β * heisIm (oneBody h) t (site c i) =
      gibbs (oneBody h) β * splitField hh β c i t +
        splitField hh β c i t * gibbs (oneBody h) β := by
  rw [site_evolution hh, splitField, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, orbital_gibbs, smul_smul, ← add_smul]
  congr 1
  have hn : (1 + (Real.exp (β * energy hh c k) : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 + Real.exp (β * energy hh c k)) ≠ 0 by positivity)
  simp only [thermalWeight, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hn]

private lemma sum_car (X Y : Fin M → FockOp M) (u v : Fin M → ℂ) (c : Fin M → Fin M → ℂ)
    (hc : ∀ i j, X i * Y j + Y j * X i = c i j • 1) :
    (∑ i, u i • X i) * (∑ j, v j • Y j) + (∑ j, v j • Y j) * (∑ i, u i • X i) =
      (∑ i, ∑ j, u i * v j * c i j) • 1 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j i =>
    (v j • Y j) * (u i • X i)), ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v j), ← smul_add, hc, smul_smul]

private lemma orb_car (hh : h.IsHermitian) (c e : Bool) (k l : Fin M) :
    orbital hh c k * orbital hh e l + orbital hh e l * orbital hh c k =
      (if c != e && k == l then (1 : ℂ) else 0) • 1 := by
  have mixed (k l : Fin M) :
      annV (hh.eigenvectorBasis k) * creV (hh.eigenvectorBasis l) +
      creV (hh.eigenvectorBasis l) * annV (hh.eigenvectorBasis k) =
        (if k = l then (1 : ℂ) else 0) • 1 := by
    rw [annV_mul_creV_add, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hh.eigenvectorBasis.orthonormal]
  cases c <;> cases e
  · simp only [orbital, Bool.false_eq_true, ite_false, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, zero_smul]
    rw [annV_eq, annV_eq, sum_car _ _ _ _ (fun _ _ => 0) (by simp [ann_mul_ann_add])]
    simp
  · simpa [orbital] using mixed k l
  · rw [add_comm]
    simpa [orbital, eq_comm (a := k) (b := l)] using mixed l k
  · simp only [orbital, ite_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false,
      zero_smul]
    rw [creV, creV, sum_car _ _ _ _ (fun _ _ => 0) (by simp [cre_mul_cre_add])]
    simp

/-- Spectral form of the ordered thermal contraction. -/
noncomputable def contraction (hh : h.IsHermitian) (β : ℝ)
    (c e : Bool) (i j : Fin M) (s t : ℝ) : ℂ :=
  if c = e then 0 else ∑ k, (amplitude hh c i s k * thermalWeight hh β c k) * amplitude hh e j t k

theorem site_split_car (hh : h.IsHermitian) (β : ℝ) (c e : Bool) (i j : Fin M) (s t : ℝ) :
    splitField hh β c i s * heisIm (oneBody h) t (site e j) +
      heisIm (oneBody h) t (site e j) * splitField hh β c i s =
        contraction hh β c e i j s t • 1 := by
  rw [site_evolution hh, splitField, sum_car _ _ _ _ _ (orb_car hh c e)]
  cases c <;> cases e <;> simp [contraction, mul_ite]

end QM.Green.Wick
