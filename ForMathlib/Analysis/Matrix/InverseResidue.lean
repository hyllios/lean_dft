/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Projection

/-!
# Inverting an analytic matrix function at a singular point

The matrix at the centre is real symmetric. The derivative need only
induce a nondegenerate bilinear form on the kernel. Any projection onto
the kernel gives the same residue, including when the nullity exceeds one.

## Main results

* `Matrix.InverseResidue.extension` extends the scaled inverse analytically.
* `Matrix.InverseResidue.same_iff` compares residues by restricted derivatives.
-/

@[expose] public section

namespace Matrix.InverseResidue

open Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {A B D E R S : Matrix ι ι ℝ}

/-- Nondegeneracy of the bilinear form of D restricted to the kernel of A. -/
def NondegenerateOnKer (A D : Matrix ι ι ℝ) : Prop :=
  ∀ v, A *ᵥ v = 0 → (∀ u, A *ᵥ u = 0 → u ⬝ᵥ D *ᵥ v = 0) → v = 0

/-- R solves the restricted linear equation for each right-hand side. -/
structure Solves (A D R : Matrix ι ι ℝ) : Prop where
  mem : ∀ b, A *ᵥ R *ᵥ b = 0
  test : ∀ b u, A *ᵥ u = 0 → u ⬝ᵥ D *ᵥ R *ᵥ b = u ⬝ᵥ b

/-- Data visible in the residue. -/
def SameData (A D B E : Matrix ι ι ℝ) : Prop :=
  (∀ v, A *ᵥ v = 0 ↔ B *ᵥ v = 0) ∧
  ∀ u v, A *ᵥ u = 0 → A *ᵥ v = 0 → u ⬝ᵥ D *ᵥ v = u ⬝ᵥ E *ᵥ v

lemma Solves.unique (h : Solves A D R) (hd : NondegenerateOnKer A D)
    (b v : ι → ℝ) (hv : A *ᵥ v = 0)
    (ht : ∀ u, A *ᵥ u = 0 → u ⬝ᵥ D *ᵥ v = u ⬝ᵥ b) : R *ᵥ b = v := by
  apply sub_eq_zero.mp
  apply hd
  · rw [mulVec_sub, h.mem, hv, sub_zero]
  intro u hu
  rw [mulVec_sub, dotProduct_sub, h.test b u hu, ht u hu, sub_self]

lemma Solves.recover (h : Solves A D R) (hd : NondegenerateOnKer A D)
    {v : ι → ℝ} (hv : A *ᵥ v = 0) : R *ᵥ D *ᵥ v = v :=
  h.unique hd _ _ hv fun _ _ => rfl

theorem same_iff (h : Solves A D R) (k : Solves B E S)
    (hd : NondegenerateOnKer A D) (he : NondegenerateOnKer B E) :
    R = S ↔ SameData A D B E := by
  constructor
  · rintro rfl
    have ker (v) : A *ᵥ v = 0 ↔ B *ᵥ v = 0 := by
      constructor
      · intro hv
        simpa only [h.recover hd hv] using k.mem (D *ᵥ v)
      · intro hv
        simpa only [k.recover he hv] using h.mem (E *ᵥ v)
    refine ⟨ker, fun u v hu hv => ?_⟩
    simpa only [h.recover hd hv] using (k.test (D *ᵥ v) u ((ker u).mp hu)).symm
  rintro ⟨ker, form⟩
  classical
  apply ext_of_mulVec_single
  intro i
  apply h.unique hd
  · exact (ker _).mpr (k.mem _)
  intro u hu
  rw [form u _ hu ((ker _).mpr (k.mem _)), k.test _ u ((ker u).mp hu)]

private theorem projection (A : Matrix ι ι ℝ) :
    ∃ P : Matrix ι ι ℝ, A * P = 0 ∧ ∀ v, A *ᵥ v = 0 → P *ᵥ v = v := by
  classical
  let V := LinearMap.ker A.mulVecLin
  obtain ⟨W, hw⟩ := V.exists_isCompl
  refine ⟨LinearMap.toMatrix' (V.projection W hw), ?_, ?_⟩
  · apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    exact Submodule.projection_apply_mem hw _
  intro v hv
  rw [LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_left hw ⟨v, hv⟩

private lemma left_zero (ha : A.IsSymm) {u : ι → ℝ} (hu : A *ᵥ u = 0) (v : ι → ℝ) :
    u ⬝ᵥ A *ᵥ v = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ha.eq, hu, zero_dotProduct]

variable [DecidableEq ι] {P : Matrix ι ι ℝ}

private lemma regular (ha : A.IsSymm) (hd : NondegenerateOnKer A D)
    (hp : A * P = 0) (hfix : ∀ v, A *ᵥ v = 0 → P *ᵥ v = v) :
    IsUnit (A + D * P) ∧ Solves A D (P * (A + D * P)⁻¹) := by
  have hm (v) : A *ᵥ P *ᵥ v = 0 := by rw [mulVec_mulVec, hp, zero_mulVec]
  have hi : IsUnit (A + D * P).det := by
    rw [isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨v, hn, hv⟩
    rw [add_mulVec, ← mulVec_mulVec] at hv
    have hz : P *ᵥ v = 0 := by
      refine hd _ (hm v) fun u hu => ?_
      simpa only [dotProduct_add, left_zero ha hu, zero_add, dotProduct_zero] using
        congrArg (u ⬝ᵥ ·) hv
    rw [hz, mulVec_zero, add_zero] at hv
    exact hn ((hfix v hv).symm.trans hz)
  refine ⟨(isUnit_iff_isUnit_det _).mpr hi, ?_, ?_⟩
  · intro b
    rw [← mulVec_mulVec]
    exact hm _
  intro b u hu
  have hb : (A + D * P) *ᵥ (A + D * P)⁻¹ *ᵥ b = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hi, one_mulVec]
  rw [add_mulVec, ← mulVec_mulVec] at hb
  rw [← mulVec_mulVec]
  simpa only [dotProduct_add, left_zero ha hu, zero_add] using congrArg (u ⬝ᵥ ·) hb

variable {F : ℝ → Matrix ι ι ℝ} {x : ℝ}

/-- The scaled inverse extends analytically even at a multiple zero.
The unscaled matrix is a unit throughout a punctured neighbourhood. -/
theorem extension (hf : AnalyticAt ℝ F x) (ha : (F x).IsSymm)
    (hd : NondegenerateOnKer (F x) (deriv F x)) :
    ∃ G : ℝ → Matrix ι ι ℝ, AnalyticAt ℝ G x ∧ Solves (F x) (deriv F x) (G x) ∧
      ∀ᶠ z in 𝓝[≠] x, IsUnit (F z) ∧ G z = (z - x) • (F z)⁻¹ := by
  obtain ⟨P, hp, hfix⟩ := projection (F x)
  obtain ⟨hi, hs⟩ := regular ha hd hp hfix
  let L := fun z => F z * (1 - P) + dslope F x z * P
  let T := fun z : ℝ => P + (z - x) • (1 - P)
  have hl : AnalyticAt ℝ L x :=
    (hf.mul analyticAt_const).add ((hf.dslope x).mul analyticAt_const)
  have ht : AnalyticAt ℝ T x :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  have lx : L x = F x + deriv F x * P := by
    unfold L
    rw [dslope_same, mul_sub, hp, sub_zero, mul_one]
    rfl
  have hx : IsUnit (L x) := lx.symm ▸ hi
  have hinv : AnalyticAt ℝ (fun z => (L z)⁻¹) x := by
    simp_rw [nonsing_inv_eq_ringInverse]
    have h : AnalyticAt ℝ Ring.inverse (L x) := analyticAt_inverse hx.unit
    exact h.comp hl
  refine ⟨fun z => T z * (L z)⁻¹, ht.mul hinv, ?_, ?_⟩
  · simpa only [T, sub_self, zero_smul, add_zero, lx] using hs
  have hu : ∀ᶠ z in 𝓝 x, IsUnit (L z) :=
    hl.continuousAt.eventually (Units.isOpen.mem_nhds hx)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hu, self_mem_nhdsWithin] with z hz hn
  have hne := sub_ne_zero.mpr (show z ≠ x from hn)
  have eq : F z * T z = (z - x) • L z := by
    unfold T L
    rw [mul_add, Matrix.mul_smul, smul_add, ← Matrix.smul_mul _ (dslope F x z),
      sub_smul_dslope, sub_mul, hp, sub_zero, add_comm]
  have hr : F z * ((z - x)⁻¹ • (T z * (L z)⁻¹)) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, eq, Matrix.smul_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hz), inv_smul_smul₀ hne]
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hr), ?_⟩
  rw [inv_eq_right_inv hr, smul_inv_smul₀ hne]

end
end Matrix.InverseResidue
