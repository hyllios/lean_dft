/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshDensity

/-!
# Comparison of the energy of two scalar Bose representations

## Main results

* `ScalarFit.overlap_le` bounds the sum of energy changes weighted by the
  initial occupations by the change of potential tested on the density.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology QM.ManyBody.BoseMode
variable {d : periodicSpace} {v w : RingDual} {f g : ℕ → periodicSpace}
  {E F : ℕ → ℝ}

namespace ScalarFit

def basis (h : ScalarFit β v d E f) : HilbertBasis ℕ ℝ HL :=
  HilbertBasis.mk h.ortho h.complete.ge

lemma basis_apply (h : ScalarFit β v d E f) (i : ℕ) : h.basis i = JE (f i).val := by
  simp [basis, HilbertBasis.coe_mk]

lemma nonnegative (s : OrbitalData v) (h : ScalarFit β v d s.E f) (u : periodicSpace) :
    0 ≤ orbitalForm v u u :=
  (mul_nonneg (h.pos 0).le (sq_nonneg _)).trans (s.cutoff 0 u (by simp))

private lemma bessel (s : OrbitalData v) (h : ScalarFit β v d s.E f) (u : periodicSpace)
    (I : Finset ℕ) :
    ∑ i ∈ I, s.E i * inner ℝ (JE u.val) (JE (f i).val) ^ 2 ≤ orbitalForm v u u := by
  let c (i) := inner ℝ (JE u.val) (JE (f i).val)
  let p := ∑ i ∈ I, c i • f i
  have proj (i) (hi : i ∈ I) : inner ℝ (JE (f i).val) (JE p.val) = c i := by
    simp only [p, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp h.ortho,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ite_true]
  have same : orbitalForm v p p = orbitalForm v p u := by
    change orbitalForm v (∑ i ∈ I, c i • f i) p = orbitalForm v (∑ i ∈ I, c i • f i) u
    rw [map_sum (orbitalForm v), sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, smul_apply, smul_apply, h.eigen, h.eigen, proj i hi,
      real_inner_comm (JE u.val)]
  have eq : orbitalForm v p u = ∑ i ∈ I, s.E i * c i ^ 2 := by
    unfold p
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, h.eigen, real_inner_comm (JE u.val)]
    unfold c
    ring
  have le := nonnegative s h (u - p)
  rw [map_sub (orbitalForm v), sub_apply, map_sub, map_sub, same, orbitalForm_symm v u p, eq] at le
  change ∑ i ∈ I, s.E i * c i ^ 2 ≤ _
  linarith

/-- Difference of energies weighted by the initial occupation and squared overlap. -/
def changeTerm (β : ℝ) (E F : ℕ → ℝ) (f g : ℕ → periodicSpace) (p : ℕ × ℕ) :=
  depletion β (E p.1) * (F p.2 - E p.1) * inner ℝ (JE (f p.1).val) (JE (g p.2).val) ^ 2

theorem overlap_le (hb : 0 < β) (h : ScalarFit β v d E f)
    (t : OrbitalData w) (r : ScalarFit β w d t.E g) :
    Summable (changeTerm β E t.E f g) ∧
      ∑' p, changeTerm β E t.E f g p ≤ (w - v) d := by
  let c (i j) := inner ℝ (JE (f i).val) (JE (g j).val) ^ 2
  let b (i) := depletion β (E i)
  let A (p : ℕ × ℕ) := E p.1 * b p.1 * c p.1 p.2
  let B (p : ℕ × ℕ) := b p.1 * (t.E p.2 * c p.1 p.2)
  have hp (i) : 0 ≤ b i := inv_nonneg.mpr (depletion_den_pos hb (h.pos i)).le
  have ha (i) : HasSum (fun j ↦ A (i,j)) (E i * b i) := by
    have H := r.basis.hasSum_inner_mul_inner (JE (f i).val) (JE (f i).val)
    rw [real_inner_self_eq_norm_sq, h.ortho.1 i, one_pow] at H
    simpa only [basis_apply, real_inner_comm (JE (f i).val), ← sq, mul_one, A, c] using
      H.mul_left (E i * b i)
  have As : Summable A := by
    apply (summable_prod_of_nonneg (f := A) (fun p ↦
      mul_nonneg (mul_nonneg (h.pos p.1).le (hp _)) (sq_nonneg _))).mpr
    exact ⟨fun i ↦ (ha i).summable, h.moment.congr fun i ↦ (ha i).tsum_eq.symm⟩
  have H := h.moment.hasSum.add (h.diagonal.mapL (w - v))
  have bn : 0 ≤ B := fun p ↦ mul_nonneg (hp _) (mul_nonneg (r.pos _).le (sq_nonneg _))
  have up (i : ℕ) (I : Finset ℕ) : ∑ j ∈ I, B (i,j) ≤
      E i * depletion β (E i) + (w - v) (depletion β (E i) • periodicProduct (f i) (f i)) := by
    have H₁ := mul_le_mul_of_nonneg_left (bessel t r (f i) I) (hp i)
    have H₂ := h.eigen i (f i)
    rw [real_inner_self_eq_norm_sq, h.ortho.1 i, one_pow, mul_one] at H₂
    simp only [B, c, ← Finset.mul_sum, map_smul, smul_eq_mul, sub_apply]
    rw [orbitalForm_apply] at H₁ H₂
    unfold b at H₁ ⊢
    linarith only [H₁, congrArg (depletion β (E i) * ·) H₂]
  have hs (i) : Summable fun j ↦ B (i,j) :=
    summable_of_sum_le (fun j ↦ bn (i,j)) (up i)
  have le (i) := (hs i).tsum_le_of_sum_le (up i)
  have Bs := (summable_prod_of_nonneg bn).mpr ⟨hs,
    H.summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun j ↦ bn (i,j)) le⟩
  have eq : changeTerm β E t.E f g = fun p ↦ B p - A p := by
    funext p
    unfold changeTerm B A c b
    ring
  rw [eq]
  refine ⟨Bs.sub As, ?_⟩
  rw [Bs.tsum_sub As, Bs.tsum_prod, As.tsum_prod]
  simp_rw [fun i ↦ (ha i).tsum_eq]
  have bound := ((summable_prod_of_nonneg bn).mp Bs).2.tsum_le_tsum le H.summable
  rw [H.tsum_eq] at bound
  unfold b
  linarith

end ScalarFit

end DFT.Continuum.Torus.Bose
