/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshOverlap
import DFT.Continuum.Torus.Bose.MeshStrong
import DFT.Continuum.Torus.GroundState.OrbitalPositivity

/-!
# Uniqueness for scalar Bose representations on the ring

## Main results

* `ScalarFit.unique` fixes the entire potential, including its constant part,
  by strict decrease of Bose occupations and positivity of a ground orbital.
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

private lemma strict_pair {x y : ℝ} (hb : 0 < β) (hx : 0 < x) (hy : 0 < y)
    (h : x ≠ y) : 0 < (depletion β x - depletion β y) * (y - x) := by
  rcases h.lt_or_gt with h | h
  · exact mul_pos (sub_pos.mpr (depletion_lt hb hx h)) (sub_pos.mpr h)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (depletion_lt hb hy h)) (sub_neg.mpr h)

lemma disjoint_levels (hb : 0 < β) (s : OrbitalData v) (t : OrbitalData w)
    (h : ScalarFit β v d s.E f) (r : ScalarFit β w d t.E g)
    (i j : ℕ) (hne : s.E i ≠ t.E j) : inner ℝ (JE (f i).val) (JE (g j).val) = 0 := by
  let A := changeTerm β s.E t.E f g
  let B := changeTerm β t.E s.E g f
  let e := Equiv.prodComm ℕ ℕ
  let C := fun p ↦ A p + B (e p)
  obtain ⟨ha, la⟩ := h.overlap_le hb t r
  obtain ⟨hb', lb⟩ := r.overlap_le hb s h
  have H : Summable (fun p ↦ B (e p)) := e.summable_iff.mpr hb'
  have le : ∑' p, C p ≤ 0 := by
    unfold C
    rw [Summable.tsum_add (show Summable A from ha) H, e.tsum_eq B]
    rw [sub_apply] at la lb
    unfold A B
    linarith
  have eq (k l) : C (k,l) = (depletion β (s.E k) - depletion β (t.E l)) *
      (t.E l - s.E k) * inner ℝ (JE (f k).val) (JE (g l).val) ^ 2 := by
    change changeTerm β s.E t.E f g (k,l) + changeTerm β t.E s.E g f (l,k) = _
    simp only [changeTerm, real_inner_comm (JE (f k).val)]
    ring
  have nn (p) : 0 ≤ C p := by
    obtain ⟨k,l⟩ := p
    rw [eq]
    by_cases hkl : s.E k = t.E l
    · simp [hkl]
    exact mul_nonneg (strict_pair hb (h.pos k) (r.pos l) hkl).le (sq_nonneg _)
  by_contra hn
  have hp : 0 < C (i,j) := by
    rw [eq]
    exact mul_pos (strict_pair hb (h.pos i) (r.pos j) hne) (sq_pos_of_ne_zero hn)
  exact ((ha.add H).tsum_pos nn (i,j) hp).not_ge le

lemma same_equation (hb : 0 < β) (s : OrbitalData v) (t : OrbitalData w)
    (h : ScalarFit β v d s.E f) (r : ScalarFit β w d t.E g)
    (i : ℕ) (u : periodicSpace) : orbitalForm v (f i) u = orbitalForm w (f i) u := by
  let c (j) := r.basis.repr (JE (f i).val) j
  have off (j) (hne : s.E i ≠ t.E j) : c j = 0 := by
    unfold c
    rw [HilbertBasis.repr_apply_apply, basis_apply, real_inner_comm,
      disjoint_levels hb s t h r i j hne]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t.grows.eventually (eventually_gt_atTop (s.E i)))
  have exp : f i = ∑ j ∈ Finset.range N, c j • g j := by
    apply Subtype.ext
    apply JE_injective
    have hz (j) (hj : j ∉ Finset.range N) : c j • r.basis j = 0 := by
      rw [off j (hN j (le_of_not_gt fun h ↦ hj (Finset.mem_range.mpr h))).ne, zero_smul]
    have H := (r.basis.hasSum_repr (JE (f i).val)).tsum_eq.symm.trans (tsum_eq_sum hz)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      basis_apply] using H
  rw [h.eigen, exp, map_sum (orbitalForm w), sum_apply, Submodule.coe_sum, map_sum, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, r.eigen, Submodule.coe_smul_of_tower, map_smul,
    real_inner_smul_left]
  by_cases he : s.E i = t.E j
  · rw [he]; ring
  · rw [off _ he]; ring

theorem unique (hb : 0 < β) (s : OrbitalData v) (t : OrbitalData w)
    (h : ScalarFit β v d s.E f) (r : ScalarFit β w d t.E g) : v = w := by
  have low (z : periodicSpace) : s.E 0 * ‖JE z.val‖ ^ 2 ≤
      ‖z.val.snd‖ ^ 2 + v (periodicProduct z z) := by
    simpa only [orbitalForm_apply, real_inner_self_eq_norm_sq] using s.cutoff 0 z (by simp)
  obtain ⟨c, _, hc⟩ := positive_smul_of_ground_orbital v (s.E 0) (f 0) (h.ortho.1 0) low
    (fun z ↦ by rw [← orbitalForm_apply, h.eigen])
  refine cancel_profile (d := c • f 0) (fun _ hx ↦ hc.pos hx) fun z ↦ ?_
  have eq : orbitalForm v (c • f 0) z = orbitalForm w (c • f 0) z := by
    rw [map_smul, map_smul, smul_apply, smul_apply, same_equation hb s t h r]
  rw [orbitalForm_apply, orbitalForm_apply] at eq
  exact add_left_cancel eq

end ScalarFit

end DFT.Continuum.Torus.Bose
