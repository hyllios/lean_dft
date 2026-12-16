/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HubbardDimerEnsemble
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kohn–Sham singlets for the three-weight dimer

The potential couples to half the difference in particle numbers. The
singlet hopping matrix element is kept at minus one, matching the
interacting benchmark.

## Main results

* `Dimer.eigen` diagonalizes the reference at arbitrary real bias.
* `Dimer.ref_minimum` and `Dimer.ref_density` give the energy and
  the unique imbalance of every minimizing frame.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Frame := OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))

def bias : Mat := diagonal ![1, 0, -1]
def hopping : Mat := !![0,-1,0; -1,0,-1; 0,-1,0]
def ref (v : ℝ) : Mat := hopping + v • bias
def gap (v : ℝ) := √(v^2 + 2)
def capacity (p q : ℝ) := 1 - p - 2*q
def imbalance (c v : ℝ) := -c * (v / gap v)

lemma gap_pos (v : ℝ) : 0 < gap v := by unfold gap; positivity
lemma gap_sq (v : ℝ) : gap v ^ 2 = v^2 + 2 := Real.sq_sqrt (by positivity)

def levels (v : ℝ) : Fin 3 → ℝ := ![-gap v, 0, gap v]

private def modes (v : ℝ) : Mat :=
  let g : ℂ := gap v
  !![g-v, 2, g+v; 1, v, -1; g+v, -2, g-v]

private def scale (v : ℝ) : Fin 3 → ℝ := ![2 * gap v, gap v, 2 * gap v]

private def vector (v : ℝ) (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  (↑(scale v i) : ℂ)⁻¹ • WithLp.toLp 2 (modes v i)

private lemma radical (v : ℝ) : (gap v : ℂ)^2 = (v : ℂ)^2 + 2 := by
  exact_mod_cast gap_sq v

private lemma ortho (v : ℝ) : Orthonormal ℂ (vector v) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have he : inner ℂ (WithLp.toLp 2 (modes v i) : EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 (modes v j)) = if i = j then (scale v i : ℂ)^2 else 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      norm_num [modes, scale, dotProduct, Fin.sum_univ_three, map_ofNat] <;>
      ring_nf <;> rw [radical] <;> ring
  rw [vector, vector, inner_smul_left, inner_smul_right, he]
  split
  · subst j
    have hg := gap_pos v
    have h : 0 < scale v i := by fin_cases i <;> norm_num [scale] <;> positivity
    have hn : (↑(scale v i) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp
  · simp

def basis (v : ℝ) : Frame :=
  OrthonormalBasis.mk (ortho v)
    ((ortho v).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

theorem eigen (v : ℝ) (i : Fin 3) :
    ref v *ᵥ (basis v i).ofLp = (levels v i : ℂ) • (basis v i).ofLp := by
  have he : ref v *ᵥ modes v i = (levels v i : ℂ) • modes v i := by
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [modes, levels, ref, hopping, bias, mulVec, dotProduct, Fin.sum_univ_three,
        Complex.real_smul] <;> ring_nf <;> rw [radical] <;> ring
  have hi : basis v i = vector v i := by simp [basis]
  rw [hi, vector, WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul, he, smul_comm]

lemma hermitian (v : ℝ) : (ref v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ref, hopping, bias, Complex.real_smul]

lemma ordered (v : ℝ) : Monotone (levels v) := by
  have h := gap_pos v
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [levels] at * <;> linarith

variable {p q : ℝ}

theorem ref_minimum (h : Allowed p q) (v : ℝ) :
    IsLeast (Set.range (energy (ref v) (weights h))) (-capacity p q * gap v) := by
  have he : -capacity p q * gap v = ∑ i, (weights h).w i * levels v i := by
    simp [capacity, levels, weights, Fin.sum_univ_three]
    ring
  rw [he]
  exact minimum (d := 2) (hermitian v) (ordered v) (eigen v) _

lemma trial (v : ℝ) (w : Weights 3) (φ : Frame) :
    energy (ref v) w φ = energy hopping w φ + v * energy bias w φ := by
  change Scope.trv (hopping + v • bias) (state w φ) = _
  rw [Scope.trv_add, Scope.trv_smul]
  rfl

theorem gap_deriv (v : ℝ) : HasDerivAt gap (v / gap v) v := by
  have hd := (((hasDerivAt_id' v).pow 2).add_const (2 : ℝ)).sqrt
    (by simp only [Pi.pow_apply]; positivity)
  apply hd.congr_deriv
  simp only [gap, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

theorem ref_density (h : Allowed p q) {v : ℝ} {φ : Frame}
    (hm : energy (ref v) (weights h) φ = -capacity p q * gap v) :
    energy bias (weights h) φ = imbalance (capacity p q) v := by
  let f := fun t => energy hopping (weights h) φ + t * energy bias (weights h) φ
  have hx : IsLocalMin (fun t => f t - -capacity p q * gap t) v := by
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [f]
    rw [← trial, ← trial, hm, sub_self]
    exact sub_nonneg.mpr ((ref_minimum h x).2 ⟨φ, rfl⟩)
  have hd : HasDerivAt f (energy bias (weights h) φ) v :=
    (((hasDerivAt_id' v).mul_const (energy bias (weights h) φ)).const_add
      (energy hopping (weights h) φ)).congr_deriv (one_mul _)
  exact sub_eq_zero.mp (hx.hasDerivAt_eq_zero
    (hd.sub ((gap_deriv v).const_mul (-capacity p q))))

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
