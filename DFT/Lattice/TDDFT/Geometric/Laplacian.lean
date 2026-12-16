/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Orbitals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Occupation velocities in geometric Kohn–Sham dynamics

## Main results

* `density_correction` computes the weighted graph Laplacian.
* `null_iff` and `generator_unique` identify exactly the redundant fields.
* `solvable` characterizes all attainable geometric corrections.
* `Evolves.tracks` propagates a prescribed occupation profile.
-/

namespace DFT.Lattice.TDDFT.Geometric
namespace KS

open Set Matrix Complex
open scoped ComplexConjugate

noncomputable section

variable {V O : Type*} [Fintype V] {P : Matrix V V ℂ} {w v : V → ℝ}

/-- Twice the graph Laplacian, with edge weights given by squared coherences. -/
def lap (P : Matrix V V ℂ) (w : V → ℝ) (i : V) :=
  ∑ j, 2 * ‖P i j‖ ^ 2 * (w i - w j)

theorem pairing (hp : P.IsHermitian) (v w : V → ℝ) :
    ∑ i, v i * lap P w i = ∑ i, ∑ j, ‖P i j‖ ^ 2 * (v i - v j) * (w i - w j) := by
  let f := fun i j => v i * (2 * ‖P i j‖ ^ 2 * (w i - w j))
  have hs : ∑ i, v i * lap P w i = ∑ i, ∑ j, f i j := by simp [lap, Finset.mul_sum, f]
  rw [hs]
  calc
    _ = ∑ i, ∑ j, (f i j + f j i) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [show ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j from Finset.sum_comm]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : P j i = conj (P i j) := (congrArg (fun M => M j i) hp.eq).symm
      simp only [f, he, norm_conj]
      ring

theorem quadratic (hp : P.IsHermitian) (w : V → ℝ) :
    ∑ i, w i * lap P w i = ∑ i, ∑ j, ‖P i j‖ ^ 2 * (w i - w j) ^ 2 := by
  simpa only [sq, mul_assoc] using pairing hp w w

theorem null_iff (hp : P.IsHermitian) : lap P w = 0 ↔
    ∀ i j, P i j ≠ 0 → w i = w j := by
  constructor
  · intro h i j hij
    have hz := (quadratic hp w).symm
    rw [h] at hz
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hz
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity)).mp hz i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 j
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hij))))
  · intro h
    funext i
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : P i j = 0
    · simp [he]
    simp [h i j he]

def lapLinear (P : Matrix V V ℂ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := lap P
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, lap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  map_smul' c u := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, lap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Exact compatibility with all pieces of the support graph, even if disconnected. -/
theorem solvable (hp : P.IsHermitian) (b : V → ℝ) :
    (∃ w, lap P w = b) ↔ ∀ d : V → ℝ, (∀ i j, P i j ≠ 0 → d i = d j) → d ⬝ᵥ b = 0 := by
  classical
  have symm (u v : V → ℝ) : u ⬝ᵥ lap P v = v ⬝ᵥ lap P u := by
    rw [dotProduct, dotProduct, pairing hp, pairing hp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · rintro ⟨w, rfl⟩ d hd
    rw [symm, (null_iff hp).mpr hd, dotProduct_zero]
  · intro h
    change b ∈ LinearMap.range (lapLinear P)
    by_contra hn
    obtain ⟨g, hg, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    obtain ⟨d, rfl⟩ := (dotProductEquiv ℝ V).surjective g
    have H (u : V → ℝ) : d ⬝ᵥ lap P u = 0 := by
      have hm : (dotProductEquiv ℝ V d) (lapLinear P u) ∈
          (lapLinear P).range.map (dotProductEquiv ℝ V d) :=
        ⟨_, ⟨u, rfl⟩, rfl⟩
      rw [hz] at hm
      exact hm
    have h0 := H (lap P d)
    rw [symm] at h0
    exact hg (h d ((null_iff hp).mp (dotProduct_self_eq_zero.mp h0)))

theorem solvable_connected (hp : P.IsHermitian)
    (hc : ∀ d : V → ℝ, (∀ i j, P i j ≠ 0 → d i = d j) → ∃ c, ∀ i, d i = c)
    (b : V → ℝ) : (∃ w, lap P w = b) ↔ ∑ i, b i = 0 := by
  rw [solvable hp]
  constructor
  · intro h
    simpa [dotProduct] using h (fun _ => 1) (fun _ _ _ => rfl)
  · intro h d hd
    obtain ⟨c, he⟩ := hc d hd
    simp [dotProduct, he, ← Finset.mul_sum, h]

variable [DecidableEq V]

theorem generator_unique (hp : P.IsHermitian) (he : lap P w = lap P v)
    (H : Matrix V V ℂ) : generator H P w = generator H P v := by
  have hd : lap P (w - v) = 0 := by
    funext i
    rw [Pi.zero_apply, ← sub_eq_zero.mpr (congrFun he i)]
    unfold lap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [split, split]
  congr 1
  ext i j
  rw [correction_apply, correction_apply]
  by_cases hij : P i j = 0
  · simp [hij]
  have e : w i - v i = w j - v j := (null_iff hp).mp hd i j hij
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, show w i - w j = v i - v j by linarith]

theorem density_correction (hp : P.IsHermitian) (w : V → ℝ) (i : V) :
    (correction P w * P - P * correction P w) i i = ↑(lap P w i) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
    lap, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : P j i = conj (P i j) := (congrArg (fun M => M j i) hp.eq).symm
  rw [correction_apply, correction_apply, he]
  push_cast
  rw [← Complex.mul_conj']
  ring

/-- Free occupation velocity written as a diagonal commutator. -/
def free (H P : Matrix V V ℂ) (i : V) :=
  (((-I) • H) * P - P * ((-I) • H)) i i

variable [Fintype O] {J : Set ℝ} {h : ℝ → Matrix V V ℂ} {f : ℝ → V → ℝ}
  {φ : ℝ → Matrix V O ℂ} {t s : ℝ}

lemma Evolves.velocity (g : Evolves J h f φ) (ht : t ∈ J) (i : V) :
    let P := occupied (φ t)
    HasDerivAt (fun u => occupied (φ u) i i) (free (h t) P i + ↑(lap P (f t) i)) t := by
  refine (g.equation ht i i).congr_deriv ?_
  rw [split, Matrix.add_mul, Matrix.mul_add, add_sub_add_comm, Matrix.add_apply,
    density_correction (occupied_hermitian _)]
  rfl

theorem Evolves.tracks (g : Evolves J h f φ) (ho : IsOpen J) (hc : IsPreconnected J)
    (hs : s ∈ J) (ρ : V → ℝ → ℝ) (h0 : ∀ i, occupied (φ s) i i = ↑(ρ i s))
    (hr : ∀ i, ∀ t ∈ J, DifferentiableAt ℝ (ρ i) t)
    (hf : ∀ i, ∀ t ∈ J, let P := occupied (φ t)
      free (h t) P i + ↑(lap P (f t) i) = ↑(deriv (ρ i) t)) (ht : t ∈ J) (i : V) :
    occupied (φ t) i i = ↑(ρ i t) := by
  have hd (u : ℝ) (hu : u ∈ J) :
      HasDerivAt (fun v => occupied (φ v) i i - ↑(ρ i v)) 0 u := by
    exact ((g.velocity hu i).sub (hr i u hu).hasDerivAt.ofReal_comp).congr_deriv
      (sub_eq_zero.mpr (hf i u hu))
  have e := ho.is_const_of_deriv_eq_zero hc
    (f := fun u => occupied (φ u) i i - ↑(ρ i u))
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs
  simpa [h0 i, sub_eq_zero] using e

end
end KS

end DFT.Lattice.TDDFT.Geometric
