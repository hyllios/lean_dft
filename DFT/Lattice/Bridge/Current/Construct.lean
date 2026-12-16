/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Inverse
import DFT.Lattice.Bridge.Current.Second

/-!
# Realizing the alternative in the original orbital gauge

Use the original orbital at every site. Equal absolute real
weights and physical currents imply equal hopping magnitudes.

## Main results

* `construct` turns any compatible reduced matrix into a physical solution.
* `diagonal_change` computes the potential change at the endpoints.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

variable {u v x : Fin (n + 1) → ℂ} {ρ t J : Fin (n + 1) → ℝ} {p : Fin (n + 1)}

lemma equal_norm {A : Fin (n + 1) → ℝ} (hk : Fits K A J) (hg : Fits G A J)
    (i : Fin (n + 1)) : ‖K i (finRotate _ i)‖ = ‖G i (finRotate _ i)‖ := by
  let l := finRotate _ i
  have he : |(K i l).re| = |(G i l).re| := by
    simpa only [realBond, abs_neg, l] using ((hk.2.2 i).1.trans (hg.2.2 i).1.symm)
  have hi : (K i l).im = (G i l).im := by
    have hh := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      ((hk.2.2 i).2.trans (hg.2.2 i).2.symm)
    rw [← hk.1.1.apply, ← hg.1.1.apply]
    simp only [← starRingEnd_apply, Complex.conj_im, l, hh]
  have hr := congrArg (fun r : ℝ => r ^ 2) he
  simp only [sq_abs] at hr
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hh := Complex.sq_norm_sub_sq_re (K i l)
  rw [hr, hi] at hh
  change ‖K i l‖ ^ 2 = ‖G i l‖ ^ 2
  linarith [Complex.sq_norm_sub_sq_re (G i l)]

theorem construct (h : Reports K u ρ t J) (hg : Fits G (weight ρ t J) J) :
    Reports (realize G u) u ρ t J := by
  refine ⟨h.full, (realization h.full).mpr hg.1, ?_, h.density, ?_, ?_⟩
  · intro i j he hf hb
    rw [realize, hg.2.1 i j he hf hb, zero_div]
  · intro i
    have he := equal_norm hg h.fits i
    calc
      _ = ‖realize (weighted K u) u i (finRotate _ i)‖ := by
        rw [realize, realize, norm_div, norm_div, he]
      _ = _ := by rw [realize_weighted h.full, h.magnitude]
  intro i
  rw [current, weighted_realize h.full, (hg.2.2 i).2]

theorem diagonal_change (hu : ∀ i, u i ≠ 0) (hn : 2 ≤ n) (K : Matrix
    (Fin (n + 1)) (Fin (n + 1)) ℂ) (p i : Fin (n + 1)) (hi : i = p ∨ i = finRotate _ p) :
    realize (reverse (weighted K u) p) u i i =
      K i i - Complex.ofReal (2 * realBond (weighted K u) p / ‖u i‖ ^ 2) := by
  have hs : source p (finRotate _ p) i * source p (finRotate _ p) i = 1 := by
    rcases hi with rfl|rfl <;>
      simp [-finRotate_apply, source, step_ne hn _, (step_ne hn _).symm]
  have he : conj (u i) * u i = ↑(‖u i‖ ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hh : weighted K u i i / (conj (u i) * u i) = K i i :=
    congrFun (congrFun (realize_weighted hu K) i) i
  rw [realize, reverse, subtractBond, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, hs, mul_one, sub_div, hh, he, Complex.ofReal_div]

end Ring

end

end DFT.Lattice.Bridge.Current
