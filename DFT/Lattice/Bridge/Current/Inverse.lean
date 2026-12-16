/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Weakest

/-!
# Gauge classes at prescribed charges and currents on a ring

Measure the density at each site and the current into its
successor, and fix all hopping magnitudes. Convert these
data into the absolute real bond weights used in the cut test.

## Main results

* `at_most_two` bounds the number of gauge classes.
* `unique_tied` gives uniqueness for a tie in the weakest bonds.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

variable {u v : Fin (n + 1) → ℂ} {ρ t J : Fin (n + 1) → ℝ}

structure Reports (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin (n + 1) → ℂ)
    (ρ t J : Fin (n + 1) → ℝ) : Prop where
  full : ∀ i, u i ≠ 0
  simple : Simple H u
  sparse : Sparse H
  density : ∀ i, ‖u i‖ ^ 2 = ρ i
  magnitude : ∀ i, ‖H i (finRotate _ i)‖ = t i
  flux : ∀ i, current H u (finRotate _ i) i = J i

def weight (ρ t J : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :=
  √(ρ i * t i ^ 2 * ρ (finRotate _ i) - (J i / 2) ^ 2)

lemma Reports.fits (h : Reports K u ρ t J) : Fits (weighted K u) (weight ρ t J) J := by
  have hh := (simple_iff h.full).mp h.simple
  refine ⟨hh, ?_, fun i => ⟨?_, h.flux i⟩⟩
  · intro i j hne hf hb
    rw [weighted, h.sparse i j hne hf hb, mul_zero, zero_mul]
  let l := finRotate _ i
  have he : ‖weighted K u i l‖ ^ 2 = ρ i * t i ^ 2 * ρ l := by
    simp only [weighted, norm_mul, Complex.norm_conj, mul_pow, h.density, l, h.magnitude]
  have hi : J i / 2 = -(weighted K u i l).im := by
    rw [← h.flux i, current, ← hh.1.apply, ← starRingEnd_apply, Complex.conj_im]
    unfold l
    ring
  have hs := Complex.sq_norm_sub_sq_re (weighted K u i l)
  have hc : ρ i * t i ^ 2 * ρ l - (J i / 2) ^ 2 = (weighted K u i l).re ^ 2 := by
    rw [hi, neg_sq, ← he]
    linarith
  change |-(weighted K u i l).re| = √(ρ i * t i ^ 2 * ρ l - (J i / 2) ^ 2)
  rw [hc, Real.sqrt_sq_eq_abs, abs_neg]

lemma Reports.gauged (h : Reports K u ρ t J) (g : Reports G v ρ t J)
    (he : weighted K u = weighted G v) : Gauged K G :=
  partial_gauge h.full (fun i => (h.density i).trans (g.density i).symm) he

theorem at_most_two (hn : 2 ≤ n) {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {w : Fin (n + 1) → ℂ} (h : Reports K u ρ t J) (g : Reports G v ρ t J)
    (f : Reports F w ρ t J) : Gauged K G ∨ Gauged K F ∨ Gauged G F := by
  rcases two_branches hn h.fits g.fits f.fits with e|e|e
  · exact Or.inl (h.gauged g e)
  · exact Or.inr (Or.inl (h.gauged f e))
  exact Or.inr (Or.inr (g.gauged f e))

theorem unique_tied (hn : 2 ≤ n) (h : Reports K u ρ t J) (g : Reports G v ρ t J)
    {p q : Fin (n + 1)} (hp : ∀ i, weight ρ t J p ≤ weight ρ t J i) (he : p ≠ q)
    (hh : weight ρ t J p = weight ρ t J q) : Gauged K G :=
  h.gauged g (tied hn h.fits g.fits hp he hh)

end Ring

end

end DFT.Lattice.Bridge.Current
