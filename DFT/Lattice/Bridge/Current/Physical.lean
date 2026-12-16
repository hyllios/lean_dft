/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Construct

/-!
# An exact current-density inverse test on the ring

The sign reversal keeps the orbital, physical currents and
hopping magnitudes. Its changed diagonal prevents site-gauge
equivalence.

## Main results

* `second_solution` characterizes a second gauge class by one linear solve.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

variable {u v x : Fin (n + 1) → ℂ} {ρ t J : Fin (n + 1) → ℝ} {p : Fin (n + 1)}

lemma gauge_diagonal (hg : Gauged K G) (i : Fin (n + 1)) : G i i = K i i := by
  obtain ⟨z,hz,he⟩ := hg
  rw [he, mul_comm (z i), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hz, one_pow, Complex.ofReal_one, mul_one]

theorem second_solution (hn : 2 ≤ n) (h : Reports K u ρ t J)
    (hp : ∀ i, weight ρ t J p ≤ weight ρ t J i) (ha : 0 < realBond (weighted K u) p)
    (hx : weighted K u *ᵥ x = source p (finRotate _ p)) :
    (∃ G v, Reports G v ρ t J ∧ ¬ Gauged K G) ↔
      2 * realBond (weighted K u) p * form (weighted K u) x < 1 := by
  constructor
  · rintro ⟨G,v,hg,he⟩
    apply (second_iff hn h.fits hp ha hx).mp
    exact ⟨weighted G v, hg.fits, fun hh => he (h.gauged hg hh.symm)⟩
  intro he
  have hv : Valid (reverse (weighted K u) p) :=
    (stability h.fits.1 (step_ne hn p) hx (show 0 ≤ 2 * realBond (weighted K u) p by
      positivity)).mpr he
  refine ⟨_, u, construct h (reverse_fits hn h.fits hv), ?_⟩
  intro hg
  have hh := gauge_diagonal hg p
  rw [diagonal_change h.full hn K p p (.inl rfl), sub_eq_self, Complex.ofReal_eq_zero] at hh
  have hu := norm_pos_iff.mpr (h.full p)
  exact (show 0 < 2 * realBond (weighted K u) p / ‖u p‖ ^ 2 by positivity).ne' hh

end Ring

end

end DFT.Lattice.Bridge.Current
