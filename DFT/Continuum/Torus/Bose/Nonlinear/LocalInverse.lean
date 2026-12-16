/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Estimate

/-!
# Local thermal representability of depletion in a periodic box

## Main results

* `local_representability` solves the nonlinear scalar inverse about each positive
  constant depletion. Uniqueness and stability hold inside the stated ball.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {V U : Fn D} {a r : ℝ}

/-- The nonlinear map retains at least half the lower bound of its derivative
on the chosen ball. -/
theorem Region.stability (h : Region D β c g a r)
    (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hv : InBall r V) (hu : InBall r U) :
    a / 2 * l2 (V-U) ≤ h2 (continuum β c g V - continuum β c g U) := by
  have hvs := hv.bound.trans h.small
  have hus := hu.bound.trans h.small
  have hm := hs_sub
    (continuum_bound hD hb hc hg (small_of_le hD hv.mem hvs) hv.real).1
    (continuum_bound hD hb hc hg (small_of_le hD hu.mem hus) hu.real).1
  have hn := hs_sub (error_mem hD hb hc hg hv.mem hv.real hvs)
    (error_mem hD hb hc hg hu.mem hu.real hus)
  have he : response β c g (V-U) = continuum β c g V - continuum β c g U -
      (error β c g V - error β c g U) := by
    unfold error response
    rw [scale_sub]
    abel
  have hl := h.lower _ (qb_memL2_sub hv.mem hu.mem)
  rw [he] at hl
  have h1 := hl.trans (h2_sub hm hn)
  have h2' := (error_lipschitz hD hb hc hg h.size h.small hv.mem hu.mem hv.real hu.real
    hv.bound hu.bound).trans (mul_le_mul_of_nonneg_right h.lip (l2_nonneg _))
  linarith

/-- Fourier data of a constant background plus a prescribed depletion variation. -/
def target (d : ℝ) (u : Fn D) : Fn D :=
  fun q ↦ (if q = 0 then (d : ℂ) else 0) + u q

/-- Local inverse for a fixed scalar background. The definition of the continuum
map uses the full net of plane-wave cutoffs, with no restriction on their shape. -/
theorem Region.represent (h : Region D β c g a r)
    (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    {u : Fn D} (hm : MemHsB 2 u) (hr : IsReal u) (hs : h2 u ≤ a * r / 2) :
    ∃! V : Fn D, InBall r V ∧ continuum β c g V = target (uniformDensity D β c g) u := by
  have he : target (uniformDensity D β c g) u = continuum β c g 0 + u := by
    funext p
    rw [Pi.add_apply, uniform_reference hD hb hc hg]
    rfl
  rw [he]
  exact h.local_inverse hD hb hc hg hm hr hs

/-- Around any prescribed positive constant depletion d, all sufficiently small
real H² changes are realized by a unique nearby real L² potential. -/
theorem local_representability (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c)
    {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ, 0 < g ∧ uniformDensity D β c g = d ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 < L ∧
        (∀ V : Fn D, InBall ρ V → Small c g V) ∧
        (∀ u : Fn D, MemHsB 2 u → IsReal u → h2 u ≤ δ →
          ∃! V : Fn D, InBall ρ V ∧ continuum β c g V = target d u) ∧
        (∀ V U : Fn D, InBall ρ V → InBall ρ U →
          l2 (V-U) ≤ L * h2 (continuum β c g V - continuum β c g U)) := by
  obtain ⟨g,⟨hg,he⟩,_⟩ := uniform_inverse hD hb hc hd
  obtain ⟨a,r,h⟩ := region_exists hD hb hc hg
  have ha := h.pos
  have hr := h.size
  refine ⟨g,hg,he,a * r / 2,by positivity,r,hr,(a / 2)⁻¹,by positivity,
    fun _ hv ↦ small_of_le hD hv.mem (hv.bound.trans h.small),?_,?_⟩
  · rw [← he]
    exact fun _ ↦ h.represent hD hb hc hg
  · intro V U hv hu
    exact (le_inv_mul_iff₀ (half_pos ha)).mpr (h.stability hD hb hc hg hv hu)

end DFT.Continuum.Torus.Bose.Box
