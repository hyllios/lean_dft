/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Source
import DFT.Lattice.Bridge.Staggered.Pinning

/-!
# Uniqueness beyond the staggered source line

Equality of the local data fixes the thermal response along
the difference of the Hamiltonians. To remove the possible
scalar shift, translate the equality to the pinned endpoint.

## Main results

* `thermal_unique` fixes both potentials and both complex pair coefficients.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Finite

variable {v w e r β : ℝ} {a b : ℂ} {ρ σ : Op}

private lemma local_trace (h : Fit ρ r) (g : Fit σ r) (l : ℝ) :
    (ρ * (reference v w a b - line l)).trace =
      (σ * (reference v w a b - line l)).trace := by
  simp only [reference,line,drive,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,trace_add,
    trace_sub,trace_smul,smul_eq_mul,trace_adj h.density.1.isHermitian,
    trace_adj g.density.1.isHermitian,h.left,g.left,h.right,g.right,
    h.pairLeft,g.pairLeft,h.pairRight,g.pairRight]
  ring

private lemma translate {l : ℝ} (he : reference v w a b - line l = (e : ℂ) • (1 : Op)) :
    residual v w (a+l-1) (b-l+1) (e-2) = shifted 1 := by
  rw [endpoint, residual, Complex.ofReal_sub, Complex.ofReal_ofNat,sub_smul, ← he]
  simp only [reference,line,drive,star_add,star_sub,star_one,Complex.star_def,Complex.conj_ofReal]
  module

theorem thermal_unique (hr : 0 < r) (hs : r < 1 / 2) (hb : 0 < β)
    (h : Fit (gibbs (reference v w a b) β) r) :
    v = 0 ∧ w = 0 ∧ a = -(strength r β : ℂ) ∧ b = strength r β := by
  let l := strength r β
  have hh := reference_herm v w a b
  have hk := line_herm l
  have hg := gibbs_eq_of_response_eq hh hk hb
    (congrArg Complex.re (local_trace (v := v) (w := w) (a := a) (b := b)
      h (source_fit hr hs hb) l))
  obtain ⟨e,he⟩ := scalar_of_gibbs_eq hh hk hb hg
  have ht := translate he
  have hp := pinned (v := v) (w := w) (a := a+l-1) (b := b-l+1) (e := e-2)
    hr hs (mixture_fit hr.le hs.le) (by rw [ht]; exact positive le_rfl)
    (by rw [ht,trace_mul_comm,mixture_ground,trace_zero])
  obtain ⟨hv,hw,ha,hb',_⟩ := hp
  refine ⟨hv,hw,?_,?_⟩
  · change a = -(l : ℂ)
    linear_combination ha
  change b = (l : ℂ)
  linear_combination hb'

end

end DFT.Lattice.Bridge.Staggered
