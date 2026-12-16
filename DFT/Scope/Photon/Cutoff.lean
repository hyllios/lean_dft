/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Source
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Observable convergence of photon cutoff trials

Compare the energy at neighboring biases before taking the limit.
The trial states may be approximate minimizers and need not be unique.

## Main results

* `cutoff_balance` proves convergence of the inferred photon source.
* `cutoff_pair` gives joint convergence at a differentiable electronic bias.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

variable {t g v j z : ℝ} {s : ℕ → State}

def Ritz (t g v j : ℝ) (s : ℕ → State) :=
  (∀ k, 0 < mass (s k)) ∧ (∀ k, Supported k (s k)) ∧
  Tendsto (fun k => rayleigh t g v j (s k) - cutoffEnergy t g v j k) atTop (𝓝 0)

lemma ritz_energy (h : Ritz t g v j s) :
    Tendsto (fun k => rayleigh t g v j (s k)) atTop (𝓝 (groundEnergy t g v j)) := by
  simpa using h.2.2.add (cutoff_groundEnergy t g v j).2

theorem cutoff_balance (h : Ritz t g v j s) :
    Tendsto (fun k => residual g j (s k)) atTop (𝓝 0) := by
  have he := ((ritz_energy h).sub_const (groundEnergy t g v j)).const_mul 4
  rw [sub_self,mul_zero] at he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds (pow_pos hε 2))] with k hk
  rw [Real.dist_eq,sub_zero]
  have hl := (balance_bound t g v j (h.1 k)).trans_lt hk
  exact (sq_lt_sq.mp hl).trans_eq (abs_of_pos hε)

lemma compare_bias (t g v j a : ℝ) {u : State} (h : 0 < mass u) :
    groundEnergy t g (v-2*g*j+a) 0 - j^2 ≤
      rayleigh t g v j u + a * (densities u).1 := by
  have hh := groundEnergy_le t g (v+a) j h
  rw [eliminate,show v+a-2*g*j = v-2*g*j+a by ring,affine] at hh
  rw [affine t g v j]
  linarith

theorem cutoff_charge (h : Ritz t g v j s)
    (hd : HasDerivAt (fun b => groundEnergy t g b 0) z (v - 2 * g * j)) :
    Tendsto (fun k => (densities (s k)).1) atTop (𝓝 z) := by
  have he := ritz_energy h
  rw [eliminate] at he
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨a,ha,hs⟩ := ((eventually_mem_nhdsWithin).and
      (hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hl))).exists
    change 0 < a at ha
    rw [smul_eq_mul,← div_eq_inv_mul,lt_div_iff₀ ha] at hs
    have hu : groundEnergy t g (v-2*g*j) 0 - j^2 <
        groundEnergy t g (v-2*g*j+a) 0 - j^2 - l*a := by linarith
    filter_upwards [he.eventually (gt_mem_nhds hu)] with k hk
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith [compare_bias t g v j a (h.1 k)]
  intro r hr
  obtain ⟨a,ha,hs⟩ := ((eventually_mem_nhdsWithin).and
    (hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hr))).exists
  change a < 0 at ha
  rw [smul_eq_mul,← div_eq_inv_mul,div_lt_iff_of_neg ha] at hs
  have hu : groundEnergy t g (v-2*g*j) 0 - j^2 <
      groundEnergy t g (v-2*g*j+a) 0 - j^2 - r*a := by linarith
  filter_upwards [he.eventually (gt_mem_nhds hu)] with k hk
  apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr ha.le)
  linarith [compare_bias t g v j a (h.1 k)]

theorem cutoff_pair (h : Ritz t g v j s)
    (hd : HasDerivAt (fun b => groundEnergy t g b 0) z (v - 2 * g * j)) :
    Tendsto (fun k => densities (s k)) atTop (𝓝 (z,-2*g*z-2*j)) := by
  have hz := cutoff_charge h hd
  have hq := ((cutoff_balance h).sub (hz.const_mul (2*g))).sub_const (2*j)
  rw [zero_sub,← neg_mul,← neg_mul] at hq
  refine hz.prodMk_nhds (hq.congr' ?_)
  filter_upwards with k
  simp only [residual,densities]
  ring

end
end DFT.Scope.Photon
