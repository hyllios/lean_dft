/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Asymptotic

/-!
# Absence of a uniform inverse for the dimer band

The insulating response vanishes also for nonconstant
fields on successively larger periodic chains.

## Main results

* `inverse_limit` treats an arbitrary combination of cooling and long waves.
* `first_wave` specializes to the first nonconstant lattice harmonic.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Insulator
open Filter Topology

variable {α : Type*} {l : Filter α} {B Q : α → ℝ}

theorem inverse_limit (hb : Tendsto B l atTop) (hq : Tendsto Q l (𝓝 0)) :
    Tendsto (fun k => response (B k) (Q k)) l (𝓝 0) ∧
    Tendsto (fun k => (response (B k) (Q k))⁻¹) l atTop := by
  have ht := relative hb hq
  have ha := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hb
  have hu : Tendsto (fun k => leading (B k) (Q k)) l (𝓝 0) := by
    simpa [leading,Function.comp_def] using ha.add ((hq.pow 2).div_const 8)
  have he : ∀ᶠ k in l, 0 < leading (B k) (Q k) := by
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with k hk
    unfold leading
    positivity
  have hh := ht.mul hu
  rw [mul_zero] at hh
  have hz : Tendsto (fun k => response (B k) (Q k)) l (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [he] with k hk
    exact div_mul_cancel₀ _ hk.ne'
  have hp : ∀ᶠ k in l, 0 < response (B k) (Q k) := by
    filter_upwards [he,ht.eventually (lt_mem_nhds zero_lt_one)] with k hk hp
    simpa only [zero_mul] using (lt_div_iff₀ hk).mp hp
  exact ⟨hz,tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hp⟩)⟩

theorem first_wave {L : α → ℕ} (hb : Tendsto B l atTop) (hl : Tendsto L l atTop) :
    Tendsto (fun k => (response (B k) (π/L k))⁻¹) l atTop :=
  (inverse_limit hb ((tendsto_const_div_atTop_nhds_zero_nat π).comp hl)).2

end Insulator

end

end QM.Finite.Bands.Response
