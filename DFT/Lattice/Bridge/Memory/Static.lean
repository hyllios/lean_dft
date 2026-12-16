/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Memory.Electronic

/-!
# Intensity error of a static fit to the asymmetric dimer

## Main results

* `static_fit` gives the residues at both interacting frequencies after
  moving the single Kohn–Sham line to the lower transition.
-/

namespace DFT.Lattice.Bridge.Memory

noncomputable section
open Filter Topology HubbardDimer.Response

/-- Frequency-independent correction fitted to the lower line. -/
def fit : ℝ := (4 - gap ^ 2) / strength

def fitted (ω : ℝ) : ℝ := ksResponse (ω ^ 2) / (1 - fit * ksResponse (ω ^ 2))

private lemma gap_sq : gap ^ 2 = 392/187 := by
  change (14 * Real.sqrt 2 / Real.sqrt 187) ^ 2 = _
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

lemma fitted_eq {ω : ℝ} (hb : ω ^ 2 ≠ gap ^ 2) (hs : ω ^ 2 ≠ 4) :
    fitted ω = strength / (ω ^ 2 - 4) := by
  have he : gap ^ 2 + fit * strength = 4 := by
    rw [fit, div_mul_cancel₀ _ strength_pos.ne']
    ring
  rw [fitted, dressed_ks _ _ hb (by rw [← he] at hs; exact hs)]
  change strength / (ω ^ 2 - (gap ^ 2 + fit * strength)) = _
  rw [he]

/-- The lower line is too strong and the higher one is absent. -/
theorem static_fit :
    Tendsto (fun ω => (ω-2) * fitted ω) (𝓝[≠] 2) (𝓝 (strength/4)) ∧
    25/21 < strength/4 ∧
    Tendsto (fun ω => (ω-7/2) * fitted ω) (𝓝[≠] (7/2)) (𝓝 0) := by
  have avoid {x a : ℝ} (h : x ^ 2 ≠ a) : ∀ᶠ ω in 𝓝[≠] x, ω ^ 2 ≠ a :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually (eventually_ne_nhds h)
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun ω : ℝ => strength / (ω+2)) 2 := by
      fun_prop (disch := norm_num)
    have h := hc.continuousWithinAt (s := {(2:ℝ)}ᶜ) |>.tendsto
    norm_num at h
    apply h.congr'
    filter_upwards [avoid (a := gap ^ 2) (by rw [gap_sq]; norm_num), self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 2))]
      with ω hb hn hp
    change ω ≠ 2 at hn
    have hs : ω ^ 2 ≠ 4 := by intro e; exact hn (by nlinarith)
    rw [fitted_eq hb hs, show ω ^ 2 - 4 = (ω-2)*(ω+2) by ring]
    field_simp [sub_ne_zero.mpr hn]
  · have hg : 0 < gap := by unfold gap; positivity
    have hl : 4/3 < gap := by nlinarith [gap_sq]
    unfold strength
    linarith
  · have hc : ContinuousAt (fun ω : ℝ => (ω-7/2) * (strength / (ω ^ 2-4))) (7/2) := by
      fun_prop (disch := norm_num)
    have h := hc.continuousWithinAt (s := {(7/2:ℝ)}ᶜ) |>.tendsto
    simp only [sub_self, zero_mul] at h
    apply h.congr'
    filter_upwards [avoid (a := gap ^ 2) (by rw [gap_sq]; norm_num),
      avoid (a := 4) (by norm_num)] with ω hb hs
    rw [fitted_eq hb hs]

end
end DFT.Lattice.Bridge.Memory
