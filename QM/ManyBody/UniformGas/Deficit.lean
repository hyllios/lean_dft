/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Completion

/-!
# An integral lower bound for nonuniform classical gases

## Main results

* `deficit_integrable` and `profile_lower` eliminate the enclosing cube.
  Only the density cap and the profile remain in the estimate.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {ρ : X → ℝ} {c : ℝ}

/-- The change of the four-thirds power when density t is removed from c. -/
def deficit (c t : ℝ) := c ^ (4 / 3 : ℝ) - (c - t) ^ (4 / 3 : ℝ)

private lemma subtract_profile {f : X → ℝ} (h : Profile ρ) (g : Profile f)
    (hi : ρ ≤ f) (ht : ∀ᵐ x, ContinuousAt ρ x) : Profile (f - ρ) := by
  obtain ⟨M, hp, hb⟩ := g.bounded
  refine ⟨fun x ↦ sub_nonneg.mpr (hi x), g.measurable.sub h.measurable,
    g.integrable.sub h.integrable, ⟨M, hp, fun x ↦ (sub_le_self _ (h.nonneg x)).trans (hb x)⟩,
    ?_, ?_⟩
  · obtain ⟨n, hn⟩ := g.mass
    obtain ⟨m, hm⟩ := h.mass
    have hu := integral_mono h.integrable g.integrable hi
    rw [hn, hm] at hu
    refine ⟨n - m, ?_⟩
    simp only [Pi.sub_apply, integral_sub g.integrable h.integrable, hn, hm,
      Nat.cast_sub (show m ≤ n by exact_mod_cast hu)]
  · filter_upwards [g.regular, ht] with x hx hy
    apply lowerSemicontinuousAt_iff.mpr
    intro b hb'
    change b < f x - ρ x at hb'
    obtain ⟨a, ha, ha'⟩ := exists_between (lt_sub_iff_add_lt.mp hb')
    filter_upwards [lowerSemicontinuousAt_iff.mp hx a ha',
      hy.eventually (gt_mem_nhds (show ρ x < a - b by linarith))] with y hf hg
    change b < f y - ρ y
    linarith

private lemma complete_profile (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) (hc : 0 < c) (hb : ∀ x, ρ x ≤ c) :
    ∃ (v : X) (d : ℝ), 0 < d ∧ Profile (flat c (cell v d)) ∧ ρ ≤ flat c (cell v d) ∧
      Profile (flat c (cell v d) - ρ) := by
  let s := c ^ (1 / 3 : ℝ)
  have hp : 0 < s := Real.rpow_pos_of_pos hc _
  obtain ⟨v, k, hk, hi⟩ := enclose hs hp
  have hd : 0 < k / s := by positivity
  have hm : volume.real (cell v (k / s)) * c = ↑(k ^ 3 : ℕ) := by
    simpa only [s, third hc.le, Nat.cast_pow] using cell_mass v k hp
  have g := flat_profile (cell_measurable _ _) (by
    rw [cell_volume _ hd.le]; exact ENNReal.ofReal_ne_top) (cell_full _ hd.le) hc.le hm
  have he : ρ ≤ flat c (cell v (k / s)) := by
    intro x
    by_cases hx : x ∈ cell v (k / s)
    · simpa only [flat, indicator_of_mem hx] using hb x
    · have hz : ρ x = 0 := by_contra fun hn ↦ hx (hi hn)
      simp [flat, hx, hz]
  exact ⟨v, _, hd, g, he, subtract_profile h g he ht⟩

private lemma deficit_eq (h : Profile ρ) {A : Set X} (hi : ρ ≤ flat c A) :
    (fun x ↦ deficit c (ρ x)) =
      (fun x ↦ flat c A x ^ (4 / 3 : ℝ)) - fun x ↦ (flat c A - ρ) x ^ (4 / 3 : ℝ) := by
  funext x
  by_cases hx : x ∈ A
  · simp [flat, deficit, hx]
  have hz : ρ x = 0 := le_antisymm (by simpa [flat, hx] using hi x) (h.nonneg _)
  simp [deficit, hz]

lemma deficit_integrable (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) (hc : 0 < c) (hb : ∀ x, ρ x ≤ c) :
    Integrable (fun x ↦ deficit c (ρ x)) := by
  obtain ⟨_, _, _, g, hi, hg⟩ := complete_profile h hs ht hc hb
  rw [deficit_eq h hi]
  exact g.power.sub hg.power

/-- Lower bound independent of the volume and shape of the enclosing box. -/
theorem profile_lower (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) (hc : 0 < c) (hb : ∀ x, ρ x ≤ c)
    {a : ℝ} (ha : a < bulk * (∫ x, deficit c (ρ x))) :
    ∀ᶠ n in atTop, a < normalized ρ n := by
  obtain ⟨v, d, hd, g, hi, hg⟩ := complete_profile h hs ht hc hb
  apply completion_limit h hg hd hc (v := v) (by rw [add_sub_cancel])
  rw [deficit_eq h hi] at ha
  rw [Pi.sub_def, integral_sub g.power hg.power, flat_integral (cell_measurable _ _),
    Measure.real, cell_volume _ hd.le, ENNReal.toReal_ofReal (by positivity)] at ha
  exact ha

end QM.ManyBody.UniformGas
end
