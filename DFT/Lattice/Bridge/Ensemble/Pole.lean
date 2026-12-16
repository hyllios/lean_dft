/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HubbardDimerKernel

/-!
# Response zero and kernel residue for a pair of lines

The variable z is squared frequency. The inverse reference response
can be any function continuous at the interacting response zero.

## Main results

* `TwoLines.unique_zero` locates the zero strictly between the poles.
* `TwoLines.residue_limit` computes the kernel residue.
* `TwoLines.collision` follows a vanishing line to second order.
-/

namespace DFT.Lattice.Bridge.Ensemble

noncomputable section
open Real Filter Topology

structure TwoLines where
  A : ℝ
  B : ℝ
  S : ℝ
  T : ℝ

namespace TwoLines

variable (f : TwoLines)

def response (z : ℝ) := f.S / (z - f.A) + f.T / (z - f.B)
def zero := (f.S * f.B + f.T * f.A) / (f.S + f.T)
def residue := (f.zero - f.A) * (f.B - f.zero) / (f.S + f.T)

def Active := f.A < f.B ∧ 0 < f.S ∧ 0 < f.T

lemma distances (h : 0 < f.S + f.T) :
    f.zero - f.A = f.S * (f.B - f.A) / (f.S + f.T) ∧
    f.B - f.zero = f.T * (f.B - f.A) / (f.S + f.T) := by
  unfold zero
  constructor <;> field_simp <;> ring

lemma between (h : f.Active) : f.A < f.zero ∧ f.zero < f.B := by
  obtain ⟨hl,hs,ht⟩ := h
  have hd := sub_pos.mpr hl
  rw [← sub_pos, ← sub_pos (a := f.B), (f.distances (by positivity)).1,
    (f.distances (by positivity)).2]
  constructor <;> positivity

lemma factor (h : f.Active) {z : ℝ} (ha : z ≠ f.A) (hb : z ≠ f.B) :
    f.response z = (f.S + f.T) * (z-f.zero) / ((z-f.A)*(z-f.B)) := by
  have hs := add_pos h.2.1 h.2.2
  unfold response zero
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb]
  ring

theorem unique_zero (h : f.Active) :
    f.zero ∈ Set.Ioo f.A f.B ∧ f.response f.zero = 0 ∧
      ∀ z, z ≠ f.A → z ≠ f.B → f.response z = 0 → z = f.zero := by
  have hh := f.between h
  refine ⟨hh,?_,?_⟩
  · rw [factor f h hh.1.ne' hh.2.ne]; simp
  intro z ha hb hz
  rw [factor f h ha hb, div_eq_zero_iff, mul_eq_zero] at hz
  exact sub_eq_zero.mp ((hz.resolve_right (mul_ne_zero (sub_ne_zero.mpr ha)
    (sub_ne_zero.mpr hb))).resolve_left (add_pos h.2.1 h.2.2).ne')

theorem residue_limit (h : f.Active) {K : ℝ → ℝ} (hk : ContinuousAt K f.zero) :
    Tendsto (fun z => (z-f.zero) * (K z - 1 / f.response z))
      (𝓝[≠] f.zero) (𝓝 f.residue) ∧ 0 < f.residue := by
  have hh := f.between h
  have hs := add_pos h.2.1 h.2.2
  refine ⟨?_,div_pos (mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)) hs⟩
  have hc : ContinuousAt (fun z => (z-f.zero) * K z + (z-f.A)*(f.B-z)/(f.S+f.T)) f.zero :=
    (continuousAt_id.sub continuousAt_const |>.mul hk).add (by fun_prop)
  have he := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {f.zero}ᶜ))
  simp only [sub_self, zero_mul, zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hh.1 hh.2)]
    with z hz hI
  change z ≠ f.zero at hz
  rw [factor f h hI.1.ne' hI.2.ne]
  field_simp [sub_ne_zero.mpr hz]
  ring

theorem collision (g : ℝ → TwoLines) (s a b r : ℝ) (hs : 0 < s)
    (hS : Tendsto (fun v => (g v).S) (𝓝[≠] 0) (𝓝 s))
    (hT : Tendsto (fun v => (g v).T / v ^ 2) (𝓝[≠] 0) (𝓝 r))
    (hA : Tendsto (fun v => (g v).A) (𝓝[≠] 0) (𝓝 a))
    (hB : Tendsto (fun v => (g v).B) (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun v => ((g v).B - (g v).zero) / v^2)
      (𝓝[≠] 0) (𝓝 ((b-a)*r/s)) ∧
    Tendsto (fun v => (g v).residue / v^2)
      (𝓝[≠] 0) (𝓝 ((b-a)^2*r/s^2)) := by
  have hv : Tendsto (fun v : ℝ => v) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun v => (g v).T) (𝓝[≠] 0) (𝓝 0) := by
    have hh := hT.mul (hv.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv'
    exact div_mul_cancel₀ _ (pow_ne_zero _ hv')
  have hd := hS.add ht
  rw [add_zero] at hd
  have hp := hd.eventually (lt_mem_nhds hs)
  have h₁ := ((hB.sub hA).mul hT).div hd hs.ne'
  constructor
  · apply h₁.congr'
    filter_upwards [hp] with v hv'
    simp only [Pi.div_apply]
    rw [((g v).distances hv').2]
    ring
  · have h₂ := (((hS.mul (hB.sub hA)).div hd hs.ne').mul h₁).div hd hs.ne'
    rw [show s * (b-a) / s * ((b-a)*r/s) / s = (b-a)^2*r/s^2 by field_simp] at h₂
    apply h₂.congr'
    filter_upwards [hp] with v hv'
    simp only [Pi.div_apply]
    rw [residue, ((g v).distances hv').1, ((g v).distances hv').2]
    ring

end TwoLines
end

end DFT.Lattice.Bridge.Ensemble
