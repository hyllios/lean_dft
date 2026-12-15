/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HubbardDimerResponse

/-!
# Dynamical Hartree–exchange–correlation kernel of the asymmetric dimer

The variable z is squared frequency. The zero of the interacting response
is a pole of the kernel. Response residues use physical frequency.

## Main results

* `kernel_unique` solves the scalar Dyson equation at every regular argument.
* `kernel_residue` exhibits the simple pole between the two transitions.
* `dressed_residues` recovers the two positive-frequency residues.
-/

namespace DFT.Lattice.Bridge.HubbardDimer.Response

open Filter Topology
noncomputable section

/-- Zero of the interacting response in squared frequency. -/
def antiresonance : ℝ := 419 / 36

private def strength : ℝ := 2 * gap * (187 / 98)

private lemma strength_pos : 0 < strength := by
  unfold strength gap
  positivity

private lemma gap_sq : gap ^ 2 = 392 / 187 := by
  unfold gap
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Full scalar kernel in the site-imbalance convention. -/
def kernel (z : ℝ) : ℝ :=
  (z - gap ^ 2) / strength - 7 / 36 *
    (z + antiresonance - 4 - 49 / 4 +
      (antiresonance - 4) * (antiresonance - 49 / 4) / (z - antiresonance))

private lemma factored {z : ℝ} (h₁ : z ≠ 4) (h₂ : z ≠ 49 / 4) :
    interactingResponse z = (36 / 7) * (z - antiresonance) / ((z - 4) * (z - 49 / 4)) := by
  rw [(response_formulas z).1]
  unfold antiresonance
  have h : z * 4 - 49 ≠ 0 := by intro e; exact h₂ (by linarith)
  field_simp [h, sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₂]
  ring

theorem response_zero : interactingResponse antiresonance = 0 := by
  rw [factored (by norm_num [antiresonance]) (by norm_num [antiresonance])]
  simp

/-- Every solution of the scalar Dyson equation agrees with the kernel. -/
theorem kernel_unique {z : ℝ} (h₁ : z ≠ 4) (h₂ : z ≠ 49 / 4) (hg : z ≠ gap ^ 2)
    (ha : z ≠ antiresonance) (f : ℝ) :
    interactingResponse z = ksResponse z + ksResponse z * f * interactingResponse z ↔
      f = kernel z := by
  have hs := strength_pos.ne'
  have hk : ksResponse z = strength / (z - gap ^ 2) := (response_formulas z).2
  have hk0 : ksResponse z ≠ 0 := hk ▸ div_ne_zero hs (sub_ne_zero.mpr hg)
  have hi : interactingResponse z ≠ 0 := by
    rw [factored h₁ h₂]
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha))
      (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
  have inv : kernel z = (ksResponse z)⁻¹ - (interactingResponse z)⁻¹ := by
    rw [hk, factored h₁ h₂, kernel, inv_div, inv_div]
    congr 1
    field_simp [sub_ne_zero.mpr ha]
    ring
  rw [inv]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · rintro rfl
    field_simp
    ring

/-- Residue with respect to squared frequency. -/
theorem kernel_residue :
    Tendsto (fun z => (z - antiresonance) * kernel z) (𝓝[≠] antiresonance)
      (𝓝 (7 / 36 * (antiresonance - 4) * (49 / 4 - antiresonance))) ∧
    0 < (7 / 36 * (antiresonance - 4) * (49 / 4 - antiresonance)) := by
  refine ⟨?_, by norm_num [antiresonance]⟩
  let F (z : ℝ) := (z - antiresonance) *
    ((z - gap ^ 2) / strength - 7 / 36 * (z + antiresonance - 4 - 49 / 4)) +
    7 / 36 * (antiresonance - 4) * (49 / 4 - antiresonance)
  have hc : Continuous F := by unfold F; fun_prop
  have h := (hc.tendsto antiresonance).mono_left (nhdsWithin_le_nhds
    (s := {antiresonance}ᶜ))
  simp only [F, sub_self, zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ antiresonance at hz
  unfold kernel
  field_simp [sub_ne_zero.mpr hz]
  ring

private lemma dressed_eq {z : ℝ} (h₁ : z ≠ 4) (h₂ : z ≠ 49 / 4) (hg : z ≠ gap ^ 2)
    (ha : z ≠ antiresonance) :
    ksResponse z / (1 - kernel z * ksResponse z) = interactingResponse z := by
  have h := (kernel_unique h₁ h₂ hg ha (kernel z)).2 rfl
  have hmul : interactingResponse z * (1 - kernel z * ksResponse z) = ksResponse z := by
    linear_combination h
  apply (div_eq_iff _).2 hmul.symm
  intro he
  rw [he, mul_zero, (response_formulas z).2] at hmul
  exact (div_ne_zero strength_pos.ne' (sub_ne_zero.mpr hg)) hmul.symm

private lemma near_transition {d : ℝ} (hd : d = 2 ∨ d = 7 / 2) :
    ∀ᶠ ω in 𝓝[≠] d, ksResponse (ω ^ 2) / (1 - kernel (ω ^ 2) * ksResponse (ω ^ 2)) =
      interactingResponse (ω ^ 2) := by
  have hpos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have avoid (a : ℝ) (ha : d ^ 2 ≠ a) : ∀ᶠ ω in 𝓝[≠] d, ω ^ 2 ≠ a :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually (eventually_ne_nhds ha)
  have hg : d ^ 2 ≠ gap ^ 2 := by rw [gap_sq]; rcases hd with rfl | rfl <;> norm_num
  have ha : d ^ 2 ≠ antiresonance := by rcases hd with rfl | rfl <;> norm_num [antiresonance]
  have hother := avoid (if d = 2 then 49 / 4 else 4) (by
    rcases hd with rfl | rfl <;> norm_num)
  filter_upwards [avoid _ hg, avoid _ ha, hother, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hpos)] with ω h₁ h₂ h₃ h₄ h₅
  change ω ≠ d at h₄
  have hw : ω ^ 2 ≠ d ^ 2 := fun he => h₄ (by nlinarith)
  rcases hd with rfl | rfl
  · norm_num at hw h₃
    exact dressed_eq hw h₃ h₁ h₂
  · norm_num at hw h₃
    exact dressed_eq h₃ hw h₁ h₂

/-- Both bright excitations of the interacting dimer are restored. -/
theorem dressed_residues :
    let χ := fun ω : ℝ => ksResponse (ω ^ 2) / (1 - kernel (ω ^ 2) * ksResponse (ω ^ 2))
    Tendsto (fun ω => (ω - 2) * χ ω) (𝓝[≠] 2) (𝓝 (25 / 21)) ∧
    Tendsto (fun ω => (ω - 7 / 2) * χ ω) (𝓝[≠] (7 / 2)) (𝓝 (8 / 147)) := by
  refine ⟨frequency_residues.1.congr' ?_, frequency_residues.2.1.congr' ?_⟩
  · filter_upwards [near_transition (d := 2) (.inl rfl)] with ω h using congrArg _ h.symm
  · filter_upwards [near_transition (d := 7 / 2) (.inr rfl)] with ω h using congrArg _ h.symm

end
end DFT.Lattice.Bridge.HubbardDimer.Response
