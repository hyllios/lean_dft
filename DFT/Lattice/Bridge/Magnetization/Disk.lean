/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Radius

/-!
# Two opposite coherences fill the disk

The two pure ground states used here have exactly the requested
spin populations. Only the relative phase needs to change.

## Main results

* `two_states` realizes every point in the disk.
* `diagonal` exhibits the failure of pure representability.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable {M : ℝ} {w : ℂ}

lemma diameter {R : ℝ} (hr : ‖w‖ ≤ R) :
    ∃ (a : ℝ) (v : ℂ), a ∈ Set.Icc (0 : ℝ) 1 ∧ ‖v‖ = R ∧
      (a : ℂ) * v + (1 - (a : ℂ)) * (-v) = w := by
  rcases (norm_nonneg w).trans hr |>.eq_or_lt with he|he
  · have hw : w = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg w))
    exact ⟨0,0,⟨le_rfl,zero_le_one⟩,by simp [he],by simp [hw]⟩
  let a := (1 + ‖w‖ / R) / 2
  obtain ⟨u,hu,hw⟩ := Complex.exists_norm_mul_eq_self w
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := (div_le_one he).mpr hr
    exact ⟨by unfold a; positivity,by unfold a; linarith⟩
  have hh : (2 * a - 1) * R = ‖w‖ := by
    unfold a
    field_simp
    ring
  refine ⟨a,u * R,ha,by rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_of_nonneg he.le],?_⟩
  have hc := congrArg Complex.ofReal hh
  push_cast at hc
  linear_combination u * hc + hw

theorem two_states (ht : 0 < t) (hu : 0 < U) (hd : Disk t U h M w) :
    ∃ (a : ℝ) (s r : Sector), a ∈ Set.Icc (0 : ℝ) 1 ∧ Upper t U h s ∧ Upper t U h r ∧
      total s = M ∧ total r = M ∧ coherence r = -coherence s ∧
      (a : ℂ) * coherence s + (1 - (a : ℂ)) * coherence r = w := by
  obtain ⟨hm,he⟩ := hd
  have hp := mix_positive t U h
  let R := √(M * (1 - M) / (2 * mixing t U h))
  have hr : ‖w‖ ≤ R := Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).mpr
    (by rwa [mul_comm]))
  obtain ⟨a,v,ha,hv,hw⟩ := diameter hr
  have hh : 2 * mixing t U h * ‖v‖ ^ 2 = M * (1 - M) := by
    rw [hv]
    unfold R
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2)) (by positivity)),
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨s,hs,hm₁,hv₁⟩ := (pure_iff ht hu).mpr ⟨hm,hh⟩
  obtain ⟨r,hr,hm₂,hv₂⟩ := (pure_iff ht hu (w := -v)).mpr ⟨hm,by rw [norm_neg,hh]⟩
  exact ⟨a,s,r,ha,hs,hr,hm₁,hm₂,by rw [hv₁,hv₂],by rw [hv₁,hv₂,hw]⟩

theorem diagonal (ht : 0 < t) (hu : 0 < U) (h : ℝ) (h₀ : 0 < M) (h₁ : M < 1) :
    Disk t U h M 0 ∧ ¬ Pure t U h M 0 := by
  have hp := mul_pos h₀ (sub_pos.mpr h₁)
  rw [pure_iff ht hu]
  simp [Disk,h₀.le,h₁.le,hp.le,hp.ne]

end

end DFT.Lattice.Bridge.Magnetization
