/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Kinetic

/-!
# Sharp mixing thresholds and the spurious density cycle

The onset for the undamped ground-state update coincides with
the spin instability scale of the dimer. This oscillation occurs
in the spin-restricted charge channel.

## Main results

* `all_converge` is necessary and sufficient for all initial data.
* `cold_cycle` computes the amplitude and compares both energies.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}

theorem all_converge (ht : 0 < t) (hk : 0 < K) (hp : Population p)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ x, |x| ≤ 1 → Tendsto (orbit (ratio t K p) a x) atTop (𝓝 0)) ↔
      a * (1 + K * p t / t) ≤ 2 := by
  have hq := dimer_law ht hk hp
  rw [← origin_ratio ht K p]
  refine ⟨fun h => ?_,fun hh x hx => stable hq ha hx hh⟩
  by_contra! hh
  obtain ⟨r,⟨hr,he⟩,_⟩ := radius hq ha hh
  have hm := h r (by rw [abs_of_pos hr.1]; exact hr.2.le)
  have hc : ∀ n, |orbit (ratio t K p) a r n| = r := by
    intro n
    induction n with
    | zero => exact abs_of_pos hr.1
    | succ n ih =>
      rw [next,abs_step,ih,target_fixed (show Target (ratio t K p) a r from
        ⟨⟨hr.1.le,hr.2.le⟩,he.le,.inr he⟩),abs_of_pos hr.1]
  have hl := tendsto_nhds_unique hm.abs (tendsto_const_nhds.congr (fun n => (hc n).symm))
  exact hr.1.ne (by simpa using hl)

theorem undamped (ht : 0 < t) (hk : 0 < K) :
    (∀ x, |x| ≤ 1 → Tendsto (orbit (ratio t K (fun _ => 1)) 1 x) atTop (𝓝 0)) ↔
    2 * K ≤ 2 * t := by
  rw [all_converge ht hk cold ⟨zero_lt_one,le_rfl⟩,mul_one,one_mul]
  constructor
  · intro h
    linarith [(div_le_one ht).mp (show K / t ≤ 1 by linarith)]
  intro h
  linarith [(div_le_one ht).mpr (show K ≤ t by linarith)]

def swing (t K a : ℝ) := √((a / (2 - a)) ^ 2 - (t / K) ^ 2)

lemma swing_eq (ht : 0 < t) (hk : 0 < K) (ha : a ≤ 1) (hx : 0 < x)
    (he : a * (1 + ratio t K (fun _ => 1) x) = 2) : swing t K a = x := by
  have hp := energy_pos ht (K * x)
  have hd : 0 < 2 - a := by linarith
  rw [ratio] at he
  field_simp at he
  have hh : a / (2 - a) = energy t (K * x) / K := by
    rw [div_eq_div_iff hd.ne' hk.ne']
    linarith
  have hf : (a / (2 - a)) ^ 2 - (t / K) ^ 2 = x ^ 2 := by
    rw [hh,div_pow,div_pow,gap_sq]
    field_simp
    ring
  rw [swing,hf,Real.sqrt_sq hx.le]

theorem cold_cycle (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hh : 2 < a * (1 + K / t)) :
    let r := swing t K a
    let G := step (ratio t K (fun _ => 1)) a
    r ∈ Set.Ioo (0 : ℝ) 1 ∧ G r = -r ∧ G (-r) = r ∧ K * (-r) ≠ K * r ∧
      restricted t K (-r) = restricted t K r ∧ restricted t K 0 < restricted t K r := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := radius (dimer_law ht hk cold) ha
    (by rwa [origin_ratio ht,mul_one])
  obtain ⟨hl,hu⟩ := cycle hr.1 he
  rw [swing_eq ht hk ha.2 hr.1 he]
  exact ⟨hr,hl,hu,by nlinarith [mul_pos hk hr.1],even_energy _ _ _,
    restricted_min ht hk hr.1.ne'⟩

end

end DFT.Lattice.Bridge.Mixing
