/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Localized

/-!
# An interval of chemical potentials at half filling

The test against arbitrary number sectors uses only the norm of
hopping and a count of the forced doublons. In particular no
assumption about convexity of the ground sequence is needed.

## Main results

* `plateau` excludes every other particle number simultaneously.
* `charge_gap` bounds the fundamental gap from above and below.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

variable {t : Bonds M} {U E μ : ℝ}

theorem plateau (h0 : ∀ i, t i i = 0) (he : Ground t U M E)
    (hl : scale t < μ) (hr : μ < U - scale t)
    {N : ℕ} (hne : N ≠ M) {p : State M} (hp : p ∈ Sector M N) (hn : ‖p‖ = 1) :
    E - μ*M < energy t U p - μ*N := by
  have hk : 0 ≤ scale t := norm_nonneg _
  have hu : 0 ≤ U := by linarith
  have hf := sector_floor t hu hp
  rw [hn,one_pow,mul_one] at hf
  have hz := neutral_trial h0 he
  rcases lt_or_gt_of_ne hne with hs|hs
  · rw [Nat.sub_eq_zero_of_le hs.le,Nat.cast_zero] at hf
    have hc : (N : ℝ)+1 ≤ M := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_left hc (hk.trans hl.le)]
  · rw [Nat.cast_sub hs.le] at hf
    have hc : (M : ℝ)+1 ≤ N := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ U-μ by linarith)]

theorem charge_gap (hm : 0 < M) (h0 : ∀ i, t i i = 0) (hu : 0 ≤ U) {L R : ℝ}
    (hl : Ground t U (M - 1) L) (he : Ground t U M E) (hr : Ground t U (M + 1) R) :
    |R+L-2*E-U| ≤ 2*scale t := by
  have hL := ground_floor hu hl
  have hE := ground_floor hu he
  have hR := ground_floor hu hr
  rw [show M-1-M = 0 by omega,Nat.cast_zero] at hL
  rw [Nat.sub_self,Nat.cast_zero] at hE
  rw [show M+1-M = 1 by omega,Nat.cast_one] at hR
  obtain ⟨hl',hr'⟩ := adjacent_trials hm h0 hl hr
  exact abs_le.mpr ⟨by linarith [neutral_trial h0 he],by linarith⟩

end

end QM.ManyBody.Exchange
