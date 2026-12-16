/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Coordinates

/-!
# Monotonicity of the two dimer coordinates

The root and the auxiliary gap are increasing functions of
the absolute ratio. Multiplying by the signed ratio gives
strict monotonicity on the full open interval.

## Main results

* `increasing` orders the charges.
* `decreasing` orders the corresponding potentials.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

lemma gap_le (t U : ℝ) (hs : |s| < 1) (h : |r| ≤ |s|) : gap t U r ≤ gap t U s := by
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by positivity) (margin hs)
    (by nlinarith [abs_nonneg r,sq_abs r,sq_abs s])

lemma root_le (ht : 0 < t) (hu : 0 ≤ U) (hs : |s| < 1) (h : |r| ≤ |s|) :
    root t U r ≤ root t U s := by
  have hr := h.trans_lt hs
  rw [root,root,div_le_div_iff₀ (den_pos ht hu hr) (den_pos ht hu hs),den,den]
  have he := gap_le t U hs h
  have hf : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith [abs_nonneg r,sq_abs r,sq_abs s]
  linear_combination U * (mul_nonneg (sub_nonneg.mpr he) (margin hr).le) +
    U * (mul_nonneg (sub_nonneg.mpr (strict ht U hr).le) hf)

lemma radial {f : ℝ → ℝ} (hf : ∀ r, |r| < 1 → 0 < f r)
    (hm : ∀ r s, |s| < 1 → |r| ≤ |s| → f r ≤ f s) :
    StrictMonoOn (fun r => r * f r) (Set.Ioo (-1) 1) := by
  intro r hr s hs h
  have ha := abs_lt.mpr hr
  have hb := abs_lt.mpr hs
  rcases le_total 0 s with hp|hp
  · rcases le_total 0 r with hq|hq
    · exact (mul_lt_mul_of_pos_right h (hf r ha)).trans_le
        (mul_le_mul_of_nonneg_left (hm r s hb (by
          rw [abs_of_nonneg hq,abs_of_nonneg hp]; exact h.le)) hp)
    rcases hp.eq_or_lt with he|he
    · subst s
      simpa using mul_neg_of_neg_of_pos h (hf r ha)
    exact (mul_nonpos_of_nonpos_of_nonneg hq (hf r ha).le).trans_lt (mul_pos he (hf s hb))
  exact (mul_lt_mul_of_pos_right h (hf r ha)).trans_le
    (mul_le_mul_of_nonpos_left (hm s r ha (by
      rw [abs_of_nonpos hp,abs_of_nonpos (h.le.trans hp)]; exact neg_le_neg h.le)) hp)

theorem increasing (ht : 0 < t) (hu : 0 ≤ U) :
    StrictMonoOn (charge t U) (Set.Ioo (-1) 1) :=
  radial (fun _ hr => (range_root ht hu hr).1) (fun _ _ => root_le ht hu)

theorem decreasing (ht : 0 < t) (hu : 0 ≤ U) :
    StrictAntiOn (potential t U) (Set.Ioo (-1) 1) := by
  have hh := radial (f := fun r => U + gap t U r)
    (fun r hr => by linarith [strict ht U hr])
    (fun _ _ hs h => add_le_add le_rfl (gap_le t U hs h))
  intro r hr s hs h
  unfold potential
  linarith [hh hr hs h]

lemma reflect (t U r : ℝ) :
    charge t U (-r) = -charge t U r ∧ potential t U (-r) = -potential t U r := by
  simp [charge,potential,root,den,gap,neg_div]

end

end DFT.Lattice.Bridge.DimerLimit
