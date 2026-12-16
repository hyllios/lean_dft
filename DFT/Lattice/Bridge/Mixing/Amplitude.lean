/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Distance

/-!
# Global convergence of the absolute density imbalance

Take a convergent subsequence of the amplitudes. Both it and
its one-step shift must have the limiting distance to the target.
Strict decrease then determines the limit.

## Main results

* `amplitude` proves convergence without a contraction constant.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {q : ℝ → ℝ} {a r x y : ℝ}

variable {u : ℕ → ℝ}

lemma reverse_cont (hq : Law q) (a : ℝ) : ContinuousOn (reverse q a) interval :=
  ((continuousOn_const.mul (continuousOn_const.add hq.cont)).sub continuousOn_const).mul
    continuousOn_id

theorem amplitude (hq : Law q) (ha : 0 < a) (hr : Target q a r)
    (hu : ∀ n, u n ∈ interval) (hs : ∀ n, u (n + 1) = |reverse q a (u n)|)
    (hn : r = 0 ∨ ∀ n, u n ≠ 0) : Tendsto u atTop (𝓝 r) := by
  let d : ℕ → ℝ := fun n => |u n - r|
  have hm : Antitone d := by
    apply antitone_nat_of_succ_le
    intro n
    unfold d
    rw [hs]
    exact nonincrease hq ha hr (hu n)
  have hb : BddBelow (Set.range d) := ⟨0,by rintro _ ⟨i,rfl⟩; exact abs_nonneg _⟩
  have hd := tendsto_atTop_ciInf hm hb
  obtain ⟨z,hz,v,hv,hzv⟩ := isCompact_Icc.tendsto_subseq hu
  have he : |z - r| = ⨅ n, d n :=
    tendsto_nhds_unique (hzv.sub_const r).abs (hd.comp hv.tendsto_atTop)
  have hw : Tendsto (u ∘ v) atTop (𝓝[interval] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzv,Eventually.of_forall fun i => hu (v i)⟩
  have ht := ((reverse_cont hq a z hz).tendsto.comp hw).abs
  have hs' : Tendsto (fun n => u (v n + 1)) atTop (𝓝 |reverse q a z|) := by
    exact ht.congr (fun n => (hs (v n)).symm)
  have hf : |(|reverse q a z|) - r| = ⨅ n, d n :=
    tendsto_nhds_unique (hs'.sub_const r).abs
      ((hd.comp (tendsto_add_atTop_nat 1)).comp hv.tendsto_atTop)
  have hh : z = r := by
    by_contra hne
    by_cases h : z = 0
    · subst z
      have hp := hr.1.1.lt_of_ne hne
      obtain ⟨i,hi⟩ := (hzv.eventually (gt_mem_nhds hp)).exists
      change u (v i) < r at hi
      have hk := (hu (v i)).1.lt_of_ne ((hn.resolve_left (Ne.symm hne)) (v i)).symm
      have hl := ciInf_le hb (v i)
      change _ ≤ |u (v i) - r| at hl
      rw [abs_of_neg (sub_neg.mpr hi)] at hl
      rw [zero_sub,abs_neg,abs_of_pos hp] at he
      linarith
    exact (closer hq ha hr hz h hne).ne (hf.trans he.symm)
  rw [hh,sub_self,abs_zero] at he
  rw [← he] at hd
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hd)

end

end DFT.Lattice.Bridge.Mixing
