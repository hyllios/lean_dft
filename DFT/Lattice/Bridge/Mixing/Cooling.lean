/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Stable
import DFT.Lattice.Bridge.Mixing.Affine

/-!
# Cooling cannot remove the supercritical cycle at full mixing

The coefficient of the inverse-square recurrence tends to
a strict contraction when the charge iteration is unstable.
The nonzero limiting amplitude forces persistent oscillations.

## Main results

* `cool_unstable` computes the limiting absolute imbalance.
* `cool_field` computes the limiting absolute site potential.
* `no_limit` rules out convergence of both signed quantities.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K x : ℝ} {b ε : ℕ → ℝ}

def residual (t K : ℝ) := √(1 - (t / K) ^ 2)

lemma subunit (ht : 0 < t) (hk : 0 < K) (h : t < K) : (t / K) ^ 2 < 1 := by
  nlinarith [(div_lt_one hk).mpr h,div_pos ht hk]

lemma residual_pos (ht : 0 < t) (hk : 0 < K) (h : t < K) : 0 < residual t K :=
  Real.sqrt_pos.mpr (sub_pos.mpr (subunit ht hk h))

theorem cool_unstable (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (h : t < K) :
    Tendsto (fun n => |run t K x b ε n|) atTop (𝓝 (residual t K)) := by
  have hw := weight_limit ht K x hs
  have he := hw.mul (((tendsto_const_nhds (x := t)).div (removed K hs) hk.ne').pow 2)
  rw [one_mul] at he
  have hh := affine_limit (u := fun n => invSq (run t K x b ε n))
    (sq_nonneg _) (subunit ht hk h) hw he (fun n => by
      rw [schedule_step ht hk hx hs]
      simp only [Pi.div_apply]
      ring)
  have hl := (hh.inv₀ (by exact one_div_ne_zero (sub_pos.mpr (subunit ht hk h)).ne')).sqrt
  rw [one_div,inv_inv] at hl
  exact hl.congr fun n => recover_abs _

lemma residual_field (ht : 0 < t) (hk : 0 < K) (h : t < K) :
    K * residual t K = √(K ^ 2 - t ^ 2) := by
  symm
  rw [residual,Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity),
    mul_pow,Real.sq_sqrt (sub_pos.mpr (subunit ht hk h)).le]
  field_simp

theorem cool_field (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (h : t < K) :
    Tendsto (fun n => |field t K x b ε n|) atTop (𝓝 (√(K ^ 2 - t ^ 2))) := by
  rw [← residual_field ht hk h]
  refine ((removed K hs).mul (cool_unstable ht hk hx hs h)).congr fun n => ?_
  rw [field,abs_mul,abs_of_pos (coupling_pos hk (hs.smooth n))]

lemma alternating_sign {u : ℕ → ℝ} {r : ℝ}
    (hu : ∀ n, u n * u (n + 1) < 0) (hr : 0 < r)
    (hl : Tendsto (fun n => |u n|) atTop (𝓝 r)) : ¬ ∃ y, Tendsto u atTop (𝓝 y) := by
  rintro ⟨y,hy⟩
  have he := tendsto_nhds_unique hy.abs hl
  have hn := abs_pos.mp (hr.trans_eq he.symm)
  have hw := hy.mul (hy.comp (tendsto_add_atTop_nat 1))
  have hk : y * y ≤ 0 := le_of_tendsto hw (Eventually.of_forall fun n => (hu n).le)
  exact (mul_self_pos.mpr hn).not_ge hk

theorem no_limit (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) (hs : Schedule b ε) (h : t < K) :
    (¬ ∃ y, Tendsto (run t K x b ε) atTop (𝓝 y)) ∧
    (¬ ∃ y, Tendsto (field t K x b ε) atTop (𝓝 y)) := by
  refine ⟨alternating_sign (changes ht hk hx hs) (residual_pos ht hk h)
    (cool_unstable ht hk hx hs h),?_⟩
  refine alternating_sign (fun n => ?_) (Real.sqrt_pos.mpr (by nlinarith))
    (cool_field ht hk hx hs h)
  rw [field,field,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (coupling_pos hk (hs.smooth n))
    (coupling_pos hk (hs.smooth _))) (changes ht hk hx hs n)

end

end DFT.Lattice.Bridge.Mixing
