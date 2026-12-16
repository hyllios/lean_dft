/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Bond

/-!
# An exact balanced value with spurious broken symmetry

The approximation reproduces the energy at balance. Its leading
change on moving away from balance, however, has a negative
square-root term for every nonzero hopping and repulsion.

## Main results

* `instability` computes the leading coefficient.
* `failure` compares the signs of the approximate and exact changes.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

lemma equilibrium (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) (hne : x ≠ 0) :
    search t U 0 < search t U x := by
  have he : Egs (hubD t U) occD (DimerLimit.field 0) = search t U 0 := by
    have hh := (support_iff ht hu (by norm_num : |(0 : ℝ)| < 1) _).mpr rfl
    simpa [Contact,potential,charge] using hh
  have hl := le_lieb (hubD_isSymm t U) occD (domain ht hx) (DimerLimit.field 0)
  rw [he,show DimerLimit.field 0 = 0 by ext i; fin_cases i <;> simp [DimerLimit.field],
    zero_dotProduct,sub_zero] at hl
  apply lt_of_le_of_ne hl
  intro hh
  obtain ⟨hr,ha⟩ := spec ht hu hx
  have hc : Contact t U (charge t U (ratio t U x)) 0 := by
    rw [Contact,he,ha,hh,zero_mul,add_zero]
    rfl
  have hv := (support_iff ht hu hr 0).mp hc
  have hz : ratio t U x = 0 := by
    refine (decreasing ht hu).injOn (abs_lt.mp hr) (by norm_num) ?_
    rw [← hv]
    simp [potential]
  rw [hz] at ha
  exact hne (by simpa [charge] using ha.symm)

def quotient (t U h : ℝ) :=
  (2 * t - delta t U) * h ^ 3 / (1 + √(1 - (h ^ 2) ^ 2)) +
    U * h - delta t U * √(2 * (1 - h ^ 2))

lemma displacement (t U : ℝ) {h : ℝ} (hh : 0 < h) (hl : h < 1) :
    (model t U (h ^ 2) - model t U 0) / h = quotient t U h := by
  have hs : 0 ≤ 1 - (h ^ 2) ^ 2 := by
    nlinarith [sq_nonneg h,pow_lt_one₀ hh.le hl (by decide : 4 ≠ 0)]
  have he : √(2 * h ^ 2 * (1 - h ^ 2)) = h * √(2 * (1 - h ^ 2)) := by
    rw [show 2 * h ^ 2 * (1 - h ^ 2) = h ^ 2 * (2 * (1 - h ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq hh.le]
  have ha : model t U 0 = -2 * t + delta t U := by simp [model,local_eq,shape]
  rw [ha,model,shape,local_eq,abs_of_nonneg (sq_nonneg _),he,quotient]
  field_simp
  have hsq := Real.sq_sqrt hs
  rw [← pow_mul] at hsq
  norm_num at hsq
  linear_combination (delta t U - 2*t) * hsq

theorem instability (t U : ℝ) :
    Tendsto (fun h => (model t U (h ^ 2) - model t U 0) / h)
      (𝓝[>] 0) (𝓝 (-√2 * delta t U)) := by
  have hc : Continuous (quotient t U) := by
    unfold quotient
    fun_prop (disch := intro y; positivity)
  have he : quotient t U 0 = -√2 * delta t U := by simp [quotient,mul_comm]
  rw [← he]
  refine (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with h hp hs
  exact (displacement t U hp hs).symm

theorem failure (ht : 0 < t) (hu : 0 < U) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, model t U (h ^ 2) < model t U 0 ∧
      search t U 0 < search t U (h ^ 2) := by
  have hd := delta_pos ht hu
  have he := (instability t U).eventually (Iio_mem_nhds
    (show -√2 * delta t U < 0 by exact mul_neg_of_neg_of_pos (by norm_num) hd))
  filter_upwards [he,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with h hn hp hs
  have hh : 0 < h := hp
  have hl : h < 1 := hs
  have ha := (div_lt_iff₀ hh).mp hn
  exact ⟨by linarith,equilibrium ht hu.le (by rw [abs_of_pos (sq_pos_of_pos hh)]; nlinarith)
    (pow_ne_zero 2 hh.ne')⟩

end

end DFT.Lattice.Bridge.Coupling
