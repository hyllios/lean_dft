/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Branches

/-!
# Intensity borrowed by the dark singlet

The middle component of each even eigenvector starts at zero. Its
first-order coefficient suffices for the transition, because the probe
has no entries within the even block.

## Main results

* `Dimer.amplitude_limit` gives the signed transition amplitude per unit bias.
* `Dimer.dark_weight` gives the exact leading normalized intensity.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix ComplexConjugate HubbardDimer Filter Topology

variable {t U : ℝ} {i j : Fin 3}

def mass (x : Ket) := ∑ k, Complex.normSq (x k)

def transition (t U : ℝ) (x y : Ket) := star x ⬝ᵥ probe t U *ᵥ y

def weight (b : Branch t U i) (c : Branch t U j) (v : ℝ) :=
  Complex.normSq (transition t U (b.u v) (c.u v)) / (mass (b.u v) * mass (c.u v))

theorem Branch.mass_limit (b : Branch t U i) :
    Tendsto (fun v => mass (b.u v)) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (mass) := by
    unfold mass
    simp only [Fin.sum_univ_three]
    fun_prop
  have h := hc.continuousAt.comp b.cont
  have he : mass (b.u 0) = 1 := by simp [b.start, mass, Pi.single_apply]
  simpa only [Function.comp_apply, he] using! h.tendsto

theorem bright_weight (b : Branch t U 0) (c : Branch t U 1) :
    Tendsto (weight b c) (𝓝 0) (𝓝 (ionicAmp t U ^ 2)) := by
  have hb (k : Fin 3) : ContinuousAt (fun v => b.u v k) 0 := continuousAt_pi.mp b.cont k
  have hc (k : Fin 3) : ContinuousAt (fun v => c.u v k) 0 := continuousAt_pi.mp c.cont k
  have h : ContinuousAt (fun v => Complex.normSq (transition t U (b.u v) (c.u v))) 0 := by
    simp only [transition, mulVec, dotProduct, Fin.sum_univ_three, Pi.star_apply]
    fun_prop
  have he : transition t U (b.u 0) (c.u 0) = ionicAmp t U := by
    rw [b.start,c.start,transition,mulVec_single_one]
    norm_num [dotProduct, Fin.sum_univ_three, Pi.single_apply, probe_eq]
  have hl := h.tendsto.div (b.mass_limit.mul c.mass_limit) (by norm_num)
  simpa only [he, Complex.normSq_ofReal, ← sq, one_pow, div_one] using! hl

lemma amp_prod (ht : 0 < t) (U : ℝ) :
    ionicAmp t U * covAmp t U = 2*t / cH t U := by
  have he := cH_sq (t := t) (U := U)
  have hc : 0 < cH t U := (abs_nonneg U).trans_lt (abs_lt_cH ht.ne')
  have hl := length_pos ht U
  rw [ionicAmp, covAmp, div_mul_div_comm, ← sq]
  rw [div_eq_div_iff (by positivity) hc.ne', length, sq_sqrt (by positivity)]
  linear_combination 2*t * he

private lemma coefficient (ht : 0 < t) (U : ℝ) :
    ionicAmp t U * (covAmp t U / (symE t U 2 - U)) +
      ionicAmp t U / (symE t U 0 - U) * covAmp t U = U / (2*t*cH t U) := by
  have he := cH_sq (t := t) (U := U)
  have hc := abs_lt_cH (U := U) ht.ne'
  have hg : 0 < cH t U := (abs_nonneg _).trans_lt hc
  have hh := abs_lt.mp hc
  rw [← mul_div_assoc, div_mul_eq_mul_div, amp_prod ht]
  rw [show symE t U 2 = (U+cH t U)/2 by rfl, show symE t U 0 = (U-cH t U)/2 by rfl]
  have ha : (U+cH t U)/2 - U ≠ 0 := by linarith
  have hb : (U-cH t U)/2 - U ≠ 0 := by linarith
  rw [div_add_div _ _ ha hb, mul_comm ((U+cH t U)/2 - U), ← mul_add,
    show (U-cH t U)/2 - U + ((U+cH t U)/2 - U) = -U by ring,
    show ((U+cH t U)/2 - U) * ((U-cH t U)/2 - U) = -(4*t^2) by nlinarith]
  field_simp
  ring

theorem amplitude_limit (ht : 0 < t) (b : Branch t U 0) (c : Branch t U 2) :
    Tendsto (fun v : ℝ => transition t U (b.u v) (c.u v) / (v : ℂ)) (𝓝[≠] 0)
      (𝓝 ((U / (2*t*cH t U) : ℝ) : ℂ)) := by
  have h₁ := b.component ht (show (0 : Fin 3) ≠ 1 by decide)
  have h₂ := c.component ht (show (2 : Fin 3) ≠ 1 by decide)
  have hb : ContinuousAt (fun v => conj (b.u v 0) * (ionicAmp t U : ℂ) +
      conj (b.u v 2) * (covAmp t U : ℂ)) 0 := by
    have h (k : Fin 3) : ContinuousAt (fun v => b.u v k) 0 := continuousAt_pi.mp b.cont k
    fun_prop
  have hc : ContinuousAt (fun v => (ionicAmp t U : ℂ) * c.u v 0 +
      (covAmp t U : ℂ) * c.u v 2) 0 := by
    have h (k : Fin 3) : ContinuousAt (fun v => c.u v k) 0 := continuousAt_pi.mp c.cont k
    fun_prop
  have hl := ((hb.tendsto.mono_left nhdsWithin_le_nhds).mul h₂).add
    ((Complex.continuous_conj.continuousAt.tendsto.comp h₁).mul
      (hc.tendsto.mono_left nhdsWithin_le_nhds))
  rw [← coefficient ht]
  push_cast
  norm_num [b.start, c.start, Pi.single_apply, probe_eq, symE, Function.comp_def] at hl ⊢
  apply hl.congr'
  filter_upwards with v
  simp [transition, mulVec, dotProduct, Fin.sum_univ_three, probe_eq]
  ring

theorem dark_weight (ht : 0 < t) (b : Branch t U 0) (c : Branch t U 2) :
    Tendsto (fun v => weight b c v / v^2) (𝓝[≠] 0) (𝓝 (U^2 / (4*t^2*cH t U^2))) := by
  have hn := Complex.continuous_normSq.continuousAt.tendsto.comp (amplitude_limit ht b c)
  have hd := (b.mass_limit.mul c.mass_limit).mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hl := hn.div hd (by norm_num)
  rw [show U^2 / (4*t^2*cH t U^2) =
      Complex.normSq ((U / (2*t*cH t U) : ℝ) : ℂ) / (1*1) by
    rw [Complex.normSq_ofReal, ← sq, div_pow, mul_pow, mul_pow]; norm_num]
  apply hl.congr'
  filter_upwards with v
  simp only [Pi.div_apply, Function.comp_apply, weight, map_div₀, Complex.normSq_ofReal, ← sq]
  rw [div_right_comm]

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
