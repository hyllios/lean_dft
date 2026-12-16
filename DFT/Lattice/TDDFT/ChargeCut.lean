/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Dynamics

/-!
# Speed of charge transfer across a cut

Internal transitions cancel when summing the continuity equation over
sites. The remaining matrix elements are weighted by the change of
regional charge and the geometric mean of configuration probabilities.

## Main results

* `regional_flow` and `regional_speed` apply to any finite occupation model.
* `site_speed` counts each crossing bond just once for a single particle.
* `empty_dimer` and `empty_middle` test zero density on paths of length one and two.
-/

namespace DFT.Lattice.TDDFT.ChargeCut

open Matrix Filter Topology
noncomputable section

variable {C V : Type*} [Fintype C] [DecidableEq C]

def prob (ψ : (C → ℝ) × (C → ℝ)) (c : C) : ℝ := ψ.1 c ^ 2 + ψ.2 c ^ 2

def phaseFlow (ψ : (C → ℝ) × (C → ℝ)) (c d : C) : ℝ :=
  ψ.1 c * ψ.2 d - ψ.2 c * ψ.1 d

def count (n : V → C → ℝ) (S : Finset V) (c : C) : ℝ := ∑ i ∈ S, n i c

omit [Fintype C] [DecidableEq C] in
lemma phase_bound (ψ : (C → ℝ) × (C → ℝ)) (c d : C) :
    |phaseFlow ψ c d| ≤ Real.sqrt (prob ψ c * prob ψ d) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  unfold phaseFlow prob
  nlinarith [sq_nonneg (ψ.1 c * ψ.1 d + ψ.2 c * ψ.2 d)]

variable {H : Matrix C C ℝ}

lemma flow (hH : H.IsSymm) (n : V → C → ℝ) (ψ : (C → ℝ) × (C → ℝ)) (i : V) :
    tcur H n ψ i =
      ∑ c, ∑ d, (n i c - n i d) * H c d * phaseFlow ψ c d := by
  let f := fun c d => H c d * n i d * (ψ.2 c * ψ.1 d - ψ.1 c * ψ.2 d)
  have he : tcur H n ψ i = 2 * ∑ c, ∑ d, f c d := by
    simp only [tcur, Nmat, mulVec, dotProduct, Matrix.mul_diagonal,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    unfold f
    ring
  rw [he, two_mul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold f phaseFlow
  rw [hH.apply c d]
  ring

theorem regional_flow (hH : H.IsSymm) (n : V → C → ℝ) (ψ : (C → ℝ) × (C → ℝ))
    (S : Finset V) :
    ∑ i ∈ S, tcur H n ψ i =
      ∑ c, ∑ d, (count n S c - count n S d) * H c d * phaseFlow ψ c d := by
  simp_rw [flow hH n ψ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  simp only [count, ← Finset.sum_sub_distrib, Finset.sum_mul]

theorem regional_speed (hH : H.IsSymm) (n : V → C → ℝ) (ψ : (C → ℝ) × (C → ℝ))
    (S : Finset V) :
    |∑ i ∈ S, tcur H n ψ i| ≤
      ∑ c, ∑ d, |count n S c - count n S d| * |H c d| *
        Real.sqrt (prob ψ c * prob ψ d) := by
  rw [regional_flow hH]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (phase_bound ψ c d) (by positivity)

def occ (i c : C) : ℝ := if i = c then 1 else 0

lemma prob_eq (ψ : (C → ℝ) × (C → ℝ)) (i : C) : tdens occ ψ i = prob ψ i := by
  simp [tdens, Qf, Nmat, Matrix.mulVec_diagonal, occ, dotProduct, prob, sq]

private lemma cross (S : Finset C) (f : C → C → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, |count occ S i - count occ S j| * f i j =
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
  have hc (i : C) : count occ S i = if i ∈ S then 1 else 0 := by
    simp [count, occ]
  rw [← Finset.sum_add_sum_compl S, two_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_sum_compl S]
    have hz : ∀ j ∈ S, |count occ S i - count occ S j| * f i j = 0 := by
      intro j hj
      simp [hc, hi, hj]
    rw [Finset.sum_eq_zero hz, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hc, hi, Finset.mem_compl.mp hj]
  · rw [Finset.sum_comm (s := S) (t := Sᶜ) (f := f)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_sum_compl S]
    have hz : ∀ j ∈ Sᶜ, |count occ S i - count occ S j| * f i j = 0 := by
      intro j hj
      simp [hc, Finset.mem_compl.mp hi, Finset.mem_compl.mp hj]
    rw [Finset.sum_eq_zero hz, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hc, Finset.mem_compl.mp hi, hj, hf i j]

theorem site_speed (hH : H.IsSymm) (ψ : (C → ℝ) × (C → ℝ)) (S : Finset C) :
    |∑ i ∈ S, tcur H occ ψ i| ≤
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |H i j| * Real.sqrt (tdens occ ψ i * tdens occ ψ j) := by
  simp_rw [prob_eq]
  refine (regional_speed hH occ ψ S).trans_eq ?_
  simp_rw [mul_assoc]
  exact cross S (fun i j => |H i j| * Real.sqrt (prob ψ i * prob ψ j))
    (fun i j => by rw [hH.apply i j, mul_comm (prob ψ j)])

/-- Along a Schrödinger trajectory this bounds the actual derivative of regional charge. -/
theorem site_rate (hH : H.IsSymm) {ψ : ℝ → (C → ℝ) × (C → ℝ)} {v : C → ℝ} {t : ℝ}
    (hψ : HasDerivAt ψ (schr H occ v (ψ t)) t) (S : Finset C) :
    |deriv (fun s => ∑ i ∈ S, tdens occ (ψ s) i) t| ≤
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |H i j| *
        Real.sqrt (tdens occ (ψ t) i * tdens occ (ψ t) j) := by
  have hd : HasDerivAt (fun s => ∑ i ∈ S, tdens occ (ψ s) i)
      (∑ i ∈ S, tcur H occ (ψ t) i) t :=
    HasDerivAt.fun_sum (A := fun i s => tdens occ (ψ s) i)
      (fun i _ => tdens_hasDerivAt hH hψ i)
  rw [hd.deriv]
  exact site_speed hH _ _

/-- The diagonal potential cannot supply amplitude at a persistently empty site. -/
theorem empty_balance {ψ : ℝ → (C → ℝ) × (C → ℝ)} {v : C → ℝ} {t : ℝ} {i : C}
    (hψ : HasDerivAt ψ (schr H occ v (ψ t)) t)
    (hn : ∀ᶠ s in 𝓝 t, tdens occ (ψ s) i = 0) :
    (H *ᵥ (ψ t).1) i = 0 ∧ (H *ᵥ (ψ t).2) i = 0 := by
  have he : ∀ᶠ s in 𝓝 t, (ψ s).1 i = 0 ∧ (ψ s).2 i = 0 := by
    filter_upwards [hn] with s hs
    rw [prob_eq, prob] at hs
    exact ⟨by nlinarith [sq_nonneg ((ψ s).2 i)], by nlinarith [sq_nonneg ((ψ s).1 i)]⟩
  have hx : HasDerivAt (fun s => (ψ s).1 i) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (he.mono fun _ h => h.1)
  have hy : HasDerivAt (fun s => (ψ s).2 i) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (he.mono fun _ h => h.2)
  have ha := (hasDerivAt_pi.mp (hasDerivAt_fst' hψ) i).unique hx
  have hb := (hasDerivAt_pi.mp (hasDerivAt_snd' hψ) i).unique hy
  obtain ⟨ex,ey⟩ := he.self_of_nhds
  simp only [schr, HK.hamN, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, ex, ey,
    mul_zero, add_zero, Pi.neg_apply, neg_eq_zero] at ha hb
  exact ⟨hb, ha⟩

/-- A constant localized target passes every speed bound but cannot move according to Schrödinger. -/
theorem empty_dimer {ψ : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {v : Fin 2 → ℝ} {t : ℝ}
    (hψ : HasDerivAt ψ (schr !![0,-1; -1,0] occ v (ψ t)) t)
    (hn : ∀ᶠ s in 𝓝 t, tdens occ (ψ s) 1 = 0) :
    tdens occ (ψ t) 0 = 0 := by
  have h := empty_balance hψ hn
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h
  simp [prob_eq, prob, h.1, h.2]

/-- At the empty middle site the two complex incoming amplitudes must cancel. -/
theorem empty_middle {ψ : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {t : ℝ}
    (hψ : HasDerivAt ψ (schr !![0,-1,0; -1,0,-1; 0,-1,0] occ v (ψ t)) t)
    (hn : ∀ᶠ s in 𝓝 t, tdens occ (ψ s) 1 = 0) :
    (ψ t).1 0 = -(ψ t).1 2 ∧ (ψ t).2 0 = -(ψ t).2 2 ∧
      tdens occ (ψ t) 0 = tdens occ (ψ t) 2 := by
  have h := empty_balance hψ hn
  simp [mulVec, dotProduct, Fin.sum_univ_succ] at h
  have hx : (ψ t).1 0 = -(ψ t).1 2 := by linarith [h.1]
  have hy : (ψ t).2 0 = -(ψ t).2 2 := by linarith [h.2]
  exact ⟨hx, hy, by simp [prob_eq, prob, hx, hy]⟩

end
end DFT.Lattice.TDDFT.ChargeCut
