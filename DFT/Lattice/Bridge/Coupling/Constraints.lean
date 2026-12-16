/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Bond

/-!
# Atomic and strong-coupling tests of the bond correction

At zero hopping the exact dual energy is the unavoidable double
occupation times U. At infinite repulsion the bond correction
matches the remaining kinetic contribution as well.

## Main results

* `separated` checks zero hopping directly by duality.
* `asymptotic` proves vanishing absolute error at fixed density.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

lemma atomic_ground (hv : |v| ≤ U) : Egs (hubD 0 U) occD (DimerLimit.field v) = v := by
  let ψ : Fin 4 → ℝ := ![0,1,0,0]
  have hn : ψ ⬝ᵥ ψ = 1 := by simp [ψ,dotProduct,Fin.sum_univ_four]
  have he : qf (ham 0 U v) ψ = v := by
    rw [ham,qf_hamN]
    simp [qf,ψ,hubD,occD,dens,DimerLimit.field,mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_two]
  have hg : IsGroundState (ham 0 U v) ψ := by
    refine ⟨fun h => by simp [h] at hn,fun φ => ?_⟩
    rw [hn,mul_one,he,ham,qf_hamN]
    have hl := mul_nonneg (by linarith [(abs_le.mp hv).1] : 0 ≤ U + v) (sq_nonneg (φ 0))
    have hr := mul_nonneg (sub_nonneg.mpr (abs_le.mp hv).2) (sq_nonneg (φ 3))
    simp [qf,hubD,occD,dens,DimerLimit.field,mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_two]
    linarith
  exact (qf_groundState_eq (symmetric 0 U v) hg hn).symm.trans he

lemma atomic_search (hu : 0 ≤ U) (hx : |x| < 1) : search 0 U x = U * |x| := by
  apply le_antisymm (by simpa using edge_trial 0 hu hx)
  have he (v : ℝ) (hv : |v| ≤ U) : -v * x ≤ search 0 U x := by
    have hh := le_lieb (hubD_isSymm 0 U) occD (domain zero_lt_one hx) (DimerLimit.field v)
    rw [atomic_ground hv] at hh
    unfold search
    simp only [DimerLimit.field,charges,dotProduct,Fin.sum_univ_two,
      cons_val_zero,cons_val_one,zero_mul,add_zero] at hh ⊢
    linarith
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    simpa using he (-U) (by simp [abs_of_nonneg hu])
  rw [abs_of_nonpos h]
  simpa using he U (by simp [abs_of_nonneg hu])

theorem separated (hu : 0 ≤ U) (hx : |x| < 1) : model 0 U x = search 0 U x := by
  rw [model,local_eq,atomic_search hu hx,delta,E0,cH]
  simp [Real.sqrt_sq hu]

lemma delta_limit (t : ℝ) : Tendsto (delta t) atTop (𝓝 (2 * t)) := by
  have hh : Tendsto (E0 t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (inverse_limit (-8 * t ^ 2)) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with U hu
      have he := cH_sq (t := t) (U := U)
      have hc := cH_nonneg (t := t) (U := U)
      have ha : U ≤ cH t U := by nlinarith [sq_nonneg t]
      rw [E0,div_le_div_iff₀ hu (by norm_num)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) hc]
    filter_upwards [eventually_gt_atTop 0] with U hu
    unfold E0
    nlinarith [cH_sq (t := t) (U := U),cH_nonneg (t := t) (U := U),sq_nonneg t]
  have ha := hh.const_add (2 * t)
  rw [add_zero] at ha
  exact ha

theorem asymptotic (ht : 0 < t) (hx : |x| < 1) :
    Tendsto (fun U => model t U x - search t U x) atTop (𝓝 0) := by
  have hh := (((delta_limit t).mul_const (shape x)).const_add (-2 * t * √(1 - x ^ 2))).sub
    (strong ht hx)
  rw [show -2 * t * √(1 - x ^ 2) + 2 * t * shape x -
    -2 * t * √(2 * |x| * (1 - |x|)) = 0 by unfold shape; ring] at hh
  exact hh.congr fun U => by rw [model,local_eq]; ring

end

end DFT.Lattice.Bridge.Coupling
