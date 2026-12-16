/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Coordinates

/-!
# The state and supporting field on the analytic curve

The normalized positive trial state attains the exact dual value.
Separate the hopping and interaction contributions by evaluating
the same wavefunction with the two operators individually.

## Main results

* `ground` realizes the stated density and energy.
* `components` gives the kinetic energy and double occupation.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

def charges (x : ℝ) : Fin 2 → ℝ := ![1 + x,1 - x]
def field (v : ℝ) : Fin 2 → ℝ := ![v,0]
def state (t U r : ℝ) := dimerTrial (charge t U r) (root t U r)
def search (t U x : ℝ) := lieb (hubD t U) occD (charges x)

lemma bias_eq (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    -U * charge t U r / root t U r -
      2 * t * charge t U r / dimerS (charge t U r) (root t U r) = potential t U r := by
  have hd := den_pos ht hu hr
  have hz := (range_root ht hu hr).1
  rw [kinetic ht hu hr,charge,← mul_assoc (-U),mul_div_cancel_right₀ _ hz.ne',
    root,potential]
  field_simp
  ring

lemma evaluate (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) (τ W : ℝ) :
    qf (hubD τ W) (state t U r) = W * double t U r - 8 * τ * t / den t U r := by
  have hd := den_pos ht hu hr
  have hz := (range_root ht hu hr).1
  have hh := (dimerTrial_spec τ W (physical ht hu hr)).2.2
  rw [state,hh,kinetic ht hu hr,charge,double]
  field_simp
  ring

theorem components (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    qf (hubD t 0) (state t U r) = -8 * t ^ 2 / den t U r ∧
    qf (hubD 0 1) (state t U r) = double t U r := by
  rw [evaluate ht hu hr,evaluate ht hu hr]
  constructor <;> ring

theorem ground (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    let ψ := state t U r
    IsGroundState (hamN (hubD t U) occD (field (potential t U r))) ψ ∧
    ψ ⬝ᵥ ψ = 1 ∧ dens occD ψ = charges (charge t U r) ∧
    search t U (charge t U r) = U * double t U r - 8 * t ^ 2 / den t U r := by
  intro ψ
  have hd := physical ht hu hr
  obtain ⟨hl,φ,hg,hn,hp⟩ := lieb_hubD_asymmetric ht hd (stationary ht hu hr)
  obtain ⟨ha,hb,hc⟩ := dimerTrial_spec t U hd
  refine ⟨?_,ha,hb,?_⟩
  · have hh := (lieb_duality (hubD_isSymm t U) occD _).2 φ hg hn
    rw [hp,bias_eq ht hu hr,hl] at hh
    apply isGroundState_of_qf_eq (hamN_isSymm (hubD_isSymm t U) occD _) ha
    rw [qf_hamN,hc,hb]
    exact hh.symm
  have hh : search t U (charge t U r) = qf (hubD t U) (state t U r) := hl.trans hc.symm
  rw [hh,evaluate ht hu hr]
  ring

end

end DFT.Lattice.Bridge.DimerLimit
