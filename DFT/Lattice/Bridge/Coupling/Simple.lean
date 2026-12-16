/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Reference

/-!
# Simplicity throughout the dimer adiabatic connection

The two covalent rows differ only through the eigenvalue
equation. The positive ground vector excludes the triplet
energy, so the first coordinate fixes the whole eigenvector.

## Main results

* `simple` proves simplicity at every ratio on the physical curve.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

abbrev Vec := Fin 4 → ℝ
def ham (t U v : ℝ) := hamN (hubD t U) occD (DimerLimit.field v)

lemma symmetric (t U v : ℝ) : (ham t U v).IsSymm :=
  hamN_isSymm (hubD_isSymm t U) _ _

lemma equations {ψ : Vec} {e : ℝ} (h : ham t U v *ᵥ ψ = e • ψ) :
    (U + 2*v - e) * ψ 0 = t * (ψ 1 + ψ 2) ∧
    (v - e) * ψ 1 = t * (ψ 0 + ψ 3) ∧ (v - e) * ψ 2 = t * (ψ 0 + ψ 3) := by
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  simp [ham,hamN,DimerLimit.field,hubD,occD,Fin.sum_univ_two,mulVec,dotProduct,
    Fin.sum_univ_four] at ha hb hc
  exact ⟨by linarith,by linarith,by linarith⟩

lemma vanishes (ht : 0 < t) {ψ : Vec} {e : ℝ} (he : e ≠ v)
    (h : ham t U v *ᵥ ψ = e • ψ) (hz : ψ 0 = 0) : ψ = 0 := by
  obtain ⟨ha,hb,hc⟩ := equations h
  have hp := sub_ne_zero.mpr he.symm
  have hl : ψ 1 + ψ 2 = 0 := (mul_eq_zero.mp (by rw [← ha,hz,mul_zero] :
    t * (ψ 1 + ψ 2) = 0)).resolve_left ht.ne'
  have hr := mul_left_cancel₀ hp (hb.trans hc.symm)
  have h1 : ψ 1 = 0 := by linarith
  have h2 : ψ 2 = 0 := by linarith
  rw [h1,hz,mul_zero,zero_add] at hb
  have h3 := (mul_eq_zero.mp hb.symm).resolve_left ht.ne'
  funext i
  fin_cases i <;> simp [hz,h1,h2,h3]

lemma positive (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    0 < state t U r 0 ∧ 0 < state t U r 3 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp (physical ht hu hr).1
  have hz := (range_root ht hu hr).1
  have h1 : 0 < root t U r + charge t U r := by linarith
  have h2 : 0 < root t U r - charge t U r := by linarith
  have hk : 0 < 2 * √(root t U r) := by positivity
  exact ⟨div_pos h1 hk,div_pos h2 hk⟩

lemma dependent (ht : 0 < t) {ψ φ : Vec} (hg : IsGroundState (ham t U v) ψ)
    (hn : ψ ⬝ᵥ ψ = 1) (hp : 0 < ψ 0 ∧ 0 < ψ 3) (hf : IsGroundState (ham t U v) φ) :
    ∃ c : ℝ, φ = c • ψ := by
  let e := qf (ham t U v) ψ
  have hh : ham t U v *ᵥ ψ = e • ψ := by
    simpa [hn,e] using isGroundState_eigen (symmetric t U v) hg
  have he : e ≠ v := by
    intro he
    have hu := (equations hh).2.1
    rw [he,sub_self,zero_mul] at hu
    exact (mul_pos ht (add_pos hp.1 hp.2)).ne hu
  have hd : φ ⬝ᵥ φ ≠ 0 := fun h => hf.1 (dotProduct_self_eq_zero.mp h)
  have hr : qf (ham t U v) φ / (φ ⬝ᵥ φ) = e := by
    rw [div_eq_iff hd]
    have ha := hf.2 ψ
    have hb := hg.2 φ
    rw [hn] at ha hb
    unfold e
    linarith
  have hw := isGroundState_eigen (symmetric t U v) hf
  rw [hr] at hw
  refine ⟨φ 0 / ψ 0,sub_eq_zero.mp (vanishes (U := U) ht he ?_ ?_)⟩
  · rw [mulVec_sub,mulVec_smul,hw,hh,smul_sub,smul_comm (φ 0 / ψ 0)]
  simp [div_mul_cancel₀ _ hp.1.ne']

theorem simple (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1)
    (φ : Vec) (hf : IsGroundState (ham t U (potential t U r)) φ) :
    ∃ c : ℝ, φ = c • state t U r :=
  dependent ht (ground ht hu hr).1 (ground ht hu hr).2.1 (positive ht hu hr) hf

end

end DFT.Lattice.Bridge.Coupling
