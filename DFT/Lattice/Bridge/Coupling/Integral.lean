/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Path

/-!
# The coupling integral of the double occupation

The explicit states attain the constrained minimum for every
coupling, so the abstract adiabatic connection gives the
integral of a known scalar observable.

## Main results

* `adiabatic` integrates the double occupation at fixed charges.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}
open MeasureTheory

def projector (t U x : ℝ) := vecMulVec (wave t U x) (star (wave t U x))

lemma split (t U s : ℝ) : hubD t 0 + s • hubD 0 U = hubD t (s * U) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hubD]

lemma pair_scale (U : ℝ) : hubD 0 U = U • hubD 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hubD]

lemma domain (ht : 0 < t) (hx : |x| < 1) : charges x ∈ DensDomain occD := by
  obtain ⟨_,hn,hp,_⟩ := fixed ht le_rfl hx
  rw [← hp]
  exact dens_mem_domain occD hn

lemma path_min (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let Γ := projector t (s * U) x
    Γ ∈ Scope.densMats ∧ ensDens occD Γ = charges x ∧
    lieb (hubD t 0 + s • hubD 0 U) occD (charges x) =
      Scope.trv (hubD t 0 + s • hubD 0 U) Γ := by
  have hw := mul_nonneg hs.1.le hu
  obtain ⟨_,hn,hp,_⟩ := fixed ht hw hx
  dsimp only [projector]
  refine ⟨Scope.pure_mem_densMats (mem_unitVecs_iff.mpr hn),?_,?_⟩
  · rw [← hp]
    funext i
    simp [ensDens,dens,vecMulVec_apply,sq]
  rw [split,Scope.trv_pure,expv_eq_qf]
  exact (expectation ht hw hx).1.symm

lemma integrand (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) (hs : 0 ≤ s) :
    Scope.trv (hubD 0 U) (projector t (s * U) x) = U * pair t (s * U) x := by
  rw [pair_scale,Scope.trv_smul,projector,Scope.trv_pure,expv_eq_qf,
    (expectation ht (mul_nonneg hs hu) hx).2]

theorem adiabatic (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    (∫ s in (0 : ℝ)..1, U * pair t (s * U) x) = search t U x - search t 0 x := by
  have hh := integral_trv_lieb_coupling (hubD_isSymm t 0) (hubD_isSymm 0 U) occD
    (domain ht hx) (fun s => projector t (s * U) x) (path_min ht hu hx)
  have he := split t U 1
  rw [one_smul,one_mul] at he
  rw [he] at hh
  refine Eq.trans ?_ hh
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le zero_le_one] at hs
  exact (integrand ht hu hx hs.1).symm

end

end DFT.Lattice.Bridge.Coupling
