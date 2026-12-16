/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Inverse

/-!
# Real fixed-density searches and prescribed spectra

This connects the frame search used in the explicit calculations to
the scope functional in the fixed-density derivative theorem.

## Main results

* `Dimer.attainment` gives the real minimum on any nonempty density fibre.
* `Dimer.certificate` supplies the exact spectral representative and support.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Matrix QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response DFT.Scope

open scoped ComplexOrder

abbrev System := Scope ℂ (Fin 3) Unit

def constant (x : ℝ) : Unit → ℝ := fun _ => x

def system (H : Mat) (h : H.IsHermitian) : System where
  H0 := H
  B := fun _ => bias
  isHermitian_H0 := h
  isHermitian_B := by
    intro _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bias]

def interacting : System := system singletH (by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [singletH, map_ofNat])

def free : System := system hopping (by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hopping])

theorem inter_ham : interacting.ham (constant 0) = singletH := by
  simp [ham, pot, interacting, system, constant]

theorem free_ham (v : ℝ) : free.ham (constant v) = ref v := by
  simp [ham, pot, free, system, constant, ref]

def fibre (H : Mat) (w : Weights 3) (x : ℝ) : Set ℝ :=
  energy H w '' {φ | energy bias w φ = x}

open Classical in
def searchReal (H : Mat) (x p q : ℝ) : ℝ :=
  if h : Allowed p q then sInf (fibre H (weights h) x) else -1 + 2*p + 7/2*q

variable {p q x : ℝ} {S : System}

private lemma spec (hs : S.B = fun _ => bias) (h : Allowed p q)
    (hf : ∃ φ : Frame, energy bias (weights h) φ = x) :
    ∃ (ν : Mat) (hν : ν ∈ densMats) (e : Fin 3 ≃ Fin 3),
      (∀ i, hν.1.isHermitian.eigenvalues (e i) = (weights h).w i) ∧
      ∃ a : ℝ, IsLeast (fibre S.H0 (weights h) x) a ∧
        S.weightedFunctional ν (constant x) = a := by
  obtain ⟨ν,hν,e,he⟩ := weights_realization (weights h)
  refine ⟨ν,hν,e,he,?_⟩
  have heq := fixedSpectrum_eq_range hν (weights h) e he
  have hd (φ : Frame) :
      S.dens (state (weights h) φ) = constant x ↔ energy bias (weights h) φ = x := by
    unfold Scope.dens
    rw [hs]
    exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  have hr : constant x ∈ S.dens '' fixedSpectrum ν := by
    obtain ⟨φ,hφ⟩ := hf
    exact ⟨_,heq.symm ▸ (Set.mem_range_self φ), (hd φ).mpr hφ⟩
  obtain ⟨Γ,hΓ,hx,hm⟩ := S.search_attained (compact_spectrum hν) hr
  rw [← S.search_fixed]
  refine ⟨_,⟨?_,?_⟩,hm⟩
  · rw [heq] at hΓ
    obtain ⟨φ,rfl⟩ := hΓ
    exact ⟨φ,(hd φ).mp hx,rfl⟩
  · rintro _ ⟨φ,hφ,rfl⟩
    apply EReal.coe_le_coe_iff.mp
    rw [← hm]
    unfold search
    refine iInf₂_le (state (weights h) φ) ?_
    exact ⟨heq.symm ▸ (Set.mem_range_self φ), (hd φ).mpr hφ⟩

theorem attainment (hs : S.B = fun _ => bias) (h : Allowed p q)
    (hf : ∃ φ : Frame, energy bias (weights h) φ = x) :
    IsLeast (fibre S.H0 (weights h) x) (searchReal S.H0 x p q) := by
  obtain ⟨_,_,_,_,a,ha,_⟩ := spec hs h hf
  rw [searchReal, dite_eq_left h, ha.csInf_eq]
  exact ha

theorem certificate (hs : S.B = fun _ => bias) (h : Allowed p q)
    (hf : ∃ φ : Frame, energy bias (weights h) φ = x)
    (v : Unit → ℝ) (P : Prop)
    (hc : P → ∃ φ : Frame, energy bias (weights h) φ = x ∧
      ∀ ψ, energy (S.ham v) (weights h) φ ≤ energy (S.ham v) (weights h) ψ) :
    ∃ (ν : Mat) (hν : ν ∈ densMats) (e : Fin 3 ≃ Fin 3),
      (∀ i, hν.1.isHermitian.eigenvalues (e i) = (![1 - p - q, p, q] : Fin 3 → ℝ) i) ∧
      S.weightedFunctional ν (constant x) = searchReal S.H0 x p q ∧
      (P → S.Supports (fixedSpectrum ν) v (constant x)) := by
  obtain ⟨ν,hν,e,he,a,ha,hm⟩ := spec hs h hf
  refine ⟨ν,hν,e,he,?_,?_⟩
  · rw [searchReal, dite_eq_left h, ha.csInf_eq, hm]
  intro hp
  obtain ⟨φ,hφ,hopt⟩ := hc hp
  have heq := fixedSpectrum_eq_range hν (weights h) e he
  have hmφ : state (weights h) φ ∈ fixedSpectrum ν := by rw [heq]; exact ⟨φ,rfl⟩
  apply (S.supports_matrix_iff (compact_spectrum hν) ⟨_,hmφ⟩ v).mpr
  refine ⟨_,hmφ,?_,?_⟩
  · unfold Scope.dens
    rw [hs]; exact funext fun _ => hφ
  · rw [heq]
    rintro _ ⟨ψ,rfl⟩
    exact hopt ψ

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
