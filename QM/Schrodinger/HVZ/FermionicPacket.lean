/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicFiber
import Mathlib.GroupTheory.Perm.Fin

/-!
# Antisymmetrizing a separated electron

## Main results

* `antisymmetricTrial_eq_on_separated` evaluates the signed average wherever electron zero
  is the unique outermost electron, for trials supported in that region.
-/

open QuantumMechanics QM.Schrodinger.Kato QM.ManyBody
open SchwartzMap SpaceDHilbertSpace MeasureTheory QuantumMechanics.SpaceDQuantumSystem
open Filter Topology
open scoped Laplacian

namespace QM.Schrodinger.HVZ

variable {n : ℕ}

/-- The placement in which the first electron is strictly farther out than all other electrons. -/
def firstElectronOuter (x : Space ((n + 1) * 3)) : Prop :=
  ∀ j : Fin n, ‖pos j.succ x‖ < ‖pos (0 : Fin (n + 1)) x‖

/-- On the original placement of a separated electron, only permutations fixing it contribute
to the signed average. Their combined coefficient is exactly `1/(n+1)`. -/
theorem antisymmetricTrial_eq_on_separated (f : 𝓢(Space ((n + 1) * 3), ℂ))
    (hs : ∀ x, f x ≠ 0 → firstElectronOuter x)
    (hf : ∀ (p : Equiv.Perm (Fin n)) x,
      f (electronPerm (residualPerm 0 p) x) = ((p.sign : ℤ) : ℂ) • f x)
    {x : Space ((n + 1) * 3)} (hx : firstElectronOuter x) :
    antisymmetricTrial f x = ((n + 1 : ℂ)⁻¹) * f x := by
  classical
  let e := Equiv.Perm.decomposeFin (n := n)
  have he (p : Equiv.Perm (Fin n)) : e.symm (0, p) = residualPerm 0 p := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [e]
    · simpa [e] using congrArg Fin.val (residualPerm_succAbove (0 : Fin (n + 1)) p k).symm
  have hoff (i : Fin (n + 1)) (hi : i ≠ 0) (p : Equiv.Perm (Fin n)) :
      f (electronPerm (e.symm (i, p)) x) = 0 := by
    by_contra hn
    let q := e.symm (i, p)
    have hq : q 0 = i := Equiv.Perm.decomposeFin_symm_apply_zero _ _
    have hpre : q.symm 0 ≠ 0 := by
      intro h
      exact hi (hq ▸ (congrArg q h).symm.trans (q.apply_symm_apply 0))
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hpre
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hi
    have h := hs _ hn j
    change ‖pos j.succ (electronPerm q x)‖ < ‖pos 0 (electronPerm q x)‖ at h
    rw [pos_electronPerm, pos_electronPerm, hj, q.apply_symm_apply, hq, ← hk] at h
    exact (hx k).asymm h
  let F (p : Equiv.Perm (Fin (n + 1))) := ((p.sign : ℤ) : ℂ) • f (electronPerm p x)
  change ((n + 1).factorial : ℂ)⁻¹ • (∑ p, ((p.sign : ℤ) : ℂ) • exchangeSchwartz p f) x = _
  rw [_root_.sum_apply]
  change ((n + 1).factorial : ℂ)⁻¹ • ∑ p, F p = _
  rw [← Equiv.sum_comp e.symm F, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hon (p : Equiv.Perm (Fin n)) : F (e.symm (0, p)) = f x := by
      simp only [F, he, residualPerm_sign, hf, smul_smul, sign_mul_sign, one_smul]
    simp only [hon, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, smul_eq_mul]
    field_simp [factorial_ne_zero' (N := n) (𝕜 := ℂ)]
  · intro i _ hi
    exact Finset.sum_eq_zero fun p _ ↦ by simp [F, hoff i hi p]
  · simp

/-- For a separated cluster trial, projection scales the squared norm and the quadratic form
by the same factor. The gap between placements also separates the support of the Laplacian. -/
theorem fermionicEnergy_le_separated_form {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)
    (f : 𝓢(Space ((n + 1) * 3), ℂ))
    (hs : ∀ x ∈ tsupport (⇑f), firstElectronOuter x)
    (hf : ∀ (p : Equiv.Perm (Fin n)) x,
      f (electronPerm (residualPerm 0 p) x) = ((p.sign : ℤ) : ℂ) • f x) :
    fermionicEnergy R Z (n + 1) * (∫ x, ‖f x‖ ^ 2) ≤
      kinForm f + potForm (molecule (n + 1) R Z).potential f := by
  let Q := molecule (n + 1) R Z
  let hQ := molecule_potential R Z (n + 1)
  let H (g : 𝓢(Space ((n + 1) * 3), ℂ)) := Q.hamiltonianOperator (Q.schwartzDom _ hQ g)
  let I := schwartzIncl (d := (n + 1) * 3) volume
  let w := antisymmetricTrial f
  let c : ℝ := (n + 1 : ℝ)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hw : I w ∈ fermionicSector (n + 1) := antisymmetrize_schwartzIncl f ▸ antisymmetrize_mem _
  have hx x (h : x ∈ tsupport (⇑f)) : w x = (c : ℂ) * f x := by
    simpa [c] using antisymmetricTrial_eq_on_separated f (fun y hy ↦ hs y (subset_tsupport _ hy))
      hf (hs x h)
  have pair (v : Q.HS) (hv : ∀ᵐ x ∂volume, x ∉ tsupport (⇑f) → v x = 0) :
      inner ℂ (I w) v = (c : ℂ) * inner ℂ (I f) v := by
    rw [inner_schwartzIncl_eq, inner_schwartzIncl_eq, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hv] with x h
    by_cases h' : x ∈ tsupport (⇑f)
    · rw [hx x h', map_mul, Complex.conj_ofReal, mul_assoc]
    · simp [h h']
  have hv := pair (I f) (by
    filter_upwards [schwartzIncl_coe_ae f] with x h hx
    exact h.trans (image_eq_zero_of_notMem_tsupport hx))
  have hnorm : (∫ x, ‖w x‖ ^ 2) = c * (∫ x, ‖f x‖ ^ 2) := by
    have hi : inner ℂ (I w) (I w) = inner ℂ (I w) (I f) := by
      exact (congrArg (inner ℂ (I w)) (antisymmetrize_schwartzIncl f).symm).trans
        (inner_antisymmetrize hw _)
    rw [← hi, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hv
    simpa [← norm_schwartzIncl_sq, ← Complex.ofReal_pow, I] using congrArg Complex.re hv
  have hE := pair (H f) (by
    filter_upwards [Q.hamiltonian_schwartz_ae _ (molecule_m R Z _) hQ f] with x h hx
    have hloc : (⇑f) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hl := (InnerProductSpace.laplacian_congr_nhds hloc).eq_of_nhds
    change (Q.hamiltonianOperator (Q.schwartzDom _ hQ f)) x = 0
    simp [h, hl, hloc.eq_of_nhds])
  have hi : inner ℂ (I w) (H w) = inner ℂ (I w) (H f) := by
    rw [show H w = antisymmetrize _ (H f) from hamiltonian_antisymmetricTrial R Z f,
      inner_antisymmetrize hw]
  have hform := congrArg Complex.re (hi.trans hE)
  change (inner ℂ (I w) (H w)).re = _ at hform
  rw [Complex.re_ofReal_mul] at hform
  have hwf := Q.form_schwartz _ (molecule_m R Z _) hQ w
  have hff := Q.form_schwartz _ (molecule_m R Z _) hQ f
  change (inner ℂ (I w) (H w)).re = _ at hwf
  change (inner ℂ (I f) (H f)).re = _ at hff
  rw [hwf, hff] at hform
  have hle := form_ge_fermionicEnergy R Z w hw
  rw [hnorm, hform, mul_left_comm (fermionicEnergy R Z (n + 1)) c] at hle
  exact le_of_mul_le_mul_left hle hc

end QM.Schrodinger.HVZ
