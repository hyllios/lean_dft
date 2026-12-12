/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.TwoStateComparison
import QM.Dispersion.Channels.ParityTrial
import QM.Dispersion.Channels.TrialComplement

/-!
# Molecular form comparison using even and odd trial states
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "P" => exchange swapElectrons

private lemma parity_perp (t y : H)
    (hp : inner ℂ (parityTrial true t) y=0) (hm : inner ℂ (parityTrial false t) y=0) :
    inner ℂ t y=0 ∧ inner ℂ (P t) y=0 := by
  change inner ℂ (t+P t) y = 0 at hp
  change inner ℂ (t-P t) y = 0 at hm
  rw [inner_add_left] at hp
  rw [inner_sub_left,sub_eq_zero] at hm
  rw [← hm,← two_mul] at hp
  have h := (mul_eq_zero.mp hp).resolve_left (by norm_num)
  exact ⟨h,hm ▸ h⟩

/-- Operator domain of the two-proton electronic Hamiltonian. -/
noncomputable abbrev molecularDomain (R : ℝ) (n : E) := (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure.domain

/-- The molecular Hamiltonian shifted by the nuclear repulsion and the dissociation threshold. -/
noncomputable def shiftedAction (R : ℝ) (n : E) :
    (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure.domain →ₗ[ℂ] H :=
  let T := (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure
  T.toFun + (((1/R:ℝ):ℂ) • T.domain.subtype + T.domain.subtype)

lemma shifted_eq (R : ℝ) (n : E) (x : (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure.domain) :
    shiftedAction R n x = (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure x + ((1/R:ℝ):ℂ) • (x:H)+(x:H) := by
  exact (add_assoc _ _ _).symm

private lemma shifted_symm (R : ℝ) (n : E) (x y : (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure.domain) :
    inner ℂ (shiftedAction R n x) (y:H) = inner ℂ (x:H) (shiftedAction R n y) := by
  have hsa : IsSelfAdjoint (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure :=
    essSA_molecule ..
  simp only [shifted_eq,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,LinearPMap.IsSelfAdjoint.isSymmetric hsa x y]

lemma shifted_form (R : ℝ) (n : E) (x : (molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure.domain) :
    (inner ℂ (x:H) (shiftedAction R n x)).re =
      (inner ℂ (x:H) ((molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure x)).re + (1/R+1)*‖(x:H)‖^2 := by
  rw [shifted_eq,inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul]
  have self : (inner ℂ (x:H) (x:H)).re = ‖(x:H)‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [self]
  ring

private lemma parity_graph (R : ℝ) (n : E) (t a : H)
    (ht : ∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v = a) (s : Bool) :
    ∃ v : molecularDomain R n, (v:H) = parityTrial s t ∧ shiftedAction R n v = parityTrial s a := by
  let Q := molecule 2 ![0,R • n] (fun _ => 1)
  obtain ⟨v,hv,ha⟩ := ht
  have m := exchange_mem_hamiltonian_graph ![0,R • n] (fun _ => 1) swapElectrons (Q.hamiltonianOperator.closure.mem_graph v)
  obtain ⟨w,hw,hb⟩ := (LinearPMap.mem_graph_iff _).mp m
  have hwe : (w:H) = P t := by rw [← hv]; exact hw
  have hwa : shiftedAction R n w = P a := by
    rw [← ha,shifted_eq,shifted_eq,map_add,map_add,map_smul,hb,hw]
  cases s
  · exact ⟨v-w,by change (v:H)-(w:H)=_; rw [hv,hwe]; rfl,by rw [map_sub,ha,hwa]; rfl⟩
  · exact ⟨v+w,by change (v:H)+(w:H)=_; rw [hv,hwe]; rfl,by rw [map_add,ha,hwa]; rfl⟩

private noncomputable def normalizer (v : H) : ℂ := ((‖v‖⁻¹:ℝ):ℂ)

private lemma normalizer_norm (v : H) : ‖normalizer v‖ = ‖v‖⁻¹ := by simp [normalizer]

private lemma normalized_form (v a : H) :
    (inner ℂ (normalizer v • v) (normalizer v • a)).re = (inner ℂ v a).re / ‖v‖^2 := by
  simp only [inner_smul_left,inner_smul_right,normalizer,Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

private lemma parity_unit_data (R : ℝ) (n : E) (t a : H)
    (ht : ∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v = a) (s : Bool)
    (hn : 1 ≤ ‖parityTrial s t‖) :
    ∃ v : molecularDomain R n, (v:H) = normalizer (parityTrial s t) • parityTrial s t ∧
      shiftedAction R n v = normalizer (parityTrial s t) • parityTrial s a ∧ ‖(v:H)‖ = 1 ∧
      ‖shiftedAction R n v‖ ≤ 2*‖a‖ := by
  obtain ⟨p,hp,ha⟩ := parity_graph R n t a ht s
  let u := parityTrial s t
  refine ⟨normalizer u • p,?_,?_,?_,?_⟩
  · change normalizer u • (p:H) = _; rw [hp]
  · rw [map_smul,ha]
  · change ‖normalizer u • (p:H)‖ = 1
    rw [hp,norm_smul,normalizer_norm,inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one hn).ne']
  · rw [map_smul,ha,norm_smul,normalizer_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans (parityTrial_norm_le s a)

/-- The normalized even trial lies in the spin-singlet spatial graph and
its shifted form equals the even Rayleigh quotient. -/
theorem normalized_even_graph (R : ℝ) (n : E) (t a : H)
    (ht : ∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v = a)
    (hn : 1 ≤ ‖parityTrial true t‖) :
    ∃ v : molecularDomain R n, ‖(v:H)‖=1 ∧ P (v:H)=(v:H) ∧
      (inner ℂ (v:H) (shiftedAction R n v)).re =
        (inner ℂ (parityTrial true t) (parityTrial true a)).re/‖parityTrial true t‖^2 := by
  obtain ⟨v,hv,ha,nv,_⟩ := parity_unit_data R n t a ht true hn
  refine ⟨v,nv,?_,?_⟩
  · rw [hv,map_smul]
    have eq : P (parityTrial true t) = parityTrial true t := by
      change P (t+P t) = t+P t
      rw [map_add,swap_twice t,add_comm]
    rw [eq]
  · rw [hv,ha,normalized_form]

theorem molecular_parity_comparison (R : ℝ) (n : E) (t a : H)
    (ht : ∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v = a)
    {e γ : ℝ} (he : e ≤ 0) (hγ : 0 < γ)
    (hn : ∀ s, 1 ≤ ‖parityTrial s t‖)
    (hval : ∀ s, e ≤ (inner ℂ (parityTrial s t) (parityTrial s a)).re/‖parityTrial s t‖^2)
    (gap : ∀ x : molecularDomain R n, inner ℂ t (x:H)=0 → inner ℂ (P t) (x:H)=0 →
      γ*‖(x:H)‖^2 ≤ (inner ℂ (x:H) (shiftedAction R n x)).re) :
    e-2*(2*‖a‖)^2/γ ≤ molEnergy 2 ![0,R • n] (fun _ => 1)+1/R+1 := by
  obtain ⟨u,hu,au,nu,ru⟩ := parity_unit_data R n t a ht true (hn true)
  obtain ⟨v,hv,av,nv,rv⟩ := parity_unit_data R n t a ht false (hn false)
  have orth (x y : H) (c d : ℂ) : inner ℂ (c • parityTrial true x) (d • parityTrial false y) = 0 := by
    rw [inner_smul_left,inner_smul_right,parityTrial_orthogonal,mul_zero,mul_zero]
  have norm_ne (s : Bool) : normalizer (parityTrial s t) ≠ 0 := by
    simp [normalizer,(lt_of_lt_of_le zero_lt_one (hn s)).ne']
  have perp (x : H) (c : ℂ) (h : c ≠ 0) (y : H) (hy : inner ℂ (c • x) y = 0) : inner ℂ x y = 0 := by
    rw [inner_smul_left] at hy
    exact (mul_eq_zero.mp hy).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr h)
  have low := two_state_form_lower (shiftedAction R n) (shifted_symm R n) u v nu nv
    (by rw [hu,hv]; exact orth ..) (by rw [au,hv]; exact orth ..) he hγ
    (by change e ≤ (inner ℂ (u:H) (shiftedAction R n u)).re; rw [hu,au,normalized_form]; exact hval true) (by change e ≤ (inner ℂ (v:H) (shiftedAction R n v)).re; rw [hv,av,normalized_form]; exact hval false) ru rv
    (fun x p m => by
      rw [hu] at p
      rw [hv] at m
      obtain ⟨h₁,h₂⟩ := parity_perp t (x:H) (perp _ _ (norm_ne true) _ p) (perp _ _ (norm_ne false) _ m)
      exact gap x h₁ h₂)
  have bound : e-2*(2*‖a‖)^2/γ-1/R-1 ≤ molEnergy 2 ![0,R • n] (fun _ => 1) := by
    apply le_csInf (formValues_nonempty_molecule ..)
    rintro val ⟨x,nx,rfl⟩
    have b := low x
    change _ ≤ (inner ℂ (x:H) (shiftedAction R n x)).re at b
    rw [shifted_form,nx] at b
    linarith
  linarith

end QM.Dispersion
