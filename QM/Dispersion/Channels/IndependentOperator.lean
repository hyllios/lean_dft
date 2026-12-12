/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.DipoleSource
import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!
# The independent hydrogen-pair Hamiltonian

The Coulomb-sum realization on six-dimensional laboratory space is essentially
self-adjoint on Schwartz functions. A rank-one term on the product orbital
removes its ground direction, so the dissociation energy lies in the resolvent
set of the lifted operator.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "S" => Space (2*3)

/-- The two independent hydrogen atoms in coordinates relative to their nuclei. -/
noncomputable def independentHydrogenPair : SpaceDQuantumSystem (2*3) where
  m := (molecule 2 ![(0 : EuclideanSpace ℝ (Fin 3))] (fun _ => 1)).m
  hm := (molecule 2 ![(0 : EuclideanSpace ℝ (Fin 3))] (fun _ => 1)).hm
  potential x := -(‖pos 0 x‖⁻¹ + ‖pos 1 x‖⁻¹)

local notation "Q" => independentHydrogenPair
/-- The two attractive one-electron Coulomb terms. -/
noncomputable abbrev independentTerms (i : Fin 2) := nucleusTerm i 0 (-1)

lemma independent_potential_eq : (Q).potential = coulombSum independentTerms := by
  funext x
  simp [independentHydrogenPair,coulombSum,independentTerms,nucleusTerm_toFun,Fin.sum_univ_two,div_eq_mul_inv]

/-- The self-adjoint operator whose reduced resolvent enters the continuum coefficient. -/
noncomputable abbrev independentOperator := (Q).hamiltonianOperator.closure

theorem independentOperator_selfAdjoint : IsSelfAdjoint independentOperator :=
  (Q).coulombSumHamiltonian_isEssentiallySelfAdjoint _ independent_potential_eq

-- The six-dimensional molecular and L² coercions are definitionally equal across both graph representations.
set_option maxHeartbeats 800000 in
private lemma core_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : (Q).hamiltonianOperator.domain, (-1+δ)*‖(x : (Q).HS)‖^2 ≤
      (inner ℂ (x : (Q).HS) ((Q).hamiltonianOperator x)).re + δ*‖inner ℂ continuumGround (x : (Q).HS)‖^2 := by
  obtain ⟨δ,hd,gap⟩ := hydrogen_assigned_neutral_gap
  refine ⟨δ,hd,fun x => ?_⟩
  have hx := x.property.1
  rw [kineticOperator_domain] at hx
  obtain ⟨f,hf⟩ := hx
  have eq : x = (Q).schwartzDom independentTerms independent_potential_eq f := Subtype.ext hf.symm
  rw [eq]
  change (-1+δ)*‖schwartzIncl volume f‖^2 ≤
    (inner ℂ (schwartzIncl volume f) ((Q).hamiltonianOperator ((Q).schwartzDom independentTerms independent_potential_eq f))).re +
      δ*‖inner ℂ continuumGround (schwartzIncl volume f)‖^2
  rw [(Q).form_schwartz independentTerms rfl independent_potential_eq f,norm_schwartzIncl_sq,inner_eq_integral_conj_mul]
  have proj : (fun x => conj (continuumGround x) * schwartzIncl volume f x) =ᵐ[volume]
      fun x => (neutralProductOrbital 0 x : ℂ) * f x := by
    filter_upwards [continuumGround_ae,schwartzIncl_coe_ae f] with s h₁ h₂
    simp only [h₁,h₂,Complex.conj_ofReal]
  rw [integral_congr_ae proj]
  change _ ≤ kinForm f + (∫ x, -(‖pos 0 x‖⁻¹ + ‖pos 1 x‖⁻¹) * ‖f x‖^2) + _
  simp only [neg_mul,integral_neg,← sub_eq_add_neg]
  simpa only [sub_zero] using gap 0 f

/-- On the full operator domain, the shifted neutral form controls the
distance to the product ground state. -/
theorem independentOperator_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : independentOperator.domain, (-1+δ)*‖(x : (Q).HS)‖^2 ≤
      (inner ℂ (x : (Q).HS) (independentOperator x)).re + δ*‖inner ℂ continuumGround (x : (Q).HS)‖^2 := by
  obtain ⟨δ,hd,gap⟩ := core_gap
  refine ⟨δ,hd,fun x => ?_⟩
  have cl := ((Q).coulombSumHamiltonian_isEssentiallySelfAdjoint _ independent_potential_eq).isClosable
  obtain ⟨u,hu,hv⟩ := (LinearPMap.mem_graph_closure_iff cl).mp
    (independentOperator.mem_graph x)
  exact le_of_tendsto_of_tendsto' ((hu.norm.pow 2).const_mul _) (((Complex.continuous_re.tendsto _).comp
    (hu.inner hv)).add (((tendsto_const_nhds (x := continuumGround)).inner hu).norm.pow 2 |>.const_mul δ))
    fun k => gap (u k)

/-- Lifting the product direction places −1 in the resolvent set of the
actual continuum operator. -/
theorem independent_lifted_resolvent :
    ∃ δ : ℝ, 0 < δ ∧ (-1 : ℂ) ∈ (independentOperator.shiftOne continuumGround δ).resolventSet := by
  obtain ⟨δ,hd,gap⟩ := independentOperator_gap
  let B := independentOperator.shiftOne continuumGround δ
  have sa := independentOperator.isSelfAdjoint_shiftOne continuumGround δ independentOperator_selfAdjoint
  refine ⟨δ,hd,?_⟩
  rw [LinearPMap.IsSelfAdjoint.resolventSet_eq_regularityDomain sa]
  refine ⟨δ,hd,fun x => ?_⟩
  let v : (Q).HS := x
  have val : (inner ℂ v (B x - (-1 : ℂ) • v)).re =
      (inner ℂ v (independentOperator x)).re + δ*‖inner ℂ continuumGround v‖^2 + ‖v‖^2 := by
    rw [show B x = independentOperator x + (δ : ℂ) • inner ℂ continuumGround v • continuumGround from rfl,
      neg_one_smul,sub_neg_eq_add,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
      ← inner_conj_symm v continuumGround,Complex.mul_conj,inner_self_eq_norm_sq_to_K]
    simp [Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]
  have g := gap x
  change (-1+δ)*‖v‖^2 ≤ _ at g
  have low : δ*‖v‖^2 ≤ (inner ℂ v (B x - (-1 : ℂ) • v)).re := by rw [val]; linarith
  have cs := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (B x - (-1 : ℂ) • v))
  change δ*‖v‖ ≤ ‖B x - (-1 : ℂ) • v‖
  by_cases hv : v = 0
  · rw [hv,norm_zero,mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by nlinarith only [low.trans cs] : ‖v‖*(δ*‖v‖) ≤ ‖v‖*_) (norm_pos_iff.mpr hv)

end QM.Dispersion
