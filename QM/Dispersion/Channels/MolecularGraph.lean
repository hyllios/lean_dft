/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.InteractionVector
import QM.Dispersion.Channels.IndependentGround

/-!
# Translating the independent graph into the physical molecule

If the interatomic interaction times a domain vector is in L², translating
its second electron gives an explicit graph pair for the molecular Hamiltonian.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap
open scoped InnerProductSpace ComplexConjugate Laplacian
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- Translate a two-electron state by a common configuration-space vector. -/
noncomputable def translateState (a : S) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x-a) (measurePreserving_sub_right volume a)

theorem translateState_ae (a : S) (u : H) :
    ⇑(translateState a u) =ᵐ[volume] fun x => u (x-a) := Lp.coeFn_compMeasurePreserving u _

private lemma translate_inverse (a : S) (u : H) : translateState (-a) (translateState a u) = u := by
  apply Lp.ext
  filter_upwards [translateState_ae (-a) (translateState a u),
    (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae_eq_comp (translateState_ae a u)] with x hx hy
  exact hx.trans (hy.trans (by simp))

private lemma inner_translate (a : S) (u v : H) :
    inner ℂ (translateState a u) v = inner ℂ u (translateState (-a) v) := by
  rw [← (translateState (-a)).inner_map_map (translateState a u) v,translate_inverse]

private lemma shift_pos (z : E) (x : S) :
    x + posAdj 1 z = hydrogenConfiguration z (pos 0 x,pos 1 x) := by
  apply pos_injective (N := 2)
  intro j
  obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions z (pos 0 x,pos 1 x)
  rw [pos_add (N := 2),pos_posAdj]
  fin_cases j <;> simp [hl,hr]

private lemma translated_potential (R : ℝ) (n : E) (x : S) :
    (molecule 2 ![0,R • n] (fun _ => 1)).potential (x+posAdj 1 (R • n)) =
      independentHydrogenPair.potential x + interactionMultiplier R n x - 1/R := by
  rw [shift_pos]
  have h := hydrogen_molecular_potential R n (pos 0 x,pos 1 x)
  change _ = -(‖pos 0 x‖⁻¹ + ‖pos 1 x‖⁻¹) + interatomicCoulomb R n (pos 0 x,pos 1 x) - 1/R
  linarith only [h]

private lemma translated_schwartz (a : S) (f : 𝓢(S,ℂ)) :
    translateState a (schwartzIncl volume f) = schwartzIncl volume (compSubConstCLM ℂ a f) := by
  apply Lp.ext
  filter_upwards [translateState_ae a (schwartzIncl volume f),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp (schwartzIncl_coe_ae f),
    schwartzIncl_coe_ae (compSubConstCLM ℂ a f)] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

private lemma derivative_shift (a : S) (j : Fin (2*3)) (f : 𝓢(S,ℂ)) :
    dB j (compSubConstCLM ℂ a f) = compSubConstCLM ℂ a (dB j f) := by
  ext x
  rw [dB_apply,compSubConstCLM_apply,dB_apply]
  change fderiv ℝ (⇑f ∘ fun x => x-a) x _ = _
  have D : HasFDerivAt (fun y : S => y-a) (ContinuousLinearMap.id ℝ S) x := (hasFDerivAt_id x).sub_const a
  rw [((f.differentiableAt (x := _)).hasFDerivAt.comp x D).fderiv]
  rfl

private lemma lap_shift (a : S) (f : 𝓢(S,ℂ)) (x : S) :
    (Δ (⇑(compSubConstCLM ℂ a f) : S → ℂ)) x = (Δ (⇑f : S → ℂ)) (x-a) := by
  simp only [laplacian_schwartz_eq_sum,derivative_shift,compSubConstCLM_apply]

private lemma core_difference (R : ℝ) (n : E) (f : 𝓢(S,ℂ)) :
    let a := posAdj (1 : Fin 2) (R • n)
    let g := compSubConstCLM ℂ (-a) f
    let Q := molecule 2 ![0,R • n] (fun _ => 1)
    let M := Q.hamiltonianOperator (Q.schwartzDom _ (molecule_potential ..) f)
    let I := independentHydrogenPair.hamiltonianOperator (independentHydrogenPair.schwartzDom _ independent_potential_eq g)
    ⇑(translateState (-a) M - I) =ᵐ[volume] fun x => ((interactionMultiplier R n x - 1/R : ℝ):ℂ)*g x := by
  intro a g Q M I
  have hm := Q.hamiltonian_schwartz_ae _ (molecule_m ..) (molecule_potential ..) f
  have hi := independentHydrogenPair.hamiltonian_schwartz_ae independentTerms rfl independent_potential_eq g
  filter_upwards [Lp.coeFn_sub (translateState (-a) M) I,translateState_ae (-a) M,
    (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae_eq_comp hm,hi] with x hs ht hx hy
  change M (x- -a) = _ at hx
  change I x = _ at hy
  rw [hs,Pi.sub_apply,ht,hx,hy]
  simp only [Function.comp_apply,g,lap_shift,compSubConstCLM_apply,sub_neg_eq_add,a,Q,translated_potential,Complex.ofReal_sub,Complex.ofReal_add]
  ring

/-- Domain and action of the translated trial for the actual molecular
Hamiltonian, including the internuclear constant on the left. -/
theorem molecular_graph_of_interaction (R : ℝ) (n : E) (u : independentOperator.domain) (h : H)
    (hh : ⇑h =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*(u:H) x) :
    let a := posAdj (1 : Fin 2) (R • n)
    let Q := molecule 2 ![0,R • n] (fun _ => 1)
    ∃ t : Q.hamiltonianOperator.closure.domain, (t:H) = translateState a (u:H) ∧
      Q.hamiltonianOperator.closure t + ((1/R:ℝ):ℂ) • (t:H) = translateState a (independentOperator u + h) := by
  intro a Q
  let c : ℂ := ((1/R:ℝ):ℂ)
  let v : H := independentOperator u + h - c • (u:H)
  have sa := isSelfAdjoint_molecule ![0,R • n] (fun _ => 1) 2
  suffices graph : ∃ t : Q.hamiltonianOperator.closure.domain, (t:H) = translateState a (u:H) ∧
      Q.hamiltonianOperator.closure t = translateState a v by
    obtain ⟨t,ht,he⟩ := graph
    refine ⟨t,ht,?_⟩
    rw [ht,he,show translateState a v = translateState a (independentOperator u+h)-c • translateState a (u:H) by
      simp only [v,map_sub,map_smul],sub_add_cancel]
  apply LinearPMap.IsEssentiallySelfAdjoint.graph_from_weak Q.hamiltonianOperator sa
  intro y
  obtain ⟨f,hf⟩ := exists_schwartz_of_mem_domain ![0,R • n] (fun _ => 1) y
  have eq : y = Q.schwartzDom _ (molecule_potential ..) f := Subtype.ext hf
  rw [eq,inner_translate,inner_translate]
  let g := compSubConstCLM ℂ (-a) f
  let M := Q.hamiltonianOperator (Q.schwartzDom _ (molecule_potential ..) f)
  let I := independentHydrogenPair.hamiltonianOperator (independentHydrogenPair.schwartzDom _ independent_potential_eq g)
  change inner ℂ v (translateState (-a) (schwartzIncl volume f)) = inner ℂ (u:H) (translateState (-a) M)
  rw [translated_schwartz]
  let G := schwartzIncl volume g
  let y₀ := independentHydrogenPair.schwartzDom _ independent_potential_eq g
  let t₀ : independentOperator.domain := ⟨y₀.val,independentHydrogenPair.hamiltonianOperator.le_closure.1 y₀.property⟩
  have ht₀ : independentOperator t₀ = I := (independentHydrogenPair.hamiltonianOperator.le_closure.2 rfl).symm
  have sm := (LinearPMap.IsSelfAdjoint.isSymmetric independentOperator_selfAdjoint) u t₀
  rw [ht₀] at sm
  change inner ℂ (independentOperator u) G = inner ℂ (u:H) I at sm
  have mul : inner ℂ (h-c • (u:H)) G = inner ℂ (u:H) (translateState (-a) M-I) := by
    rw [inner_eq_integral_conj_mul,inner_eq_integral_conj_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub h (c • (u:H)),Lp.coeFn_smul c (u:H),hh,schwartzIncl_coe_ae g,
      core_difference R n f] with x hs hc hx hg he
    change G x = _ at hg
    change (translateState (-a) M-I) x = _ at he
    rw [hs,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hx,hg,he]
    simp only [c,map_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_sub]
    ring
  change inner ℂ v G = _
  rw [show v = independentOperator u + (h-c • (u:H)) by dsimp [v]; abel,
    inner_add_left,sm,mul,inner_sub_right]
  abel

end QM.Dispersion
