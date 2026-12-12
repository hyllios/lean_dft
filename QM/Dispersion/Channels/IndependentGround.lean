/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.IndependentOperator

/-!
# The independent product ground state

Apply the atomic 1s eigenvalue equation to both slices of a Schwartz test.
The resulting weak equation places the product orbital in the graph of the
closed independent-atom Hamiltonian.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap
open scoped InnerProductSpace ComplexConjugate Laplacian
local notation "A" => Space 3
local notation "S" => Space (2*3)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Qa" => (molecule 1 ![(0:E)] (fun _ => 1))
local notation "Q" => independentHydrogenPair

private noncomputable def atomicResidual (g : 𝓢(A,ℂ)) (x : A) : ℂ :=
  -(1/2)*(∑ j, dB j (dB j g) x) + ((-‖x‖⁻¹ : ℝ) : ℂ)*g x + (1/2)*g x

private lemma atomic_weak (g : 𝓢(A,ℂ)) :
    (∫ x, ((slater 0 x : ℝ) : ℂ)*atomicResidual g x) = 0 := by
  obtain ⟨w,_,hw,he⟩ := atomic_ground_eigenvector
  let y := (Qa).schwartzDom _ (molecule_potential ..) g
  let v : (Qa).hamiltonianOperator.closure.domain := ⟨y.val,(Qa).hamiltonianOperator.le_closure.1 y.property⟩
  have eq : (Qa).hamiltonianOperator.closure v = (Qa).hamiltonianOperator y :=
    ((Qa).hamiltonianOperator.le_closure.2 rfl).symm
  have h := (LinearPMap.IsSelfAdjoint.isSymmetric (isSelfAdjoint_molecule ![(0:E)] (fun _ => 1) 1)) w v
  rw [he,eq,inner_smul_left] at h
  let H := (Qa).hamiltonianOperator y
  let u := schwartzIncl volume g
  have zero : inner ℂ (w : (Qa).HS) (H + (1/2:ℂ) • u) = 0 := by
    rw [inner_add_right,inner_smul_right]
    change conj (-(1/2) : ℂ) * inner ℂ (w : (Qa).HS) u = inner ℂ (w : (Qa).HS) H at h
    rw [← h,show conj (-(1/2):ℂ) = -(1/2) by rw [show (-(1/2):ℂ) = ((-(1/2):ℝ):ℂ) by push_cast; rfl,Complex.conj_ofReal]]
    ring
  rw [inner_eq_integral_conj_mul] at zero
  refine (integral_congr_ae ?_).trans zero
  filter_upwards [hw,(Qa).hamiltonian_schwartz_ae _ rfl (molecule_potential ..) g,
    Lp.coeFn_add H ((1/2:ℂ) • u),Lp.coeFn_smul (1/2:ℂ) u,schwartzIncl_coe_ae g] with x hx hH hA hS hg
  change H x = _ at hH
  change u x = _ at hg
  simp only [atomicResidual,hA,Pi.add_apply,hS,Pi.smul_apply,smul_eq_mul,hg,hH,hx,Complex.conj_ofReal,
    hydrogen_atomic_potential,laplacian_schwartz_eq_sum]

private noncomputable def part (i : Fin 2) (f : 𝓢(S,ℂ)) (x : S) : ℂ :=
  -(1/2)*(∑ j, dB (idx i j) (dB (idx i j) f) x) + ((-‖pos i x‖⁻¹ : ℝ) : ℂ)*f x + (1/2)*f x

private lemma part_mem (i : Fin 2) (f : 𝓢(S,ℂ)) : MemLp (part i f) 2 := by
  have hk := memLp_finsetSum (f := fun j x => dB (idx i j) (dB (idx i j) f) x) Finset.univ
    (fun j _ => (dB (idx i j) (dB (idx i j) f)).memLp 2)
  have hc := (nucleusTerm i 0 (-1)).memHS_smul f
  have hv : MemLp (fun x => ((-‖pos i x‖⁻¹ : ℝ):ℂ)*f x) 2 volume := MemLp.ae_eq (hf_Lp := hc) (by
    filter_upwards [schwartzIncl_coe_ae f] with x hx
    simp [Function.comp_apply,nucleusTerm_toFun,div_eq_mul_inv,hx])
  exact ((hk.const_mul (-(1/2):ℂ)).add hv).add ((f.memLp 2).const_mul (1/2))

private lemma ground_weak (f : 𝓢(S,ℂ)) :
    (∫ x, (neutralProductOrbital 0 x : ℂ)*(part 0 f x + part 1 f x)) = 0 := by
  obtain ⟨C,mp,emb,posC,hg,hh⟩ := exists_atomic_slices f
  have prodMem : MemLp (fun x => (neutralProductOrbital 0 x : ℂ)) 2 volume :=
    MemLp.ae_eq continuumGround_ae (Lp.memLp continuumGround)
  let V (i : Fin 2) (x : S) := (neutralProductOrbital 0 x : ℂ)*part i f x
  have hi (i : Fin 2) : Integrable (V i) := prodMem.integrable_mul (part_mem i f)
  have pj (p : A × A) : (neutralProductOrbital 0 (C p) : ℂ) =
      ((slater 0 p.1 : ℝ) : ℂ) * ((slater 0 p.2 : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ)^2 := by
    obtain ⟨hl,hr⟩ := posC p
    simp only [neutralProductOrbital,hl,hr,sub_zero,LinearIsometryEquiv.norm_map,slater,
      Complex.ofReal_mul,Complex.ofReal_div]
    ring
  have z₀ (y : A) : (∫ x, V 0 (C (x,y))) = 0 := by
    obtain ⟨g,eq⟩ := hg y
    have e (x : A) : V 0 (C (x,y)) = (((slater 0 y : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ)^2) *
        (((slater 0 x : ℝ) : ℂ) * atomicResidual g x) := by
      obtain ⟨eg,ed⟩ := eq x
      simp only [V,pj,part,atomicResidual,ed,eg,(posC (x,y)).1,LinearIsometryEquiv.norm_map]
      ring
    simp_rw [e,integral_const_mul,atomic_weak,mul_zero]
  have z₁ (x : A) : (∫ y, V 1 (C (x,y))) = 0 := by
    obtain ⟨g,eq⟩ := hh x
    have e (y : A) : V 1 (C (x,y)) = (((slater 0 x : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ)^2) *
        (((slater 0 y : ℝ) : ℂ) * atomicResidual g y) := by
      obtain ⟨eg,ed⟩ := eq y
      simp only [V,pj,part,atomicResidual,ed,eg,(posC (x,y)).2,LinearIsometryEquiv.norm_map]
      ring
    simp_rw [e,integral_const_mul,atomic_weak,mul_zero]
  simp_rw [mul_add]
  rw [integral_add (hi 0) (hi 1),← mp.integral_comp emb (V 0),← mp.integral_comp emb (V 1)]
  change (∫ p, V 0 (C p) ∂Measure.prod volume volume) + (∫ p, V 1 (C p) ∂Measure.prod volume volume) = 0
  rw [integral_prod_symm (fun p => V 0 (C p)) ((mp.integrable_comp_emb emb).2 (hi 0)),
    integral_prod (fun p => V 1 (C p)) ((mp.integrable_comp_emb emb).2 (hi 1))]
  simp only [z₀,z₁,integral_zero,add_zero]

private lemma add_parts (f : 𝓢(S,ℂ)) (x : S) :
    -(1/2:ℂ)*(Δ (⇑f : S → ℂ)) x + ((Q).potential x : ℂ)*f x + f x =
      part 0 f x + part 1 f x := by
  have kin := (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).sum_comp
    (fun j => dB j (dB j f) x)
  rw [Fintype.sum_prod_type,Fin.sum_univ_two] at kin
  rw [laplacian_schwartz_eq_sum, ← kin]
  change -(1/2:ℂ)*((∑ j, dB (idx 0 j) (dB (idx 0 j) f) x) + (∑ j, dB (idx 1 j) (dB (idx 1 j) f) x)) +
    ((-(‖pos 0 x‖⁻¹ + ‖pos 1 x‖⁻¹):ℝ):ℂ)*f x + f x = _
  simp only [part,Complex.ofReal_neg,Complex.ofReal_add]
  ring

private lemma core_weak (f : 𝓢(S,ℂ)) : inner ℂ (-continuumGround) (schwartzIncl volume f) =
    inner ℂ continuumGround ((Q).hamiltonianOperator ((Q).schwartzDom independentTerms independent_potential_eq f)) := by
  let v := (Q).hamiltonianOperator ((Q).schwartzDom independentTerms independent_potential_eq f)
  let u := schwartzIncl volume f
  have h : inner ℂ continuumGround (v+u) = 0 := by
    rw [inner_eq_integral_conj_mul]
    refine (integral_congr_ae ?_).trans (ground_weak f)
    filter_upwards [continuumGround_ae,Lp.coeFn_add v u,schwartzIncl_coe_ae f,
      (Q).hamiltonian_schwartz_ae independentTerms rfl independent_potential_eq f] with x hw ha hu hv
    change v x = _ at hv
    change u x = _ at hu
    simp only [hw,ha,Pi.add_apply,hu,hv,Complex.conj_ofReal,add_parts]
  rw [inner_add_right] at h
  change inner ℂ (-continuumGround) u = inner ℂ continuumGround v
  rw [inner_neg_left]
  linear_combination -h

/-- A weak equation on an essentially self-adjoint core gives a graph pair of the closure. -/
lemma _root_.LinearPMap.IsEssentiallySelfAdjoint.graph_from_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗ.[ℂ] H) (sa : T.IsEssentiallySelfAdjoint) (u v : H)
    (weak : ∀ y : T.domain, inner ℂ v (y:H) = inner ℂ u (T y)) :
    ∃ w : T.closure.domain, (w:H) = u ∧ T.closure w = v := by
  have adj : T.adjoint = T.closure := sa.isUnbounded.adjoint_closure_eq_adjoint.symm.trans
    (LinearPMap.isSelfAdjoint_def.mp sa)
  have hdom := LinearPMap.mem_adjoint_domain_of_exists u ⟨v,weak⟩
  have graph := T.adjoint.mem_graph ⟨u,hdom⟩
  rw [LinearPMap.adjoint_apply_eq sa.hasDenseDomain _ weak] at graph
  change (u,v) ∈ T.adjoint.graph at graph
  rw [adj] at graph
  exact T.closure.mem_graph_iff.mp graph

/-- The normalized product orbital belongs to the graph of the decoupled
Hamiltonian and has energy exactly −1 Hartree. -/
theorem continuumGround_graph :
    ∃ w : independentOperator.domain, (w : (Q).HS) = continuumGround ∧ independentOperator w = -continuumGround := by
  apply LinearPMap.IsEssentiallySelfAdjoint.graph_from_weak (Q).hamiltonianOperator ((Q).coulombSumHamiltonian_isEssentiallySelfAdjoint independentTerms independent_potential_eq)
  intro y
  have hy : (y : (Q).HS) ∈ (Q).kineticOperator.domain := y.property.1
  rw [kineticOperator_domain] at hy
  obtain ⟨f,hf⟩ := hy
  have eq : y = (Q).schwartzDom independentTerms independent_potential_eq f := Subtype.ext hf.symm
  exact eq ▸ core_weak f

end QM.Dispersion
