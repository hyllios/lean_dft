/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.MolecularGraph
import QM.Schrodinger.HVZ.SchwartzCore

/-!
# Rotational invariance of the two-proton variational energy
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap
open scoped InnerProductSpace Laplacian
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
private noncomputable abbrev mol (z : E) := molecule 2 ![0,z] (fun _ => 1)

private noncomputable def act (O : E ≃ₗᵢ[ℝ] E) (x : S) : S := ∑ i, posAdj i (O (pos i x))

private lemma pos_act (O : E ≃ₗᵢ[ℝ] E) (x : S) (i : Fin 2) : pos i (act O x) = O (pos i x) := by
  unfold act
  rw [pos_sum]
  simp [pos_posAdj]

private noncomputable def rotate (O : E ≃ₗᵢ[ℝ] E) : S ≃ₗᵢ[ℝ] S where
  toFun := act O
  invFun := act O.symm
  left_inv x := pos_injective fun i => by rw [pos_act,pos_act,O.symm_apply_apply]
  right_inv x := pos_injective fun i => by rw [pos_act,pos_act,O.apply_symm_apply]
  map_add' x y := pos_injective fun i => by rw [pos_act,pos_add,pos_add,pos_act,pos_act,map_add]
  map_smul' c x := pos_injective fun i => by
    change pos i (act O (c • x)) = (posCLM i) (c • act O x)
    rw [pos_act,map_smul]
    change O ((posCLM i) (c • x)) = c • pos i (act O x)
    rw [map_smul,map_smul,pos_act,posCLM_apply]
  norm_map' x := by
    change ‖act O x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_sum_pos,norm_sq_eq_sum_pos x]
    simp only [pos_act,LinearIsometryEquiv.norm_map]

private lemma potential_rotate (O : E ≃ₗᵢ[ℝ] E) (z : E) (x : S) :
    (mol (O z)).potential (rotate O x) = (mol z).potential x := by
  change (mol (O z)).potential (act O x) = _
  rw [molecule_potential_eq,molecule_potential_eq]
  unfold molecularPotential
  have centers (k : Fin 2) : (![0,O z] : Fin 2 → E) k = O ((![0,z] : Fin 2 → E) k) := by fin_cases k <;> simp
  simp only [pos_act,centers,← map_sub,LinearIsometryEquiv.norm_map]

private lemma energy_rotate_le (O : E ≃ₗᵢ[ℝ] E) (z : E) :
    molEnergy 2 ![0,z] (fun _ => 1) ≤ molEnergy 2 ![0,O z] (fun _ => 1) := by
  apply le_molEnergy_of_schwartz
  intro f hf
  let L := rotate O
  let U : H →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ ℂ L L.measurePreserving
  let g : 𝓢(S,ℂ) := compCLMOfContinuousLinearEquiv (F := ℂ) ℂ L.toContinuousLinearEquiv f
  have mp := L.measurePreserving.quasiMeasurePreserving
  have hx : U (schwartzIncl volume f) = schwartzIncl volume g := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (schwartzIncl volume f) L.measurePreserving).trans
      ((mp.ae_eq_comp (schwartzIncl_coe_ae f)).trans (schwartzIncl_coe_ae g).symm)
  have hz := molecule_potential ![0,z] (fun _ => 1) 2
  have ho := molecule_potential ![0,O z] (fun _ => 1) 2
  let v := (mol (O z)).schwartzDom _ ho f
  let w := (mol z).schwartzDom _ hz g
  have hy : U ((mol (O z)).hamiltonianOperator v) = (mol z).hamiltonianOperator w := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving ((mol (O z)).hamiltonianOperator v) L.measurePreserving).trans ?_
    refine (mp.ae_eq_comp ((mol (O z)).hamiltonian_schwartz_ae _ rfl ho f)).trans ?_
    filter_upwards [(mol z).hamiltonian_schwartz_ae _ rfl hz g] with x he
    rw [he]
    change -(1/2:ℂ)*(Δ (⇑f)) (L x) + ((mol (O z)).potential (L x):ℂ)*f (L x) =
      -(1/2:ℂ)*(Δ (⇑f ∘ L)) x + ((mol z).potential x:ℂ)*f (L x)
    have h := laplacian_comp_symm_apply L.symm (f.smooth 2) (L x)
    simp only [LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.symm_apply_apply] at h
    rw [h,potential_rotate]
  have en := U.inner_map_map (schwartzIncl volume f) ((mol (O z)).hamiltonianOperator v)
  rw [hx,hy] at en
  have val := congrArg Complex.re en
  rw [(mol z).form_schwartz _ rfl hz g,(mol (O z)).form_schwartz _ rfl ho f] at val
  have norm : (∫ x, ‖g x‖^2) = 1 := by rw [← norm_schwartzIncl_sq,← hx,LinearIsometry.norm_map,norm_schwartzIncl_sq,hf]
  have l := form_ge_molEnergy ![0,z] (fun _ => 1) 2 g
  rw [norm,mul_one,val] at l
  exact l

/-- Rigid orthogonal changes of the internuclear axis leave the unrestricted
ground energy invariant. -/
theorem hydrogen_energy_isotropic (z w : E) (h : ‖z‖=‖w‖) :
    molEnergy 2 ![0,z] (fun _ => 1) = molEnergy 2 ![0,w] (fun _ => 1) := by
  have le (a b : E) (e : ‖a‖=‖b‖) :
      molEnergy 2 ![0,a] (fun _ => 1) ≤ molEnergy 2 ![0,b] (fun _ => 1) := by
    let O := (ℝ ∙ (a-b))ᗮ.reflection
    have eq : O a=b := Submodule.reflection_sub e
    simpa only [eq] using energy_rotate_le O a
  exact le_antisymm (le _ _ h) (le _ _ h.symm)

end QM.Dispersion
