/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.NeutralPairGap
import QM.Dispersion.MolecularCoordinates

/-!
# The independent-atom gap in molecular coordinates

Each fixed-spectator slice of a molecular Schwartz function belongs to the
atomic form domain. After translating the second nucleus, the sum of the
two integrated slice energies is the laboratory kinetic energy plus the
attraction of each electron to its assigned proton.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap
open scoped InnerProductSpace ComplexConjugate
local notation "A" => Space 3
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "Q" => (molecule 1 ![(0 : E)] (fun _ => 1))

private noncomputable def block (i : Fin 2) : A →L[ℝ] S :=
  (posCLM i).adjoint.comp Space.basis.repr.toContinuousLinearMap

private lemma block_apply (i : Fin 2) (x : A) : block i x = posAdj i (Space.basis.repr x) :=
  adjoint_posCLM i _

private lemma block_norm (i : Fin 2) (x : A) : ‖block i x‖ = ‖x‖ := by
  rw [block_apply,norm_posAdj,LinearIsometryEquiv.norm_map]

private lemma block_basis (i : Fin 2) (j : Fin 3) : block i (Space.basis j) = Space.basis (idx i j) := by
  rw [block_apply,OrthonormalBasis.repr_self]
  simp [posAdj,EuclideanSpace.single,PiLp.single_apply]

private noncomputable def config (z : E) (p : A × A) : S :=
  hydrogenConfiguration z (Space.basis.repr p.1, Space.basis.repr p.2)

private lemma config_eq (z : E) (p : A × A) :
    config z p = block 0 p.1 + block 1 p.2 + posAdj 1 z := by
  apply pos_injective (N := 2)
  intro j
  obtain ⟨h0,h1⟩ := hydrogenConfiguration_positions z (Space.basis.repr p.1,Space.basis.repr p.2)
  rw [pos_add (N := 2),pos_add (N := 2),block_apply,block_apply,pos_posAdj,pos_posAdj,pos_posAdj]
  fin_cases j <;> simp [config,h0,h1]

private lemma config_mp (z : E) : MeasurePreserving (config z) :=
  (hydrogenConfiguration_measurePreserving z).comp
    (Space.basis.measurePreserving_repr.prod Space.basis.measurePreserving_repr)

private lemma config_emb (z : E) : MeasurableEmbedding (config z) :=
  (hydrogenConfiguration_measurableEmbedding z).comp
    (Space.basis.repr.toHomeomorph.prodCongr Space.basis.repr.toHomeomorph).measurableEmbedding

private noncomputable def slice (i : Fin 2) (b : S) (f : 𝓢(S,ℂ)) : 𝓢(A,ℂ) :=
  compCLMOfAntilipschitz ℂ ((block i).hasTemperateGrowth.add (Function.HasTemperateGrowth.const b))
    (K := 1) (AntilipschitzWith.of_le_mul_dist fun x y => by
      simp only [Pi.add_apply,dist_eq_norm,add_sub_add_right_eq_sub, ← map_sub, block_norm,NNReal.coe_one,one_mul,le_refl]) f

private lemma slice_deriv (i : Fin 2) (b : S) (f : 𝓢(S,ℂ)) (j : Fin 3) (x : A) :
    dB j (slice i b f) x = dB (idx i j) f (block i x+b) := by
  rw [dB_apply,dB_apply]
  change fderiv ℝ (⇑f ∘ fun x => block i x + b) x _ = _
  rw [((f.differentiableAt (x := _)).hasFDerivAt.comp x ((block i).hasFDerivAt.add_const b)).fderiv,
    ContinuousLinearMap.comp_apply,block_basis]

private lemma slice_deriv_map (i : Fin 2) (b : S) (f : 𝓢(S,ℂ)) (j : Fin 3) :
    dB j (slice i b f) = slice i b (dB (idx i j) f) := by
  ext x
  exact slice_deriv i b f j x

/-- Each molecular partial Laplacian is an atomic Laplacian on fixed-spectator
Schwartz slices in orthonormal atomic coordinates. -/
theorem exists_atomic_slices (f : 𝓢(S,ℂ)) :
    ∃ C : A × A → S, MeasurePreserving C ∧ MeasurableEmbedding C ∧
      (∀ p, pos 0 (C p) = Space.basis.repr p.1 ∧ pos 1 (C p) = Space.basis.repr p.2) ∧
      (∀ y : A, ∃ g : 𝓢(A,ℂ), ∀ x, g x = f (C (x,y)) ∧
        (∑ j, dB j (dB j g) x) = ∑ j : Fin 3, dB (idx 0 j) (dB (idx 0 j) f) (C (x,y))) ∧
      (∀ x : A, ∃ g : 𝓢(A,ℂ), ∀ y, g y = f (C (x,y)) ∧
        (∑ j, dB j (dB j g) y) = ∑ j : Fin 3, dB (idx 1 j) (dB (idx 1 j) f) (C (x,y))) := by
  refine ⟨config 0,config_mp 0,config_emb 0,fun p => ?_,fun y => ?_,fun x => ?_⟩
  · simpa only [config,add_zero] using hydrogenConfiguration_positions 0 (Space.basis.repr p.1,Space.basis.repr p.2)
  · refine ⟨slice 0 (block 1 y + posAdj 1 0) f,fun x => ?_⟩
    rw [config_eq,add_assoc]
    exact ⟨rfl,Finset.sum_congr rfl fun j _ => by rw [slice_deriv_map,slice_deriv]⟩
  · refine ⟨slice 1 (block 0 x + posAdj 1 0) f,fun y => ?_⟩
    rw [config_eq,add_comm (block 0 x) (block 1 y),add_assoc]
    exact ⟨rfl,Finset.sum_congr rfl fun j _ => by rw [slice_deriv_map,slice_deriv]⟩

/-- Energy density of an electron with its assigned nucleus in the independent pair. -/
private noncomputable def density (f : 𝓢(S,ℂ)) (i : Fin 2) (z : E) (s : S) : ℝ :=
  (1/2) * ∑ j : Fin 3, ‖dB (idx i j) f s‖^2 - ‖pos i s-z‖⁻¹ * ‖f s‖^2

private lemma density_integrable (f : 𝓢(S,ℂ)) (i : Fin 2) (z : E) : Integrable (density f i z) := by
  have h := integrable_coulombSum_mul_sq (fun _ : Unit => nucleusTerm i z 1) f
  apply Integrable.sub ((integrable_finsetSum _ fun j _ => integrable_norm_sq_schwartz (dB (idx i j) f)).const_mul _)
  simpa only [coulombSum,Fintype.sum_unique,nucleusTerm_toFun,one_div] using h

private lemma slice_energy (f : 𝓢(S,ℂ)) (i : Fin 2) (z : E) (b : S)
    (hp : ∀ x : A, pos i (block i x+b)-z = Space.basis.repr x) :
    IsHydrogenSliceEnergy (fun x => f (block i x+b)) (∫ x, density f i z (block i x+b)) := by
  let g := slice i b f
  have kin := integrable_finsetSum Finset.univ fun j _ => integrable_norm_sq_schwartz (dB j g)
  have pot := integrable_coulombSum_mul_sq (molecularTerms ![(0:E)] (fun (_ : Fin 1) _ => -(1:ℝ))
    (fun _ _ => (1:ℝ))) g
  rw [← molecule_potential ![(0:E)] (fun _ => 1) 1] at pot
  have eq (x : A) : density f i z (block i x+b) =
      (1/2)*(∑ j, ‖dB j g x‖^2) + (Q).potential x * ‖g x‖^2 := by
    simp only [density,hp,LinearIsometryEquiv.norm_map,hydrogen_atomic_potential,g,slice_deriv,neg_mul]
    rfl
  simp_rw [eq]
  rw [integral_add (kin.const_mul _) pot, integral_const_mul, integral_finsetSum _ (fun j _ => integrable_norm_sq_schwartz (dB j g))]
  exact isHydrogenSliceEnergy_schwartz g

private lemma first_energy (f : 𝓢(S,ℂ)) (z : E) (y : A) :
    IsHydrogenSliceEnergy (fun x => f (config z (x,y))) (∫ x, density f 0 0 (config z (x,y))) := by
  let b := block 1 y + posAdj 1 z
  have eq (x : A) : config z (x,y) = block 0 x+b := by rw [config_eq]; exact add_assoc ..
  simp_rw [eq]
  apply slice_energy
  intro x
  rw [← eq]
  exact (sub_zero _).trans (hydrogenConfiguration_positions z (Space.basis.repr x,Space.basis.repr y)).1

private lemma second_energy (f : 𝓢(S,ℂ)) (z : E) (x : A) :
    IsHydrogenSliceEnergy (fun y => f (config z (x,y))) (∫ y, density f 1 z (config z (x,y))) := by
  let b := block 0 x + posAdj 1 z
  have eq (y : A) : config z (x,y) = block 1 y+b := by rw [config_eq]; dsimp [b]; abel
  simp_rw [eq]
  apply slice_energy
  intro y
  rw [← eq]
  change pos 1 (hydrogenConfiguration z _) - z = _
  rw [(hydrogenConfiguration_positions z _).2,add_sub_cancel_right]

/-- The neutral product orbital, with its first proton at zero and its second at `z`. -/
noncomputable def neutralProductOrbital (z : E) (x : S) : ℝ :=
  (Real.exp (-‖pos 0 x‖) / Real.sqrt Real.pi) * (Real.exp (-‖pos 1 x-z‖) / Real.sqrt Real.pi)

private lemma density_sum (f : 𝓢(S,ℂ)) (z : E) :
    (∫ x, density f 0 0 x) + (∫ x, density f 1 z x) =
    kinForm f - (∫ x, (‖pos 0 x‖⁻¹ + ‖pos 1 x-z‖⁻¹) * ‖f x‖^2) := by
  have att (i : Fin 2) (c : E) : Integrable fun x => ‖pos i x-c‖⁻¹ * ‖f x‖^2 := by
    have h := integrable_coulombSum_mul_sq (fun _ : Unit => nucleusTerm i c 1) f
    simpa only [coulombSum,Fintype.sum_unique,nucleusTerm_toFun,one_div] using h
  have term (i : Fin 2) (c : E) : (∫ x, density f i c x) =
      (1/2)*(∑ j, ∫ x, ‖dB (idx i j) f x‖^2) - ∫ x, ‖pos i x-c‖⁻¹ * ‖f x‖^2 := by
    have hk := integrable_finsetSum Finset.univ fun j _ => integrable_norm_sq_schwartz (dB (idx i j) f)
    simp only [density,integral_sub (hk.const_mul _) (att i c),integral_const_mul,
      integral_finsetSum _ (fun j _ => integrable_norm_sq_schwartz (dB (idx i j) f))]
  have h0 := att 0 0
  simp only [sub_zero] at h0
  simp only [term,sub_zero,add_mul,integral_add h0 (att 1 z),kinForm]
  rw [← (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  change _ = (1/2)*((∑ j, ∫ x, ‖dB (idx 0 j) f x‖^2)+(∑ j, ∫ x, ‖dB (idx 1 j) f x‖^2)) - _
  ring

/-- Uniform in the nuclear displacement, the assigned atomic form costs at
least `δ` above dissociation on the complement of the assigned 1s product. -/
theorem hydrogen_assigned_neutral_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : E) (f : 𝓢(S,ℂ)),
      (-1+δ)*(∫ x, ‖f x‖^2) ≤ kinForm f -
        (∫ x, (‖pos 0 x‖⁻¹ + ‖pos 1 x-z‖⁻¹) * ‖f x‖^2) +
        δ*‖∫ x, (neutralProductOrbital z x : ℂ) * f x‖^2 := by
  obtain ⟨w,δ,hw,ha,hδ,gap⟩ := hydrogen_neutral_pair_form_gap
  refine ⟨δ,hδ,fun z f => ?_⟩
  let C := config z
  have mp := config_mp z
  have emb := config_emb z
  have hF := (f.memLp 2).comp_measurePreserving mp
  have hi (i : Fin 2) (c : E) := (mp.integrable_comp_emb emb).2 (density_integrable f i c)
  have raw := gap hF (hi 0 0).integral_prod_right (hi 1 z).integral_prod_left
    (Filter.Eventually.of_forall (first_energy f z)) (Filter.Eventually.of_forall (second_energy f z))
  have mass := mp.integral_comp emb (fun x => ‖f x‖^2)
  have shell : (∫ p : A × A, conj (w p.1 * w p.2) * f (C p)) =
      ∫ x, (neutralProductOrbital z x : ℂ) * f x := by
    rw [← mp.integral_comp emb (fun x => (neutralProductOrbital z x : ℂ) * f x)]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,Measure.quasiMeasurePreserving_snd.ae ha] with p hx hy
    obtain ⟨h0,h1⟩ := hydrogenConfiguration_positions z (Space.basis.repr p.1,Space.basis.repr p.2)
    simp only [C,config,neutralProductOrbital,h0,h1,add_sub_cancel_right,LinearIsometryEquiv.norm_map,
      hx,hy,slater,sub_zero,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  rw [← density_sum]
  convert raw using 1
  · exact congrArg (_ * ·) mass.symm
  · rw [← integral_prod_symm _ (hi 0 0), ← integral_prod _ (hi 1 z)]
    simp only [Function.comp_apply] at *
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (mp.integral_comp emb (density f 0 0)).symm
      (mp.integral_comp emb (density f 1 z)).symm) (congrArg (fun c : ℂ => δ*‖c‖^2) shell.symm)

end QM.Dispersion
