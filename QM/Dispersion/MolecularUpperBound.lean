/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.SingletRegularity
import QM.Schrodinger.HVZ.LipschitzForm

/-!
# Variational upper bound for the neutral two-electron molecule

## Main results

* `hydrogen_ground_energy_le_singlet` compares the molecular ground energy with the
  full symmetric trial form.
* `eventually_hydrogen_binding_lt` gives the strict dispersion benchmark.
-/

open QuantumMechanics QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter
open scoped RealInnerProductSpace Topology ComplexConjugate NNReal

namespace QM.Dispersion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)
local notation "S" => Space (2*3)

private lemma lab_comp (R : ℝ) (n : E) (p : X) :
    laboratorySinglet R n (hydrogenConfiguration (R • n) p) = singletOrbital R n p := by
  obtain ⟨h0,h1⟩ := hydrogenConfiguration_positions (R • n) p
  simp [laboratorySinglet,h0,h1]

private lemma config_eq (z : E) (p : X) :
    hydrogenConfiguration z p =
      (posCLM (0 : Fin 2)).adjoint p.1 + (posCLM (1 : Fin 2)).adjoint (p.2+z) := by
  apply pos_injective (N := 2)
  intro j
  obtain ⟨h0,h1⟩ := hydrogenConfiguration_positions z p
  rw [pos_add (N := 2) j, adjoint_posCLM, adjoint_posCLM, pos_posAdj, pos_posAdj]
  fin_cases j <;> simp [h0,h1]

private lemma kinetic_density (R : ℝ) (n : E) (p : X)
    (h : DifferentiableAt ℝ (laboratorySinglet R n) (hydrogenConfiguration (R • n) p)) :
    let D := fderiv ℝ (laboratorySinglet R n) (hydrogenConfiguration (R • n) p)
    ∑ i, (D (Space.basis i))^2 =
      ‖gradient (fun x => singletOrbital R n (x,p.2)) p.1‖^2 +
      ‖gradient (fun y => singletOrbital R n (p.1,y)) p.2‖^2 := by
  let z := R • n
  let g := laboratorySinglet R n
  let D := fderiv ℝ g (hydrogenConfiguration z p)
  let A (j : Fin 2) := (posCLM j).adjoint
  have hh : HasFDerivAt g D (A 0 p.1 + A 1 (p.2+z)) := by
    rw [← config_eq z p]
    exact h.hasFDerivAt
  have hx : HasFDerivAt (fun x => g (A 0 x + A 1 (p.2+z))) (D.comp (A 0)) p.1 := by
    have ha := ((A 0).hasFDerivAt (x := p.1)).add_const (A 1 (p.2+z))
    exact hh.comp p.1 ha
  have hy : HasFDerivAt (fun y => g (A 0 p.1 + A 1 (y+z))) (D.comp (A 1)) p.2 := by
    have ha := ((A 1).hasFDerivAt (x := p.2+z)).comp p.2 ((hasFDerivAt_id p.2).add_const z)
    exact hh.comp p.2 (ha.const_add (A 0 p.1))
  have eqs (x y : E) : g (A 0 x + A 1 (y+z)) = singletOrbital R n (x,y) := by
    rw [← config_eq z (x,y)]; exact lab_comp R n _
  simp_rw [eqs] at hx hy
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (j : Fin 2) (α : Fin 3) : A j (b α) = Space.basis (idx j α) := by
    rw [show A j (b α) = posAdj j (b α) from adjoint_posCLM j _]
    simp [posAdj,b,EuclideanSpace.basisFun_apply,EuclideanSpace.single,PiLp.single_apply]
  have sums (j : Fin 2) := sum_sq_apply_eq b (D.comp (A j))
  simp only [ContinuousLinearMap.comp_apply,hb] at sums
  change ∑ i, (D (Space.basis i))^2 = _
  rw [← (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ α, (D (Space.basis (idx 0 α)))^2) + (∑ α, (D (Space.basis (idx 1 α)))^2) = _
  rw [sums,sums]
  simp only [gradient,hx.fderiv,hy.fderiv]

/-- For the physical Hamiltonian the shifted ground energy times the trial mass
is bounded above by the integrated singlet energy, including the nuclear repulsion. -/
theorem hydrogen_ground_energy_le_singlet {R : ℝ} (hR : 0 < R) (n : E) :
    (molEnergy 2 ![0, R • n] (fun _ => 1) + 1/R + 1) * (∫ p, (singletOrbital R n p)^2) ≤
      ∫ p, singletMolecularForm R n p := by
  let f := laboratorySinglet R n
  let C := hydrogenConfiguration (R • n)
  obtain ⟨hc,K,h⟩ := laboratorySinglet_regularity hR n
  let hf := (h.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).ofReal (K := ℂ)
  let u := hf.toLp _
  have hu : u ∈ SobolevSubmodule (2*3) 1 := h.memSobolev_one_of_hasCompactSupport hc
  let d (i : Fin (2*3)) (x : S) := (fderiv ℝ f x (Space.basis i))^2
  have hd i : Integrable (d i) := (h.memLp_directional_fderiv hc (Space.basis i)).integrable_sq
  have hm := hydrogenConfiguration_measurePreserving (R • n)
  have he := hydrogenConfiguration_measurableEmbedding (R • n)
  have measure (G : S → ℝ) : (∫ p : X, G (C p)) = ∫ x, G x := hm.integral_comp he G
  have hk (i : Fin (2*3)) : ‖formDerivative hu i‖^2 = ∫ x, d i x := by
    let hD := (h.memLp_directional_fderiv hc (Space.basis i)).ofReal (K := ℂ)
    have hweak := isFormDerivative_of_compact_lipschitz h hc i
    change IsFormDerivative u i (hD.toLp _) at hweak
    have eqD : formDerivative hu i = hD.toLp _ := (hweak.unique (exists_formDerivative hu i).choose_spec).symm
    rw [eqD, norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp] with x hx
    exact (congrArg (fun t : ℂ => ‖t‖^2) hx).trans (by simp [d,Complex.norm_real,Real.norm_eq_abs,sq_abs,f])
  have hmass : (fun p => ‖u (C p)‖^2) =ᵐ[volume] fun p => (singletOrbital R n p)^2 := by
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with p hp
    change u (C p) = (f (C p) : ℂ) at hp
    simp [hp,f,C,lab_comp,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  let V (p : X) := (1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹) + interatomicCoulomb R n p
  let T (p : X) := (1/2 : ℝ) * ∑ i, d i (C p)
  have ht : Integrable T := (integrable_finsetSum _ fun i _ =>
    (hm.integrable_comp_emb he).2 (hd i)).const_mul _
  have htval : formKinetic hu = ∫ p, T p := by
    simp only [formKinetic,hk,T,integral_const_mul]
    have hi (i) : Integrable (fun p : X => d i (C p)) := (hm.integrable_comp_emb he).2 (hd i)
    rw [integral_finsetSum _ fun i _ => hi i]
    exact congrArg ((1/2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => (measure (d i)).symm)
  let Q := molecule 2 ![0,R • n] (fun _ => 1)
  have hV : Integrable (fun p => V p * ‖u (C p)‖^2) := by
    have H := (molecularPotential_integrable ![0,R • n] (fun _ => 1) hu).add
      (((Lp.memLp u).norm.integrable_sq).const_mul (1/R+1))
    have pulled := (hm.integrable_comp_emb he).2 H
    apply pulled.congr
    filter_upwards with p
    change Q.potential (C p) * _ + _ * _ = _ * _
    rw [show V p = Q.potential (C p) + 1/R + 1 from (hydrogen_molecular_potential R n p).symm]
    ring
  have H := hydrogen_form_variational R n hu
  change _ * (∫ p, ‖u (C p)‖^2) ≤ formKinetic hu + ∫ p, V p * ‖u (C p)‖^2 at H
  rw [integral_congr_ae hmass,htval,← integral_add ht hV] at H
  apply H.trans_eq
  apply integral_congr_ae
  filter_upwards [hmass, hm.quasiMeasurePreserving.ae (h.ae_differentiableAt (μ := (volume : Measure S)))] with p hp hdiff
  rw [hp]
  have heq := kinetic_density R n p hdiff
  change (∑ i, d i (C p)) = _ at heq
  change 1/2 * (∑ i, d i (C p)) + V p * _ =
    shiftedAtomicMixedDensity (Function.curry (singletOrbital R n)) (Function.curry (singletOrbital R n)) p +
      interatomicCoulomb R n p * _
  rw [heq]
  have hy : Function.curry (singletOrbital R n) p.1 = fun y => singletOrbital R n (p.1,y) := rfl
  simp only [V,shiftedAtomicMixedDensity,hy,Function.curry,real_inner_self_eq_norm_sq]
  ring

/-- The upper asymptotic coefficient in epsilon form, with no lower boundedness
assumption on the scaled ground energy. -/
theorem eventually_hydrogen_scaled_energy_lt {n : E} (hn : ‖n‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, R^6 * (molEnergy 2 ![0,R • n] (fun _ => 1) + 1/R + 1) <
      -(6313807/971504 : ℝ) + ε := by
  let q := (6313807/971504 : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_singlet_mass hn).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2)),
    (tendsto_singlet_molecular_quotient hn).eventually
      (gt_mem_nhds (show -q < -q + ε by linarith))] with R hR hm he
  have H := (le_div_iff₀ hm).2 (hydrogen_ground_energy_le_singlet hR n)
  have H' := mul_le_mul_of_nonneg_left H (pow_nonneg hR.le 6)
  rw [← mul_div_assoc] at H'
  exact H'.trans_lt he

/-- Beyond a sufficiently large separation the shifted ground energy is below −6.49/R⁶. -/
theorem eventually_hydrogen_binding_lt {n : E} (hn : ‖n‖=1) :
    ∀ᶠ R : ℝ in atTop, molEnergy 2 ![0,R • n] (fun _ => 1) + 1/R + 1 < -(649/100)/R^6 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_singlet_quotient_lt hn] with R hR h
  exact ((le_div_iff₀ h.1).2 (hydrogen_ground_energy_le_singlet hR n)).trans_lt h.2

end QM.Dispersion
