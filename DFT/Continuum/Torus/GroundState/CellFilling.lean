/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.PeriodicFilling
import DFT.Continuum.Torus.GroundState.SpinlessFourier
import Mathlib.GroupTheory.Perm.Fin

/-!
# Real and imaginary components on the period cell

## Main results

* `box_filling` bounds the energy of an antisymmetric trigonometric polynomial.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set Filter Topology MeasureTheory ForMathlib UnitAddTorus SturmLiouville Complex
open DFT.Continuum.Line.GroundState QM.ManyBody.Torus.Ring
open scoped InnerProductSpace ContDiff

private lemma cell_integral {m : ℕ} {F : UnitAddTorus (Fin m) → ℝ} (h : Continuous F) :
    (∫ x in Cube' m, F (torusProj x)) = ∫ x, F x ∂torusMeasure _ := by
  have H := measurePreserving_pi (fun _ : Fin m => vol01)
    (fun _ => AddCircle.haarAddCircle) (fun _ => period_cover)
  rw [volume_pi, Measure.restrict_pi_pi]
  change _ = ∫ x, F x ∂Measure.pi (fun _ : Fin m => AddCircle.haarAddCircle)
  rw [← H.map_eq, integral_map H.measurable.aemeasurable (by exact h.aestronglyMeasurable)]
  rfl

variable {n : ℕ}
private abbrev Poly (n : ℕ) := C(UnitAddTorus (Fin (n + 1)), ℂ)
private abbrev cell (P : Poly n) (x : Cfg n) := P (torusProj x)
private abbrev compR (P : Poly n) (x : Cfg n) := (cell P x).re
private abbrev compI (P : Poly n) (x : Cfg n) := (cell P x).im
private abbrev wave (P : Poly n) := P.toLp 2 (torusMeasure _) ℂ

private lemma cell_norm (P : Poly n) :
    (∫ x, compR P x * compR P x ∂μN n) + (∫ x, compI P x * compI P x ∂μN n) =
      ‖wave P‖ ^ 2 := by
  have cont : Continuous (cell P) := P.continuous.comp (continuous_pi fun i =>
    (AddCircle.continuous_mk' 1).comp (continuous_apply i))
  rw [← integral_add (f := fun x => compR P x * compR P x) (g := fun x => compI P x * compI P x) (integrableN ((continuous_re.comp cont).mul (continuous_re.comp cont))) (integrableN ((continuous_im.comp cont).mul (continuous_im.comp cont)))]
  simp only [← Complex.normSq_apply, ← Complex.sq_norm]
  rw [← integral_sq_norm_torusL2, cell_integral (F := fun x => ‖P x‖ ^ 2) (P.continuous.norm.pow 2)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure _) (𝕜 := ℂ) P] with x hx
  rw [hx]

private lemma neumann_of_smooth {X : Cfg n → ℝ} (h : X ∈ DomC .fer n) : X ∈ DomN .fer n :=
  ⟨memLp_cont h.1.continuous, fun j => ⟨_, isWDN_of_C1 (h.1.of_le (by norm_num)) j⟩,
    fun σ _ => ae_of_all _ (h.2 σ)⟩

private lemma rho_cell_ae {X : Cfg n → ℝ} (h : X ∈ DomN .fer n) :
    (JE (rhoE .fer X) : ℝ → ℝ) =ᵐ[vol01] rhoN X := by
  filter_upwards [JE_ae (rhoE .fer X), (gNH_spec h).2.1, ae_restrict_mem measurableSet_Ioo]
    with t ht he hmem
  rw [ht, rhoE, sqE, fnE_toE _ (Ioo_subset_Icc_self hmem)]
  exact (pow_two _).symm.trans he

private lemma cons_proj (t : ℝ) (y : Fin n → ℝ) :
    torusProj (Fin.cons t y) = Fin.cons (t : UnitAddCircle) (torusProj y) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [torusProj]

private lemma cell_density (P : Poly n) (hreg : MemWs 1 (wave P))
    (hR : compR P ∈ DomN .fer n) (hI : compI P ∈ DomN .fer n)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ x : UnitAddTorus (Fin (n + 1)),
      P (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * P x) :
    (totalDensityRep (fun _ : Unit => wave P) (fun _ => hreg)).val =
      rhoE .fer (compR P) + rhoE .fer (compI P) := by
  let F (x : UnitAddTorus (Fin (n + 1))) := ‖P x‖ ^ 2
  have rep := ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure _) (𝕜 := ℂ) P
  have hm (j : Fin (n + 1)) := coordMarginal_congr j (rep.mono fun _ e =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) e)
  have he (j : Fin (n + 1)) (t : UnitAddCircle) (y : UnitAddTorus (Fin n)) :
      F (j.insertNth t y) = F (Fin.cons t y) := by
    change ‖P _‖ ^ 2 = ‖P _‖ ^ 2
    rw [← Fin.cons_comp_cycleRange, hex, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign j.cycleRange) with e | e <;> simp [e]
  have first (j : Fin (n + 1)) (t : ℝ) : coordMarginal j F (t : UnitAddCircle) =
      marg (compR P) t + marg (compI P) t := by
    change (∫ y, F (j.insertNth _ y) ∂torusMeasure _) = _
    simp only [he]
    have cc : Continuous (fun y : UnitAddTorus (Fin n) => (Fin.cons (t : UnitAddCircle) y : UnitAddTorus (Fin (n + 1)))) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp <;> fun_prop
    rw [← cell_integral (F := fun y => F (Fin.cons (t : UnitAddCircle) y)) ((P.continuous.comp cc).norm.pow 2)]
    have ct : Continuous (fun y : Fin n → ℝ => cell P (Fin.cons t y)) := by
      simp only [cell, cons_proj]
      exact (P.continuous.comp cc).comp (continuous_pi fun i =>
        (AddCircle.continuous_mk' 1).comp (continuous_apply i))
    rw [marg, marg, ← integral_add (f := fun y => compR P (Fin.cons t y) ^ 2)
      (g := fun y => compI P (Fin.cons t y) ^ 2) (integrableOn_cube' ((continuous_re.comp ct).pow 2))
      (integrableOn_cube' ((continuous_im.comp ct).pow 2))]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [F, compR, compI, cell, cons_proj]
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  apply JE_injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [JE_ae _, totalDensityRep_ae (fun _ : Unit => wave P) (fun _ => hreg),
    Lp.coeFn_add (JE (rhoE .fer (compR P))) (JE (rhoE .fer (compI P))),
    rho_cell_ae hR, rho_cell_ae hI,
    ae_all_iff.mpr (fun j => period_cover.quasiMeasurePreserving.ae_eq_comp (hm j))] with t hj ht ha hr hi hm'
  rw [hj, ht, ha, Pi.add_apply, hr, hi]
  simp only [totalDensity, Fintype.sum_prod_type, Fintype.sum_unique]
  simp_rw [show ∀ j, coordMarginal j (fun y => ‖wave P y‖ ^ 2) (t : UnitAddCircle) =
    marg (compR P) t + marg (compI P) t from fun j => (hm' j).trans (first j t)]
  simp [rhoN, add_mul]


private lemma cell_kinetic (P : Poly n) (D : Fin (n + 1) → Poly n)
    (hs : ContDiff ℝ 2 (cell P)) (hD : ∀ j x, pderiv j (cell P) x = cell (D j) x) :
    kinN (compR P) + kinN (compI P) = ∑ j, ‖wave (D j)‖ ^ 2 := by
  have hc := hs.differentiable (by norm_num)
  have re (j : Fin (n + 1)) (x : Cfg n) : dk j (compR P) x = compR (D j) x := by
    change fderiv ℝ (Complex.reCLM ∘ cell P) x _ = _
    rw [Complex.reCLM.hasFDerivAt.comp x (hc x).hasFDerivAt |>.fderiv]
    exact congrArg Complex.re (hD j x)
  have im (j : Fin (n + 1)) (x : Cfg n) : dk j (compI P) x = compI (D j) x := by
    change fderiv ℝ (Complex.imCLM ∘ cell P) x _ = _
    rw [Complex.imCLM.hasFDerivAt.comp x (hc x).hasFDerivAt |>.fderiv]
    exact congrArg Complex.im (hD j x)
  simp only [kinN, kinT, ← dWN.eq_1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Eq.trans _ (cell_norm (D j))
  apply congrArg₂ (· + ·) <;> apply integral_congr_ae
  · filter_upwards [dWN_ae_eq (isWDN_of_C1 ((Complex.reCLM.contDiff.comp hs).of_le (by norm_num)) j)]
      with x hx
    exact congrArg (fun t : ℝ => t * t) (hx.trans (re j x))
  · filter_upwards [dWN_ae_eq (isWDN_of_C1 ((Complex.imCLM.contDiff.comp hs).of_le (by norm_num)) j)]
      with x hx
    exact congrArg (fun t : ℝ => t * t) (hx.trans (im j x))

/-- The periodic filling inequality on finite Fourier truncations of scalar H¹ states. -/
theorem box_filling (v : RingDual) (φ : ℕ → periodicSpace) (lam : ℕ → ℝ)
    (b : HilbertBasis ℕ ℝ HL) (hJ : ∀ k, JE (φ k).val = b k) (hm : Monotone lam)
    (hb : ∀ g : periodicSpace, ∑ j ∈ Finset.range (n + 1), lam j * ⟪b j, JE g.val⟫_ℝ ^ 2 +
      lam (n + 1) * (‖JE g.val‖ ^ 2 - ∑ j ∈ Finset.range (n + 1), ⟪b j, JE g.val⟫_ℝ ^ 2) ≤
        ‖g.val.snd‖ ^ 2 + v (periodicProduct g g))
    (u : SpinlessState n) (d : Fin (n + 1) → TorusL2 (Fin (n + 1)))
    (hd : ∀ j, HasWeakDeriv j u.wave (d j)) (M : ℕ) (hreg : MemWs 1 (boxWave u.wave M)) :
    (∑ j ∈ Finset.range (n + 1), lam j) * ‖boxWave u.wave M‖ ^ 2 ≤
      (∑ j, ‖boxWave (d j) M‖ ^ 2) +
      v (totalDensityRep (fun _ : Unit => boxWave u.wave M) (fun _ => hreg)) := by
  obtain ⟨w, hw, -⟩ := exists_extension_norm_eq periodicSpace v
  let P := boxPolynomial u.wave M
  have smooth : ContDiff ℝ 2 (cell P) := (boxPolynomial_smooth _ _).of_le (by norm_num)
  have exchange (σ : Equiv.Perm (Fin (n + 1))) (x : Cfg n) :
      cell P (pm σ x) = ((sgn σ : ℝ) : ℂ) * cell P x := by
    rw [show ((sgn σ : ℝ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp [sgn]]
    exact boxPolynomial_exchange u M σ (torusProj x)
  have hR : compR P ∈ DomC .fer n := ⟨Complex.reCLM.contDiff.comp smooth, fun σ x => by
    change (cell P (pm σ x)).re = _
    rw [exchange]; simp [compR]⟩
  have hI : compI P ∈ DomC .fer n := ⟨Complex.imCLM.contDiff.comp smooth, fun σ x => by
    change (cell P (pm σ x)).im = _
    rw [exchange]; simp [compI]⟩
  have face (y : Fin n → ℝ) : cell P (Fin.insertNth 0 1 y) = cell P (Fin.insertNth 0 0 y) := by
    simp [cell, cons_proj, AddCircle.coe_period]
  have R := periodic_filling_smooth v w hw φ lam b hJ hm hb hR (neumann_of_smooth hR)
    (fun y => congrArg Complex.re (face y))
  have I := periodic_filling_smooth v w hw φ lam b hJ hm hb hI (neumann_of_smooth hI)
    (fun y => congrArg Complex.im (face y))
  have dens := cell_density P hreg (neumann_of_smooth hR) (neumann_of_smooth hI)
    (boxPolynomial_exchange u M)
  have pot := hw (totalDensityRep (fun _ : Unit => wave P) (fun _ => hreg))
  rw [dens, map_add] at pot
  have kin := cell_kinetic P (fun j => boxPolynomial (d j) M) smooth
    (fun j => boxPolynomial_partial (hd j) M)
  change _ * ‖wave P‖ ^ 2 ≤ _
  rw [← cell_norm, mul_add, ← kin, ← pot]
  linarith

end DFT.Continuum.Torus.GroundState
