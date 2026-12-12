/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.DualCertificate
import ForMathlib.Analysis.HydrogenLower

/-!
# First-order form of the independent hydrogen-pair energy
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)

/-- First-order differential in the ground-state factorization, applied
in one Cartesian direction of one electron. -/
noncomputable def pairDifferential (f : 𝓢(S,ℂ)) (i : Fin 2) (j : Fin 3) (x : S) : ℂ :=
  ((pos i x j / ‖pos i x‖):ℝ) • f x + dB (idx i j) f x

private lemma one_factor (f : 𝓢(S,ℂ)) (i : Fin 2) :
    (∫ x, ∑ j, ‖pairDifferential f i j x‖^2) = (∫ x, ‖f x‖^2) +
      (∑ j, ∫ x, ‖dB (idx i j) f x‖^2) - 2*(∫ x, ‖pos i x‖⁻¹*‖f x‖^2) := by
  let s := Finset.univ.image (idx i)
  have hc : s.card = 3 := by dsimp [s]; rw [Finset.card_image_of_injective _ (idx_injective i)]; simp
  have rad (x : S) : Real.sqrt (partialSqOf Space.basis s 0 x) = ‖pos i x‖ := by
    rw [← sub_zero (pos i x),norm_sub_eq_sqrt]
    unfold partialSqOf s
    rw [Finset.sum_image fun _ _ _ _ h => idx_injective i h]
    simp only [sub_zero,PiLp.zero_apply]
    rfl
  have h := hydrogen_ground_form_partial_basis Space.basis s hc f
  simp_rw [rad,← dB_apply] at h
  simp only [s,Finset.sum_image fun _ _ _ _ he => idx_injective i he] at h
  rw [integral_finsetSum _ (fun j _ => integrable_norm_sq_schwartz (dB (idx i j) f))] at h
  have coord_eq (x : S) (j : Fin 3) : pos i x j = inner ℝ (Space.basis (idx i j)) x := rfl
  simpa only [pairDifferential,coord_eq,OrthonormalBasis.repr_apply_apply,div_eq_inv_mul] using h

/-- Twice the physical excitation energy is the integrated sum of the six
squared first-order differentials. -/
theorem responseAction_factorization (f : 𝓢(S,ℂ)) :
    2*(inner ℂ (schwartzIncl volume f) (responseAction f)).re =
      ∑ i, ∫ x, ∑ j, ‖pairDifferential f i j x‖^2 := by
  have p (i : Fin 2) : Integrable fun x => ‖pos i x‖⁻¹*‖f x‖^2 := by
    have h := integrable_coulombSum_mul_sq (fun _ : Unit => nucleusTerm i 0 1) f
    simpa only [coulombSum,Fintype.sum_unique,nucleusTerm_toFun,sub_zero,one_div] using h
  rw [responseAction,inner_add_right,Complex.add_re,show (inner ℂ (schwartzIncl volume f) (schwartzIncl volume f)).re =
    ‖schwartzIncl volume f‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,norm_schwartzIncl_sq,
    independentHydrogenPair.form_schwartz independentTerms rfl independent_potential_eq f]
  simp_rw [one_factor]
  rw [kinForm,← (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).sum_comp,Fintype.sum_prod_type,Fin.sum_univ_two,
    Fin.sum_univ_two]
  change 2*((_ + ∫ x, -(‖pos 0 x‖⁻¹+‖pos 1 x‖⁻¹)*‖f x‖^2)+_) = _
  simp_rw [neg_mul,add_mul]
  rw [integral_neg,integral_add (p 0) (p 1)]
  simp only [idx]
  ring

/-- A flux representing twice the dipole source on all compact tests
bounds the actual continuum coefficient by half its squared norm. -/
theorem continuumLondonCoefficient_le_flux {n : E} (hn : ‖n‖=1) (G : Fin 2 → Fin 3 → S → ℝ)
    (hG : ∀ i, Integrable (fun x => ∑ j, (G i j x)^2))
    (hD : ∀ (f : 𝓢(S,ℂ)), HasCompactSupport (⇑f) → ∀ i,
      Integrable (fun x => ∑ j, ‖pairDifferential f i j x‖^2))
    (hGD : ∀ (f : 𝓢(S,ℂ)), HasCompactSupport (⇑f) → ∀ i,
      Integrable (fun x => ∑ j, G i j x*(pairDifferential f i j x).re))
    (repr : ∀ (f : 𝓢(S,ℂ)), HasCompactSupport (⇑f) →
      2*(inner ℂ (schwartzIncl volume f) (continuumSource hn)).re =
        ∑ i, ∫ x, ∑ j, G i j x*(pairDifferential f i j x).re) :
    continuumLondonCoefficient hn ≤ (∑ i, ∫ x, ∑ j, (G i j x)^2)/2 := by
  apply continuumLondonCoefficient_le_of_compact hn
  intro f hf
  have bound (i : Fin 2) :
      2*(∫ x, ∑ j, G i j x*(pairDifferential f i j x).re) ≤
        (∫ x, ∑ j, (G i j x)^2)+(∫ x, ∑ j, ‖pairDifferential f i j x‖^2) := by
    rw [← integral_const_mul,← integral_add (hG i) (hD f hf i)]
    apply integral_mono ((hGD f hf i).const_mul _) ((hG i).add (hD f hf i))
    intro x
    change 2*(∑ j : Fin 3, G i j x*(pairDifferential f i j x).re) ≤ (∑ j, (G i j x)^2) + ∑ j, ‖pairDifferential f i j x‖^2
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let z := pairDifferential f i j x
    have r := pow_le_pow_left₀ (abs_nonneg z.re) (Complex.abs_re_le_norm z) 2
    rw [sq_abs] at r
    change 2*(G i j x*z.re) ≤ (G i j x)^2+‖z‖^2
    nlinarith only [r,sq_nonneg (G i j x-z.re)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← repr f hf,← responseAction_factorization f] at sum
  unfold responseTrialCoefficient
  linarith only [sum]

private lemma pos_direction_bound (i : Fin 2) (j : Fin 3) (x : S) :
    |pos i x j / ‖pos i x‖| ≤ 1 := by
  by_cases hz : pos i x = 0
  · simp [hz]
  · rw [abs_div,abs_norm,div_le_one (norm_pos_iff.mpr hz)]
    simpa [EuclideanSpace.inner_single_right] using
      abs_real_inner_le_norm (pos i x) (EuclideanSpace.single j (1 : ℝ))

/-- Each component belongs to the physical configuration-space L². -/
theorem memLp_pairDifferential (f : 𝓢(S,ℂ)) (i : Fin 2) (j : Fin 3) :
    MemLp (pairDifferential f i j) 2 volume := by
  let c (x : S) : ℝ := pos i x j / ‖pos i x‖
  have hp : Continuous (pos i : S → E) := (posCLM i).continuous
  have hc : Measurable c := (((EuclideanSpace.proj j).continuous.comp hp).measurable).div hp.norm.measurable
  have hm : MemLp (fun x => c x • f x) 2 volume := by
    apply (f.memLp 2 (μ := volume)).of_le (f := fun x => c x • f x)
    · exact (hc.smul f.continuous.measurable).aestronglyMeasurable
    filter_upwards with x
    have hb : |c x| ≤ 1 := pos_direction_bound i j x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  exact hm.add ((dB (idx i j) f).memLp 2)

/-- The independent graph norm bounds each ordinary first derivative.
The constants apply to all compact approximants to the continuum response. -/
theorem response_derivative_bound (f : 𝓢(S,ℂ)) (i : Fin 2) (j : Fin 3) :
    ‖schwartzIncl volume (dB (idx i j) f)‖^2 ≤
      4*‖schwartzIncl volume f‖*‖responseAction f‖ + 2*‖schwartzIncl volume f‖^2 := by
  let g (i : Fin 2) (j : Fin 3) (x : S) := ‖pairDifferential f i j x‖^2
  have ig (a b) : Integrable (g a b) := (memLp_pairDifferential f a b).norm.integrable_sq
  have nonneg (a b) : 0 ≤ ∫ x, g a b x := integral_nonneg fun _ => sq_nonneg _
  have factor := responseAction_factorization f
  change _ = ∑ a, ∫ x, ∑ b, g a b x at factor
  simp_rw [fun a => integral_finsetSum Finset.univ (fun b _ => ig a b)] at factor
  have part : (∫ x, g i j x) ≤ 2*(inner ℂ (schwartzIncl volume f) (responseAction f)).re := by
    rw [factor]
    exact (Finset.single_le_sum (fun b _ => nonneg i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => nonneg a b) (Finset.mem_univ i))
  have der (x : S) : ‖dB (idx i j) f x‖^2 ≤ 2*g i j x + 2*‖f x‖^2 := by
    let u := (pos i x j / ‖pos i x‖) • f x
    have eq : dB (idx i j) f x = pairDifferential f i j x - u := by simp [pairDifferential,u]
    have hu : ‖u‖ ≤ ‖f x‖ := by
      rw [show ‖u‖ = |pos i x j / ‖pos i x‖| * ‖f x‖ from norm_smul _ _]
      exact mul_le_of_le_one_left (norm_nonneg _) (pos_direction_bound i j x)
    have h := (norm_sub_le (pairDifferential f i j x) u).trans (add_le_add le_rfl hu)
    rw [eq]
    dsimp only [g]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖pairDifferential f i j x‖-‖f x‖)]
  have it := (ig i j).const_mul (2:ℝ)
  have iu := (integrable_norm_sq_schwartz f).const_mul (2:ℝ)
  have h := integral_mono (integrable_norm_sq_schwartz _) (it.add iu) der
  simp only [Pi.add_apply] at h
  rw [integral_add it iu,integral_const_mul,integral_const_mul,← norm_schwartzIncl_sq,← norm_schwartzIncl_sq] at h
  have cs := (Complex.re_le_norm (inner ℂ (schwartzIncl volume f) (responseAction f))).trans (norm_inner_le_norm ..)
  linarith only [h,part,cs]

/-- Compact response approximants can be chosen with a single bound on
their L² norms and all six first derivatives as the residual tends to zero. -/
theorem exists_response_approx_bounded_gradient {n : E} (hn : ‖n‖=1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ε : ℝ}, 0 < ε → ∃ f : 𝓢(S,ℂ), HasCompactSupport (⇑f) ∧
      ‖responseAction f-continuumSource hn‖ < ε ∧ ‖schwartzIncl volume f‖ ≤ M ∧
      ∀ i j, ‖schwartzIncl volume (dB (idx i j) f)‖ ≤ M := by
  let a := 1+‖(continuumResponse hn : SpaceDHilbertSpace (2*3))‖
  let b := 1+‖continuumSource hn‖
  let K := 4*a*b+2*a^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max a (Real.sqrt K),ha.trans (le_max_left ..),?_⟩
  intro ε hε
  obtain ⟨f,hc,hu,hv⟩ := exists_compact_response_approx hn (lt_min zero_lt_one hε)
  have bound {x y : SpaceDHilbertSpace (2*3)} (h : ‖x-y‖ < min 1 ε) : ‖x‖ ≤ 1+‖y‖ := by
    have := norm_add_le (x-y) y
    rw [sub_add_cancel] at this
    linarith only [this,h.trans_le (min_le_left ..)]
  have hf : ‖schwartzIncl volume f‖ ≤ a := bound hu
  have hA : ‖responseAction f‖ ≤ b := bound hv
  refine ⟨f,hc,hv.trans_le (min_le_right ..),hf.trans (le_max_left ..),fun i j => ?_⟩
  apply le_trans _ (le_max_right ..)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hK]
  have bd := response_derivative_bound f i j
  dsimp only [K]
  nlinarith only [bd,mul_le_mul hf hA (norm_nonneg _) ha,pow_le_pow_left₀ (norm_nonneg _) hf 2]

/-- An L² field representing the dipole source on compact tests supplies
a variational upper bound without additional integrability hypotheses. -/
theorem continuumLondonCoefficient_le_L2_flux {n : E} (hn : ‖n‖=1) (G : Fin 2 → Fin 3 → S → ℝ)
    (hG : ∀ i j, MemLp (G i j) 2 volume)
    (repr : ∀ (f : 𝓢(S,ℂ)), HasCompactSupport (⇑f) →
      2*(inner ℂ (schwartzIncl volume f) (continuumSource hn)).re =
        ∑ i, ∫ x, ∑ j, G i j x*(pairDifferential f i j x).re) :
    continuumLondonCoefficient hn ≤ (∑ i, ∫ x, ∑ j, (G i j x)^2)/2 := by
  apply continuumLondonCoefficient_le_flux hn G _ _ _ repr
  · exact fun i => integrable_finsetSum _ fun j _ => (hG i j).integrable_sq
  · exact fun f _ i => integrable_finsetSum _ fun j _ => (memLp_pairDifferential f i j).norm.integrable_sq
  · intro f _ i
    apply integrable_finsetSum
    intro j _
    have h := memLp_pairDifferential f i j
    have hr : MemLp (fun x => (pairDifferential f i j x).re) 2 volume :=
      h.of_le (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable)
        (ae_of_all _ fun x => Complex.abs_re_le_norm _)
    exact (hG i j).integrable_mul hr

end QM.Dispersion
