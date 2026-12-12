/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.CoulombMoments
import QM.Dispersion.CoulombShell

/-!
# The interatomic interaction on the uncut ground product

Polynomial moments control the parts lost by cutting off the moving Coulomb
singularities. This gives a strong L² approximation of the interatomic
interaction on the ground orbital by its dipole source and an eighth-order
bound on the direct expectation.
-/

namespace QM.Dispersion
open MeasureTheory Set Real Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "vol₂" => (Measure.prod (volume : Measure E) volume)

private noncomputable def size (p : E × E) := (1+‖p.1‖)*(1+‖p.2‖)
private noncomputable def cut (R : ℝ) (p : E × E) := (hydrogenCutoff R ‖p.1‖ * hydrogenCutoff R ‖p.2‖)^2

private lemma size_one (p : E × E) : 1 ≤ size p := by
  dsimp [size]; nlinarith [norm_nonneg p.1,norm_nonneg p.2,mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]

private lemma size_sum (p : E × E) : ‖p.1‖+‖p.2‖ ≤ size p := by
  dsimp [size]; nlinarith [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]

private lemma weight (p : E × E) (k : ℕ) : pairWeight 0 p * size p ^ k = pairWeight k p := by
  simp only [pairWeight,atomicWeight,pow_zero,mul_one,size,mul_pow]
  ring

private lemma cut_bounds (R : ℝ) (p : E × E) : cut R p ∈ Icc 0 1 := by
  have hc (t : ℝ) : hydrogenCutoff R t ∈ Icc 0 1 := ⟨QM.Schrodinger.Kato.cutoff_nonneg _,QM.Schrodinger.Kato.cutoff_le_one _⟩
  have m := mul_le_mul (hc ‖p.1‖).2 (hc ‖p.2‖).2 (hc _).1 zero_le_one
  refine ⟨sq_nonneg _,pow_le_one₀ (mul_nonneg (hc _).1 (hc _).1) (by simpa using m)⟩

private lemma lost_weight {R : ℝ} (hr : 0 < R) (p : E × E) :
    R^8 * (1-cut R p) * pairWeight 0 p ≤ 8^8 * pairWeight 8 p := by
  rw [← weight p 8]
  rw [mul_left_comm (8^8) (pairWeight 0 p),mul_comm (pairWeight 0 p)]
  apply mul_le_mul_of_nonneg_right _ (pairWeight_nonneg ..)
  by_cases small : ‖p.1‖+‖p.2‖ ≤ R/8
  · have a : ‖p.1‖ ≤ R/8 := by linarith [norm_nonneg p.2]
    have b : ‖p.2‖ ≤ R/8 := by linarith [norm_nonneg p.1]
    simp [cut,hydrogenCutoff_one hr a,hydrogenCutoff_one hr b]
    positivity
  · have b : R ≤ 8*size p := by linarith [size_sum p]
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (cut_bounds R p).1)).trans
      ((pow_le_pow_left₀ hr.le b 8).trans_eq (mul_pow ..))

private lemma cutoff_direct {R : ℝ} (hr : 0 < R) {n : E} (hn : ‖n‖=1) :
    let F (p : E × E) := pairWeight 0 p * cutoffInteraction R n p
    Integrable F vol₂ ∧ (∫ p, F p ∂vol₂) = 0 := by
  let z := R • n
  have hz : ‖z‖ = R := by simp [z,norm_smul,hn,abs_of_pos hr]
  have h := hydrogen_direct_energy_zero (by simp : Module.finrank ℝ E = 3) z (norm_ne_zero_iff.mp (hz.trans_ne hr.ne'))
    (hydrogenCutoff R) (contDiff_hydrogenCutoff R).continuous (fun t ht => hydrogenCutoff_zero hr (hz ▸ ht.le))
  dsimp only at h
  convert h using 2
  all_goals congr 1; funext p
  all_goals simp only [pairWeight,atomicWeight,slaterMoment,pow_zero,one_mul,mul_one,cutoffInteraction,interatomicCoulomb,
    hz,one_div,mul_pow,show ∀ x y : E, z-x+y=z+(y-x) from fun _ _ => by abel,z]
  all_goals ring

private lemma major_integrable (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ n : E,
      let M (p : E × E) := pairWeight k p * (1+(interatomicCoulomb R n p)^2)
      Integrable M vol₂ ∧ (∫ p, M p ∂vol₂) ≤ B := by
  obtain ⟨b,hb,h⟩ := interatomicCoulomb_weighted_sq k
  refine ⟨(∫ p, pairWeight k p ∂vol₂)+b, add_nonneg (integral_nonneg (pairWeight_nonneg k)) hb,?_⟩
  intro R hr n M
  obtain ⟨hi,hl⟩ := h R hr n
  have eq (p : E × E) : M p = pairWeight k p + pairWeight k p*(interatomicCoulomb R n p)^2 := by dsimp [M]; ring
  change Integrable (fun p => M p) vol₂ ∧ _ ≤ _
  simp_rw [eq]
  rw [integral_add (pairWeight_integrable k) hi]
  exact ⟨(pairWeight_integrable k).add hi,add_le_add_right hl _⟩

private lemma meas_W (R : ℝ) (n : E) : Measurable (interatomicCoulomb R n) := by
  unfold interatomicCoulomb; fun_prop

attribute [local fun_prop] meas_W measurable_cutoffInteraction

/-- The diagonal interaction against the uncut product is O(R⁻⁸). -/
theorem uncut_direct_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {n : E}, ‖n‖=1 →
      R^8 * |∫ p, pairWeight 0 p * interatomicCoulomb R n p ∂vol₂| ≤ C := by
  obtain ⟨B,hB,h⟩ := major_integrable 8
  refine ⟨8^8*B,by positivity,?_⟩
  intro R hr n hn
  have pos := zero_lt_one.trans_le hr
  let W := interatomicCoulomb R n
  let M (p : E × E) := pairWeight 8 p * (1+(W p)^2)
  let F (p : E × E) := R^8 * (pairWeight 0 p * W p - pairWeight 0 p * cutoffInteraction R n p)
  have bd (p : E × E) : ‖F p‖ ≤ 8^8*M p := by
    have eq : F p = R^8*(1-cut R p)*pairWeight 0 p*W p := by dsimp [F,cutoffInteraction,cut,W]; ring
    rw [eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (cut_bounds R p).2)) (pairWeight_nonneg ..))]
    have a : |W p| ≤ 1+(W p)^2 := by nlinarith [sq_abs (W p),sq_nonneg (|W p|-1)]
    exact (mul_le_mul (lost_weight pos p) a (abs_nonneg _) (by positivity [pairWeight_nonneg 8 p])).trans_eq (by dsimp [M]; ring)
  obtain ⟨hm,hv⟩ := h hr n
  change Integrable M vol₂ at hm
  have hi : Integrable F vol₂ := (hm.const_mul (8^8)).mono' (by apply Measurable.aestronglyMeasurable; dsimp [F,W,pairWeight,atomicWeight,slaterMoment]; fun_prop) (Eventually.of_forall bd)
  have low := (norm_integral_le_integral_norm F).trans (integral_mono hi.norm (hm.const_mul (8^8)) bd)
  have cutE := cutoff_direct pos hn
  have raw : Integrable (fun p => pairWeight 0 p * W p) vol₂ := by
    have hh := (integrable_const_mul_iff (by positivity : R^8 ≠ 0).isUnit _).mp hi
    exact (hh.add cutE.1).congr (Eventually.of_forall fun p => sub_add_cancel ..)
  change ‖∫ p, R^8*(pairWeight 0 p * W p-pairWeight 0 p*cutoffInteraction R n p) ∂vol₂‖ ≤ _ at low
  rw [integral_const_mul,integral_sub raw cutE.1,cutE.2,sub_zero,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos pos _),integral_const_mul] at low
  exact low.trans (mul_le_mul_of_nonneg_left hv (by positivity))

/-- The leading dipole interaction on the uncut ground orbital converges in
L² with error O(R⁻¹) after scaling the interaction by R³. -/
theorem uncut_dipole_residual_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {n : E}, ‖n‖=1 →
      let F (p : E × E) := pairWeight 0 p * (R^3*interatomicCoulomb R n p-hydrogenDipole n p.1 p.2)^2
      Integrable F vol₂ ∧ R^2*(∫ p, F p ∂vol₂) ≤ C := by
  obtain ⟨B,hB,h⟩ := major_integrable 8
  let K : ℝ := 2*(8^8+1600)
  have hk : 0 ≤ K := by norm_num [K]
  refine ⟨K*B,mul_nonneg hk hB,?_⟩
  intro R hr n hn F
  have pos := zero_lt_one.trans_le hr
  let W := interatomicCoulomb R n
  let M (p : E × E) := pairWeight 8 p * (1+(W p)^2)
  have bd (p : E × E) : R^2*F p ≤ K*M p := by
    let V := cutoffInteraction R n p
    let D := hydrogenDipole n p.1 p.2
    let w := pairWeight 0 p
    let m := pairWeight 8 p
    have hw : 0 ≤ w := pairWeight_nonneg ..
    have hm : 0 ≤ m := pairWeight_nonneg ..
    have e₁ : R^8*w*(W p-V)^2 ≤ 8^8*m*(W p)^2 := by
      have eq : W p - V = (1-cut R p)*W p := by dsimp [V,W,cutoffInteraction,cut]; ring
      rw [eq,mul_pow]
      have c0 := (cut_bounds R p).1
      have c1 := (cut_bounds R p).2
      have c2 : (1-cut R p)^2 ≤ 1-cut R p := by nlinarith only [mul_nonneg c0 (sub_nonneg.mpr c1)]
      have b := mul_le_mul_of_nonneg_left c2 (mul_nonneg (pow_nonneg pos.le 8) hw)
      have lost := lost_weight pos p
      change R^8*(1-cut R p)*w ≤ 8^8*m at lost
      have cmp : R^8*w*(1-cut R p)^2 ≤ 8^8*m := by linarith only [b,lost]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right cmp (sq_nonneg (W p))
    have e₂ : w*(R*(R^3*V-D))^2 ≤ 1600*m := by
      have err := (le_div_iff₀ pos).mp (cutoffInteraction_dipole_error pos hn p)
      change |R^3*V-D| * R ≤ 40*(‖p.1‖+‖p.2‖)^3 at err
      have hpow := pow_le_pow_left₀ (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)) (size_sum p) 3
      have a : |R*(R^3*V-D)| ≤ 40*size p^3 := by rw [abs_mul,abs_of_pos pos]; linarith only [err,hpow]
      have b := pow_le_pow_left₀ (abs_nonneg _) a 2
      rw [sq_abs] at b
      have sz : size p^6 ≤ size p^8 := pow_le_pow_right₀ (size_one p) (by decide)
      have d : (R*(R^3*V-D))^2 ≤ 1600*size p^8 := by nlinarith only [b,sz]
      have he := mul_le_mul_of_nonneg_left d hw
      change w*(R*(R^3*V-D))^2 ≤ 1600*pairWeight 8 p
      rw [← weight p 8]
      change _ ≤ 1600*(w*size p^8)
      linarith only [he]
    have sum : R^2*F p ≤ 2*(R^8*w*(W p-V)^2+w*(R*(R^3*V-D))^2) := by
      change R^2*(w*(R^3*W p-D)^2) ≤ _
      nlinarith only [mul_nonneg hw (sq_nonneg (R^4*(W p-V)-R*(R^3*V-D)))]
    change R^2*F p ≤ K*(m*(1+(W p)^2))
    dsimp [K]
    nlinarith only [sum,e₁,e₂,hm,mul_nonneg hm (sq_nonneg (W p))]
  obtain ⟨hm,hv⟩ := h hr n
  change Integrable M vol₂ at hm
  have meas : Measurable F := by dsimp [F,pairWeight,atomicWeight,slaterMoment,hydrogenDipole]; fun_prop
  have hi : Integrable (fun p => R^2*F p) vol₂ := (hm.const_mul K).mono'
    (meas.const_mul _).aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg R) (mul_nonneg (pairWeight_nonneg ..) (sq_nonneg _)))]
      exact bd p)
  have b := integral_mono hi (hm.const_mul K) bd
  rw [integral_const_mul,integral_const_mul] at b
  exact ⟨(integrable_const_mul_iff (by positivity : R^2 ≠ 0).isUnit _).mp hi,
    b.trans (mul_le_mul_of_nonneg_left hv hk)⟩

end QM.Dispersion
