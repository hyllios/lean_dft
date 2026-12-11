/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.FreeEnergyCoupling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectral formula for thermal perturbation theory

The first thermal insertion in an energy eigenbasis involves a divided difference of
Boltzmann factors. At coincident energies its continuous value is the inverse temperature
times the Boltzmann factor.

## Main results

* `freeEnergy_perturbation_limits` gives the zero-temperature limits through order two.
* `matsubaraInsertion_one_diagonal` evaluates each entry, including repeated energies.
-/
namespace QM.Finite

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private noncomputable abbrev diagH (E : d → ℝ) : Matrix d d ℂ := diagonal fun i => (E i : ℂ)

omit [Fintype d] in
private lemma diagHerm (E : d → ℝ) : (diagH E).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext; simp)

private lemma diagExp (E : d → ℝ) (s : ℝ) :
    NormedSpace.exp ((-(s : ℂ)) • diagH E) =
      diagonal (fun i => (Real.exp (-s * E i) : ℂ)) := by
  rw [diagH, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Divided difference of the Boltzmann factors, with the diagonal value at repeated energies. -/
noncomputable def thermalWeight (β a b : ℝ) : ℝ :=
  if a = b then β * Real.exp (-β * a) else
    (Real.exp (-β * a) - Real.exp (-β * b)) / (b - a)

private lemma thermalWeight_integral (β a b : ℝ) :
    (∫ t in (0 : ℝ)..β, Real.exp (-(β-t)*a) * Real.exp (-t*b)) = thermalWeight β a b := by
  have he (t : ℝ) : Real.exp (-(β-t)*a) * Real.exp (-t*b) =
      Real.exp (-β*a) * Real.exp (t*(a-b)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, thermalWeight]
  split_ifs with h
  · subst b; simp [mul_comm]
  have hn := sub_ne_zero.mpr h
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (t*(a-b)) / (a-b)) (Real.exp (t*(a-b))) t := by
    simpa [hn] using ((((hasDerivAt_id t).mul_const (a-b)).exp).div_const (a-b))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (t*(a-b)))).intervalIntegrable _ _)]
  have he' : Real.exp (-β*a) * Real.exp (β*(a-b)) = Real.exp (-β*b) := by
    rw [← Real.exp_add]; ring_nf
  simp only [zero_mul, Real.exp_zero]
  field_simp [hn, sub_ne_zero.mpr (Ne.symm h)]
  simp only [neg_mul] at he' ⊢
  linear_combination (b-a) * he'

/-- The first Duhamel insertion in the supplied energy eigenbasis. -/
theorem matsubaraInsertion_one_diagonal (E : d → ℝ) (V : Matrix d d ℂ) (β : ℝ) (i j : d) :
    matsubaraInsertion (diagonal (fun k => (E k : ℂ))) V 1 β i j =
      (thermalWeight β (E i) (E j) : ℂ) * V i j := by
  let f := fun t : ℝ => diagonal (fun k => (Real.exp (-(β-t) * E k) : ℂ)) * V *
    diagonal (fun k => (Real.exp (-t * E k) : ℂ))
  have hf : Continuous f := by dsimp [f]; fun_prop
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h := L.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 β)
  simp only [matsubaraInsertion, diagExp]
  change L (∫ t in (0 : ℝ)..β, f t) = _
  rw [← h]
  have he (t : ℝ) : L (f t) = ((Real.exp (-(β-t)*E i) * Real.exp (-t*E j) : ℝ) : ℂ) * V i j := by
    simp [L, f, diagonal_mul, mul_diagonal, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  rw [thermalWeight_integral]

private noncomputable def prob (E : d → ℝ) (β : ℝ) (i : d) :=
  Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

omit [DecidableEq d] in
private lemma prob_sum [Nonempty d] (E : d → ℝ) (β : ℝ) : ∑ i, prob E β i = 1 := by
  simp only [prob, ← Finset.sum_div]; exact div_self (by positivity)

private lemma prob_limits (E : d → ℝ) (o : d) (hg : ∀ i, i ≠ o → E o < E i) (i : d) :
    Tendsto (fun β => prob E β i) atTop (𝓝 (if i = o then 1 else 0)) ∧
    (i ≠ o → Tendsto (fun β => β * prob E β i) atTop (𝓝 0)) := by
  let q := fun β j => Real.exp (-β * (E j - E o))
  have shift (β j) : prob E β j = q β j / ∑ k, q β k := by
    have eq (k) : q β k = Real.exp (β * E o) * Real.exp (-β * E k) := by
      rw [← Real.exp_add]; unfold q; ring_nf
    simp_rw [eq, ← Finset.mul_sum]
    exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm
  have lim (j) : Tendsto (fun β => q β j) atTop (𝓝 (if j = o then 1 else 0)) := by
    by_cases h : j = o
    · simp [q,h]
    · simpa [q, h, (sub_pos.mpr (hg j h)).ne'] using
        Real.tendsto_exp_neg_mul_atTop (sub_nonneg.mpr (hg j h).le)
  have z : Tendsto (fun β => ∑ j, q β j) atTop (𝓝 1) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => lim j)
  constructor
  · simp_rw [shift]; simpa [Pi.div_def] using (lim i).div z one_ne_zero
  · intro hi
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (sub_pos.mpr (hg i hi))
    have ht : Tendsto (fun β => β * q β i) atTop (𝓝 0) := by
      apply h.congr
      intro β; rw [Real.rpow_one]; dsimp [q]; ring_nf
    simpa only [shift, ← mul_div_assoc, Pi.div_def, zero_div] using ht.div z one_ne_zero

private lemma scaled_mean (E : d → ℝ) (o : d) (hg : ∀ i, i ≠ o → E o < E i) (f : d → ℝ) :
    Tendsto (fun β => β * ((∑ i, prob E β i * f i) - f o)) atTop (𝓝 0) := by
  have : Nonempty d := ⟨o⟩
  have he (β : ℝ) : β * ((∑ i, prob E β i * f i) - f o) =
      ∑ i ∈ Finset.univ.erase o, (β * prob E β i) * (f i - f o) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ o)]
    simp [mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, prob_sum]
    simp [Finset.mul_sum, mul_assoc]
  simp_rw [he]
  simpa only [zero_mul, Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ.erase o)
    (fun i hi => ((prob_limits E o hg i).2 (Finset.mem_erase.mp hi).1).mul_const (f i - f o))

private lemma curvature_spectral [Nonempty d] (E : d → ℝ) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    let G := fun t : ℝ => freeEnergy (diagH E + (t : ℂ) • V) β
    let Z := ∑ k, Real.exp (-β * E k)
    deriv (deriv G) 0 =
      -(∑ i, ∑ j, (thermalWeight β (E i) (E j) / Z) * ‖V i j‖^2) +
      β * (∑ i, prob E β i * (V i i).re)^2 := by
  intro G Z
  have hb : boltzmann (diagH E) β = diagonal (fun k => (Real.exp (-β * E k) : ℂ)) := by
    rw [boltzmann_eq_exp (diagHerm E)]; simpa using diagExp E β
  have hz : partitionFn (diagH E) β = Z := by
    simp only [Z, partitionFn, hb, trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  have hn : (trace (boltzmann (diagH E) β * V)).re =
      ∑ i, Real.exp (-β * E i) * (V i i).re := by
    simp only [trace, hb, diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul, diag_apply]
  have hk (i j) : (matsubaraInsertion (diagH E) V 1 β i j * V j i).re =
      thermalWeight β (E i) (E j) * ‖V i j‖ ^ 2 := by
    rw [matsubaraInsertion_one_diagonal, mul_assoc, ← hV.apply j i]
    change ((thermalWeight β (E i) (E j) : ℂ) * (V i j * (starRingEnd ℂ) (V i j))).re = _
    rw [Complex.mul_conj, Complex.re_ofReal_mul]
    rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hi : (trace (matsubaraInsertion (diagH E) V 1 β * V)).re =
      ∑ i, ∑ j, thermalWeight β (E i) (E j) * ‖V i j‖^2 := by
    simp [trace, Matrix.mul_apply, hk]
  rw [show deriv (deriv G) 0 = _ from freeEnergy_coupling_two (diagHerm E) hV hβ]
  rw [hz, hn, hi]
  simp [Z, prob, div_eq_mul_inv, Finset.sum_mul, mul_right_comm]

/-- Spectral formula for the real free-energy curvature in any energy eigenbasis. -/
theorem freeEnergy_diagonal_curvature [Nonempty d] (E : d → ℝ) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    let Z := ∑ k, Real.exp (-β * E k)
    deriv (deriv (fun t : ℝ => freeEnergy (diagonal (fun k => (E k : ℂ)) + (t : ℂ) • V) β)) 0 =
      -(∑ i, ∑ j, (thermalWeight β (E i) (E j) / Z) * ‖V i j‖^2) +
      β * (∑ i, Real.exp (-β * E i) / Z * (V i i).re)^2 :=
  curvature_spectral E V hV hβ

/-- For a simple ground state the quadratic coefficient converges to the
Rayleigh--Schrödinger energy. Equal excited energies are allowed. -/
theorem tendsto_freeEnergy_coupling_two (E : d → ℝ) (o : d) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) (hg : ∀ i, i ≠ o → E o < E i) :
    Tendsto (fun β => deriv (deriv (fun t : ℝ => freeEnergy
      (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • V) β)) 0 / 2) atTop
      (𝓝 (-∑ i ∈ Finset.univ.erase o, ‖V i o‖^2 / (E i - E o))) := by
  have : Nonempty d := ⟨o⟩
  let Z := fun β => ∑ j, Real.exp (-β * E j)
  let a := fun i => (V i i).re
  let m := fun β => ∑ i, prob E β i * a i
  let δ := fun i => if i = o then (1 : ℝ) else 0
  let k := fun β i j => if i = o ∧ j = o then 0 else
    thermalWeight β (E i) (E j) / Z β * ‖V i j‖^2
  let v := fun i => if i = o then 0 else ‖V i o‖^2 / (E i - E o)
  have pl (i) : Tendsto (fun β => prob E β i) atTop (𝓝 (δ i)) := (prob_limits E o hg i).1
  have ml : Tendsto m atTop (𝓝 (a o)) := by
    simpa [m, δ, ite_mul] using tendsto_finsetSum Finset.univ (fun i _ => (pl i).mul_const (a i))
  have pscaled : Tendsto (fun β => β * (prob E β o - 1)) atTop (𝓝 0) := by
    simpa [δ, mul_ite] using scaled_mean E o hg δ
  have err : Tendsto (fun β => β * (m β ^ 2 - prob E β o * a o ^ 2)) atTop (𝓝 0) := by
    have h := ((scaled_mean E o hg a).mul (ml.add (tendsto_const_nhds (x := a o)))).sub
      (pscaled.mul_const (a o ^ 2))
    simp only [zero_mul, sub_zero] at h
    apply h.congr
    intro β
    change β * (m β - a o) * (m β + a o) - β * (prob E β o - 1) * a o ^ 2 = _
    ring
  have symmNorm (i j) : ‖V i j‖ = ‖V j i‖ := by rw [← hV.apply i j, norm_star]
  have klim (i j) : Tendsto (fun β => k β i j) atTop
      (𝓝 ((if i = o then v j else 0) + (if j = o then v i else 0))) := by
    by_cases h : i = o ∧ j = o
    · obtain ⟨rfl,rfl⟩ := h; simp [k,v]
    by_cases en : E i = E j
    · have hio : i ≠ o := by
        intro hi; subst i
        exact h ⟨rfl, by_contra fun hj => (hg j hj).ne en⟩
      have hjo : j ≠ o := by
        intro hj; subst j; exact (hg i hio).ne' en
      simpa [k, thermalWeight, en, h, hio, hjo, prob, Z, mul_div_assoc] using
        ((prob_limits E o hg j).2 hjo).mul_const (‖V i j‖^2)
    · have ht := (((pl i).sub (pl j)).div_const (E j - E i)).mul_const (‖V i j‖^2)
      have eq (β) : k β i j = ((prob E β i - prob E β j) / (E j - E i)) * ‖V i j‖^2 := by
        simp [k, h, thermalWeight, en, prob, Z, sub_div, div_right_comm]
      simp_rw [eq]
      convert ht using 2
      by_cases hi : i = o
      · subst i
        have hj : j ≠ o := fun hjo => h ⟨rfl,hjo⟩
        simp [v, δ, hj, symmNorm o j, div_eq_mul_inv, mul_comm]
      · by_cases hj : j = o
        · subst j
          simp [v, δ, hi, div_eq_mul_inv]
          field_simp [sub_ne_zero.mpr (hg i hi).ne, sub_ne_zero.mpr (hg i hi).ne']
          ring
        · simp [v, δ, hi, hj]
  have kl := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => klim i j
  have vs : ∑ i, v i = ∑ i ∈ Finset.univ.erase o, ‖V i o‖^2 / (E i - E o) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)]
    simp only [v, ite_true, add_zero]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  have ks : Tendsto (fun β => ∑ i, ∑ j, k β i j) atTop (𝓝 (2 * ∑ i, v i)) := by
    convert kl using 2
    simp [Finset.sum_add_distrib, Finset.sum_ite_irrel, two_mul]
  have diagNorm : ‖V o o‖^2 = a o ^ 2 := by
    have him := congrArg Complex.im (hV.apply o o)
    change -(V o o).im = (V o o).im at him
    have hz : (V o o).im = 0 := by linarith
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, hz, a, pow_two]
  have total (β) : (∑ i, ∑ j, thermalWeight β (E i) (E j) / Z β * ‖V i j‖^2) =
      (∑ i, ∑ j, k β i j) + β * prob E β o * a o ^ 2 := by
    have part (i j) : thermalWeight β (E i) (E j) / Z β * ‖V i j‖^2 =
        k β i j + (if i = o ∧ j = o then β * prob E β o * a o ^ 2 else 0) := by
      by_cases h : i = o ∧ j = o
      · obtain ⟨rfl,rfl⟩ := h; simp [k,thermalWeight,prob,Z,diagNorm,mul_div_assoc]
      · simp [k,h]
    simp_rw [part, Finset.sum_add_distrib]
    simp [ite_and]
  have lim := (err.sub ks).div_const 2
  simp only [zero_sub, neg_div, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), vs] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [curvature_spectral E V hV hβ]
  rw [total]
  dsimp only [m, a]
  ring

/-- Free-energy coefficients through order two in the unperturbed eigenbasis. -/
theorem freeEnergy_zeroTemperature_coefficients (E : d → ℝ) (o : d) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) (hg : ∀ i, i ≠ o → E o < E i) :
    let G := fun β (t : ℝ) => freeEnergy (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • V) β
    Tendsto (fun β => G β 0) atTop (𝓝 (E o)) ∧
    Tendsto (fun β => deriv (G β) 0) atTop (𝓝 (V o o).re) ∧
    Tendsto (fun β => deriv (deriv (G β)) 0 / 2) atTop
      (𝓝 (-∑ i ∈ Finset.univ.erase o, ‖V i o‖^2 / (E i - E o))) := by
  intro G
  have : Nonempty d := ⟨o⟩
  have hb (β) : boltzmann (diagH E) β = diagonal (fun k => (Real.exp (-β * E k) : ℂ)) := by
    rw [boltzmann_eq_exp (diagHerm E)]; simpa using diagExp E β
  have hz (β) : partitionFn (diagH E) β = ∑ i, Real.exp (-β * E i) := by
    simp only [partitionFn, hb, trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  refine ⟨?_, ?_, tendsto_freeEnergy_coupling_two E o V hV hg⟩
  · have gnd : groundEnergy (diagH E) = E o := by
      unfold groundEnergy
      rw [← spectrum.preimage_algebraMap ℂ, diagH, spectrum_diagonal]
      apply IsLeast.csInf_eq
      refine ⟨⟨o, rfl⟩, ?_⟩
      rintro x ⟨i,hi⟩
      have h : E i = x := Complex.ofReal_injective hi
      subst x
      by_cases he : i = o
      · simp [he]
      · exact (hg i he).le
    simpa [G, ← gnd, diagH] using tendsto_freeEnergy_atTop (diagHerm E)
  · have h := tendsto_finsetSum Finset.univ fun i _ =>
      ((prob_limits E o hg i).1).mul_const (V i i).re
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    change _ = deriv (fun s : ℝ => freeEnergy (diagH E + (s : ℂ) • V) β) 0
    rw [freeEnergy_coupling_one (diagHerm E) hV hβ]
    rw [gibbs, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, hz, hb]
    simp only [trace, diag_apply, diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul]
    simp only [prob, div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The coefficient limits for an arbitrary Hermitian Hamiltonian, with the perturbation
expressed in the eigenbasis furnished by the spectral theorem. -/
theorem freeEnergy_perturbation_limits {H V : Matrix d d ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (o : d) (hg : ∀ i, i ≠ o → hH.eigenvalues o < hH.eigenvalues i) :
    let U := Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    let W := U.symm V
    let G := fun β (t : ℝ) => freeEnergy (H + (t : ℂ) • V) β
    Tendsto (fun β => G β 0) atTop (𝓝 (hH.eigenvalues o)) ∧
    Tendsto (fun β => deriv (G β) 0) atTop (𝓝 (W o o).re) ∧
    Tendsto (fun β => deriv (deriv (G β)) 0 / 2) atTop
      (𝓝 (-∑ i ∈ Finset.univ.erase o, ‖W i o‖^2 / (hH.eigenvalues i - hH.eigenvalues o))) := by
  intro U W G
  let E := hH.eigenvalues
  have hw : W.IsHermitian := by
    change star (U.symm V) = U.symm V
    rw [← map_star, show star V = V from hV]
  let hunit := hH.eigenvectorUnitary
  let S := Unitary.toUnits hunit
  have equiv (β t : ℝ) : G β t = freeEnergy (diagH E + (t : ℂ) • W) β := by
    let D := diagH E + (t : ℂ) • W
    have hh := hH.add (hV.smul (by simp [IsSelfAdjoint]) : ((t : ℂ) • V).IsHermitian)
    have hD := (diagHerm E).add (hw.smul (by simp [IsSelfAdjoint]) : ((t : ℂ) • W).IsHermitian)
    have hd : U D = H + (t : ℂ) • V := by
      rw [show U D = U (diagH E) + (t : ℂ) • U W from by simp only [D, map_add, map_smul]]
      rw [show U (diagH E) = H from hH.spectral_theorem.symm, U.apply_symm_apply]
    have he : (↑S : Matrix d d ℂ) * ((↑(-β) : ℂ) • D) * (↑S⁻¹ : Matrix d d ℂ) =
        ((↑(-β) : ℂ) • (H + (t : ℂ) • V)) := by
      rw [← hd, ← map_smul]
      rfl
    change -β⁻¹ * Real.log (partitionFn _ _) = -β⁻¹ * Real.log (partitionFn _ _)
    rw [partitionFn, partitionFn, boltzmann_eq_exp hh, boltzmann_eq_exp hD, ← he,
      Matrix.exp_units_conj, Matrix.trace_units_conj]
  have heq : G = fun β (t : ℝ) => freeEnergy (diagH E + (t : ℂ) • W) β :=
    funext fun β => funext (equiv β)
  rw [heq]
  exact freeEnergy_zeroTemperature_coefficients E o W hw hg

end QM.Finite
