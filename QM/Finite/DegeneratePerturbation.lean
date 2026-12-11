/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.ThermalPerturbation

/-!
# Degenerate ground states in thermal perturbation theory

## Main results

* `degenerate_curvature_limit` separates the term linear in inverse temperature
  from the finite ground--excited contribution.
-/

namespace QM.Finite

open Matrix Filter Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Uniform probability on the orbitals of energy `m` in the supplied energy eigenbasis. -/
noncomputable def groundWeight (E : d → ℝ) (m : ℝ) (i : d) : ℝ :=
  (if E i = m then 1 else 0) / (∑ j, if E j = m then 1 else 0)

private noncomputable def weight (E : d → ℝ) (β : ℝ) (i : d) : ℝ :=
  Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

omit [DecidableEq d] in
private lemma weight_rate (E : d → ℝ) (o : d) (hg : ∀ i, E o ≤ E i) (i : d) :
    Tendsto (fun β => weight E β i) atTop (𝓝 (groundWeight E (E o) i)) ∧
    Tendsto (fun β => β * (weight E β i - groundWeight E (E o) i)) atTop (𝓝 0) := by
  let a := fun j => if E j = E o then (1 : ℝ) else 0
  let q := fun β j => Real.exp (-β * (E j - E o))
  let Z := fun β => ∑ j, q β j
  let g := ∑ j, a j
  have gpos : 0 < g := Finset.sum_pos' (fun j _ => by dsimp [a]; positivity)
    ⟨o, Finset.mem_univ _, by simp [a]⟩
  have hZ (β) : Z β ≠ 0 := (Finset.sum_pos' (fun j _ => (Real.exp_pos _).le)
    ⟨o, Finset.mem_univ _, Real.exp_pos _⟩).ne'
  have shift (β j) : weight E β j = q β j / Z β := by
    have eq (k) : q β k = Real.exp (β * E o) * Real.exp (-β * E k) := by
      rw [← Real.exp_add]; unfold q; ring_nf
    dsimp only [Z]
    simp_rw [eq, ← Finset.mul_sum]
    exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm
  have lim (j) : Tendsto (fun β => q β j) atTop (𝓝 (a j)) := by
    simpa [q, a, sub_eq_zero] using Real.tendsto_exp_neg_mul_atTop (sub_nonneg.mpr (hg j))
  have rate (j) : Tendsto (fun β => β * (q β j - a j)) atTop (𝓝 0) := by
    by_cases h : E j = E o
    · simp [q,a,h]
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (sub_pos.mpr ((hg j).lt_of_ne (Ne.symm h)))
    apply ht.congr
    intro β; simp only [Real.rpow_one, a, q, ite_eq_right h, sub_zero]; ring_nf
  have zl : Tendsto Z atTop (𝓝 g) := tendsto_finsetSum _ fun j _ => lim j
  have zr : Tendsto (fun β => β * (Z β - g)) atTop (𝓝 0) := by
    simpa only [Z, g, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => rate j)
  constructor
  · simp_rw [shift]; exact (lim i).div zl gpos.ne'
  · have h := (((rate i).mul_const g).sub (zr.mul_const (a i))).div
      (zl.mul_const g) (mul_ne_zero gpos.ne' gpos.ne')
    simp only [zero_mul, sub_zero, zero_div] at h
    apply h.congr
    intro β; rw [shift]
    change (β * (q β i - a i) * g - β * (Z β - g) * a i) / (Z β * g) =
      β * (q β i / Z β - a i / g)
    field_simp [hZ β,gpos.ne']
    ring

/-- After subtracting the ground-space variance term the remaining curvature converges
to the divided-difference sum between distinct energy levels. The factor one half
converts the second derivative into the quadratic Taylor coefficient. -/
theorem degenerate_curvature_limit (E : d → ℝ) (o : d) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) (hg : ∀ i, E o ≤ E i) :
    let p := groundWeight E (E o)
    let mean := ∑ i, p i * (V i i).re
    let variance := (∑ i, ∑ j, (if E i = E j then p i else 0) * ‖V i j‖^2) - mean^2
    let G := fun β (t : ℝ) => freeEnergy (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • V) β
    Tendsto (fun β => deriv (deriv (G β)) 0 / 2 + β * variance / 2) atTop
      (𝓝 (-(∑ i, ∑ j, ((p i - p j) / (E j - E i)) * ‖V i j‖^2) / 2)) := by
  intro p mean variance G
  have : Nonempty d := ⟨o⟩
  let Z := fun β => ∑ j, Real.exp (-β * E j)
  let m := fun β => ∑ i, weight E β i * (V i i).re
  let k := fun β i j => thermalWeight β (E i) (E j) / Z β -
    β * (if E i = E j then p i else 0)
  have kl (i j) : Tendsto (fun β => k β i j) atTop (𝓝 ((p i - p j) / (E j - E i))) := by
    by_cases eq : E i = E j
    · have h := (weight_rate E o hg i).2
      simpa only [k, thermalWeight, eq, ite_true, sub_self, div_zero, mul_div_assoc, weight,
        mul_sub, Z] using h
    · have h := (((weight_rate E o hg i).1).sub (weight_rate E o hg j).1).div_const (E j - E i)
      apply h.congr
      intro β; simp [k, thermalWeight, eq, weight, Z, sub_div, div_right_comm]
  have mr : Tendsto (fun β => β * (m β - mean)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i _ =>
      ((weight_rate E o hg i).2).mul_const (V i i).re
    simp only [zero_mul, Finset.sum_const_zero] at h
    apply h.congr
    intro β
    simp [m, mean, p, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, sub_mul, mul_assoc]
  have ml : Tendsto m atTop (𝓝 mean) := tendsto_finsetSum _ fun i _ =>
    ((weight_rate E o hg i).1).mul_const (V i i).re
  have sl := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (kl i j).mul_const (‖V i j‖^2)
  have h := ((mr.mul (ml.add (tendsto_const_nhds (x := mean)))).sub sl).div_const 2
  simp only [zero_mul, zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [show deriv (deriv (G β)) 0 = _ from freeEnergy_diagonal_curvature E V hV hβ]
  dsimp only [variance, k, m, weight, Z]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc β, ← Finset.mul_sum]
  ring

omit [DecidableEq d] in
private lemma groundWeight_sum (E : d → ℝ) (o : d) : ∑ i, groundWeight E (E o) i = 1 := by
  let a := fun i => if E i = E o then (1 : ℝ) else 0
  have hp : 0 < ∑ i, a i := Finset.sum_pos' (fun i _ => by dsimp [a]; positivity)
    ⟨o, Finset.mem_univ _, by simp [a]⟩
  exact (Finset.sum_div ..).symm.trans (div_self hp.ne')

omit [DecidableEq d] in
private lemma groundWeight_nonneg (E : d → ℝ) (m : ℝ) (i : d) : 0 ≤ groundWeight E m i := by
  unfold groundWeight; positivity

omit [DecidableEq d] in
private lemma groundWeight_pos (E : d → ℝ) {o i : d} (hi : E i = E o) :
    0 < groundWeight E (E o) i := by
  unfold groundWeight
  rw [ite_eq_left hi]
  apply div_pos zero_lt_one
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨o, Finset.mem_univ _, by simp⟩

/-- The ground-space variance vanishes precisely when the compressed perturbation is scalar. -/
theorem ground_variance_eq_zero_iff (E : d → ℝ) (o : d) (V : Matrix d d ℂ)
    (_hV : V.IsHermitian) :
    let p := groundWeight E (E o)
    let m := ∑ i, p i * (V i i).re
    (∑ i, ∑ j, (if E i = E j then p i else 0) * ‖V i j‖^2) - m^2 = 0 ↔
      ∀ i j, E i = E o → E j = E o → V i j = if i = j then (m : ℂ) else 0 := by
  classical
  intro p m
  let c := fun i j => (if E i = E j then p i else 0) *
    ‖V i j - (if i = j then (m : ℂ) else 0)‖^2
  have diagNorm (i) :
      ‖V i i - (m : ℂ)‖^2 = ‖V i i‖^2 - 2 * m * (V i i).re + m^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have rows (i) : ∑ j, c i j = (∑ j, (if E i = E j then p i else 0) * ‖V i j‖^2) -
      2*m*(p i * (V i i).re) + m^2 * p i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add _ (fun j => (if E i = E j then p i else 0) * ‖V i j‖^2) (Finset.mem_univ i)]
    have he (j) (hj : j ∈ Finset.univ.erase i) : c i j =
        (if E i = E j then p i else 0) * ‖V i j‖^2 := by
      simp [c, Ne.symm (Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl he]
    simp [c, diagNorm]; ring
  have total : ∑ i, ∑ j, c i j =
      (∑ i, ∑ j, (if E i = E j then p i else 0) * ‖V i j‖^2) - m^2 := by
    simp_rw [rows, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ i, p i = 1 from groundWeight_sum E o]
    change _ - 2*m*m + m^2*1 = _; ring
  rw [← total]
  have nn (i j) : 0 ≤ c i j := mul_nonneg (by split_ifs <;> first | exact groundWeight_nonneg .. | rfl)
    (sq_nonneg _)
  constructor
  · intro h i j hi hj
    have hh := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j).mp h i (Finset.mem_univ _)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn i j).mp hh j (Finset.mem_univ _)
    have hp : p i ≠ 0 := (groundWeight_pos E hi).ne'
    simpa [c, hi.trans hj.symm, hp, sub_eq_zero] using hz
  · intro h
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : E i = E o
    · by_cases hj : E j = E o
      · simp [c, h i j hi hj]
      · simp [c, hi, Ne.symm hj]
    · simp [c,p,groundWeight,hi]

omit [DecidableEq d] in
/-- In a ground eigenbasis the finite remainder is the normalized trace of the negative
second-order operator. Terms with two ground indices vanish by the reduced inverse convention. -/
theorem curvature_finite_part (E : d → ℝ) (o : d) (V : Matrix d d ℂ) (hV : V.IsHermitian) :
    let p := groundWeight E (E o)
    (-(∑ i, ∑ j, ((p i - p j) / (E j - E i)) * ‖V i j‖^2) / 2) =
      -(∑ i, p i * ∑ j, ‖V j i‖^2 / (E j - E o)) := by
  intro p
  let f := fun i j => (p i / (E j - E i)) * ‖V j i‖^2
  have he (i j) : ((p i - p j) / (E j - E i)) * ‖V i j‖^2 = f i j + f j i := by
    have hn : ‖V j i‖ = ‖V i j‖ := by rw [← hV.apply j i, norm_star]
    dsimp [f]; rw [hn, ← neg_sub (E j) (E i), div_neg, sub_div]; ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  rw [show -((∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j)) / 2 = -(∑ i, ∑ j, f i j) by ring]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : E i = E o
  · dsimp [f]; rw [hi]; ring
  · simp [f,p,groundWeight,hi]

/-- The unrenormalized thermal coefficient has a finite limit exactly when the
perturbation acts as a scalar after compression to the ground space. -/
theorem finite_curvature_iff_scalar (E : d → ℝ) (o : d) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) (hg : ∀ i, E o ≤ E i) :
    let p := groundWeight E (E o)
    let m := ∑ i, p i * (V i i).re
    let G := fun β (t : ℝ) => freeEnergy (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • V) β
    (∃ L, Tendsto (fun β => deriv (deriv (G β)) 0 / 2) atTop (𝓝 L)) ↔
      ∀ i j, E i = E o → E j = E o → V i j = if i = j then (m : ℂ) else 0 := by
  intro p m G
  let v := (∑ i, ∑ j, (if E i = E j then p i else 0) * ‖V i j‖^2) - m^2
  have hc := degenerate_curvature_limit E o V hV hg
  refine Iff.trans ?_ (ground_variance_eq_zero_iff E o V hV)
  change _ ↔ v = 0
  change Tendsto (fun β => deriv (deriv (G β)) 0 / 2 + β * v / 2) atTop _ at hc
  constructor
  · rintro ⟨L, hL⟩
    have h := (hc.sub hL).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simp only [mul_zero] at h
    have hv : Tendsto (fun _ : ℝ => v / 2) atTop (𝓝 0) := by
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      change (_ + β*v/2 - _) * β⁻¹ = v/2
      field_simp [hβ.ne']
      ring
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hv)).resolve_right
      (by norm_num)
  · intro hv
    exact ⟨_, by simpa [hv] using hc⟩

/-- The normalized trace of a Hermitian effective Hamiltonian equals its lowest
eigenvalue precisely when it acts as that scalar on its whole space. -/
theorem mean_eq_groundEnergy_iff_scalar [Nonempty d] (K : Matrix d d ℂ)
    (hK : K.IsHermitian) :
    K.trace.re / Fintype.card d = groundEnergy K ↔
      K = (groundEnergy K : ℂ) • (1 : Matrix d d ℂ) := by
  let m := groundEnergy K
  have hn : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : K.trace.re = ∑ i, hK.eigenvalues i := by
    rw [hK.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
  constructor
  · intro h
    have hs := (div_eq_iff hn).mp h
    rw [ht] at hs
    have hz : ∑ i, (hK.eigenvalues i - m) = 0 := by
      rw [Finset.sum_sub_distrib, hs]; simp [m,mul_comm]
    have hi (i : d) : hK.eigenvalues i = m := by
      apply sub_eq_zero.mp
      apply (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr ?_)).mp hz i (Finset.mem_univ _)
      exact (groundEnergy_eq hK).trans_le (Finset.inf'_le _ (Finset.mem_univ j))
    have hd : diagonal (RCLike.ofReal ∘ hK.eigenvalues) =
        (m : ℂ) • (1 : Matrix d d ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h, hi]
    calc
      K = _ := hK.spectral_theorem
      _ = _ := by rw [hd, map_smul, map_one]
  · intro h
    change K.trace.re / Fintype.card d = m
    change K = (m : ℂ) • (1 : Matrix d d ℂ) at h
    conv_lhs => rw [h]
    simp [trace_smul, hn]

end QM.Finite
