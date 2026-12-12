/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.HVZ.WavePackets

/-!
# Weak Laplacian of a translated Slater orbital

## Main results

* `slater_hamiltonian_graph` identifies the action of the closed two-centre
  Hamiltonian on each translated orbital.
* `slater_weak_laplacian` tests the Laplacian of the unnormalized 1s orbital
  against Schwartz functions, including at the nuclear cusp.
-/

namespace QM.Schrodinger.HVZ

open MeasureTheory Real Filter Set SchwartzMap
open scoped Laplacian Topology
noncomputable section

def slater (c x : Space 3) : ℝ := exp (-‖x - c‖)

private def cosine (c : Space 3) (i : Fin 3) (x : Space 3) := (x - c) i / ‖x - c‖
private def firstD (c : Space 3) (i : Fin 3) (x : Space 3) := -slater c x * cosine c i x
private def secondD (c : Space 3) (i : Fin 3) (x : Space 3) :=
  slater c x * ((cosine c i x)^2 + ((cosine c i x)^2 - 1) / ‖x - c‖)

private theorem abs_cosine_le (c x : Space 3) (i : Fin 3) : |cosine c i x| ≤ 1 := by
  by_cases hx : x = c
  · simp [hx, cosine]
  have h := abs_real_inner_le_norm (x - c) (Space.basis i)
  rw [Space.inner_basis, Space.basis.norm_eq_one, mul_one] at h
  simpa [cosine, abs_div, abs_norm, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hx))] using h

theorem slater_memLp (c : Space 3) : MemLp (slater c) 2 := by
  have h := ForMathlib.memLp_of_le_radial (E := Space 3) (f := fun x => exp (-‖x‖))
    (by fun_prop) (C := 1) (c := 1) (a := 0) (q := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ForMathlib.dimR, Space.finrank_eq_dim])
    (fun x _ => by simp)
  have ht := h.comp_measurePreserving (measurePreserving_add_right volume (-c))
  change MemLp (fun x => exp (-‖x - c‖)) 2
  simpa [sub_eq_add_neg, Function.comp_def] using ht

theorem slater_div_dist_memLp (c : Space 3) :
    MemLp (fun x => slater c x / ‖x - c‖) 2 := by
  have h := ForMathlib.memLp_of_le_radial (E := Space 3) (f := fun x => exp (-‖x‖) / ‖x‖)
    (by fun_prop) (C := 1) (c := 1) (a := -1) (q := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ForMathlib.dimR, Space.finrank_eq_dim])
    (fun x _ => by simp [div_eq_mul_inv, mul_comm, Real.rpow_neg_one])
  simpa [slater, sub_eq_add_neg, Function.comp_def] using
    h.comp_measurePreserving (measurePreserving_add_right volume (-c))

private theorem first_mem (c : Space 3) (i : Fin 3) : MemLp (firstD c i) 2 := by
  have hc : Measurable (fun x : Space 3 => (x - c) i) := (Space.eval_continuous i).measurable.comp (by fun_prop)
  apply (slater_memLp c).mono (Measurable.aestronglyMeasurable (by unfold firstD slater cosine; fun_prop))
  filter_upwards with x
  simp only [firstD, norm_mul, norm_neg, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosine_le c x i)

private theorem second_mem (c : Space 3) (i : Fin 3) : MemLp (secondD c i) 2 := by
  have hc₀ : Measurable (fun x : Space 3 => (x - c) i) := (Space.eval_continuous i).measurable.comp (by fun_prop)
  apply ((slater_memLp c).add (slater_div_dist_memLp c)).mono
    (Measurable.aestronglyMeasurable (by unfold secondD slater cosine; fun_prop))
  filter_upwards with x
  have hn := norm_nonneg (x - c)
  have ht : 0 < slater c x := exp_pos _
  have hc := abs_cosine_le c x i
  have hcs : (cosine c i x)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hc
  change ‖slater c x * _‖ ≤ ‖slater c x + slater c x / ‖x - c‖‖
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos ht,
    abs_of_nonneg (add_nonneg ht.le (div_nonneg ht.le hn))]
  calc
    _ ≤ slater c x * (|(cosine c i x)^2| + |((cosine c i x)^2 - 1) / ‖x - c‖|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) ht.le
    _ ≤ slater c x * (1 + 1 / ‖x - c‖) := by
      rw [abs_div, abs_of_nonneg hn, abs_of_nonneg (sq_nonneg _), abs_of_nonpos (sub_nonpos.mpr hcs)]
      exact mul_le_mul_of_nonneg_left (add_le_add hcs
        (div_le_div_of_nonneg_right (by linarith [sq_nonneg (cosine c i x)]) hn)) ht.le
    _ = _ := by ring

private theorem line_jets {c x : Space 3} (i : Fin 3) (hx : x ≠ c) :
    HasLineDerivAt ℝ (slater c) (firstD c i x) x (Space.basis i) ∧
    HasLineDerivAt ℝ (firstD c i) (secondD c i x) x (Space.basis i) := by
  let w := x - c
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  let l := fun t : ℝ => x + t • Space.basis i - c
  have hl : HasDerivAt l (Space.basis i) 0 := by
    simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const (Space.basis i)).const_add x).sub_const c
  have hr' : HasDerivAt (fun t => ‖l t‖) (cosine c i x) 0 := by
    have hh := hl.norm_sq
    have hs := hh.sqrt (by simpa [l] using pow_ne_zero 2 hr)
    simpa [l, cosine, Real.sqrt_sq, hr, real_inner_comm, mul_div_mul_left] using hs
  have hcoord : HasDerivAt (fun t => (l t) i) 1 0 := by
    simpa [l, Space.add_apply, Space.sub_apply, Space.smul_apply] using
      (((hasDerivAt_id (0 : ℝ)).const_add (x i)).sub_const (c i))
  have hs := hr'.neg.exp
  constructor
  · apply hs.congr_deriv
    simp [slater, firstD, l, mul_neg, neg_mul]
  · have hh := hs.neg.mul (hcoord.div hr' (by simpa [l] using hr))
    apply hh.congr_deriv
    dsimp [secondD, slater, cosine, l, w] at *
    simp only [zero_smul, add_zero]
    field_simp [hr]
    ring

private theorem line_ibp (c : Space 3) (i : Fin 3) {f g : Space 3 → ℝ}
    (hf : MemLp f 2) (hg : MemLp g 2)
    (hd : ∀ x ≠ c, HasLineDerivAt ℝ f (g x) x (Space.basis i)) (η : 𝓢(Space 3, ℂ)) :
    (∫ x, (f x : ℂ) * dB i η x) = -(∫ x, (g x : ℂ) * η x) := by
  -- Remove a null hyperplane through the cusp parallel to the integration direction.
  -- On its complement every line is smooth, and the zero extensions are constant on it.
  obtain ⟨j, hj⟩ := exists_ne i
  let S := {x : Space 3 | x j ≠ c j}
  have hm := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).comp
    (Space.basis (d := 3)).repr.measurePreserving
  have hpi := Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) j (c j)
  have heval := hm.quasiMeasurePreserving.ae (p := fun y => y j ≠ c j) hpi
  have hae : ∀ᵐ x ∂volume, x ∈ S := heval
  classical
  let F := S.indicator (fun x => (f x : ℂ))
  let G := S.indicator (fun x => (g x : ℂ))
  have hF : F =ᵐ[volume] fun x => (f x : ℂ) := hae.mono fun x hx => indicator_of_mem hx _
  have hG : G =ᵐ[volume] fun x => (g x : ℂ) := hae.mono fun x hx => indicator_of_mem hx _
  have hline (x : Space 3) : HasLineDerivAt ℝ F (G x) x (Space.basis i) := by
    have hin (t : ℝ) : x + t • Space.basis i ∈ S ↔ x ∈ S := by
      simp [S, Space.add_apply, Space.smul_apply, Space.basis_apply, hj.symm]
    by_cases hx : x ∈ S
    · have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hd x (by
        rintro rfl; exact hx rfl))
      simpa [HasLineDerivAt, F, G, hin, hx, Function.comp_def] using h
    · simp [HasLineDerivAt, F, G, hin, hx, indicator_of_notMem, hasDerivAt_const]
  have hFm := hf.ofReal.ae_eq hF.symm
  have hGm := hg.ofReal.ae_eq hG.symm
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := F) (g := fun x => η x) (f' := G) (g' := fun x => dB i η x) (v := Space.basis i)
    (B := ContinuousLinearMap.mul ℝ ℂ) (hGm.integrable_mul (η.memLp 2))
    (hFm.integrable_mul ((dB i η).memLp 2)) (hFm.integrable_mul (η.memLp 2))
    (fun x _ => hline x) (fun x _ => by
      simpa only [dB_apply] using (η.differentiableAt.hasFDerivAt.hasLineDerivAt (Space.basis i)))
  exact (integral_congr_ae (hF.symm.mul (EventuallyEq.refl _ _))).trans
    (h.trans (congrArg Neg.neg (integral_congr_ae (hG.mul (EventuallyEq.refl _ _)))))

theorem slater_weak_laplacian (c : Space 3) (η : 𝓢(Space 3, ℂ)) :
    (∫ x, (slater c x : ℂ) * (Δ (⇑η : Space 3 → ℂ)) x) =
      ∫ x, ((slater c x - 2 * slater c x / ‖x - c‖ : ℝ) : ℂ) * η x := by
  have hh (i : Fin 3) :
      (∫ x, (slater c x : ℂ) * dB i (dB i η) x) = ∫ x, (secondD c i x : ℂ) * η x := by
    rw [line_ibp c i (slater_memLp c) (first_mem c i) (fun x hx => (line_jets i hx).1),
      line_ibp c i (first_mem c i) (second_mem c i) (fun x hx => (line_jets i hx).2), neg_neg]
  simp_rw [laplacian_schwartz_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum (Finset.univ : Finset (Fin 3)) (f := fun i x => (slater c x : ℂ) * dB i (dB i η) x) (fun i _ => (slater_memLp c).ofReal.integrable_mul ((dB i (dB i η)).memLp 2))]
  simp only [hh]
  rw [← integral_finsetSum (Finset.univ : Finset (Fin 3)) (f := fun i x => (secondD c i x : ℂ) * η x) (fun i _ => (second_mem c i).ofReal.integrable_mul (η.memLp 2))]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume c] with x hx
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2
  have hr : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hn := real_inner_self_eq_norm_sq (x - c)
  rw [Space.inner_eq_sum] at hn
  simp only [secondD, cosine, div_pow, Fin.sum_univ_three] at *
  field_simp [hr] at *
  linear_combination slater c x * (‖x - c‖ + 1) * hn

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace LinearPMap
open scoped InnerProductSpace ComplexConjugate

/-- A translated orbital times the Coulomb potential of another centre is in L². -/
theorem slater_div_other_memLp (c d : Space 3) :
    MemLp (fun x => slater c x / ‖x - d‖) 2 := by
  apply ((slater_div_dist_memLp d).const_mul (exp ‖c - d‖)).mono
    (by unfold slater; exact Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with x
  have hh : slater c x ≤ exp ‖c - d‖ * slater d x := by
    rw [slater, slater, ← exp_add, exp_le_exp]
    linarith [norm_sub_le_norm_sub_add_norm_sub x c d]
  simp only [Real.norm_eq_abs, slater, abs_mul, abs_div, abs_of_pos (exp_pos _), abs_norm]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (norm_nonneg _)

-- heartbeats: elaborate both unbounded-operator domains and the Schwartz test identity.
set_option maxHeartbeats 600000 in
/-- The atomic orbital is in the graph of a Coulomb Hamiltonian when its
additional potential times the orbital is square integrable. -/
theorem slater_hamiltonian_graph_of_perturbation (Q : SpaceDQuantumSystem 3) {ι : Type*} [Fintype ι]
    (T : ι → CoulombTerm 3) (hQ : Q.potential = coulombSum T) (hm : Q.m = (Constants.ℏ : ℝ)^2)
    (c : Space 3) (U : Space 3 → ℝ) (hU : MemLp (fun x => U x * slater c x) 2)
    (hV : ∀ x, Q.potential x = -‖x-c‖⁻¹ + U x) :
    ∃ ψ : Q.hamiltonianOperator.closure.domain,
      ((ψ : Q.HS) : Space 3 → ℂ) =ᵐ[volume] (fun x => (slater c x : ℂ)) ∧
      (Q.hamiltonianOperator.closure ψ : Space 3 → ℂ) =ᵐ[volume]
        fun x => ((-(1 / 2) * slater c x + U x * slater c x : ℝ) : ℂ) := by
  let k := fun x => slater c x - 2 * slater c x / ‖x - c‖
  let w := fun x => -(1 / 2) * slater c x + U x * slater c x
  have hs := slater_memLp c
  have hk : MemLp k 2 := by
    unfold k
    simp only [mul_div_assoc]
    exact hs.sub ((slater_div_dist_memLp c).const_mul 2)
  have hw : MemLp w 2 := (hs.const_mul (-(1 / 2))).add hU
  let u := SpaceDHilbertSpace.mk (hs.ofReal (K := ℂ))
  let v := SpaceDHilbertSpace.mk (hw.ofReal (K := ℂ))
  have hu := SpaceDHilbertSpace.coeFn_mk (hs.ofReal (K := ℂ))
  have hv := SpaceDHilbertSpace.coeFn_mk (hw.ofReal (K := ℂ))
  have hsa := Q.coulombSumHamiltonian_isEssentiallySelfAdjoint T hQ
  have hadj : ∀ y : Q.hamiltonianOperator.domain, inner ℂ v (y : Q.HS) =
      inner ℂ u (Q.hamiltonianOperator y) := by
    intro y
    have hy : (y : Q.HS) ∈ (kineticOperator (Q := Q)).domain := y.2.1
    rw [kineticOperator_domain] at hy
    obtain ⟨η, hη⟩ := hy
    have hys : y = Q.schwartzDom T hQ η := Subtype.ext hη.symm
    rw [hys]
    let Hη := Q.hamiltonianOperator (Q.schwartzDom T hQ η)
    have ih : Integrable (fun x => star (u x) * Hη x) := (Lp.memLp u).star.integrable_mul (Lp.memLp Hη)
    have ilap : MemLp (Δ (⇑η : Space 3 → ℂ)) 2 := by
      simp_rw [show (Δ (⇑η : Space 3 → ℂ)) = fun x => ∑ i, dB i (dB i η) x from
        funext (laplacian_schwartz_eq_sum η)]
      exact memLp_finsetSum (f := fun i x => dB i (dB i η) x) _ fun i _ => (dB i (dB i η)).memLp 2
    rw [inner_eq_integral_conj_mul, inner_eq_integral_conj_mul]
    change (∫ x, star (v x) * schwartzIncl volume η x) = ∫ x, star (u x) * Hη x
    have iv' : Integrable (fun x => star (v x) * schwartzIncl volume η x) := (Lp.memLp v).star.integrable_mul (Lp.memLp (schwartzIncl volume η))
    apply sub_eq_zero.mp
    rw [← integral_sub iv' ih]
    have he : ∀ᵐ x, star (v x) * schwartzIncl volume η x - star (u x) * Hη x =
        (1 / 2 : ℂ) * ((slater c x : ℂ) * (Δ (⇑η : Space 3 → ℂ)) x - (k x : ℂ) * η x) := by
      filter_upwards [hu, hv, schwartzIncl_coe_ae η, Q.hamiltonian_schwartz_ae T hm hQ η]
        with x h₁ h₂ h₃ h₄
      change star (SpaceDHilbertSpace.mk _ x) * _ - star (SpaceDHilbertSpace.mk _ x) *
        Q.hamiltonianOperator (Q.schwartzDom T hQ η) x = _
      rw [h₁, h₂, h₃, h₄, hV]
      change star (w x : ℂ) * η x - star (slater c x : ℂ) * _ = _
      rw [show star (w x : ℂ) = (w x : ℂ) from Complex.conj_ofReal _,
        show star (slater c x : ℂ) = (slater c x : ℂ) from Complex.conj_ofReal _]
      dsimp [w, k]
      push_cast
      ring
    have h₁ : Integrable (fun x => (slater c x : ℂ) * (Δ (⇑η : Space 3 → ℂ)) x) := hs.ofReal.integrable_mul ilap
    have h₂ : Integrable (fun x => (k x : ℂ) * η x) := hk.ofReal.integrable_mul (η.memLp 2)
    rw [integral_congr_ae he, integral_const_mul, integral_sub h₁ h₂, slater_weak_laplacian, show
        (∫ x, ((slater c x - 2 * slater c x / ‖x - c‖ : ℝ) : ℂ) * η x) =
        ∫ x, (k x : ℂ) * η x from rfl, sub_self, mul_zero]
  have ha : Q.hamiltonianOperator.adjoint = Q.hamiltonianOperator.closure :=
    hsa.isUnbounded.adjoint_closure_eq_adjoint.symm.trans (LinearPMap.isSelfAdjoint_def.mp hsa)
  have hu' := LinearPMap.mem_adjoint_domain_of_exists u ⟨v, hadj⟩
  have ha' := LinearPMap.adjoint_apply_eq hsa.hasDenseDomain ⟨u,hu'⟩ hadj
  have hgraph := Q.hamiltonianOperator.adjoint.mem_graph ⟨u,hu'⟩
  rw [ha'] at hgraph
  change (u,v) ∈ Q.hamiltonianOperator.adjoint.graph at hgraph
  rw [ha] at hgraph
  obtain ⟨ψ,hψ,hH⟩ := Q.hamiltonianOperator.closure.mem_graph_iff.mp hgraph
  refine ⟨ψ, ?_, ?_⟩
  · rw [hψ]; exact hu
  · rw [hH]; exact hv

/-- The closed two-centre Hamiltonian sends the orbital at `c` to its atomic
energy times the orbital plus the attraction to `d`. -/
theorem slater_hamiltonian_graph (Q : SpaceDQuantumSystem 3) {ι : Type*} [Fintype ι]
    (T : ι → CoulombTerm 3) (hQ : Q.potential = coulombSum T) (hm : Q.m = (Constants.ℏ : ℝ)^2)
    (c d : Space 3) (hV : ∀ x, Q.potential x = -(‖x - c‖⁻¹ + ‖x - d‖⁻¹)) :
    ∃ ψ : Q.hamiltonianOperator.closure.domain,
      ((ψ : Q.HS) : Space 3 → ℂ) =ᵐ[volume] (fun x => (slater c x : ℂ)) ∧
      (Q.hamiltonianOperator.closure ψ : Space 3 → ℂ) =ᵐ[volume]
        fun x => ((-(1 / 2) * slater c x - slater c x / ‖x - d‖ : ℝ) : ℂ) := by
  have hu : MemLp (fun x => -‖x-d‖⁻¹ * slater c x) 2 := by
    have eq : (fun x => -‖x-d‖⁻¹ * slater c x) = -(fun x => slater c x / ‖x-d‖) := by
      funext x
      simp only [Pi.neg_apply,div_eq_inv_mul,neg_mul]
    rw [eq]
    exact (slater_div_other_memLp c d).neg
  obtain ⟨ψ,hψ,hH⟩ := slater_hamiltonian_graph_of_perturbation Q T hQ hm c
    (fun x => -‖x-d‖⁻¹) hu (fun x => by rw [hV]; ring)
  refine ⟨ψ,hψ,?_⟩
  simpa only [div_eq_inv_mul,neg_mul,sub_eq_add_neg] using hH

/-- The one-centre Hamiltonian acts on its translated 1s orbital by −1/2. -/
theorem atomic_slater_graph (Q : SpaceDQuantumSystem 3) {ι : Type*} [Fintype ι]
    (T : ι → CoulombTerm 3) (hQ : Q.potential = coulombSum T) (hm : Q.m = (Constants.ℏ : ℝ)^2)
    (c : Space 3) (hV : ∀ x, Q.potential x = -‖x-c‖⁻¹) :
    ∃ ψ : Q.hamiltonianOperator.closure.domain,
      ((ψ : Q.HS) : Space 3 → ℂ) =ᵐ[volume] (fun x => (slater c x : ℂ)) ∧
      (Q.hamiltonianOperator.closure ψ : Space 3 → ℂ) =ᵐ[volume]
        fun x => ((-(1 / 2) * slater c x : ℝ) : ℂ) := by
  simpa using slater_hamiltonian_graph_of_perturbation Q T hQ hm c (fun _ => 0)
    (by simp) (by simpa using hV)

end
end QM.Schrodinger.HVZ
