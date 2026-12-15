/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicBinding
import QM.Schrodinger.HVZ.FermionicFormBound

/-!
# Virial identities by finite dilations

## Main results

* `molecular_dilation_limit` gives the mixed potential quotient for arbitrary molecular eigenstates.
* `atomic_virial` applies to eigenvectors in the closed Hamiltonian domain.
* `coulomb_virial` gives the matrix element identity on a whole eigenspace.
* `fermionic_atomic_virial` realizes the energy split on a normalized antisymmetric ground state.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology
open scoped InnerProductSpace Laplacian LineDeriv

variable {d : ℕ}
local notation "H" => SpaceDHilbertSpace d
local notation "S" => 𝓢(Space d, ℂ)

private noncomputable def factor (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)

private lemma factor_gt (n : ℕ) : 1 < factor n := by
  unfold factor
  exact lt_add_of_pos_right _ (by positivity)

private lemma factor_pos (n : ℕ) : 0 < factor n := zero_lt_one.trans (factor_gt n)

private lemma factor_lim : Tendsto factor atTop (𝓝 1) := by
  unfold factor; simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

private lemma dil_mem (n : ℕ) (u : H) :
    MemLp (fun x => u (factor n • x)) 2 volume := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) (factor_pos n).ne'
  apply MemLp.comp_of_map _ hm.aemeasurable
  rw [Measure.map_addHaar_smul _ (factor_pos n).ne']
  exact (Lp.memLp u).smul_measure ENNReal.ofReal_ne_top

private noncomputable def dil (n : ℕ) (u : H) : H := (dil_mem n u).toLp _

private lemma dil_ae (n : ℕ) (u : H) :
    ⇑(dil n u) =ᵐ[volume] fun x => u (factor n • x) := (dil_mem n u).coeFn_toLp

private lemma dil_norm (n : ℕ) (u : H) :
    ‖dil n u‖^2 = (factor n ^ Module.finrank ℝ (Space d))⁻¹ * ‖u‖^2 := by
  rw [norm_sq_eq_integral,norm_sq_eq_integral u]
  have h := Measure.integral_comp_smul volume (fun x => ‖u x‖^2) (factor n)
  rw [abs_of_pos (inv_pos.mpr (pow_pos (factor_pos n) _)),smul_eq_mul] at h
  exact (integral_congr_ae ((dil_ae n u).mono fun _ e => by rw [e])).trans h

private lemma dil_dist (n : ℕ) (u v : H) : dist (dil n u) (dil n v) ≤ dist u v := by
  have eq : dil n u - dil n v = dil n (u-v) := by
    apply Lp.ext
    have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) (factor_pos n).ne'
    filter_upwards [Lp.coeFn_sub (dil n u) (dil n v),dil_ae n u,dil_ae n v,dil_ae n (u-v),
      hm.ae (Lp.coeFn_sub u v)] with x hx hu hv hw h
    exact hx.trans (by simp only [Pi.sub_apply,hu,hv,hw]; exact h.symm)
  rw [dist_eq_norm,dist_eq_norm,eq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [dil_norm]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (factor_gt n).le))

private lemma dil_schwartz_lim (f : S) :
    Tendsto (fun n => dil n (schwartzIncl volume f)) atTop (𝓝 (schwartzIncl volume f)) := by
  let u := schwartzIncl volume f
  have pair : Tendsto (fun n => inner ℂ u (dil n u)) atTop (𝓝 (inner ℂ u u)) := by
    have eq (n : ℕ) : inner ℂ u (dil n u) =
        ∫ x, (starRingEnd ℂ) (f x) * f (factor n • x) := by
      rw [inner_eq_integral_conj_mul]
      apply integral_congr_ae
      have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) (factor_pos n).ne'
      filter_upwards [schwartzIncl_coe_ae f,dil_ae n u,
        hm.ae (schwartzIncl_coe_ae f)] with x hx hy hz
      rw [hy]
      exact congrArg₂ (· * ·) (congrArg _ hx) hz
    have self : inner ℂ u u = ∫ x, (starRingEnd ℂ) (f x) * f x := by
      rw [inner_eq_integral_conj_mul]
      apply integral_congr_ae
      filter_upwards [schwartzIncl_coe_ae f] with x hx
      exact congrArg₂ (· * ·) (congrArg _ hx) hx
    simp_rw [eq,self]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 f)
    · exact Eventually.of_forall fun n => by fun_prop
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        rw [norm_mul,Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (f.norm_le_seminorm ℝ _) (norm_nonneg _)
    · exact f.integrable.norm.mul_const _
    · exact ae_of_all _ fun x => tendsto_const_nhds.mul (f.continuous.continuousAt.tendsto.comp
        (by simpa using factor_lim.smul (tendsto_const_nhds (x := x))))
  have normlim : Tendsto (fun n => ‖dil n u‖^2) atTop (𝓝 (‖u‖^2)) := by
    simp_rw [dil_norm]
    simpa using ((factor_lim.pow (Module.finrank ℝ (Space d))).inv₀ (by simp)).mul_const (‖u‖^2)
  have lim : Tendsto (fun n => dist (dil n u) u ^ 2) atTop (𝓝 0) := by
    simp_rw [dist_comm _ u,dist_eq_norm,norm_sub_sq (𝕜 := ℂ)]
    have h := ((tendsto_const_nhds (x := ‖u‖^2)).sub
      ((Complex.continuous_re.tendsto _ |>.comp pair).const_mul 2)).add normlim
    rw [inner_self_eq_norm_sq_to_K] at h
    simpa [← Complex.ofReal_pow,Complex.ofReal_re,show ‖u‖^2-2*‖u‖^2+‖u‖^2 = 0 by ring] using h
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.sqrt_sq dist_nonneg] using lim.sqrt)

private lemma dil_lim (u : H) : Tendsto (fun n => dil n u) atTop (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have dense : DenseRange (fun f : S => schwartzIncl volume f) :=
    SchwartzMap.denseRange_toLpCLM (p := 2) (by simp)
  obtain ⟨f,hf⟩ := dense.exists_dist_lt u (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (dil_schwartz_lim f) (ε/3) (by positivity)] with n hn
  let v := schwartzIncl volume f
  have h : dist u v < ε/3 := hf
  change dist (dil n v) v < ε/3 at hn
  linarith only [dist_triangle (dil n u) (dil n v) u,dist_triangle (dil n v) v u,
    dil_dist n u v,h,hn,dist_comm u v]

private noncomputable def scaleEquiv (n : ℕ) : Space d ≃L[ℝ] Space d :=
  (LinearEquiv.smulOfNeZero ℝ (Space d) (factor n) (factor_pos n).ne').toContinuousLinearEquiv

private noncomputable def scaled (n : ℕ) (f : S) : S :=
  compCLMOfContinuousLinearEquiv ℝ (scaleEquiv n) f

private lemma scaled_dB (n : ℕ) (f : S) (i : Fin d) :
    dB i (scaled n f) = factor n • scaled n (dB i f) := by
  unfold dB scaled
  rw [lineDerivOp_compCLMOfContinuousLinearEquiv]
  change compCLMOfContinuousLinearEquiv ℝ _ (LineDeriv.lineDerivOp (factor n • Space.basis i) f) = _
  rw [LineDeriv.lineDerivOp_left_smul,_root_.map_smul]

variable (Q : SpaceDQuantumSystem d) {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d)
  (hQ : Q.potential = coulombSum T)

private lemma scaled_kinetic (hm : Q.m = (ℏ : ℝ) ^ 2) (n : ℕ) (f : S) (x : Space d) :
    Q.kineticCLM (scaled n f) x = (factor n : ℂ) ^ 2 * Q.kineticCLM f (factor n • x) := by
  rw [Q.kineticCLM_apply_eq_laplacian hm,Q.kineticCLM_apply_eq_laplacian hm,
    laplacian_schwartz_eq_sum,laplacian_schwartz_eq_sum,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_dB,show ∀ (c : ℝ) (g : S), dB i (c • g) = c • dB i g from
    fun _ _ => LineDeriv.lineDerivOp_smul ..,scaled_dB, _root_.smul_apply,
    _root_.smul_apply, Complex.real_smul,
    Complex.real_smul,sq,mul_assoc]
  rfl

private lemma dil_cont (n : ℕ) : Continuous (dil (d := d) n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun u v => by simpa using dil_dist n u v)).continuous

private lemma dil_scaled (n : ℕ) (f : S) :
    dil n (schwartzIncl volume f) = schwartzIncl volume (scaled n f) := by
  apply Lp.ext
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) (factor_pos n).ne'
  filter_upwards [dil_ae n (schwartzIncl volume f),hm.ae (schwartzIncl_coe_ae f),
    schwartzIncl_coe_ae (scaled n f)] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

private lemma dil_kin (hm : Q.m = (ℏ : ℝ) ^ 2) (n : ℕ) (f : S) :
    schwartzIncl volume (Q.kineticCLM (scaled n f)) =
      (factor n : ℂ) ^ 2 • dil n (schwartzIncl volume (Q.kineticCLM f)) := by
  rw [dil_scaled]
  apply Lp.ext
  filter_upwards [schwartzIncl_coe_ae (Q.kineticCLM (scaled n f)),
    Lp.coeFn_smul ((factor n : ℂ) ^ 2) (schwartzIncl volume (scaled n (Q.kineticCLM f))),
    schwartzIncl_coe_ae (scaled n (Q.kineticCLM f))] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,hz]
  exact scaled_kinetic Q hm n f x

private lemma dil_pot (P : SpaceDQuantumSystem d) (n : ℕ)
    (hom : ∀ x, P.potential x = factor n * Q.potential (factor n • x))
    {u : H} (hu : u ∈ Q.potentialOperator.domain) (hv : dil n u ∈ P.potentialOperator.domain) :
    P.potentialOperator ⟨dil n u,hv⟩ =
      (factor n : ℂ) • dil n (Q.potentialOperator ⟨u,hu⟩) := by
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) (factor_pos n).ne'
  apply Lp.ext
  have mult (Q : SpaceDQuantumSystem d) (y : Q.potentialOperator.domain) :
      ⇑(Q.potentialOperator y) =ᵐ[volume] fun x => (Q.potential x : ℂ) * (y : H) x :=
    mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ Q.potential) y
  filter_upwards [mult P ⟨dil n u,hv⟩,dil_ae n u,
    Lp.coeFn_smul (factor n : ℂ) (dil n (Q.potentialOperator ⟨u,hu⟩)),
    dil_ae n (Q.potentialOperator ⟨u,hu⟩),hs.ae (mult Q ⟨u,hu⟩)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₃,Pi.smul_apply,h₄,h₅]
  rw [h₂,hom,Complex.ofReal_mul,mul_assoc]
  rfl

private noncomputable abbrev kin (u : Q.hamiltonianOperator.domain) :=
  kineticOperator (Q := Q) ⟨u,u.2.1⟩

private noncomputable abbrev pot (u : Q.hamiltonianOperator.domain) :=
  Q.potentialOperator ⟨u,u.2.2⟩

include hQ in
private lemma graph_approx (u : Q.hamiltonianOperator.closure.domain) :
    ∃ (v : ℕ → Q.hamiltonianOperator.domain) (y : H),
      Tendsto (fun n => (v n : H)) atTop (𝓝 (u : H)) ∧
      Tendsto (fun n => kin Q (v n)) atTop (𝓝 y) ∧
      Tendsto (fun n => pot Q (v n)) atTop (𝓝 (Q.hamiltonianOperator.closure u - y)) := by
  have hc := (Q.coulombSumHamiltonian_isEssentiallySelfAdjoint T hQ).isClosable
  have hg : ((u : H),Q.hamiltonianOperator.closure u) ∈ Q.hamiltonianOperator.closure.graph :=
    (mem_graph_iff _).mpr ⟨u,rfl,rfl⟩
  obtain ⟨v,hv,hHv⟩ := (mem_graph_closure_iff hc).mp hg
  let w : ℕ → (kineticOperator (Q := Q)).domain := fun n => ⟨v n,(v n).2.1⟩
  have hdom := Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ
  have hw : Tendsto (fun n => (w n : H)) atTop (𝓝 (u : H)) := hv
  have hHw : Tendsto
      (fun n => (kineticOperator (Q := Q) + Q.potentialOperator) (inclAdd hdom (w n)))
      atTop (𝓝 (Q.hamiltonianOperator.closure u)) := hHv
  obtain ⟨y,hy⟩ := tendsto_of_add_of_relBound hdom (Q.coulombSum_relBound T hQ)
    (by norm_num) (by positivity) w hw hHw
  refine ⟨v,y,hv,hy,?_⟩
  have h : Tendsto (fun n => kin Q (v n) + pot Q (v n)) atTop
      (𝓝 (Q.hamiltonianOperator.closure u)) := hHv
  have h' : Tendsto (fun n => kin Q (v n)) atTop (𝓝 y) := hy
  simpa only [add_sub_cancel_left] using h.sub h'

private lemma closed_pair {A : H →ₗ.[ℂ] H} (hc : A.IsClosed)
    {u v : ℕ → H} {x y : H} (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ n, (u n, v n) ∈ A.graph) : ∃ hx : x ∈ A.domain, A ⟨x,hx⟩ = y := by
  have hg : (x,y) ∈ A.graph :=
    IsClosed.mem_of_tendsto hc (hu.prodMk_nhds hv) (Eventually.of_forall h)
  obtain ⟨⟨z,hz⟩,he,hf⟩ := (mem_graph_iff A).mp hg
  change z = x at he
  subst z
  exact ⟨hz,hf⟩

private lemma graph_limit {A : H →ₗ.[ℂ] H} (hc : A.IsClosable)
    {u v : ℕ → H} {x y : H} (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ n, (u n, v n) ∈ A.graph) : (x,y) ∈ A.closure.graph := by
  choose w hw hw' using fun n => (mem_graph_iff A).mp (h n)
  change ∀ n, (w n : H) = u n at hw
  change ∀ n, A (w n) = v n at hw'
  exact (mem_graph_closure_iff hc).mpr ⟨w,by simpa only [hw] using hu,by simpa only [hw'] using hv⟩

/-! ### Dilating the electronic coordinates at fixed nuclear geometry -/

private lemma dil_kineticSA (hm : Q.m = (ℏ : ℝ) ^ 2) (u : Q.kineticSA.domain) (n : ℕ) :
    ∃ hn : dil n (u : H) ∈ Q.kineticSA.domain,
      Q.kineticSA ⟨_, hn⟩ = (factor n : ℂ) ^ 2 • dil n (Q.kineticSA u) := by
  obtain ⟨g, hg, ht⟩ := Q.exists_schwartz_tendsto u
  have hc := dil_cont (d := d) n
  apply closed_pair (LinearPMap.IsSelfAdjoint.isClosed Q.kineticSA_isSelfAdjoint)
    ((hc.tendsto _).comp hg) (((hc.tendsto _).comp ht).const_smul ((factor n : ℂ) ^ 2))
  intro i
  simp only [Function.comp_apply, dil_scaled n (g i), ← dil_kin Q hm]
  exact (mem_graph_iff _).mpr ⟨⟨_, Q.mem_kineticSA_domain_schwartz _⟩, rfl, Q.kineticSA_schwartz _⟩

include hQ in
/-- On the closure domain, the Coulomb Hamiltonian acts as the sum of the
self-adjoint kinetic operator and multiplication by the potential. -/
lemma split_closed (u : Q.hamiltonianOperator.closure.domain) :
    ∃ (ht : (u : H) ∈ Q.kineticSA.domain) (hv : (u : H) ∈ Q.potentialOperator.domain),
      Q.hamiltonianOperator.closure u = Q.kineticSA ⟨u,ht⟩ + Q.potentialOperator ⟨u,hv⟩ := by
  obtain ⟨v,y,hu,hy,hz⟩ := graph_approx Q T hQ u
  have ht := graph_limit Q.kineticOperator_isEssentiallySelfAdjoint.isClosable hu hy
    (fun n => (mem_graph_iff _).mpr ⟨⟨v n,(v n).2.1⟩,rfl,rfl⟩)
  rw [Q.kineticOperator_closure_eq] at ht
  obtain ⟨⟨x,hx⟩,he,hf⟩ := (mem_graph_iff _).mp ht
  change x = (u : H) at he
  subst x
  change Q.kineticSA ⟨u,hx⟩ = y at hf
  have hc := LinearPMap.IsSelfAdjoint.isClosed (Q.potentialOperator_isSelfAdjoint
    (by rw [hQ]; exact (measurable_coulombSum T).aestronglyMeasurable))
  obtain ⟨hv,he⟩ := closed_pair hc hu hz (fun n => (mem_graph_iff _).mpr ⟨⟨v n,(v n).2.2⟩,rfl,rfl⟩)
  exact ⟨hx, hv, by rw [hf, he, add_sub_cancel]⟩

include hQ in
private lemma dil_graph (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hom : ∀ (r : ℝ), 0 < r → ∀ x, Q.potential x = r * Q.potential (r • x))
    (u : Q.hamiltonianOperator.closure.domain) :
    ∃ (ht : (u : H) ∈ Q.kineticSA.domain) (hv : (u : H) ∈ Q.potentialOperator.domain),
      Q.hamiltonianOperator.closure u = Q.kineticSA ⟨u,ht⟩ + Q.potentialOperator ⟨u,hv⟩ ∧
      ∀ n, ∃ hn : dil n (u : H) ∈ Q.hamiltonianOperator.closure.domain,
        Q.hamiltonianOperator.closure ⟨_,hn⟩ =
          (factor n : ℂ) ^ 2 • dil n (Q.kineticSA ⟨u,ht⟩) +
          (factor n : ℂ) • dil n (Q.potentialOperator ⟨u,hv⟩) := by
  obtain ⟨ht, hv, he⟩ := split_closed Q T hQ u
  refine ⟨ht, hv, he, fun n => ?_⟩
  obtain ⟨hn, hk⟩ := dil_kineticSA Q hm ⟨u, ht⟩ n
  have hd : dil n (u : H) ∈ Q.hamiltonianOperator.closure.domain := by
    have hdom := (Q.coulombSumHamiltonian_kato T hQ).2
    rw [Q.kineticOperator_closure_eq] at hdom
    exact hdom.ge hn
  obtain ⟨_, hw, hh⟩ := split_closed Q T hQ ⟨_, hd⟩
  refine ⟨hd, hh.trans (congrArg₂ (· + ·) hk (dil_pot Q Q n (hom _ (factor_pos n)) hv hw))⟩

private lemma dil_eigen (n : ℕ) {u y z : H} {E : ℝ} (he : y + z = (E : ℂ) • u) :
    dil n y + dil n z = (E : ℂ) • dil n u := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) (factor_pos n).ne'
  have ae : ∀ᵐ x ∂volume, y x + z x = (E : ℂ) * u x := by
    filter_upwards [Lp.coeFn_add y z,Lp.coeFn_smul (E : ℂ) u] with x hx hy
    rw [he] at hx
    exact hx.symm.trans hy
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (dil n y) (dil n z),Lp.coeFn_smul (E : ℂ) (dil n u),
    dil_ae n u,dil_ae n y,dil_ae n z,hm.ae ae] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,Pi.add_apply,Pi.smul_apply,h₃,h₄,h₅]
  exact h₆

private lemma finite_virial {A : H →ₗ.[ℂ] H} (hs : A.IsSymmetric)
    (u v : A.domain) (y z : H) {E : ℝ} (hv : A v = (E : ℂ) • (v : H))
    (he : y + z = (E : ℂ) • (u : H)) (n : ℕ) (hn : dil n (u : H) ∈ A.domain)
    (hh : A ⟨_, hn⟩ = (factor n : ℂ) ^ 2 • dil n y + (factor n : ℂ) • dil n z) :
    ((factor n : ℂ)+1)*inner ℂ (v : H) (dil n y) + inner ℂ (v : H) (dil n z) = 0 := by
  have h := hs v ⟨_,hn⟩
  rw [hv,hh,inner_smul_left,Complex.conj_ofReal,inner_add_right,
    inner_smul_right,inner_smul_right] at h
  have e := congrArg (inner ℂ (v : H)) (dil_eigen n he)
  rw [inner_add_right,inner_smul_right] at e
  have hn' : (factor n : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (factor_gt n).ne')
  apply mul_left_cancel₀ hn'
  linear_combination -e - h

/-- For a homogeneous Coulomb potential the virial form vanishes on the
entire eigenspace. The domain facts are conclusions, so no regularity of
eigenvectors under the dilation generator is required. -/
theorem coulomb_virial (hpot : Q.potential = coulombSum T) (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hom : ∀ (r : ℝ), 0 < r → ∀ x, Q.potential x = r * Q.potential (r • x))
    (u : Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hu : Q.hamiltonianOperator.closure u = (E : ℂ) • (u : H)) :
    ∃ (ht : (u : H) ∈ Q.kineticSA.domain) (hv : (u : H) ∈ Q.potentialOperator.domain),
      Q.hamiltonianOperator.closure u = Q.kineticSA ⟨u,ht⟩ + Q.potentialOperator ⟨u,hv⟩ ∧
      ∀ v : Q.hamiltonianOperator.closure.domain,
        Q.hamiltonianOperator.closure v = (E : ℂ) • (v : H) →
        2 * inner ℂ (v : H) (Q.kineticSA ⟨u,ht⟩) +
          inner ℂ (v : H) (Q.potentialOperator ⟨u,hv⟩) = 0 := by
  obtain ⟨ht,hv,splitH,dilH⟩ := dil_graph Q T hpot hm hom u
  refine ⟨ht,hv,splitH,fun v he => ?_⟩
  let y := Q.kineticSA ⟨u,ht⟩
  let z := Q.potentialOperator ⟨u,hv⟩
  have hs := LinearPMap.IsSelfAdjoint.isSymmetric
    (isEssentiallySelfAdjoint_def.mp (Q.coulombSumHamiltonian_isEssentiallySelfAdjoint T hpot))
  have h (n : ℕ) :
      ((factor n : ℂ) + 1) * inner ℂ (v : H) (dil n y) + inner ℂ (v : H) (dil n z) = 0 := by
    obtain ⟨hn,hh⟩ := dilH n
    exact finite_virial hs u v y z he (splitH.symm.trans hu) n hn hh
  have pair (w : H) : Tendsto (fun n => inner ℂ (v : H) (dil n w)) atTop (𝓝 (inner ℂ (v : H) w)) :=
    tendsto_const_nhds.inner (dil_lim w)
  have lim := ((((Complex.continuous_ofReal.tendsto 1).comp factor_lim).add_const 1).mul
    (pair y)).add (pair z)
  have eq := tendsto_nhds_unique lim ((tendsto_const_nhds (x := (0:ℂ))).congr (fun n => (h n).symm))
  norm_num at eq
  exact eq

private lemma molecular_scale {N K : ℕ} (R : Fin K → Kato.R3) (Z : Fin K → ℝ)
    (r : ℝ) (hr : 0 < r) (x : Space (N * 3)) :
    (molecule N (r⁻¹ • R) Z).potential x = r * (molecule N R Z).potential (r • x) := by
  have pos_scale (i : Fin N) : pos i (r • x) = r • pos i x := by
    ext j
    simp [pos, coord]
  have sub (i : Fin N) (k : Fin K) :
      r • pos i x - R k = r • (pos i x - r⁻¹ • R k) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']
  rw [molecule_potential_eq, molecule_potential_eq R, molecularPotential,
    molecularPotential, mul_add]
  simp only [Finset.mul_sum, pos_scale, Pi.smul_apply, sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, mul_div_assoc', mul_div_mul_left _ _ hr.ne']

private lemma atomic_hom (N : ℕ) (Z : ℝ) (r : ℝ) (hr : 0 < r) (x : Space (N * 3)) :
    (molecule N (fun _ : Fin 1 => 0) (fun _ => Z)).potential x =
      r * (molecule N (fun _ : Fin 1 => 0) (fun _ => Z)).potential (r • x) := by
  simpa only [Pi.smul_def, smul_zero] using
    molecular_scale (fun _ : Fin 1 => 0) (fun _ => Z) r hr x

/-- **Atomic virial theorem** for any number of interacting electrons with
one nucleus of charge Z at the origin. Every eigenvector of the closed
Hamiltonian satisfies 2⟨T⟩ + ⟨V⟩ = 0 and ⟨T⟩ = -E‖ψ‖². -/
theorem atomic_virial (N : ℕ) (Z : ℝ) :
    let A := molecule N (fun _ : Fin 1 => 0) (fun _ => Z)
    ∀ (ψ : A.hamiltonianOperator.closure.domain) (E : ℝ),
      A.hamiltonianOperator.closure ψ = (E : ℂ) • (ψ : A.HS) →
      ∃ (ht : (ψ : A.HS) ∈ A.kineticSA.domain) (hv : (ψ : A.HS) ∈ A.potentialOperator.domain),
        2 * inner ℂ (ψ : A.HS) (A.kineticSA ⟨ψ,ht⟩) +
          inner ℂ (ψ : A.HS) (A.potentialOperator ⟨ψ,hv⟩) = 0 ∧
        (inner ℂ (ψ : A.HS) (A.kineticSA ⟨ψ,ht⟩)).re = -E * ‖(ψ : A.HS)‖^2 := by
  intro A ψ E he
  obtain ⟨ht,hv,h,hvrl⟩ := coulomb_virial A _ (molecule_potential ..) rfl (atomic_hom N Z) ψ he
  have vir := hvrl ψ he
  refine ⟨ht,hv,vir,?_⟩
  have sum := congrArg (inner ℂ (ψ : A.HS)) (h.symm.trans he)
  rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at sum
  have eq : inner ℂ (ψ : A.HS) (A.kineticSA ⟨ψ,ht⟩) = -(E : ℂ) * (‖(ψ : A.HS)‖:ℂ)^2 := by
    linear_combination vir - sum
  rw [eq,← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]

/-- Every atom with N = n+1 spinless electrons and Z > n has a normalized
antisymmetric ground state whose kinetic energy is -E and whose full
Coulomb potential energy is 2E. -/
theorem fermionic_atomic_virial (n : ℕ) (Z : ℝ) (hZ : (n : ℝ) < Z) :
    let R := fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 3))
    let z := fun _ : Fin 1 => Z
    let A := molecule (n+1) R z
    let E := fermionicEnergy R z (n+1)
    ∃ ψ : A.hamiltonianOperator.closure.domain,
      (ψ : A.HS) ∈ fermionicSector (n+1) ∧ ‖(ψ : A.HS)‖ = 1 ∧
      A.hamiltonianOperator.closure ψ = (E : ℂ) • (ψ : A.HS) ∧
      ∃ ht : (ψ : A.HS) ∈ A.kineticSA.domain,
        (inner ℂ (ψ : A.HS) (A.kineticSA ⟨ψ,ht⟩)).re = -E ∧
        (∫ x, A.potential x * ‖(ψ : A.HS) x‖^2) = 2*E := by
  intro R z A E
  obtain ⟨u,hn,he⟩ := fermionic_molecule_ground_state R z n (by simpa [z] using hZ)
  let ψ : A.hamiltonianOperator.closure.domain := ⟨u.val.val,u.property⟩
  have eq : A.hamiltonianOperator.closure ψ = (E : ℂ) • (ψ : A.HS) := congrArg Subtype.val he
  have unit : ‖(ψ : A.HS)‖ = 1 := hn
  obtain ⟨ht,hv,vir,kinetic⟩ := atomic_virial (n+1) Z ψ E eq
  change (inner ℂ (ψ : A.HS) (A.kineticSA ⟨ψ,ht⟩)).re = -E * ‖(ψ : A.HS)‖^2 at kinetic
  rw [unit,one_pow,mul_one] at kinetic
  refine ⟨ψ,u.val.property,unit,eq,ht,kinetic,?_⟩
  have h := congrArg Complex.re vir
  rw [two_mul,Complex.add_re,Complex.add_re,Complex.zero_re] at h
  have hp := molecularPotential_expectation R z (u := ψ.val) hv
  change (inner ℂ (ψ : A.HS) (A.potentialOperator ⟨ψ,hv⟩)).re = _ at hp
  linarith only [h,hp,kinetic]


/-! ### Moving centres in the finite dilation identity -/

open QM.Schrodinger.Kato

variable {N K : ℕ} (R W : Fin K → R3) (Z : Fin K → ℝ)

/-- Kinetic operator states belong to the molecular form domain. -/
lemma kineticSA_memH1 (x : (molecule N R Z).kineticSA.domain) :
    x.val ∈ SobolevSubmodule (N*3) 1 :=
  SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2)
    ((molecule N R Z).kineticSA_domain.le x.property)

private lemma mem_potential (x : (molecule N R Z).kineticSA.domain) :
    x.val ∈ (molecule N W Z).potentialOperator.domain :=
  mem_molecularPotential_domain W Z (kineticSA_memH1 R Z x)

/-- The potential at W restricted to the common kinetic domain at R. -/
noncomputable def potentialOnKinetic :
    (molecule N R Z).kineticSA.domain →ₗ[ℂ] SpaceDHilbertSpace (N * 3) :=
  (molecule N W Z).potentialOperator.toFun.comp
    (Submodule.inclusion fun x hx => mem_potential R W Z ⟨x, hx⟩)

theorem potentialOnKinetic_apply (x : (molecule N R Z).kineticSA.domain)
    (hx : x.val ∈ (molecule N W Z).potentialOperator.domain) :
    potentialOnKinetic R W Z x = (molecule N W Z).potentialOperator ⟨x.val, hx⟩ := rfl

theorem potentialOnKinetic_symm (x y : (molecule N R Z).kineticSA.domain) :
    inner ℂ (potentialOnKinetic R W Z x) y.val = inner ℂ x.val (potentialOnKinetic R W Z y) := by
  have dom := mem_potential (N := N) R W Z
  rw [potentialOnKinetic_apply _ _ _ x (dom x), potentialOnKinetic_apply _ _ _ y (dom y)]
  exact (molecule N W Z).potentialOperator_isSymmetric_sum _ (molecule_potential W Z N)
    ⟨_, dom x⟩ ⟨_, dom y⟩

private lemma finite_molecular (x y : (molecule N R Z).kineticSA.domain) {E : ℝ}
    (he : (molecule N R Z).kineticSA x + potentialOnKinetic R R Z x = (E : ℂ) • x.val)
    (n : ℕ) (hy : y.val = dil n x.val)
    (hk : (molecule N R Z).kineticSA y =
      (factor n : ℂ) ^ 2 • dil n ((molecule N R Z).kineticSA x)) :
    (inner ℂ x.val ((potentialOnKinetic (N := N) R ((factor n)⁻¹ • R) Z -
      potentialOnKinetic (N := N) R R Z) y)).re / (factor n - 1) =
      (factor n + 1) * (inner ℂ x.val (dil n ((molecule N R Z).kineticSA x))).re +
        (inner ℂ x.val (dil n (potentialOnKinetic R R Z x))).re := by
  let A := molecule N R Z
  let V := potentialOnKinetic R R Z (N := N)
  have hv : potentialOnKinetic (N := N) R ((factor n)⁻¹ • R) Z y =
      (factor n : ℂ) • dil n (V x) := by
    have dom (z : A.kineticSA.domain) (P : Fin K → R3) := mem_potential R P Z z
    have h := dom y ((factor n)⁻¹ • R)
    rw [hy] at h
    unfold V
    rw [potentialOnKinetic_apply _ _ _ y (dom y _), potentialOnKinetic_apply _ _ _ x (dom x _)]
    simp only [hy]
    exact dil_pot A _ n (molecular_scale R Z _ (factor_pos n)) (dom x R) h
  have ht := congrArg (fun z => inner ℂ z y.val) he
  rw [inner_add_left, LinearPMap.IsSelfAdjoint.isSymmetric A.kineticSA_isSelfAdjoint x y,
    potentialOnKinetic_symm, hk, inner_smul_left, Complex.conj_ofReal, hy, inner_smul_right] at ht
  have h := congrArg (inner ℂ x.val) (dil_eigen n he)
  rw [inner_add_right, inner_smul_right] at h
  have eq : inner ℂ x.val ((potentialOnKinetic (N := N) R ((factor n)⁻¹ • R) Z -
      potentialOnKinetic (N := N) R R Z) y) = ((factor n : ℂ) - 1) *
        (((factor n : ℂ) + 1) * inner ℂ x.val (dil n (A.kineticSA x)) +
         inner ℂ x.val (dil n (V x))) := by
    rw [LinearMap.sub_apply, hv, inner_sub_right, inner_smul_right]
    unfold A V
    linear_combination h - ht
  rw [eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr (factor_gt n).ne')]

/-- Finite dilation identity for a molecular eigenstate. Moving the centres to
`s⁻¹ • R` gives a mixed potential difference quotient. The dilated state
converges in the kinetic graph norm, with no derivative of the state required. -/
theorem molecular_dilation_limit (u : (molecule N R Z).hamiltonianOperator.closure.domain)
    {E : ℝ} (he : (molecule N R Z).hamiltonianOperator.closure u = (E : ℂ) • u.val) :
    ∃ ht : u.val ∈ (molecule N R Z).kineticSA.domain,
    ∃ (s : ℕ → ℝ) (v : ℕ → (molecule N R Z).kineticSA.domain),
      (∀ n, 1 < s n) ∧ Tendsto s atTop (𝓝 1) ∧
      Tendsto (fun n => (v n).val) atTop (𝓝 u.val) ∧
      Tendsto (fun n => (molecule N R Z).kineticSA (v n)) atTop
        (𝓝 ((molecule N R Z).kineticSA ⟨_, ht⟩)) ∧
      Tendsto (fun n => (inner ℂ u.val ((potentialOnKinetic (N := N) R ((s n)⁻¹ • R) Z -
          potentialOnKinetic (N := N) R R Z) (v n))).re / (s n - 1)) atTop
        (𝓝 (2 * (inner ℂ u.val ((molecule N R Z).kineticSA ⟨_, ht⟩)).re +
          (inner ℂ u.val (potentialOnKinetic R R Z ⟨_, ht⟩)).re)) := by
  let A := molecule N R Z
  obtain ⟨ht, hv, hh⟩ := split_closed A _ (molecule_potential R Z N) u
  let x : A.kineticSA.domain := ⟨_, ht⟩
  have h : A.kineticSA x + potentialOnKinetic R R Z x = (E : ℂ) • x.val := by
    rw [potentialOnKinetic_apply R R Z x hv]
    exact hh.symm.trans he
  choose hn hk using dil_kineticSA A (molecule_m ..) x
  let v (n : ℕ) : A.kineticSA.domain := ⟨_, hn n⟩
  refine ⟨ht, factor, v, factor_gt, factor_lim, dil_lim _, ?_, ?_⟩
  · have hl := (((Complex.continuous_ofReal.tendsto 1).comp factor_lim).pow 2).smul
      (dil_lim (A.kineticSA x))
    simp only [Complex.ofReal_one, one_pow, one_smul] at hl
    exact hl.congr (fun n => (hk n).symm)
  · have pair (w : A.HS) : Tendsto (fun n => (inner ℂ x.val (dil n w)).re) atTop
        (𝓝 (inner ℂ x.val w).re) :=
      (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner (dil_lim w))
    have hl := ((factor_lim.add_const 1).mul (pair (A.kineticSA x))).add
      (pair (potentialOnKinetic R R Z x))
    rw [one_add_one_eq_two] at hl
    exact hl.congr (fun n => (finite_molecular R Z x (v n) h n rfl (hk n)).symm)

end QM.Schrodinger.HVZ
