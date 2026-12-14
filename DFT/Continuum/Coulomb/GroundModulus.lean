/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.LipschitzForm
import QM.Schrodinger.HVZ.FermionicFormBound
import QM.Schrodinger.HVZ.FermionicCompact

/-!
# Taking the modulus of an unrestricted molecular ground state

## Main results

* `ground_modulus` preserves the ground eigenvalue of the interacting molecular
  Hamiltonian. This uses the unrestricted variational principle. Taking the
  modulus generally loses antisymmetry.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory SchwartzMap Filter Topology ForMathlib

noncomputable section
namespace DFT.Continuum.Coulomb

private lemma abs_lip : LipschitzWith 1 (fun z : ℂ => (‖z‖ : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simpa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    using abs_norm_sub_norm_le a b

variable {d : ℕ}

private def modulus (u : SpaceDHilbertSpace d) : SpaceDHilbertSpace d :=
  abs_lip.compLp (by simp) u

private lemma modulus_ae (u : SpaceDHilbertSpace d) :
    ∀ᵐ x ∂volume, modulus u x = (‖u x‖ : ℂ) :=
  abs_lip.coeFn_compLp (by simp) u

private lemma modulus_norm (u : SpaceDHilbertSpace d) : ‖modulus u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [modulus_ae u] with x hx
  simp [hx]

private lemma partial_bound (f : 𝓢(Space d, ℂ)) (x : Space d) (i : Fin d) :
    ‖fderiv ℝ (fun y => ‖f y‖) x (Space.basis i)‖ ≤ ‖dB i f x‖ := by
  by_cases hx : f x = 0
  · have hm : IsLocalMin (fun y => ‖f y‖) x :=
      Eventually.of_forall fun y => by simp [hx]
    rw [hm.fderiv_eq_zero]
    simp
  have hd : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) (f x) := differentiableAt_id.norm ℝ hx
  rw [show (fun y => ‖f y‖) = (fun z : ℂ => ‖z‖) ∘ f from rfl,
    fderiv_comp _ hd (f.differentiable x), ContinuousLinearMap.comp_apply, dB_apply]
  exact ((fderiv ℝ (fun z : ℂ => ‖z‖) (f x)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := f x)
        (f := fun z : ℂ => ‖z‖) lipschitzWith_one_norm)))

private lemma modulus_kinetic (f : 𝓢(Space d, ℂ)) (hc : HasCompactSupport ⇑f) :
    ∃ h : modulus (schwartzIncl volume f) ∈ SobolevSubmodule d 1,
      formKinetic h ≤ kinForm f := by
  have hl : LipschitzWith ((SchwartzMap.seminorm ℝ 0 1 f).toNNReal) ⇑f := by
    apply lipschitzWith_of_nnNorm_fderiv_le f.differentiable
    intro x
    exact_mod_cast (show ‖fderiv ℝ f x‖ ≤ (↑((SchwartzMap.seminorm ℝ 0 1 f).toNNReal) : ℝ) by
      rw [Real.coe_toNNReal _ (apply_nonneg _ _)]
      simpa only [norm_iteratedFDeriv_one] using f.norm_iteratedFDeriv_le_seminorm ℝ 1 x)
  have hl' := lipschitzWith_one_norm.comp hl
  let hf :=
    (hl'.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc.norm).ofReal (K := ℂ)
  have he : modulus (schwartzIncl volume f) = hf.toLp _ := by
    apply Lp.ext
    filter_upwards [modulus_ae (schwartzIncl volume f), schwartzIncl_coe_ae f,
      hf.coeFn_toLp] with x hx hy hz
    rw [hx, hy, hz]; rfl
  rw [he]
  have hu : hf.toLp _ ∈ SobolevSubmodule d 1 := hl'.memSobolev_one_of_hasCompactSupport hc.norm
  refine ⟨hu, mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)⟩
  let hd := (hl'.memLp_directional_fderiv hc.norm (Space.basis i)).ofReal (K := ℂ)
  have hw : IsFormDerivative (hf.toLp _) i (hd.toLp _) :=
    isFormDerivative_of_compact_lipschitz hl' hc.norm i
  have heq : formDerivative hu i = hd.toLp _ :=
    (exists_formDerivative hu i).choose_spec.unique hw
  rw [heq, norm_sq_eq_integral]
  apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
    (integrable_norm_sq_schwartz _)
  filter_upwards [hd.coeFn_toLp] with x hx
  rw [hx]
  simpa [Complex.norm_real, Real.norm_eq_abs] using!
    pow_le_pow_left₀ (norm_nonneg _) (partial_bound f x i) 2

variable {N K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)
local notation "Q" => molecule N R Z
local notation "H" => SpaceDHilbertSpace (N * 3)
local notation "e₀" => molEnergy N R Z

private def shifted (y : (Q).hamiltonianOperator.closure.domain) : H :=
  (Q).hamiltonianOperator.closure y - (e₀ : ℂ) • y.val

private lemma shift_re (x : (Q).hamiltonianOperator.closure.domain) :
    (inner ℂ x.val (shifted R Z x)).re =
      (inner ℂ x.val ((Q).hamiltonianOperator.closure x)).re - e₀ * ‖x.val‖ ^ 2 := by
  rw [shifted, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

private lemma shift_pos (x : (Q).hamiltonianOperator.closure.domain) :
    0 ≤ (inner ℂ x.val (shifted R Z x)).re := by
  rw [shift_re]
  exact sub_nonneg.mpr (formEnergy_mul_le (molecule_formValues_bddBelow R Z N) x)

private lemma tangent (x y : (Q).hamiltonianOperator.closure.domain) :
    2 * (inner ℂ x.val (shifted R Z y)).re - (inner ℂ y.val (shifted R Z y)).re ≤
      (inner ℂ x.val (shifted R Z x)).re := by
  have h := shift_pos R Z (x - y)
  have he : shifted R Z (x - y) = shifted R Z x - shifted R Z y := by
    simp only [shifted, LinearPMap.map_sub, Submodule.coe_sub, smul_sub]; abel
  have hs : inner ℂ (shifted R Z y) x.val = inner ℂ y.val (shifted R Z x) := by
    simp only [shifted, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_apply_symm (isSelfAdjoint_molecule R Z N), Complex.conj_ofReal]
  rw [he, Submodule.coe_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hs,
    ← inner_conj_symm (shifted R Z y) x.val] at h
  simp only [Complex.sub_re, Complex.conj_re] at h
  linarith

private lemma form_tangent (y : (Q).hamiltonianOperator.closure.domain)
    {u : H} (hu : u ∈ SobolevSubmodule (N * 3) 1) :
    2 * (inner ℂ u (shifted R Z y)).re - (inner ℂ y.val (shifted R Z y)).re +
      e₀ * ‖u‖ ^ 2 ≤ formKinetic hu + ∫ x, (Q).potential x * ‖u x‖ ^ 2 := by
  obtain ⟨g, b, hg, hx⟩ := exists_formSmooth_tendsto hu
  let f n := formSmooth (g n)
  have hd i : Tendsto (fun n => schwartzIncl volume (dB i (f n))) atTop
      (𝓝 (formDerivative hu i)) := by
    obtain ⟨v, hv, hl⟩ := smooth_derivatives hg hx i
    rwa [hv.unique (exists_formDerivative hu i).choose_spec] at hl
  have ht := (Complex.continuous_re.tendsto _).comp
    (hx.inner (tendsto_const_nhds (x := shifted R Z y)))
  apply le_of_tendsto_of_tendsto' (((ht.const_mul 2).sub_const _).add
    ((hx.norm.pow 2).const_mul _)) (tendsto_molecular_form R Z hu hx hd)
  intro n
  let a := (Q).schwartzDom _ (molecule_potential R Z N) (f n)
  let x : (Q).hamiltonianOperator.closure.domain :=
    ⟨a.val, (Q).hamiltonianOperator.le_closure.1 a.property⟩
  have h := tangent R Z x y
  rw [shift_re R Z x, ← (Q).hamiltonianOperator.le_closure.2 (x := a) (y := x) rfl] at h
  rw [← (Q).form_schwartz _ rfl (molecule_potential R Z N)]
  exact le_sub_iff_add_le.mp h

private lemma modulus_test (y : (Q).hamiltonianOperator.closure.domain)
    (f : 𝓢(Space (N * 3), ℂ)) :
    2 * (inner ℂ (modulus (schwartzIncl volume f)) (shifted R Z y)).re -
      (inner ℂ y.val (shifted R Z y)).re + e₀ * ‖schwartzIncl volume f‖ ^ 2 ≤
      (inner ℂ (schwartzIncl volume f)
        ((Q).hamiltonianOperator ((Q).schwartzDom _ (molecule_potential R Z N) f))).re := by
  let L : (H) → ℝ := fun x => 2 * (inner ℂ (modulus x) (shifted R Z y)).re -
    (inner ℂ y.val (shifted R Z y)).re + e₀ * ‖x‖ ^ 2
  have hc : Continuous L := by
    have hm : Continuous (modulus (d := N * 3)) := abs_lip.continuous_compLp (by simp)
    unfold L
    fun_prop
  have closed := isClosed_le (hc.comp (schwartzIncl volume).continuous)
    (Complex.continuous_re.comp ((schwartzIncl volume).continuous.inner
      (continuous_hamiltonian_schwartz R Z N)))
  refine (closure_minimal (s := {g : 𝓢(Space (N * 3), ℂ) | HasCompactSupport ⇑g})
    ?_ closed) (SchwartzMap.dense_hasCompactSupport f)
  intro g hgc
  obtain ⟨hu, hk⟩ := modulus_kinetic g hgc
  have h := form_tangent R Z y hu
  rw [modulus_norm] at h
  have he : (∫ x, (Q).potential x * ‖modulus (schwartzIncl volume g) x‖ ^ 2) =
      potForm (Q).potential g := by
    apply integral_congr_ae
    filter_upwards [modulus_ae (schwartzIncl volume g), schwartzIncl_coe_ae g] with x hx hy
    simp [hx, hy]
  rw [he] at h
  have hh := h.trans (add_le_add_left hk _)
  rw [← (Q).form_schwartz _ rfl (molecule_potential R Z N)] at hh
  exact hh


-- Pass to an arbitrary ground state in the graph norm. Only L² convergence
-- is needed for the moduli, since the kinetic terms stay on the original states.
private lemma modulus_tangent (p y : (Q).hamiltonianOperator.closure.domain)
    (hp : (Q).hamiltonianOperator.closure p = (e₀ : ℂ) • p.val) :
    2 * (inner ℂ (modulus p.val) (shifted R Z y)).re ≤
      (inner ℂ y.val (shifted R Z y)).re := by
  obtain ⟨u, h₁, h₂⟩ := (LinearPMap.mem_graph_closure_iff (essSA_molecule R Z N).isClosable).mp
    ((LinearPMap.mem_graph_iff _).mpr ⟨p, rfl, rfl⟩ :
      (p.val, (Q).hamiltonianOperator.closure p) ∈ (Q).hamiltonianOperator.closure.graph)
  have hc : Continuous (modulus (d := N * 3)) := abs_lip.continuous_compLp (by simp)
  have hm := (hc.tendsto _).comp h₁
  have ht := (Complex.continuous_re.tendsto _).comp
    (hm.inner (tendsto_const_nhds (x := shifted R Z y)))
  have he : (inner ℂ p.val ((Q).hamiltonianOperator.closure p)).re = e₀ * ‖p.val‖ ^ 2 := by
    rw [hp, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  apply sub_nonpos.mp
  apply le_of_add_le_add_right (a := e₀ * ‖p.val‖ ^ 2)
  rw [zero_add]
  apply le_trans _ he.le
  apply le_of_tendsto_of_tendsto' (((ht.const_mul 2).sub_const _).add
    ((h₁.norm.pow 2).const_mul _)) ((Complex.continuous_re.tendsto _).comp (h₁.inner h₂))
  intro n
  have hd : (u n).val ∈ (Q).kineticOperator.domain := (u n).2.1
  rw [kineticOperator_domain] at hd
  obtain ⟨f, hf⟩ := hd
  have hu : (Q).schwartzDom _ (molecule_potential R Z N) f = u n := Subtype.ext hf
  have heq : schwartzIncl volume f = (u n).val := hf
  have h := modulus_test R Z y f
  rw [hu, heq] at h
  exact h

/-- The pointwise modulus of any unrestricted molecular ground eigenfunction is
again an eigenfunction at the same energy, including the electron repulsion. -/
theorem ground_modulus (p : (Q).hamiltonianOperator.closure.domain)
    (hp : (Q).hamiltonianOperator.closure p = (e₀ : ℂ) • p.val) :
    ∃ q : (Q).hamiltonianOperator.closure.domain,
      (∀ᵐ x ∂volume, q.val x = (‖p.val x‖ : ℂ)) ∧ ‖q.val‖ = ‖p.val‖ ∧
      (Q).hamiltonianOperator.closure q = (e₀ : ℂ) • q.val := by
  -- With B = H - E₀, solve (1+B)q = |p|. The tangent inequality at q
  -- forces both the energy excess and the squared residual to vanish.
  obtain ⟨q, hq⟩ := exists_sub_smul_eq (isSelfAdjoint_molecule R Z N)
    (formEnergy_mul_le (molecule_formValues_bddBelow R Z N))
    (sub_lt_self e₀ zero_lt_one) (modulus p.val)
  have hdecomp : modulus p.val = q.val + shifted R Z q := by
    rw [← hq, shifted, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have ht := modulus_tangent R Z p q hp
  rw [hdecomp, inner_add_left, Complex.add_re, re_inner_self] at ht
  have hz : shifted R Z q = 0 := by
    apply norm_eq_zero.mp
    nlinarith [shift_pos R Z q]
  rw [hz, add_zero] at hdecomp
  exact ⟨q, hdecomp ▸ modulus_ae p.val, hdecomp ▸ modulus_norm p.val, sub_eq_zero.mp hz⟩

end DFT.Continuum.Coulomb
