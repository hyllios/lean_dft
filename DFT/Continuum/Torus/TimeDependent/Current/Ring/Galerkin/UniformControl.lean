/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.PrescribedData
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.Dissipation
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.TimeControl
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.EnergyDeriv

/-!
# Uniform control along the ring Galerkin equations

In the translating frame the projected Schrödinger equation has a scalar multiplier.
There are two real ordinary differential equations, for the uniform vector potential
and the displacement. Bounds for the mixed energy and the circulation are independent
of the displacement and of the cutoff eigenvalues.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib
open scoped lp

variable {N : ℕ} [NeZero N] {fermionic : Bool} {w : Fn 1} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)

local notation3 "X" => ↥(b.energyProjection E hf L).range

noncomputable def Inputs.scalar (u : Inputs) (w : Fn 1) (a : ℝ) (φ : Wf N 1) : Fn 1 :=
  penaltyBase u.n u.J u.Jt w a φ - divCurrent φ

noncomputable def Inputs.rate (u : Inputs) (w : Fn 1) (a : ℝ) (φ : Wf N 1) : ℝ :=
  uniformRate u.n u.J u.Jt w a φ

/-- Closed-interval Galerkin evolution for a given laboratory history. The phase of
the transformed state absorbs the spatially constant term Na². -/
structure IsCutoffFlow (w : Fn 1) (u : ℝ → Inputs) (φ : ℝ → X) (a d : ℝ → ℝ) (S : ℝ) : Prop where
  state : ∀ t ∈ Icc 0 S, HasDerivWithinAt φ
    (spectralLin b E hf L w (((u t).translate (d t)).scalar w (a t) (φ t).val.val) (φ t))
    (Icc 0 S) t
  circulation : ∀ t ∈ Icc 0 S, HasDerivWithinAt a
    (((u t).translate (d t)).rate w (a t) (φ t).val.val) (Icc 0 S) t
  shift : ∀ t ∈ Icc 0 S, HasDerivWithinAt d (-2 * a t) (Icc 0 S) t

/-- Coercivity of the same shifted Hamiltonian simultaneously controls the state
and its total momentum squared. -/
theorem mixed_energy_lower (hw : VeeAssumption w) :
    ∃ K ≥ 0, (∀ x : Wf N 1, MemHsN 1 x → 0 ≤ rgQf w K x) ∧ ∀ ψ : Wf N 1, MemH12 ψ →
      0 ≤ energyTwo w K ψ ∧ normH12Sq ψ ≤ 2 * energyTwo w K ψ := by
  obtain ⟨K, hK, form⟩ := rg_Qf_bounds (N := N) hw
  refine ⟨K, hK, fun x hx => (div_nonneg (ne_normHsSqN_nonneg 1 x) (by norm_num : (0:ℝ) ≤ 2)).trans
    (form K le_rfl x hx).1, fun ψ hψ => ?_⟩
  obtain ⟨h1, hP⟩ := (memH12_iff_memHsN_one ψ).mp hψ
  have hb := (form K le_rfl ψ h1).1
  have hp := (form K le_rfl _ hP).1
  rw [normH12Sq_eq hψ, energyTwo]
  constructor <;> linarith [ne_normHsSqN_nonneg 1 ψ, ne_normHsSqN_nonneg 1 (pSqAct ψ)]

variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)

include he in
/-- The moving-frame Galerkin state keeps its initial norm throughout its existence interval. -/
theorem IsCutoffFlow.norm_eq (hw : VeeAssumption w) {c B S : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    {u : ℝ → Inputs} {φ : ℝ → X} {a d : ℝ → ℝ} (flow : IsCutoffFlow b E hf L w u φ a d S)
    (hu : ∀ t ∈ Icc 0 S, (u t).Regular c B) : ∀ t ∈ Icc 0 S, ‖φ t‖ = ‖φ 0‖ := by
  classical
  let F (t : ℝ) (x : X) := if t ∈ Icc 0 S then
    spectralLin b E hf L w (((u t).translate (d t)).scalar w (a t) x.val.val) x else 0
  have sk t (x : X) : (inner ℂ x (F t x)).re = 0 := by
    by_cases ht : t ∈ Icc 0 S
    · simp only [F, ite_eq_left ht]
      have v := (hu t ht).translate (d t)
      obtain ⟨_, _, domain⟩ := spectral_current_control b E hf L he (by decide) hw
      obtain ⟨_, hm, _, hj, _⟩ := domain x
      obtain ⟨_, _, pot⟩ := feedback_energy_bound (N := N) hw hB hc
      have z := pot _ _ _ v.n_hs v.n_bound v.j_hs v.j_bound v.jt_hs v.jt_bound v.floor
        (a t) x.val.val hm
      have r := penaltyBase_real hw hc v.floor v.n_hs v.j_hs v.jt_hs v.n_real v.j_real
        v.jt_real (a t) hm
      exact spectralLin_skew b E hf L he hw (by decide) (z.2.1.sub hj)
        (r.sub (isReal_divCurrent _)) x
    · simp only [F, ite_eq_right ht, inner_zero_right, Complex.zero_re]
  have hd t (ht : t ∈ Icc 0 S) : HasDerivWithinAt φ (F t (φ t)) (Icc 0 S) t := by
    simpa only [F, ite_eq_left ht] using flow.state t ht
  intro t ht
  have e := norm_sq_const_of_norm_preserving sk hd t ht
  nlinarith [norm_nonneg (φ t), norm_nonneg (φ 0)]

include he in
/-- Every genuine finite-cutoff solution satisfies a differential inequality with a
constant fixed before choosing the cutoff. This includes the circulation's contribution
to the energy and the full H² current dissipation. -/
theorem cutoff_energy_rate (hw : VeeAssumption w) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ K ≥ 0, (∀ x : Wf N 1, MemHsN 1 x → 0 ≤ rgQf w K x) ∧ ∃ C ≥ 0, ∀ L : ℝ,
      let Z := ↥(b.energyProjection E hf L).range
      ∀ (u : ℝ → Inputs) (φ : ℝ → Z) (a d : ℝ → ℝ) (S : ℝ),
      (∀ t ∈ Icc 0 S, (u t).Regular c B) → IsCutoffFlow b E hf L w u φ a d S →
      let Y := fun t => 1 + energyTwo w K (φ t).val.val + a t ^ 2
      ∃ D : ℝ → ℝ, ∀ t ∈ Icc 0 S,
        HasDerivWithinAt Y (D t) (Icc 0 S) t ∧
        D t + normHsSq 2 (divCurrent (φ t).val.val) / 2 ≤ C * Y t ^ 2 ∧
        1 + normH12Sq (φ t).val.val + a t^2 ≤ 2 * Y t := by
  obtain ⟨K, hK, hform, lower⟩ := mixed_energy_lower (N := N) hw
  obtain ⟨C, hC, rates⟩ := coupled_rate_bound (N := N) hw K hB hc
  refine ⟨K, hK, hform, 4*C, by positivity, ?_⟩
  intro L Z u φ a d S hu flow Y
  obtain ⟨M, hM, band⟩ := spectral_symbol_cutoff b E hf L he hw
  obtain ⟨_, _, domain⟩ := spectral_current_control b E hf L he (by decide) hw
  let v t := (u t).translate (d t)
  let ψ (t : ℝ) : Wf N 1 := (φ t).val.val
  let D t := rgD w K M ((v t).scalar w (a t) (ψ t)) (ψ t) + 2 * a t * (v t).rate w (a t) (ψ t)
  refine ⟨D, ?_⟩
  intro t ht
  have vr := (hu t ht).translate (d t)
  obtain ⟨h2, hm, _, hj, _⟩ := domain (φ t)
  have hs : IsSymm fermionic (ψ t) := (φ t).val.prop
  have hbase := feedback_energy_bound (N := N) hw hB hc
  have hW := (hbase.choose_spec.2 _ _ _ vr.n_hs vr.n_bound vr.j_hs vr.j_bound
    vr.jt_hs vr.jt_bound vr.floor (a t) (ψ t) hm).2.1.sub hj
  have en := spectral_energy_deriv b E hf L he hw (by decide) K M (fun x => (band x).1)
    hW.memL2 (flow.state t ht)
  have circ := (flow.circulation t ht).pow 2
  have hlow := lower (ψ t) hm
  have gy : 1 + normH12Sq (ψ t) + a t ^ 2 ≤ 2 * Y t := by
    dsimp only [Y]
    linarith [hlow.2, sq_nonneg (a t)]
  refine ⟨?_, ?_, gy⟩
  · have hd := (en.const_add 1).add circ
    convert hd using 1
    simp [D, v, ψ, Inputs.scalar, Inputs.rate, mul_assoc]
  · have h := rates _ _ _ vr.n_hs vr.n_bound vr.j_hs vr.j_bound vr.jt_hs vr.jt_bound
      vr.n_real vr.j_real vr.jt_real vr.floor (a t) hm h2 hs hj hM (band (φ t)).2
    have hsq := pow_le_pow_left₀ (by linarith [normH12Sq_nonneg' hm, sq_nonneg (a t)] :
      0 ≤ 1 + normH12Sq (ψ t) + a t ^ 2) gy 2
    exact h.trans ((mul_le_mul_of_nonneg_left hsq hC).trans_eq (by ring))

include he in
/-- Before a common positive time, the mixed energy and the squared uniform vector
potential of every cutoff flow remain bounded by the same number. Both constants
are chosen before the spectral threshold and the interval of the trial solution. -/
theorem cutoff_common_bound (hw : VeeAssumption w) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (x₀ : exchangeSector N 1 fermionic) (h₀ : MemH12 x₀.val) (a₀ : ℝ) :
    ∃ τ > 0, ∃ Z ≥ 0, ∀ L : ℝ, 1/2 < ‖b.energyProjection E hf L x₀‖ →
      let Xs := ↥(b.energyProjection E hf L).range
      ∀ (u : ℝ → Inputs) (φ : ℝ → Xs) (a d : ℝ → ℝ) (S : ℝ),
      (∀ t ∈ Icc 0 S, (u t).Regular c B) → IsCutoffFlow b E hf L w u φ a d S →
      ⇑(φ 0).val.val = (‖b.energyProjection E hf L x₀‖⁻¹ : ℝ) •
        (⇑(b.energyProjection E hf L x₀).val : Wf N 1) → a 0 = a₀ →
      ∀ t ∈ Icc 0 (min S τ), 1 + normH12Sq (φ t).val.val + a t ^ 2 ≤ Z := by
  obtain ⟨K, _, form, C, hC, rates⟩ := cutoff_energy_rate b E hf he hw hc hB
  let Z₀ := 1 + 4 * energyTwo w K x₀.val + a₀ ^ 2
  refine ⟨riccatiTime C 0 Z₀, riccatiTime_pos hC le_rfl _, 4 * max Z₀ 1, by positivity, ?_⟩
  intro L hp Xs u φ a d S inputs flow init ha
  obtain ⟨D, hb⟩ := rates L u φ a d S inputs flow
  let Y (t : ℝ) := 1 + energyTwo w K (φ t).val.val + a t ^ 2
  have hinit : Y 0 ≤ Z₀ := by
    dsimp only [Y, Z₀]
    rw [init, ha]
    linarith [spectral_initial_energy_le b E hf L he hw K form x₀ h₀ hp]
  have cont : ContinuousOn Y (Icc 0 S) := fun t ht => (hb t ht).1.continuousWithinAt
  have bound := riccati_bound hC (le_refl 0) cont (E' := D)
    (fun t ht => (hb t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t ht => by
      have hr := (hb t (Ico_subset_Icc_self ht)).2.1
      change _ ≤ C * (Y t)^2 at hr
      linarith [nx_normHsSq_nonneg 2 (divCurrent (φ t).val.val)]) hinit
  intro t ht
  have htS : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have he := bound t htS (ht.2.trans (min_le_right _ _))
  exact ((hb t htS).2.2).trans (by change 2 * Y t ≤ _; linarith)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
