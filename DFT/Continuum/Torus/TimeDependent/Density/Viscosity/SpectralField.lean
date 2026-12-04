/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Viscosity.Potential
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.TimeControl

/-!
# The viscous field on an interacting spectral subspace

## Main results

* `viscosity_spectral_field` supplies the potential hypotheses for the global
  finite-dimensional projected ODE, including nonpositive viscosity.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology
variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

include he in
/-- The viscous inverse field is real, has H² values, is Lipschitz on each
bounded subset of the spectral subspace, and varies continuously in time. -/
theorem viscosity_spectral_field (ν : ℝ) (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (L : ℝ) :
    let X := (b.energyProjection E hf L).range
    let W := fun t (x : X) => nxUViscosity ν Vee ρ ρ' ρ'' T t x.val.val
    (∀ t (x : X), MemHs 2 (W t x)) ∧ (∀ t (x : X), IsReal (W t x)) ∧
    (∀ R : ℝ, ∃ K ≥ 0, ∀ t (x y : X), ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (W t x - W t y) ≤ K * ‖x - y‖ ^ 2) ∧
    (∀ R : ℝ, ∃ M ≥ 0, ∀ t (x : X), ‖x‖ ≤ R → normL2Sq (W t x) ≤ M) ∧
    (∀ (x : X) t₀, Tendsto (fun t => normL2Sq (W t x - W t₀ x)) (𝓝 t₀) (𝓝 0)) := by
  let X := (b.energyProjection E hf L).range
  let W := fun t (x : X) => nxUViscosity ν Vee ρ ρ' ρ'' T t x.val.val
  have hcl := nx_clamp_mem hdata.T_pos.le
  have hclamp (t : ℝ) (x : X) : W (nxClamp T t) x = W t x := by
    simp only [W, nxUViscosity, nx_clamp_of_mem (hcl t)]
  obtain ⟨C, hC, hctrl⟩ := spectral_current_control b E hf L he hD hVee
  have hc (x : X) := And.intro (hctrl x).1 (And.intro (hctrl x).2.1 (hctrl x).2.2.1)
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨_, _, hV⟩ := hdata.nx_V_spec (Vee := Vee) hD
  have hdataQ (x : X) := (hQ _ (hc x).2.1).1
  have hrQ (x : X) := paper_aux_isReal_qPsi hD hVee (hc x).2.1
  have hVx t (x : X) := hV (nxClamp T t) (hcl t) _ (hc x).2.1 (hdataQ x) (hrQ x)
  obtain ⟨_, _, hρ', _, _⟩ := hdata.mem_D
  have hm t (x : X) : MemHs 2 (W t x) :=
    (hVx t x).2.1.1.add (((hctrl x).2.2.2.1.neg.sub (hρ'.1 _ (hcl t))).smul ν)
  have hr t (x : X) : IsReal (W t x) := by
    have hm := (isReal_divCurrent x.val.val).neg.sub
      (InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real _ (hcl t)).1
    intro q
    simp only [W, nxUViscosity, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      map_add, map_mul, Complex.conj_ofReal, (hVx t x).1 q, hm q]
  obtain ⟨A, hA, hU⟩ := viscosity_field_lipschitz ν hD hVee hdata
  have hlip (R : ℝ) : ∃ K ≥ 0, ∀ t (x y : X), ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (W t x - W t y) ≤ K * ‖x - y‖ ^ 2 := by
    refine ⟨A * (2 * C) * (2 * C * R ^ 2), by positivity, fun t x y hx hy => ?_⟩
    have hu := hU _ (hcl t) _ _ (hc x).2.1 (hc y).2.1 (hc x).1 (hc y).1
    change normL2Sq (W (nxClamp T t) x - W (nxClamp T t) y) ≤ _ at hu
    rw [hclamp, hclamp] at hu
    have hd : normH11Sq (x.val.val - y.val.val : Wf N D) ≤ 2 * C * ‖x - y‖ ^ 2 := by
      have h := nx_H11_le_H12 (hc (x - y)).2.1
      change normH11Sq ((x - y : X).val.val) ≤ _
      linarith [(hc (x - y)).2.2, h.2]
    have hb (z : X) (hz : ‖z‖ ≤ R) : normH12Sq z.val.val ≤ C * R ^ 2 :=
      (hc z).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hC)
    have hsum : normH12Sq x.val.val + normH12Sq y.val.val ≤ 2 * C * R ^ 2 := by
      linarith [hb x hx, hb y hy]
    apply hu.trans
    calc
      _ ≤ A * (2 * C * ‖x - y‖ ^ 2) * (2 * C * R ^ 2) := by
        have := add_nonneg (du_normH12Sq_nonneg x.val.val) (du_normH12Sq_nonneg y.val.val)
        have := normH11Sq_nonneg' (x.val.val - y.val.val : Wf N D)
        gcongr
      _ = _ := by ring
  have htime (x : X) t₀ : Tendsto (fun t => normL2Sq (W t x - W t₀ x)) (𝓝 t₀) (𝓝 0) := by
    have hlim := viscosity_field_time ν hD hdata (hc x).2.1 (hdataQ x) (hrQ x) (hcl t₀)
    have hct : Tendsto (nxClamp T) (𝓝 t₀) (𝓝[Icc 0 T] (nxClamp T t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨(nx_continuous_clamp T).tendsto t₀, Eventually.of_forall hcl⟩
    have ht := hlim.comp hct
    change Tendsto (fun t => normL2Sq (W (nxClamp T t) x - W (nxClamp T t₀) x)) _ _ at ht
    simpa only [hclamp] using ht
  refine ⟨hm, hr, hlip, ?_, htime⟩
  intro R
  obtain ⟨B, hB⟩ := bdd_of_tendsto_weighted (ι := Mom D) (w := fun _ => 1)
    (f := fun t => W t 0) (T := T) (fun _ => zero_le_one)
    (fun t _ => by simpa only [one_mul, MemL2] using (hm t 0).memL2)
    (fun t _ => by simpa only [one_mul, normL2Sq] using (htime 0 t).mono_left nhdsWithin_le_nhds)
  obtain ⟨K, hK, hLip⟩ := hlip R
  refine ⟨2 * K * R ^ 2 + 2 * max B 0, by positivity, fun t x hx => ?_⟩
  have h0 : normL2Sq (W t 0) ≤ max B 0 := by
    rw [← hclamp t 0]
    simpa only [one_mul, normL2Sq] using (hB _ (hcl t)).trans (le_max_left B 0)
  have hRx : 0 ≤ R := (norm_nonneg x).trans hx
  have hdiff := hLip t x 0 hx (by simpa)
  rw [sub_zero] at hdiff
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hK)
  have htri := nx_normL2Sq_sub_le (a := W t x) (b := W t 0) (c := 0)
    ((hm t x).sub (hm t 0)).memL2 (by simpa only [sub_zero] using (hm t 0).memL2)
  simp only [sub_zero] at htri
  linarith

end DFT.Continuum.Torus.TimeDependent.Density
