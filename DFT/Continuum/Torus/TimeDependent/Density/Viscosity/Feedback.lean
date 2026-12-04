/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# Positive viscosity in the feedback equation

## Main results

* `viscosity_solution_iff` identifies the solutions of the positive-viscosity
  nonlinear equation in the paper's class for every viscosity.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D}
  {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- Feedback field with the paper's arbitrary strictly positive viscosity. -/
noncomputable def nlsPotViscosity (ν : ℝ) (V ρ' : ℝ → Fn D) (Ψ : ℝ → Wf N D) :
    ℝ → Fn D := fun t => V t + ν • (-divCurrent (Ψ t) - ρ' t)

private theorem scaled_density {ν : ℝ} (hν : 0 ≤ ν) (x : Wf N D) :
    density ((√ν : ℂ) • x) = ν • density x := by
  let z := (√ν : ℂ)
  have hzz : conj z * z = (ν : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hν]
  funext m
  simp only [density, rhoBil, Pi.smul_apply, smul_eq_mul, map_mul, Complex.real_smul]
  have he (p : Fin N → Mom D) :
      conj z * conj (x p) * (z * x (Function.update p 0 (p 0 + m))) =
      (ν : ℂ) * (conj (x p) * x (Function.update p 0 (p 0 + m))) := by rw [← hzz]; ring
  change _ * (∑' p, conj z * conj (x p) * (z * _)) = _
  simp only [he, tsum_mul_left]
  ring

omit [NeZero N] in
private theorem scaled_mem {x : Wf N D} (hx : MemH12 x) (z : ℂ) : MemH12 (z • x) := by
  exact (hx.mul_left (‖z‖ ^ 2)).congr fun p => by simp [Pi.smul_apply]; ring

private theorem scaled_action {ν : ℝ} (hν : 0 ≤ ν) (x : Wf N D) (g : Fn D) (m : Mom D) :
    kAct (density ((√ν : ℂ) • x)) g m = kAct (density x) (ν • g) m := by
  rw [scaled_density hν]
  apply tsum_congr
  intro q
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

private theorem viscous_unique (hD : D ≤ 3) {ν : ℝ} (hν : 0 < ν)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ T'' ∈ Ioc 0 T, ∀ (Ψ : ℝ → Wf N D) (V : ℝ → Fn D),
    InClass Ψ T'' → BddHs 2 V T'' →
    (∀ m, ∀ t ∈ Icc 0 T'',
      HasDerivWithinAt (fun u => density (Ψ u) m - ρ u m) (-divCurrent (Ψ t) m - ρ' t m)
        (Icc 0 T'') t) →
    (∀ m, ∀ t ∈ Icc 0 T'',
      HasDerivWithinAt (fun u => -divCurrent (Ψ u) m - ρ' u m)
        (-bilap (density (Ψ t) - ρ t) m - 2 * kAct (density (Ψ t) - ρ t) (V t) m
          - 2 * kAct (density (Ψ t)) (ν • (-divCurrent (Ψ t) - ρ' t)) m)
        (Icc 0 T'') t) →
    density (Ψ 0) = ρ 0 → -divCurrent (Ψ 0) = ρ' 0 →
    ∀ t ∈ Icc 0 T'', density (Ψ t) = ρ t := by
  intro T'' hT'' Ψ V hcl hVb hd1 hd2 h0 h0'
  obtain ⟨-, ⟨B, hB⟩, -⟩ := hcl
  obtain ⟨BV, hBV⟩ := hVb
  obtain ⟨CK, hCK0, hCK⟩ := du_kAct_bound_H2 (D := D) hD
  obtain ⟨Bh, Bg, A, hbd⟩ := hdata.du_uniform_bounds hD hT'' hB
  have hBV'0 : 0 ≤ max BV 0 := le_max_right _ _
  let χ t := (√ν : ℂ) • Ψ t
  have hd t q : ‖density (χ t) q‖ = ν * ‖density (Ψ t) q‖ := by
    rw [scaled_density hν.le, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hν.le]
  have ha t (ht : t ∈ Icc 0 T'') : Summable (fun q => ‖density (χ t) q‖) ∧
      ∑' q, ‖density (χ t) q‖ ≤ ν * A := by
    simp only [hd, tsum_mul_left]
    exact ⟨(hbd t ht).2.2.1.mul_left ν, mul_le_mul_of_nonneg_left (hbd t ht).2.2.2 hν.le⟩
  have hstep : ∀ t ∈ Icc 0 T'', _ := fun t ht =>
    du_energy_step hD hCK0 hCK (scaled_mem (hB t ht).1 (√ν : ℂ)) (hbd t ht).1.1 (hbd t ht).2.1.1
      (hBV t ht).1 (ha t ht).1 (ha t ht).2 (hbd t ht).1.2 (hbd t ht).2.1.2 hBV'0
      ((hBV t ht).2.trans (le_max_left _ _))
  have hderI : ∀ m, ∀ t ∈ Icc 0 T'', HasDerivWithinAt
      (fun u => (1 + kSq m ^ 2) * ‖(density (Ψ u) - ρ u) m‖ ^ 2
        + ‖(-divCurrent (Ψ u) - ρ' u) m‖ ^ 2)
      (du_rate (χ t) (density (Ψ t) - ρ t) (-divCurrent (Ψ t) - ρ' t) (V t) m)
      (Icc 0 T'') t := by
    intro m t ht
    have hder := ((hd1 m t ht).norm_sq.const_mul (1 + kSq m ^ 2)).add (hd2 m t ht).norm_sq
    refine hder.congr_deriv ?_
    rw [Complex.inner, Complex.inner, du_rate, scaled_action hν.le]
    exact du_mode_identity (kSq m ^ 2) _ _ _ _
  have hIoo : ∀ t ∈ Ioo 0 T'', t ∈ Icc 0 T'' := fun t ht => Ioo_subset_Icc_self ht
  have hE := du_tsum_eq_zero_of_deriv
    (e := fun m u => (1 + kSq m ^ 2) * ‖(density (Ψ u) - ρ u) m‖ ^ 2
        + ‖(-divCurrent (Ψ u) - ρ' u) m‖ ^ 2)
    (φ := fun m t => du_rate (χ t) (density (Ψ t) - ρ t) (-divCurrent (Ψ t) - ρ' t) (V t) m)
    (fun m t ht => (hderI m t ht).continuousWithinAt)
    (fun m t ht => (hderI m t (hIoo t ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun m => by simp only [h0, h0', sub_self, Pi.zero_apply, norm_zero]; ring)
    (fun m t _ => by positivity)
    (fun t ht => (hstep t (hIoo t ht)).1) (fun t ht => (hstep t (hIoo t ht)).2.1)
    (fun t ht => (hstep t (hIoo t ht)).2.2)
  intro t ht
  funext m
  have hes : Summable fun m => (1 + kSq m ^ 2) * ‖(density (Ψ t) - ρ t) m‖ ^ 2
      + ‖(-divCurrent (Ψ t) - ρ' t) m‖ ^ 2 :=
    Summable.add (hbd t ht).1.1 (hbd t ht).2.1.1.summable_sq
  have hle : (1 + kSq m ^ 2) * ‖(density (Ψ t) - ρ t) m‖ ^ 2
      + ‖(-divCurrent (Ψ t) - ρ' t) m‖ ^ 2 ≤ 0 :=
    (hes.le_tsum m fun j _ => by positivity).trans_eq (hE t ht)
  have hw : 0 < 1 + kSq m ^ 2 := by positivity
  have hb := sq_nonneg ‖(-divCurrent (Ψ t) - ρ' t) m‖
  have ha := sq_nonneg ‖(density (Ψ t) - ρ t) m‖
  have hz : (1 + kSq m ^ 2) * ‖(density (Ψ t) - ρ t) m‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (mul_nonneg hw.le ha)
  have hz2 : ‖(density (Ψ t) - ρ t) m‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hw.ne'
  have hz3 : (density (Ψ t) - ρ t) m = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz2)
  rw [Pi.sub_apply, sub_eq_zero] at hz3
  exact hz3

/-- At positive viscosity, zero initial mismatch solves the damped equation
uniquely. Thus the feedback field on a solution equals the inverse field. -/
theorem viscosity_solution_iff (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {τ : ℝ} (hτ : τ ∈ Ioc 0 T)
    {ν : ℝ} (hν : 0 < ν) {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : InClass Ψ τ)
    (hV : ∀ t ∈ Icc 0 τ, IsVPsi Vee ρ ρ'' t (Ψ t) (V t)) :
    IsSolution Vee (nlsPotViscosity ν V ρ' Ψ) Ψ₀ τ Ψ ↔ IsNLS Vee ρ ρ' ρ'' Ψ₀ τ Ψ V := by
  let W := nlsPotViscosity ν V ρ' Ψ
  obtain ⟨B, hB⟩ := hΨ.2.1
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  obtain ⟨K, hK, hVB⟩ := paper_aux_V_bound hD hVee hdata
  have hb : BddHs 2 V τ := by
    refine ⟨K * (1 + B) ^ 2, fun t ht => ⟨(hV t ht).1, (hVB _ (hsub ht) _ (hB t ht).1 _
      (hV t ht)).trans (mul_le_mul_of_nonneg_left ?_ hK)⟩⟩
    exact pow_le_pow_left₀ (by linarith [du_normH12Sq_nonneg (Ψ t)]) (by linarith [(hB t ht).2]) 2
  obtain ⟨CQ, hCQ, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨CV, hCV, hspec⟩ := hdata.nx_V_spec (Vee := Vee) hD
  have hw (t : ℝ) (ht : t ∈ Icc 0 τ) : IsReal (W t) ∧ MemHs 0 (W t) := by
    have e := hspec t (hsub ht) _ (hB t ht).1 (hQ _ (hB t ht).1).1
      (paper_aux_isReal_qPsi hD hVee (hB t ht).1)
    have hVr : IsReal (V t) := by
      rw [paper_aux_isVPsi_unique hD hdata (hsub ht) (hV t ht) e.2.1]
      exact e.1
    have hgr := (isReal_divCurrent (Ψ t)).neg.sub
      (InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real t (hsub ht)).1
    refine ⟨fun q => ?_, (memHs_mono (Nat.zero_le _) (hV t ht).1).add
      (((divCurrent_memHs_zero hD (hB t ht).1).neg.sub
        (memHs_mono (Nat.zero_le _) (hdata.mem_D.2.2.1.1 t (hsub ht)))).smul ν)⟩
    simp only [W, nlsPotViscosity, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      map_add, map_mul, Complex.conj_ofReal, hVr q, hgr q]
  constructor
  · intro hsol
    have hW : ∀ t ∈ Icc 0 τ, IsReal (nlsPotViscosity ν V ρ' Ψ t) ∧
        MemHs 0 (nlsPotViscosity ν V ρ' Ψ t) := hw
    have hacc (m : Mom D) (t : ℝ) (ht : t ∈ Icc 0 τ) :
        HasDerivWithinAt (fun u => -divCurrent (Ψ u) m - ρ' u m)
          (-bilap (density (Ψ t) - ρ t) m - 2 * kAct (density (Ψ t) - ρ t) (V t) m
            - 2 * kAct (density (Ψ t)) (ν • (-divCurrent (Ψ t) - ρ' t)) m) (Icc 0 τ) t := by
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hτ.2⟩
      have hfb := (force_balance_eq hD hVee hdata.symm hW hsol m t ht).sub
        (hdata.hasDerivWithinAt_ρ' hτ m t ht)
      convert hfb using 1
      have hρΨ : MemHs 1 (density (Ψ t)) :=
        memHs_mono (by norm_num) (density_memHs_two hD (hB t ht).1)
      have hρt : MemHs 1 (ρ t) := memHs_mono (by norm_num) (hdata.mem_D.1.1 t htT)
      have hVt : MemHs 0 (V t) := memHs_mono (Nat.zero_le _) (hV t ht).1
      have hh' : MemHs 0 (-divCurrent (Ψ t) - ρ' t) :=
        (divCurrent_memHs_zero hD (hB t ht).1).neg.sub
          (memHs_mono (Nat.zero_le _) (hdata.mem_D.2.2.1.1 t htT))
      have hK1 := congrFun (kAct_add_right hρΨ hVt (hh'.smul ν)) m
      have hK2 := congrFun (kAct_sub_left hρΨ hρt hVt) m
      have hvpsi := (hV t ht).2.2 m
      rw [nlsPotViscosity, hK1]
      simp only [Pi.add_apply, Pi.sub_apply] at hK2 ⊢
      rw [← hK2]
      simp only [bilap, Pi.sub_apply] at hvpsi ⊢
      linear_combination hvpsi
    have hd := viscous_unique hD hν hdata τ hτ Ψ V hΨ hb
      (fun m t ht => (continuity_equation hD hVee hW hsol m t ht).sub
        (hdata.hasDerivWithinAt_ρ hτ m t ht)) hacc
      (hsol.2.1 ▸ hdata.init_density.symm) (hsol.2.1 ▸ hdata.init_current.symm)
    have hg := divCurrent_eq_of_density hD hVee hdata hτ hW hsol hd
    apply paper_aux_isNLS hD hVee hdata hτ hΨ hV
    apply hsol.congr
    intro t ht
    simp only [nlsPotViscosity, nlsPot, ← hg t ht, sub_self, smul_zero, add_zero]
    abel
  · intro hn
    have hd := density_eq_of_isNLS hD hVee hdata hτ hn
    have hg := divCurrent_eq_of_density hD hVee hdata hτ (nlsPot_real_memHs hD hdata hτ hn)
      hn.2.2.2 hd
    apply hn.2.2.2.congr
    intro t ht
    simp only [nlsPotViscosity, nlsPot, ← hg t ht, sub_self, smul_zero, add_zero]
    abel

end DFT.Continuum.Torus.TimeDependent.Density
