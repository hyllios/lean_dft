/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Trunc
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyLip
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.VPsiCont
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Unique
import ForMathlib.Analysis.Calculus.Deriv.IntervalBound
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# The nonlinear potential `V_Φ(t)` as a function of `(t, Φ)` (for Lemma 3.9)

The regularized equation of Lemma 3.6 of arXiv:2611.22942 needs `V_Φ(t)` for every state `Φ`,
not only along a given curve. We define `nxV Vee ρ ρ'' t Φ` as a real solution of (2.4),
`2 K_{ρ(t)} V = -∂ₜ²ρ(t) - Δ²ρ(t) + Q_Φ`, mean zero and in `H²` (chosen when it exists, `0`
otherwise), and `nxU T t Φ = V_Φ(t) - ∇·j_Φ - ∂ₜρ(t)` with the time clamped to `[0,T]`.

## Main results

* `nx_isReal_qPsi`: `Q_Φ` is real for finitely supported `Φ`.
* `DensityData.nx_rho''_zero`: `∂ₜ²ρ̂(t, 0) = 0` (conservation of the particle number).
* `DensityData.nx_V_spec`: for `Φ ∈ H¹₂` with `Q_Φ` real, `nxV` is real, solves (2.4) and
  `‖V_Φ(t)‖²_{H²} ≤ C (1 + ‖Q_Φ‖²₂)`, uniformly in `t ∈ [0,T]`.
* `DensityData.nx_V_lip`: Lemma 3.5 (3.3) at `s = 0` for `nxV` (from `ne_vpsi_lip`).
* `DensityData.nx_V_cont`: for fixed `Φ`, `t ↦ V_Φ(t)` is in `C⁰([0,T]; H²)`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

section NeZero

variable [NeZero N]

/-! ## Reality of `Q_Φ` -/

/-- The kinetic part of `Q` satisfies `A(-k) = conj A(k)`. -/
theorem nx_qKin_neg (Ψ : Wf N D) (m : Mom D) :
    ∑' pv, ((kDot (-m) (pv 0) * kDot (-m) (pv 0 + -m) : ℝ) : ℂ)
        * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + -m)))
      = conj (∑' pv, ((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)))) := by
  rw [Complex.conj_tsum, ← (shiftFirst (N := N) m).tsum_eq]
  refine tsum_congr fun pv => ?_
  have h1 : (shiftFirst (N := N) m pv) 0 = pv 0 + m := by simp [shiftFirst]
  have h2 : Function.update (shiftFirst (N := N) m pv) 0 (pv 0 + m + -m) = pv := by
    funext j; by_cases hj : j = 0 <;> simp [shiftFirst, hj]
  rw [h1, h2, show pv 0 + m + -m = pv 0 by abel]
  simp only [nx_kDot_neg_left, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  simp only [shiftFirst, Equiv.coe_fn_mk]
  push_cast
  ring

/-- The interaction part of `Q` satisfies `B(-k) = conj B(k)` for finitely supported `Ψ`. -/
theorem nx_qVee_neg {Vee : Fn D} (hVee : VeeAssumption Vee) (h01 : (1 : Fin N) ≠ 0)
    {S : Finset (Fin N → Mom D)} {Ψ : Wf N D} (hΨ : NxSupp S Ψ) (m : Mom D) :
    ∑' pv, ∑' q, Vee q * (kDot (-m) q : ℂ) * (conj (Ψ pv)
        * Ψ (Function.update (Function.update pv 0 (pv 0 + -m - q)) 1 (pv 1 + q)))
      = conj (∑' pv, ∑' q, Vee q * (kDot m q : ℂ) * (conj (Ψ pv)
        * Ψ (Function.update (Function.update pv 0 (pv 0 + m - q)) 1 (pv 1 + q)))) := by
  set r : Mom D → (Fin N → Mom D) → Mom D → (Fin N → Mom D) := fun k pv q =>
    Function.update (Function.update pv 0 (pv 0 + k - q)) 1 (pv 1 + q) with hr
  set g : Mom D → (Fin N → Mom D) × Mom D → ℂ := fun k x =>
    Vee x.2 * (kDot k x.2 : ℂ) * (conj (Ψ x.1) * Ψ (r k x.1 x.2)) with hg
  have hr1 : ∀ k pv q, r k pv q 1 = pv 1 + q := fun k pv q => by simp [hr]
  have hr0 : ∀ k pv q, r k pv q 0 = pv 0 + k - q := fun k pv q => by
    simp [hr, Function.update_of_ne (Ne.symm h01)]
  -- finite support of the double series
  set Q : Finset (Mom D) := (S ×ˢ S).image fun x => x.2 1 - x.1 1 with hQ
  have hsupp : ∀ k x, x ∉ S ×ˢ Q → g k x = 0 := by
    intro k x hx
    by_cases h1 : x.1 ∈ S
    · by_cases h2 : r k x.1 x.2 ∈ S
      · exfalso; apply hx
        refine Finset.mem_product.2 ⟨h1, Finset.mem_image.2 ⟨(x.1, r k x.1 x.2),
          Finset.mem_product.2 ⟨h1, h2⟩, ?_⟩⟩
        simp only [hr1]; abel
      · simp [hg, hΨ _ h2]
    · simp [hg, hΨ _ h1]
  have hsum : ∀ k, Summable (g k) := fun k => summable_of_ne_finset_zero (hsupp k)
  have hprod : ∀ k, ∑' pv, ∑' q, g k (pv, q) = ∑' x, g k x := fun k =>
    ((hsum k).tsum_prod).symm
  -- the involution `(p⃗, q) ↦ (r_m(p⃗, q), -q)`
  let e : (Fin N → Mom D) × Mom D ≃ (Fin N → Mom D) × Mom D :=
    { toFun := fun x => (r m x.1 x.2, -x.2)
      invFun := fun x => (r (-m) x.1 x.2, -x.2)
      left_inv := fun x => by
        ext j : 2
        · by_cases hj1 : j = 1
          · subst hj1; simp [hr1]
          · by_cases hj0 : j = 0
            · subst hj0; simp only [hr0]; abel
            · simp [hr, Function.update_of_ne hj1, Function.update_of_ne hj0]
        · simp
      right_inv := fun x => by
        ext j : 2
        · by_cases hj1 : j = 1
          · subst hj1; simp [hr1]
          · by_cases hj0 : j = 0
            · subst hj0; simp only [hr0]; abel
            · simp [hr, Function.update_of_ne hj1, Function.update_of_ne hj0]
        · simp }
  have hre : ∀ x : (Fin N → Mom D) × Mom D, r (-m) (r m x.1 x.2) (-x.2) = x.1 :=
    fun x => congrArg Prod.fst (e.left_inv x)
  change ∑' pv, ∑' q, g (-m) (pv, q) = conj (∑' pv, ∑' q, g m (pv, q))
  rw [hprod, hprod, Complex.conj_tsum, ← e.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [hg, e, Equiv.coe_fn_mk, hre, hVee.even, nx_kDot_neg_left, ne_kDot_neg, neg_neg,
    map_mul, Complex.conj_ofReal, Complex.conj_conj, hVee.real]
  ring

/-- **`Q_Φ` is real** for finitely supported `Φ`. -/
theorem nx_isReal_qPsi {Vee : Fn D} (hVee : VeeAssumption Vee) {S : Finset (Fin N → Mom D)}
    {Ψ : Wf N D} (hΨ : NxSupp S Ψ) : IsReal (qPsi Vee Ψ) := by
  intro m
  by_cases h01 : (1 : Fin N) = 0
  · have hN : (N : ℂ) - 1 = 0 := by rw [qb_eq_one_of_one_eq_zero h01]; simp
    simp only [qPsi, hN, mul_zero, zero_mul, sub_zero, map_mul, map_neg, map_ofNat,
      map_natCast]
    rw [nx_qKin_neg]
  · simp only [qPsi, map_sub, map_mul, map_neg, map_ofNat, map_natCast, map_sub, map_one]
    rw [nx_qKin_neg, nx_qVee_neg hVee h01 hΨ]

end NeZero

/-! ## Conservation of the particle number -/

variable {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

section Data

variable [NeZero N]

theorem DensityData.nx_rho'_zero (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ t ∈ Icc 0 T, ρ' t 0 = 0 := by
  obtain ⟨h4, hd1, -, -, -⟩ := hdata.mem_D
  exact nx_deriv_const_zero hdata.T_pos hdata.normalization
    (hasDerivWithinAt_coeff hd1 (fun u hu => memHs_mono (by norm_num) (h4.1 u hu)) 0)

theorem DensityData.nx_rho''_zero (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ t ∈ Icc 0 T, ρ'' t 0 = 0 := by
  obtain ⟨-, -, hc2, hd2, -⟩ := hdata.mem_D
  exact nx_deriv_const_zero hdata.T_pos hdata.nx_rho'_zero
    (hasDerivWithinAt_coeff hd2 (fun u hu => memHs_mono (by norm_num) (hc2.1 u hu)) 0)

end Data

/-! ## The potential `V_Φ(t)` -/

section NeZero

variable [NeZero N]

open Classical in
/-- `V_Φ(t)`: a real, mean-zero `H²` solution of (2.4) (chosen; `0` if there is none). -/
noncomputable def nxV (Vee : Fn D) (ρ ρ'' : ℝ → Fn D) (t : ℝ) (Φ : Wf N D) : Fn D :=
  if h : ∃ V, IsReal V ∧ IsVPsi Vee ρ ρ'' t Φ V then h.choose else 0

/-- `U_Φ(t) = V_Φ(t) - ∇·j_Φ - ∂ₜρ(t)`, with `t` clamped to `[0,T]`. -/
noncomputable def nxU (Vee : Fn D) (ρ ρ' ρ'' : ℝ → Fn D) (T t : ℝ) (Φ : Wf N D) : Fn D :=
  nxV Vee ρ ρ'' (nxClamp T t) Φ - divCurrent Φ - ρ' (nxClamp T t)

theorem nx_V_eq {t : ℝ} {Φ : Wf N D} (h : ∃ V, IsReal V ∧ IsVPsi Vee ρ ρ'' t Φ V) :
    IsReal (nxV Vee ρ ρ'' t Φ) ∧ IsVPsi Vee ρ ρ'' t Φ (nxV Vee ρ ρ'' t Φ) := by
  rw [nxV, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- `‖Q_Φ‖²₂ ≤ C ‖Φ‖⁴_{H¹₂}`. -/
theorem nx_qPsi_bound (hD : D ≤ 3) (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ Φ : Wf N D, MemH12 Φ →
      MemL2 (qPsi Vee Φ) ∧ normL2Sq (qPsi Vee Φ) ≤ C * normH12Sq Φ ^ 2 := by
  obtain ⟨C, hC, hL⟩ := qPsi_lipschitz (N := N) hD hVee
  refine ⟨C, hC, fun Φ hΦ => ?_⟩
  have h0 : MemH12 (0 : Wf N D) := summable_zero.congr fun p => by simp
  obtain ⟨hm, -, hle⟩ := hL Φ 0 hΦ h0
  have hQ0 : qPsi Vee (0 : Wf N D) = 0 := by funext m; simp [qPsi]
  have hn0 : normH12Sq (0 : Wf N D) = 0 := by simp [normH12Sq]
  rw [hQ0, sub_zero, sub_zero, hn0, add_zero] at hle
  exact ⟨hm, hle.trans_eq (by ring)⟩

/-- **`V_Φ(t)` exists and is bounded**: for `t ∈ [0,T]` and `Φ ∈ H¹₂` with `Q_Φ` real, `nxV` is a
real solution of (2.4), and `‖V_Φ(t)‖²_{H²} ≤ C (1 + ‖Q_Φ‖²₂)` with `C` uniform in `t`. -/
theorem DensityData.nx_V_spec (hD : D ≤ 3) (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ Φ : Wf N D, MemH12 Φ → MemL2 (qPsi Vee Φ) →
      IsReal (qPsi Vee Φ) →
      IsReal (nxV Vee ρ ρ'' t Φ) ∧ IsVPsi Vee ρ ρ'' t Φ (nxV Vee ρ ρ'' t Φ) ∧
        normHsSq 2 (nxV Vee ρ ρ'' t Φ) ≤ C * (1 + normL2Sq (qPsi Vee Φ)) := by
  obtain ⟨Ci, hCi, hinv⟩ := hdata.invert_K_exists hD
  obtain ⟨h4, -, -, -, h0''⟩ := hdata.mem_D
  obtain ⟨B4, hB4⟩ := h4.bdd
  obtain ⟨B0, hB0⟩ := h0''.bdd
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hdata.T_pos.le⟩
  have hB40 : 0 ≤ B4 := (tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)).trans (hB4 0 h0T).2
  have hB00 : 0 ≤ B0 := (tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)).trans (hB0 0 h0T).2
  refine ⟨Ci * (B0 + B4 + 1), by positivity, fun t ht Φ hΦ hQ hQr => ?_⟩
  set F : Fn D := fun m => (-ρ'' t m - bilap (ρ t) m + qPsi Vee Φ m) / 2 with hF
  have hρ'' : MemL2 (ρ'' t) := (hB0 t ht).1.memL2
  obtain ⟨hbl, hblb⟩ := vc_bilap_bound (hB4 t ht).1
  have hFL : MemL2 F := by
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun m => nx_norm_F_sq_le _ _ _) ((hρ''.add hbl).add hQ)
  have hF0 : F 0 = 0 := by
    simp [hF, hdata.nx_rho''_zero t ht, bilap, kSq, qPsi, kDot]
  have hFr : IsReal F := by
    have h1 := (InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real t ht).2
    have h2 := nx_isReal_bilap (hdata.real t ht)
    intro m
    simp only [hF, h1 m, h2 m, hQr m, map_div₀, map_add, map_sub, map_neg, map_ofNat]
  obtain ⟨V, hV2, hV0, hVK, hVb, hVr⟩ := hinv t ht F hFL hF0
  have hVpsi : IsVPsi Vee ρ ρ'' t Φ V := ⟨hV2, hV0, fun m => by
    rw [hVK]; simp only [hF]; ring⟩
  have hex : ∃ V, IsReal V ∧ IsVPsi Vee ρ ρ'' t Φ V := ⟨V, hVr hFr, hVpsi⟩
  obtain ⟨hr, hv⟩ := nx_V_eq hex
  have heq : nxV Vee ρ ρ'' t Φ = V := by
    refine hdata.invert_K_unique hD t ht _ _ hv.1 hV2 hv.2.1 hV0 ?_
    funext m
    have e1 := hv.2.2 m
    have e2 := hVpsi.2.2 m
    linear_combination (e1 - e2) / 2
  refine ⟨hr, hv, ?_⟩
  rw [heq]
  refine hVb.trans ((mul_le_mul_of_nonneg_left (b := normL2Sq F)
    (c := (B0 + B4 + 1) * (1 + normL2Sq (qPsi Vee Φ))) ?_ hCi).trans ?_)
  · have hle : ∀ m, ‖F m‖ ^ 2 ≤ ‖ρ'' t m‖ ^ 2 + ‖bilap (ρ t) m‖ ^ 2 + ‖qPsi Vee Φ m‖ ^ 2 :=
      fun m => nx_norm_F_sq_le _ _ _
    have h1 : normL2Sq F ≤ normL2Sq (ρ'' t) + normL2Sq (bilap (ρ t)) + normL2Sq (qPsi Vee Φ) := by
      refine (Summable.tsum_le_tsum hle hFL ((hρ''.add hbl).add hQ)).trans_eq ?_
      rw [(hρ''.add hbl).tsum_add hQ, hρ''.tsum_add hbl]; rfl
    have h2 : normL2Sq (ρ'' t) ≤ B0 := by
      have := (qb_memHs_zero hρ'').2
      have hb := (hB0 t ht).2
      have h0 : 0 ≤ normL2Sq (ρ'' t) := tsum_nonneg fun _ => sq_nonneg _
      linarith
    have h3 : normL2Sq (bilap (ρ t)) ≤ B4 := hblb.trans (hB4 t ht).2
    have hQ0 : 0 ≤ normL2Sq (qPsi Vee Φ) := tsum_nonneg fun _ => sq_nonneg _
    nlinarith
  · exact le_of_eq (by ring)

/-- **Lemma 3.5 (3.3) at `s = 0` for `nxV`**. -/
theorem DensityData.nx_V_lip (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ a b : Wf N D, MemH12 a → MemH12 b → MemL2 (qPsi Vee a) →
      MemL2 (qPsi Vee b) → IsReal (qPsi Vee a) → IsReal (qPsi Vee b) →
      normL2Sq (nxV Vee ρ ρ'' t a - nxV Vee ρ ρ'' t b)
        ≤ C * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
  obtain ⟨C, hC, hL⟩ := hdata.ne_vpsi_lip hD hVee
  obtain ⟨_, -, hS⟩ := hdata.nx_V_spec (Vee := Vee) hD
  refine ⟨C, hC, fun t ht a b ha hb hQa hQb hra hrb => ?_⟩
  exact hL t ht a b _ _ ha hb (hS t ht a ha hQa hra).2.1 (hS t ht b hb hQb hrb).2.1

/-- **Continuity in time of `V_Φ(t)`** for fixed `Φ`. -/
theorem DensityData.nx_V_cont (hD : D ≤ 3) (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {Φ : Wf N D} (hΦ : MemH12 Φ) (hQ : MemL2 (qPsi Vee Φ)) (hQr : IsReal (qPsi Vee Φ)) :
    ContHs 2 (fun t => nxV Vee ρ ρ'' t Φ) T := by
  obtain ⟨_, -, hS⟩ := hdata.nx_V_spec (Vee := Vee) hD
  refine hdata.contHs_two_of_contHs_qPsi hD ⟨hdata.T_pos, le_rfl⟩ (Ψ := fun _ => Φ) ?_
    fun t ht => (hS t ht Φ hΦ hQ hQr).2.1
  refine ⟨fun _ _ => (qb_memHs_zero hQ).1, fun t _ => ?_⟩
  simp only [sub_self]
  have : normHsSq 0 (0 : Fn D) = 0 := by simp [normHsSq]
  rw [this]
  exact tendsto_const_nhds

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
