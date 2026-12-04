/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Rate
import ForMathlib.Analysis.ODE.EnergyBounds
import ForMathlib.Analysis.ODE.NormPreserving
import ForMathlib.Analysis.SpecialFunctions.Inequalities

/-!
# Uniform bounds for the regularized solutions (Lemma 3.7)

For the regularized solutions `Ψ_n = ext ψ_n` of `Galerkin.lean` (cutoff set `S_n`,
regularization radius `M_n`) we prove the bounds of Lemma 3.7 of arXiv:2611.22942, uniformly in
`n`, on a common interval `[0, T']`, `0 < T' ≤ T`:

* `DensityData.nx_gal`: the regularized solution, the potential along it,
  `W_n(t) = U_{Ψ_n(t)}(t)`, well-posedness of the *linear* truncated equation with potential
  `W_n`, (anti)symmetry of `Ψ_n(t)` and `‖Ψ_n(t)‖₂ ≤ 1`;
* `DensityData.nx_uniform`: with `E_n = E^{M_n}(Ψ_n)` and `G_n = ‖P_n(H₀+K)Ψ_n‖²`, the sum
  `Z_n = E_n + G_n` satisfies `Z_n' ≤ -‖∇·j‖²_{H²}/2 + C (1 + Z_n)²` (`nx_rates`, `nx_G_rate`),
  hence the Riccati comparison (`riccati_bound`) bounds `Z_n` on `[0, T']`, `T'` independent
  of `n`. Consequences: `‖Ψ_n‖_{H²}`, `‖Ψ_n‖_{H¹₂}`, `‖W_n‖₂` bounded, `‖W_n‖_{H²} ≤ B + 2‖∇·j‖`,
  the dissipation `E_n' + ‖∇·j_{Ψ_n}‖²_{H²}/2 ≤ B`, and the `L²`-Lipschitz bound
  `‖Ψ_n(t) - Ψ_n(s)‖²₂ ≤ B |t - s|²`.

The paper bounds `H₀`-energies with the spectral cutoff `Π_L`; here the cutoff is the momentum
cutoff `P_n`, and the energy `G_n` is the `H²` energy compressed by `P_n` (see
`H2.lean`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Elementary bounds -/

/-- The cutoff does not increase weighted norms. -/
theorem nx_weighted_proj_le (S : Finset (Fin N → Mom D)) {w : (Fin N → Mom D) → ℝ}
    (hw : ∀ p, 0 ≤ w p) {Ψ : Wf N D} (hΨ : Summable fun p => w p * ‖Ψ p‖ ^ 2) :
    ∑' p, w p * ‖nxProj S Ψ p‖ ^ 2 ≤ ∑' p, w p * ‖Ψ p‖ ^ 2 := by
  refine Summable.tsum_le_tsum (fun p => ?_) ((nx_supp_proj S Ψ).summable w) hΨ
  by_cases hp : p ∈ S
  · simp [nxProj, hp]
  · simp only [nxProj, hp, ite_false, norm_zero]
    have := hw p; nlinarith [sq_nonneg ‖Ψ p‖]

/-- `‖a + b + c‖²₂ ≤ 3 (‖a‖²₂ + ‖b‖²₂ + ‖c‖²₂)`. -/
theorem nx_normL2SqN_three_add {a b c : Wf N D} (ha : MemL2N a) (hb : MemL2N b)
    (hc : MemL2N c) :
    MemL2N (a + b + c) ∧
      normL2SqN (a + b + c) ≤ 3 * (normL2SqN a + normL2SqN b + normL2SqN c) := by
  have e : a + b + c = a - (-b) - (-c) := by abel
  have hn : ∀ f : Wf N D, normL2SqN (-f) = normL2SqN f := fun f => by simp [normL2SqN]
  have hm : ∀ f : Wf N D, MemL2N f → MemL2N (-f) := fun f hf => by
    simpa [MemL2N] using hf
  rw [e]
  have := nx_normL2SqN_three ha (hm b hb) (hm c hc)
  rwa [hn, hn] at this

/-- `‖-i Y‖²₂ = ‖Y‖²₂`. -/
theorem nx_normL2SqN_negI (Y : Wf N D) : normL2SqN (-I • Y) = normL2SqN Y := by
  simp [normL2SqN]

variable [NeZero N]

/-- `‖∑ⱼ W(x_j)Φ‖²₂ ≤ C ‖W‖²₂ ‖Φ‖²_{H²}` (`D ≤ 3`). -/
theorem nx_potAct_L2 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (Φ : Wf N D), MemL2 W → MemHsN 2 Φ →
      MemL2N (potAct W Φ) ∧ normL2SqN (potAct W Φ) ≤ C * normL2Sq W * normHsSqN 2 Φ := by
  obtain ⟨C, hC, hb⟩ := ne_Mj_bound (N := N) hD
  refine ⟨N * (N * C), by positivity, fun W Φ hW hΦ => ?_⟩
  have hj : ∀ j : Fin N, MemL2N (neMj j W Φ) := fun j => (hb j W Φ hW hΦ).2.1
  have hle : ∀ p, ‖potAct W Φ p‖ ^ 2 ≤ N * ∑ j, ‖neMj j W Φ p‖ ^ 2 := by
    intro p
    rw [ne_potAct_eq_sum, Finset.sum_apply]
    have h1 := norm_sum_le (Finset.univ : Finset (Fin N)) fun j => neMj j W Φ p
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun j => ‖neMj j W Φ p‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    have h0 : 0 ≤ ‖∑ j, neMj j W Φ p‖ := norm_nonneg _
    calc ‖∑ j, neMj j W Φ p‖ ^ 2 ≤ (∑ j, ‖neMj j W Φ p‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ N * ∑ j, ‖neMj j W Φ p‖ ^ 2 := h2
  have hs : Summable fun p => (N : ℝ) * ∑ j, ‖neMj j W Φ p‖ ^ 2 :=
    (summable_sum fun j _ => hj j).mul_left _
  have hm : MemL2N (potAct W Φ) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs
  refine ⟨hm, (Summable.tsum_le_tsum hle hm hs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => hj j]
  have : ∑ j : Fin N, ∑' p, ‖neMj j W Φ p‖ ^ 2 ≤ ∑ _j : Fin N, C * normL2Sq W * normHsSqN 2 Φ :=
    Finset.sum_le_sum fun j _ => (hb j W Φ hW hΦ).2.2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hN : (0 : ℝ) ≤ N := by positivity
  calc (N : ℝ) * ∑ j : Fin N, ∑' p, ‖neMj j W Φ p‖ ^ 2
      ≤ N * (N * (C * normL2Sq W * normHsSqN 2 Φ)) := mul_le_mul_of_nonneg_left this hN
    _ = N * (N * C) * normL2Sq W * normHsSqN 2 Φ := by ring

/-- `‖P(H₀+K)Φ‖²₂ ≤ C ‖Φ‖²_{H²}` for finitely supported `Φ`, uniformly in `S`. -/
theorem nx_G_le_H2 {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (Φ : Wf N D), NxSupp S Φ →
      normL2SqN (nxProj S (hamK Vee K Φ)) ≤ C * normHsSqN 2 Φ := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨3 * (1 + K ^ 2 + 2 * Cv), by positivity, fun S Φ h => ?_⟩
  rw [nx_proj_hamK K h]
  obtain ⟨hvm, hvle⟩ := hv Φ (h.memHsN 1)
  have h3 := (nx_normL2SqN_three_add h.kin.memL2N (h.smul (K : ℂ)).memL2N
    (nx_supp_proj S (veeAct Vee Φ)).memL2N).2
  rw [nx_normL2SqN_smul_real] at h3
  have hk := nx_H2_eq h
  have hpv := nx_normL2SqN_proj_le S hvm
  have h12 := (ne_memHsN_one (h.memHsN 2)).2
  have hl0 := ne_normL2SqN_nonneg Φ
  have hk0 := ne_normL2SqN_nonneg (kinAct Φ)
  have hK : K ^ 2 * normL2SqN Φ ≤ K ^ 2 * normHsSqN 2 Φ :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
  have hc : Cv * normHsSqN 1 Φ ≤ Cv * (2 * normHsSqN 2 Φ) := mul_le_mul_of_nonneg_left h12 hCv
  have e : 3 * (1 + K ^ 2 + 2 * Cv) * normHsSqN 2 Φ
      = 3 * (normHsSqN 2 Φ + K ^ 2 * normHsSqN 2 Φ + Cv * (2 * normHsSqN 2 Φ)) := by ring
  linarith

/-! ## The regularized solution and the potential along it -/

variable {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- The potential along a curve `ψ` in `ℂ^S`: `W(t) = U_{ext ψ(t)}(t)` (time clamped to
`[0,T]`). -/
noncomputable def nxWc (Vee : Fn D) (ρ ρ' ρ'' : ℝ → Fn D) (T : ℝ) (S : Finset (Fin N → Mom D))
    (ψ : ℝ → NxE S) (t : ℝ) : Fn D :=
  nxU Vee ρ ρ' ρ'' T t (nxExt S (ψ (nxClamp T t)))

theorem nx_Wc_eq {S : Finset (Fin N → Mom D)} {ψ : ℝ → NxE S} {t : ℝ} (ht : t ∈ Icc 0 T) :
    nxWc Vee ρ ρ' ρ'' T S ψ t = nxU Vee ρ ρ' ρ'' T t (nxExt S (ψ t)) := by
  rw [nxWc, nx_clamp_of_mem ht]

/-- **The regularized solution** with its basic properties: the equation with the potential
`W(t) = nxWc … ψ t`, the regularity of `W`, the well-posedness of the linear truncated equation
with potential `W`, (anti)symmetry and `‖ψ(t)‖ ≤ 1`. -/
theorem DensityData.nx_gal (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {S : Finset (Fin N → Mom D)}
    (hS : NxPermInv S) :
    ∃ ψ : ℝ → NxE S, ψ 0 = nxRes S Ψ₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) (ψ t))
        (Icc 0 T) t) ∧
      (∀ t, MemHs 2 (nxWc Vee ρ ρ' ρ'' T S ψ t) ∧ IsReal (nxWc Vee ρ ρ' ρ'' T S ψ t)) ∧
      (∀ x₀ : NxE S, ∃ φ : ℝ → NxE S, φ 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) (φ t))
          (Icc 0 T) t) ∧
        ∀ φ' : ℝ → NxE S, φ' 0 = x₀ →
          (∀ t ∈ Icc 0 T, HasDerivWithinAt φ' (nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) (φ' t))
            (Icc 0 T) t) → ∀ t ∈ Icc 0 T, φ' t = φ t) ∧
      ∀ t ∈ Icc 0 T, IsSymm fermionic (nxExt S (ψ t)) ∧ ‖ψ t‖ ^ 2 ≤ 1 := by
  have hT0 := hdata.T_pos.le
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdata.nx_G_props hD hVee S
  obtain ⟨ψ, hψ0, hψ⟩ := hdata.nx_galerkin hD hVee S
  obtain ⟨hc, R, hR⟩ := nx_bdd_of_deriv hψ
  obtain ⟨g1, g2, g3⟩ := nx_curve_props h1 h3 h4 h5 hT0 hc hR
  have hcl := nx_clamp_mem hT0
  have hWm : ∀ t, MemHs 2 (nxWc Vee ρ ρ' ρ'' T S ψ t) := fun t => h1 t _
  have hWr : ∀ t, IsReal (nxWc Vee ρ ρ' ρ'' T S ψ t) := fun t => h2 t _
  have hψW : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ
      (nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) (ψ t)) (Icc 0 T) t := fun t ht => by
    rw [nx_Wc_eq ht]; exact hψ t ht
  have hlin : ∀ x₀ : NxE S, ∃ φ : ℝ → NxE S, φ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) (φ t))
        (Icc 0 T) t) ∧
      ∀ φ' : ℝ → NxE S, φ' 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ' (nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) (φ' t))
          (Icc 0 T) t) → ∀ t ∈ Icc 0 T, φ' t = φ t := fun x₀ =>
    nx_ode_exists hD hVee (G := fun t _ => nxWc Vee ρ ρ' ρ'' T S ψ t) (fun t _ => hWm t)
      (fun t _ => hWr t) g1 g2 g3 hT0 x₀
  refine ⟨ψ, hψ0, hψW, fun t => ⟨hWm t, hWr t⟩, hlin, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨φ, -, hφ, huφ⟩ := hlin (ψ 0)
    refine nx_isSymm_of_unique hS hVee hψW (fun φ' h0' hd' u hu => ?_) ?_ t ht
    · rw [huφ φ' h0' hd' u hu, huφ ψ rfl hψW u hu]
    · rw [hψ0, nxExt_res]; exact nx_isSymm_proj hS hdata.symm
  · have hn := ForMathlib.norm_sq_const_of_norm_preserving
      (F := fun t x => nxLin Vee S (nxWc Vee ρ ρ' ρ'' T S ψ t) x)
      (fun t x => nx_re_inner_lin hD hVee (hWr t) (hWm t) x) hψW t ht
    rw [hn, hψ0, ← hdata.normalized]
    exact nx_norm_res_le hdata.mem_H2.memL2N

/-! ## The uniform bounds -/

/-- `‖ψ'‖² ≤ ‖H_W Φ‖²₂ ≤ 3 (‖Φ‖²_{H²} + C_p ‖W‖²₂ ‖Φ‖²_{H²} + C_v ‖Φ‖²_{H¹})` for the
truncated generator. -/
theorem nx_lin_norm_le (hD : D ≤ 3) (hVee : VeeAssumption Vee) :
    ∃ Cp ≥ 0, ∃ Cv ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (W : Fn D) (x : NxE S), MemL2 W →
      ‖nxLin Vee S W x‖ ^ 2 ≤ 3 * (normHsSqN 2 (nxExt S x)
        + Cp * normL2Sq W * normHsSqN 2 (nxExt S x) + Cv * normHsSqN 1 (nxExt S x)) := by
  obtain ⟨Cp, hCp, hpot⟩ := nx_potAct_L2 (N := N) hD
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  refine ⟨Cp, hCp, Cv, hCv, fun S W x hW => ?_⟩
  have h := nx_supp_ext x
  set Φ := nxExt S x
  obtain ⟨hpm, hple⟩ := hpot W Φ hW (h.memHsN 2)
  obtain ⟨hvm, hvle⟩ := hv Φ (h.memHsN 1)
  obtain ⟨hHm, hHle⟩ := nx_normL2SqN_three_add h.kin.memL2N hpm hvm
  have hk : normL2SqN (kinAct Φ) ≤ normHsSqN 2 Φ := by
    rw [nx_H2_eq h]; linarith [ne_normL2SqN_nonneg Φ]
  have hHm' : MemL2N (-I • hamAct Vee W Φ) := by
    have : MemL2N (hamAct Vee W Φ) := hHm
    simpa [MemL2N, norm_mul] using this
  have h1 : ‖nxLin Vee S W x‖ ^ 2 ≤ normL2SqN (hamAct Vee W Φ) := by
    have := nx_norm_res_le (S := S) hHm'
    rwa [nx_normL2SqN_negI] at this
  refine h1.trans (hHle.trans ?_)
  linarith

/-- **Lemma 3.7 for the regularized solutions**: uniform bounds on a common interval `[0,T']`
(see the module docstring). Here `S = S_n`, `M = M_n`, `W(t) = nxWc … ψ t`. -/
theorem DensityData.nx_uniform (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ K ≥ 0, ∃ T' ∈ Ioc 0 T, ∃ B ≥ 0, ∀ n : ℕ, ∃ ψ : ℝ → NxE (nxS (N := N) (D := D) n),
      ψ 0 = nxRes _ Ψ₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ
        (nxLin Vee (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) (ψ t)) (Icc 0 T) t) ∧
      (∀ t, MemHs 2 (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) ∧
        IsReal (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t)) ∧
      (∀ x₀ : NxE (nxS (N := N) (D := D) n), ∃ φ : ℝ → NxE (nxS n), φ 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ
          (nxLin Vee (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) (φ t)) (Icc 0 T) t) ∧
        ∀ φ' : ℝ → NxE (nxS n), φ' 0 = x₀ →
          (∀ t ∈ Icc 0 T, HasDerivWithinAt φ'
            (nxLin Vee (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) (φ' t)) (Icc 0 T) t) →
          ∀ t ∈ Icc 0 T, φ' t = φ t) ∧
      (∀ t ∈ Icc 0 T, IsSymm fermionic (nxExt _ (ψ t)) ∧ ‖ψ t‖ ^ 2 ≤ 1) ∧
      (∀ t ∈ Icc 0 T', normHsSqN 2 (nxExt _ (ψ t)) ≤ B ∧ normH12Sq (nxExt _ (ψ t)) ≤ B ∧
        0 ≤ rgEM Vee K (nxM N n) (nxExt _ (ψ t)) ∧ rgEM Vee K (nxM N n) (nxExt _ (ψ t)) ≤ B ∧
        normL2Sq (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) ≤ B ∧
        √(normHsSq 2 (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t))
          ≤ B + 2 * √(normHsSq 2 (divCurrent (nxExt _ (ψ t))))) ∧
      (∃ E' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt
          (fun u => rgEM Vee K (nxM N n) (nxExt _ (ψ u))) (E' t) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T', E' t + normHsSq 2 (divCurrent (nxExt _ (ψ t))) / 2 ≤ B) ∧
      ∀ s ∈ Icc 0 T', ∀ t ∈ Icc 0 T',
        normL2SqN (nxExt _ (ψ t) - nxExt _ (ψ s)) ≤ B * |t - s| ^ 2 := by
  have hT0 := hdata.T_pos.le
  obtain ⟨K₀, hK₀, hQf⟩ := rg_Qf_bounds (N := N) hVee
  have hK : ∀ Φ : Wf N D, MemHsN 1 Φ → normHsSqN 1 Φ / 2 ≤ rgQf Vee K₀ Φ :=
    fun Φ hΦ => (hQf K₀ le_rfl Φ hΦ).1
  obtain ⟨Cr, hCr, hrate⟩ := hdata.nx_rates hD hVee hK₀ hK
  obtain ⟨CG, hCG, hGr⟩ := nx_G_rate (N := N) hD hVee K₀
  obtain ⟨CGH, hCGH, hGH⟩ := nx_G_le_H2 (N := N) hVee K₀
  obtain ⟨Cp, hCp, Cv, hCv, hlinb⟩ := nx_lin_norm_le (N := N) hD hVee
  set c0 : ℝ := Cr + 4 * CG + 2 * CG * Cr with hc0
  obtain ⟨Cd, hCd, hdis⟩ := ForMathlib.energy_square_dissipation (c := c0) (by positivity)
  set z₀ : ℝ := (2 + K₀ + K₀) * normH12Sq Ψ₀ + CGH * normHsSqN 2 Ψ₀ with hz₀
  set τ := ForMathlib.riccatiTime (2 * Cd) (2 * Cd) z₀ with hτd
  have hτ : 0 < τ := ForMathlib.riccatiTime_pos (by positivity) (by positivity) z₀
  set B0 : ℝ := 2 * max z₀ 1 with hB0d
  have hB0 : 0 ≤ B0 := by have := le_max_right z₀ 1; positivity
  set R0 : ℝ := 1 + B0 with hR0d
  have hR0 : 0 ≤ R0 := by positivity
  set L : ℝ := 3 * (Cr * R0 + Cp * (Cr * R0 ^ 2) * (Cr * R0) + Cv * (2 * (Cr * R0))) with hLd
  have hL0 : 0 ≤ L := by positivity
  set B : ℝ := Cr * R0 + Cr * R0 ^ 2 + B0 + Cd * R0 ^ 2 + L with hBd
  have hCrR0 : 0 ≤ Cr * R0 := by positivity
  have hCrR02 : 0 ≤ Cr * R0 ^ 2 := by positivity
  have hCdR02 : 0 ≤ Cd * R0 ^ 2 := by positivity
  set T' := min T τ with hT'd
  have hT'T : T' ≤ T := min_le_left _ _
  have hT'τ : T' ≤ τ := min_le_right _ _
  refine ⟨K₀, hK₀, T', ⟨lt_min hdata.T_pos hτ, hT'T⟩, B, by positivity, fun n => ?_⟩
  obtain ⟨ψ, hψ0, hψ, hW, hlin, hsn⟩ :=
    hdata.nx_gal hD hVee (nx_permInv_nxS (N := N) (D := D) n)
  refine ⟨ψ, hψ0, hψ, hW, hlin, hsn, ?_⟩
  set M := nxM N n with hM
  have hsub' : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'T
  have hEd := nx_E_deriv hVee hD (nxS n) K₀ M (fun t => (hW t).1) hψ
  have hGd := nx_G_deriv hD hVee K₀ (nx_permInv_nxS n) (fun t => (hW t).1) (fun t => (hW t).2)
    hψ (fun t ht => (hsn t ht).1)
  set Ef : ℝ → ℝ := fun u => rgEM Vee K₀ M (nxExt (nxS n) (ψ u)) with hEf
  set Gf : ℝ → ℝ := fun u => ‖nxHK hVee (nxS n) K₀ (ψ u)‖ ^ 2 with hGf
  set E' : ℝ → ℝ := fun t => rgD Vee K₀ M (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) (nxExt (nxS n) (ψ t))
    - nxErr Vee (nxS n) M (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) (nxExt (nxS n) (ψ t)) with hE'd
  set G' : ℝ → ℝ := fun t => 2 * (nxGR Vee (nxS n) K₀ (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t)
    (nxExt (nxS n) (ψ t))).im with hG'd
  -- the fixed-time estimates
  have hfix : ∀ t ∈ Icc 0 T,
      0 ≤ Ef t ∧ 0 ≤ Gf t ∧
      normHsSqN 2 (nxExt (nxS n) (ψ t)) ≤ Cr * (1 + Ef t + Gf t) ∧
      normH12Sq (nxExt (nxS n) (ψ t)) ≤ Cr * (1 + Ef t + Gf t) ∧
      normL2Sq (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) ≤ Cr * (1 + Ef t + Gf t) ^ 2 ∧
      √(normHsSq 2 (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t))
        ≤ Cr * (1 + Ef t + Gf t) + 2 * √(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t)))) ∧
      E' t ≤ -normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t)))
        + c0 * (1 + Ef t + Gf t) * √(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t))))
        + c0 * (1 + Ef t + Gf t) ^ 2 ∧
      E' t + G' t ≤ -normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t)))
        + c0 * (1 + Ef t + Gf t) * √(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t))))
        + c0 * (1 + Ef t + Gf t) ^ 2 := by
    intro t ht
    have hs := nx_supp_ext (ψ t)
    have hl : normL2SqN (nxExt (nxS n) (ψ t)) ≤ 1 := by rw [← nx_norm_sq]; exact (hsn t ht).2
    have hg : Gf t = normL2SqN (nxProj (nxS n) (hamK Vee K₀ (nxExt (nxS n) (ψ t)))) :=
      nx_norm_sq_res _
    have hRe : nxR Vee K₀ n (nxExt (nxS n) (ψ t)) = 1 + Ef t + Gf t := by rw [hg]; rfl
    obtain ⟨hE0, hH2, hH12, hWL2, hWs, hEr⟩ := hrate n t ht _ hs (hsn t ht).1 hl
    rw [← nx_Wc_eq (ψ := ψ) ht, hRe] at hWL2 hWs hEr
    rw [hRe] at hH2 hH12
    have hG0 : 0 ≤ Gf t := sq_nonneg _
    set R := 1 + Ef t + Gf t with hR
    set x := √(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t)))) with hx
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hR0' : 0 ≤ R := by rw [hR]; linarith
    have hRx : 0 ≤ R * x := mul_nonneg hR0' hx0
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    have hEc : E' t ≤ -normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t))) + c0 * R * x + c0 * R ^ 2 := by
      have a1 : Cr * R * x ≤ c0 * R * x := by
        have hc : Cr ≤ c0 := by rw [hc0]; have := mul_nonneg hCG hCr; linarith
        have := mul_le_mul_of_nonneg_right hc hRx
        linarith [mul_assoc Cr R x, mul_assoc c0 R x]
      have a2 : Cr * R ^ 2 ≤ c0 * R ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [hc0]; have := mul_nonneg hCG hCr; linarith) hR2
      exact hEr.trans (by linarith)
    refine ⟨hE0, hG0, hH2, hH12, hWL2, hWs, hEc, ?_⟩
    -- the `G` rate
    have hGb := hGr (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t) _ hs (hW t).1
    rw [← hg] at hGb
    have hgl : Gf t + normL2SqN (nxExt (nxS n) (ψ t)) ≤ R := by rw [hR]; linarith
    set a := √(normHsSq 2 (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ t)) with ha
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hG'1 : G' t ≤ 2 * (CG * a * R) := by
      have h1 := (abs_le.1 hGb).2
      have h2 : CG * a * (Gf t + normL2SqN (nxExt (nxS n) (ψ t))) ≤ CG * a * R :=
        mul_le_mul_of_nonneg_left hgl (by positivity)
      show 2 * _ ≤ _
      linarith
    have hG'2 : CG * a * R ≤ CG * (Cr * R + 2 * x) * R := by
      have := mul_le_mul_of_nonneg_left hWs hCG
      exact mul_le_mul_of_nonneg_right this hR0'
    have e1 : 2 * (CG * (Cr * R + 2 * x) * R) = 2 * CG * Cr * R ^ 2 + 4 * CG * (R * x) := by
      ring
    have e2 : c0 * R * x = Cr * (R * x) + 4 * CG * (R * x) + 2 * CG * Cr * (R * x) := by
      rw [hc0]; ring
    have e3 : c0 * R ^ 2 = Cr * R ^ 2 + 4 * CG * R ^ 2 + 2 * CG * Cr * R ^ 2 := by
      rw [hc0]; ring
    have p1 : 0 ≤ 2 * CG * Cr * (R * x) := by positivity
    have p2 : 0 ≤ 4 * CG * R ^ 2 := by positivity
    have e4 : Cr * R * x = Cr * (R * x) := by ring
    linarith
  -- the Riccati comparison for `Z = E + G`
  have hZd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => Ef u + Gf u) (E' t + G' t) (Icc 0 T) t :=
    fun t ht => (hEd t ht).add (hGd t ht)
  have hZb : ∀ t ∈ Icc 0 T, E' t + G' t ≤ (2 * Cd) * (Ef t + Gf t) ^ 2 + 2 * Cd := by
    intro t ht
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hfix t ht
    have hd := hdis (√(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t))))) (1 + Ef t + Gf t) 0
    simp only [add_zero] at hd
    have hq := nx_one_add_sq_le2 (Ef t + Gf t)
    have e : (1 + Ef t + Gf t) = 1 + (Ef t + Gf t) := by ring
    rw [e] at hd h
    have h1 := mul_le_mul_of_nonneg_left hq hCd
    have hx2 := sq_nonneg (√(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t)))))
    have e2 : Cd * (2 + 2 * (Ef t + Gf t) ^ 2) = 2 * Cd * (Ef t + Gf t) ^ 2 + 2 * Cd := by ring
    rw [Real.sq_sqrt (nx_normHsSq_nonneg 2 _)] at hd hx2
    linarith
  have hZ0 : Ef 0 + Gf 0 ≤ z₀ := by
    have hΦ0 : nxExt (nxS n) (ψ 0) = nxProj (nxS n) Ψ₀ := by rw [hψ0, nxExt_res]
    have hs0 := nx_supp_proj (nxS n) Ψ₀
    have hE0 : Ef 0 ≤ (2 + K₀ + K₀) * normH12Sq Ψ₀ := by
      show rgEM Vee K₀ M (nxExt (nxS n) (ψ 0)) ≤ _
      rw [hΦ0, rg_EM_eq hVee K₀ M (hs0.memHsN 2)]
      have q1 := (hQf K₀ le_rfl _ (hs0.memHsN 1)).2
      have q2 := (hQf K₀ le_rfl _ (rg_memHsN_rgMul_b 1 M (hs0.memHsN 1))).2
      have heb : normHsSqN 1 (nxProj (nxS n) Ψ₀) + normHsSqN 1 (rgMul (rgB M) (nxProj (nxS n) Ψ₀))
          = normH12Sq (nxProj (nxS n) Ψ₀) := nx_rgEbar_eq hs0
      have hle : normH12Sq (nxProj (nxS n) Ψ₀) ≤ normH12Sq Ψ₀ :=
        nx_weighted_proj_le (nxS n) (fun p => by
          have := kSq_nonneg (totalMom p); have := kSqN_nonneg p; positivity) hdata.mem_H12
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 + K₀ + K₀)
      nlinarith
    have hG0 : Gf 0 ≤ CGH * normHsSqN 2 Ψ₀ := by
      have hg : Gf 0 = normL2SqN (nxProj (nxS n) (hamK Vee K₀ (nxExt (nxS n) (ψ 0)))) :=
        nx_norm_sq_res _
      rw [hg, hΦ0]
      refine (hGH (nxS n) _ hs0).trans (mul_le_mul_of_nonneg_left ?_ hCGH)
      exact nx_weighted_proj_le (nxS n) (fun p => by have := kSqN_nonneg p; positivity) hdata.mem_H2
    rw [hz₀]; linarith
  have hZc : ContinuousOn (fun u => Ef u + Gf u) (Icc 0 T) :=
    fun t ht => (hZd t ht).continuousWithinAt
  have hric := ForMathlib.riccati_bound (E := fun u => Ef u + Gf u) (E' := fun t => E' t + G' t)
    (a := 2 * Cd) (k := 2 * Cd) (z₀ := z₀) (T := T) (by positivity) (by positivity) hZc
    (fun t ht => (hZd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t ht => hZb t (Ico_subset_Icc_self ht)) hZ0
  have hZB : ∀ t ∈ Icc 0 T', Ef t + Gf t ≤ B0 := fun t ht =>
    hric t (hsub' ht) (ht.2.trans hT'τ)
  -- consequences on `[0,T']`
  have hcons : ∀ t ∈ Icc 0 T', 0 ≤ Ef t ∧ Ef t ≤ B0 ∧ 0 ≤ 1 + Ef t + Gf t ∧
      1 + Ef t + Gf t ≤ R0 ∧ (1 + Ef t + Gf t) ^ 2 ≤ R0 ^ 2 := by
    intro t ht
    obtain ⟨hE0, hG0, -⟩ := hfix t (hsub' ht)
    have h := hZB t ht
    have h1 : 1 + Ef t + Gf t ≤ R0 := by rw [hR0d]; linarith
    exact ⟨hE0, by linarith, by linarith, h1, pow_le_pow_left₀ (by linarith) h1 2⟩
  have hBge : Cr * R0 ≤ B ∧ Cr * R0 ^ 2 ≤ B ∧ B0 ≤ B ∧ Cd * R0 ^ 2 ≤ B ∧ L ≤ B := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hBd] <;> linarith
  refine ⟨fun t ht => ?_, ⟨E', hEd, fun t ht => ?_⟩, fun s hs t ht => ?_⟩
  · obtain ⟨-, -, hH2, hH12, hWL2, hWs, -, -⟩ := hfix t (hsub' ht)
    obtain ⟨hE0, hEB, hRn, hRR, hRR2⟩ := hcons t ht
    have m1 : Cr * (1 + Ef t + Gf t) ≤ Cr * R0 := mul_le_mul_of_nonneg_left hRR hCr
    have m2 : Cr * (1 + Ef t + Gf t) ^ 2 ≤ Cr * R0 ^ 2 := mul_le_mul_of_nonneg_left hRR2 hCr
    refine ⟨by linarith [hBge.1], by linarith [hBge.1], hE0, by linarith [hBge.2.2.1],
      by linarith [hBge.2.1], by linarith [hBge.1]⟩
  · obtain ⟨-, -, -, -, -, -, hEc, -⟩ := hfix t (hsub' ht)
    obtain ⟨-, -, hRn, -, hRR2⟩ := hcons t ht
    have hd := hdis (√(normHsSq 2 (divCurrent (nxExt (nxS n) (ψ t))))) (1 + Ef t + Gf t) 0
    simp only [add_zero] at hd
    rw [Real.sq_sqrt (nx_normHsSq_nonneg 2 _)] at hd
    have m := mul_le_mul_of_nonneg_left hRR2 hCd
    linarith [hBge.2.2.2.1]
  · -- the `L²`-Lipschitz bound
    have hder : ∀ u ∈ Icc 0 T',
        ‖nxLin Vee (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ u) (ψ u)‖ ≤ √L := by
      intro u hu
      obtain ⟨-, -, hH2, -, hWL2, -, -, -⟩ := hfix u (hsub' hu)
      obtain ⟨-, -, hRn, hRR, hRR2⟩ := hcons u hu
      have hb := hlinb (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ u) (ψ u) (hW u).1.memL2
      have h2 : normHsSqN 2 (nxExt (nxS n) (ψ u)) ≤ Cr * R0 :=
        hH2.trans (mul_le_mul_of_nonneg_left hRR hCr)
      have hw2 : normL2Sq (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ u) ≤ Cr * R0 ^ 2 :=
        hWL2.trans (mul_le_mul_of_nonneg_left hRR2 hCr)
      have h1 : normHsSqN 1 (nxExt (nxS n) (ψ u)) ≤ 2 * (Cr * R0) :=
        (ne_memHsN_one ((nx_supp_ext _).memHsN 2)).2.trans (by linarith)
      have p1 : Cp * normL2Sq (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ u) * normHsSqN 2 (nxExt (nxS n) (ψ u))
          ≤ Cp * (Cr * R0 ^ 2) * (Cr * R0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw2 hCp) h2 (ne_normHsSqN_nonneg _ _)
          (by positivity)
      have p2 : Cv * normHsSqN 1 (nxExt (nxS n) (ψ u)) ≤ Cv * (2 * (Cr * R0)) :=
        mul_le_mul_of_nonneg_left h1 hCv
      have hsq : ‖nxLin Vee (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ u) (ψ u)‖ ^ 2 ≤ L := by
        rw [hLd]; linarith
      have := Real.abs_le_sqrt hsq
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    have hmv : ∀ a ∈ Icc 0 T', ∀ b ∈ Icc 0 T', a ≤ b → ‖ψ b - ψ a‖ ≤ √L * (b - a) := by
      intro a ha b hb hab
      have hsab : Icc a b ⊆ Icc 0 T := (Icc_subset_Icc ha.1 hb.2).trans hsub'
      exact norm_image_sub_le_of_norm_deriv_le_segment'
        (f' := fun u => nxLin Vee (nxS n) (nxWc Vee ρ ρ' ρ'' T (nxS n) ψ u) (ψ u))
        (fun u hu => (hψ u (hsab hu)).mono hsab)
        (fun u hu => hder u ⟨ha.1.trans hu.1, hu.2.le.trans hb.2⟩) b ⟨hab, le_rfl⟩
    have hnorm : normL2SqN (nxExt (nxS n) (ψ t) - nxExt (nxS n) (ψ s)) = ‖ψ t - ψ s‖ ^ 2 := by
      rw [← nxExt_sub, ← nx_norm_sq]
    rw [hnorm]
    have hsL := Real.sq_sqrt hL0
    have key : ‖ψ t - ψ s‖ ≤ √L * |t - s| := by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (by linarith)]; exact hmv s hs t ht hst
      · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]; exact hmv t ht s hs hts
    have h0 : 0 ≤ ‖ψ t - ψ s‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 key 2
    rw [mul_pow, hsL] at this
    have := mul_le_mul_of_nonneg_right hBge.2.2.2.2 (sq_nonneg |t - s|)
    linarith

end DFT.Continuum.Torus.TimeDependent.Density
