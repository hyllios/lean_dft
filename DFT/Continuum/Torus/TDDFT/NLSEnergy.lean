/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.OrbitalEnergyDifference

/-!
# Lemma 3.11, the energy step: the former analytic input `nls_energy`

For two solutions `Ψ, Ψ̃` of (2.6) with density `ρ` (arXiv:2611.22942, Lemma 3.11), let
`δ = Ψ - Ψ̃` and `E = Re ⟨δ, H₀ δ⟩ + K ‖δ‖²` with `K = 2 + C_v` (`C_v` the constant of
`‖V_ee δ‖²₂ ≤ C_v ‖δ‖²_{H¹}`). Then:

* `ne_klmn` (KLMN): `‖δ‖²₂ ≤ E` and `‖δ‖²_{H¹} ≤ 2E`;
* `E` is continuous with derivative `E' = 2 Re ⟨∂ₜδ, H₀δ⟩ + 2K Re ⟨∂ₜδ, δ⟩` (`ne_quad_deriv`, in
  `QM/ManyBody/Torus/Operators.lean`);
* `ne_deriv_bound`: `E' ≤ C₀ ‖δ‖²_{H¹}`. With `i∂ₜδ = H₀δ + W`,
  `W = ∑ⱼ V(x_j) δ + ∑ⱼ u(x_j) Ψ̃`, `u = V_Ψ - V_Ψ̃`, one has
  `E' = -2 Im ⟨W, H₀δ⟩ - 2K Im ⟨W, δ⟩`. The term `Im ⟨∑ⱼ V(x_j) δ, -Δδ⟩` is a commutator
  (`ne_comm_bound`); `Im ⟨∑ⱼ u(x_j) Ψ̃, -Δδ⟩ = -Im ⟨∑ⱼ u(x_j) δ, -ΔΨ⟩` by the continuity
  equations of `Ψ` and `Ψ̃` (equal currents, `ne_im_potAct_kin`), and that is bounded by
  `‖u‖₂ ‖Ψ‖_{H¹₂} ‖δ‖_{H¹}` (`ne_kin_rem_bound`); the rest are pairings (Lemma 3.4). Finally
  `‖u‖₂ ≲ ‖δ‖_{H¹}` (`DensityData.ne_vpsi_lip`).

The paper takes `K = 0` after normalizing `H₀ ≥ 1`; here the energy of the field is fixed
(decision D15) and `K` absorbs the form bound of `V_ee`.

## Main result

* `DensityData.nls_energy`: replaces the former analytic input `nls_energy`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

theorem ne_im_inner_self (a : Wf N D) : (innerN a a).im = 0 := by
  rw [ne_inner_self, Complex.ofReal_im]

section NeZero

variable [NeZero N] {Vee : Fn D}

omit [NeZero N] in
/-- **KLMN**: with `K = 2 + C_v`, `E = Re ⟨δ, H₀ δ⟩ + K ‖δ‖²` satisfies `‖δ‖²₂ ≤ E` and
`‖δ‖²_{H¹} ≤ 2E`. -/
theorem ne_klmn {Cv : ℝ} (hCv0 : 0 ≤ Cv)
    (hv : ∀ Φ : Wf N D, MemHsN 1 Φ →
      MemL2N (veeAct Vee Φ) ∧ normL2SqN (veeAct Vee Φ) ≤ Cv * normHsSqN 1 Φ)
    {δ : Wf N D} (hδ : MemHsN 2 δ) :
    normL2SqN δ ≤ (innerN δ (hamAct Vee 0 δ)).re + (2 + Cv) * normL2SqN δ ∧
      normHsSqN 1 δ ≤ 2 * ((innerN δ (hamAct Vee 0 δ)).re + (2 + Cv) * normL2SqN δ) := by
  obtain ⟨hδ1, -⟩ := ne_memHsN_one hδ
  obtain ⟨hvv, hvb⟩ := hv δ hδ1
  have hk := (ne_kinAct_bound hδ).1
  set n0 := normL2SqN δ
  set e := normHsSqN 1 δ
  have hn1s : Summable fun p => kSqN p * ‖δ p‖ ^ 2 := Summable.of_nonneg_of_le
    (fun p => mul_nonneg (kSqN_nonneg p) (sq_nonneg _))
    (fun p => mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _)) hδ1
  set n1 := ∑' p, kSqN p * ‖δ p‖ ^ 2
  have he : e = n0 + n1 := by
    simp only [e, normHsSqN, pow_one, add_mul, one_mul]
    exact hδ.memL2N.tsum_add hn1s
  have hn0 : 0 ≤ n0 := ne_normL2SqN_nonneg δ
  have hn10 : 0 ≤ n1 := tsum_nonneg fun p => mul_nonneg (kSqN_nonneg p) (sq_nonneg _)
  have hkin : innerN δ (kinAct δ) = ((n1 : ℝ) : ℂ) := by
    simp only [innerN, kinAct, n1, Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    rw [mul_left_comm, Complex.conj_mul']
    push_cast; ring
  rw [ne_ham0_eq, ne_inner_add_right (ne_summable_inner hδ.memL2N hk)
    (ne_summable_inner hδ.memL2N hvv), Complex.add_re, hkin, Complex.ofReal_re]
  set x := (innerN δ (veeAct Vee δ)).re
  have hx : |x| ≤ √n0 * √(Cv * e) :=
    (ne_abs_re_inner_le hδ.memL2N hvv).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvb) (Real.sqrt_nonneg _))
  have hx2 : |x| ^ 2 ≤ n0 * (Cv * e) := by
    have h0 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [mul_pow, Real.sq_sqrt hn0, Real.sq_sqrt (mul_nonneg hCv0 (by rw [he]; linarith))] at h0
  have hxle : |x| ≤ e / 4 + Cv * n0 := by
    have hy : 0 ≤ e / 4 + Cv * n0 :=
      add_nonneg (div_nonneg (by rw [he]; linarith) (by norm_num)) (mul_nonneg hCv0 hn0)
    nlinarith [sq_nonneg (e / 4 - Cv * n0), abs_nonneg x]
  have hx' := neg_abs_le x
  constructor <;> nlinarith

/-- **The derivative bound at a fixed time**: `E' ≤ C₀ ‖δ‖²_{H¹}`, with `C₀` depending only on
bounds `B_V` for `‖V‖²_{H²}`, `B` for `‖Ψ‖²_{H¹₂}, ‖Ψ̃‖²_{H¹₂}`, `C_L` for the Lipschitz bound
`‖V - V'‖²₂ ≤ C_L ‖δ‖²_{H¹}`, and on `K`. -/
theorem ne_deriv_bound (hD : D ≤ 3) (hVee : VeeAssumption Vee) {BV B CL K : ℝ} (hBV : 0 ≤ BV)
    (_hB : 0 ≤ B) (hCL : 0 ≤ CL) (hK : 0 ≤ K) :
    ∃ C0 ≥ 0, ∀ {fermionic : Bool} (Ψ Ψ' P P' : Wf N D) (V V' : Fn D),
      MemHsN 2 Ψ → MemHsN 2 Ψ' → MemH12 Ψ → MemH12 Ψ' → normH12Sq Ψ ≤ B →
      normH12Sq Ψ' ≤ B → MemHs 2 V → MemHs 2 V' → normHsSq 2 V ≤ BV → IsReal V → IsReal V' →
      IsSymm fermionic Ψ → IsSymm fermionic Ψ' → divCurrent Ψ = divCurrent Ψ' →
      I • P = hamAct Vee V Ψ → I • P' = hamAct Vee V' Ψ' →
      normL2Sq (V - V') ≤ CL * normHsSqN 1 (Ψ - Ψ') →
      2 * (innerN (P - P') (hamAct Vee 0 (Ψ - Ψ'))).re
          + K * (2 * (innerN (P - P') (Ψ - Ψ')).re)
        ≤ C0 * normHsSqN 1 (Ψ - Ψ') := by
  obtain ⟨C, hC, hb⟩ := orbital_energy_rate_with_defect
    (N := N) hD hVee hBV _hB hCL hK
  refine ⟨C, hC, fun {fermi} a b p q V W ha hb' ha12 hb12 hA hB' hV hW hVb hVr hWr hs hs'
    hj hp hq hl => ?_⟩
  have hVW := (hV.sub hW).memL2
  have hr := hVr.sub hWr
  have h₁ := ne_im_potAct_kin hD hr hVW hs ha
  have h₂ := ne_im_potAct_kin hD hr hVW hs' hb'
  rw [← hj, ← h₁] at h₂
  have he := congrArg Complex.im h₂
  simp only [Complex.sub_im, Complex.conj_im] at he
  have h := hb a b p q V W _ ha hb' ha12 hb12 hA hB' hV hW hVb hVr hWr le_rfl hp hq hl
  linarith

end NeZero

theorem ne_normHsSqN_sub_le {s : ℕ} {a b : Wf N D} (ha : MemHsN s a) (hb : MemHsN s b) :
    normHsSqN s (a - b) ≤ 2 * normHsSqN s a + 2 * normHsSqN s b := by
  have hw : ∀ p : Fin N → Mom D, 0 ≤ 1 + kSqN p ^ s := fun p => by
    have := pow_nonneg (kSqN_nonneg p) s; linarith
  have hle : ∀ p, (1 + kSqN p ^ s) * ‖(a - b) p‖ ^ 2
      ≤ 2 * ((1 + kSqN p ^ s) * ‖a p‖ ^ 2) + 2 * ((1 + kSqN p ^ s) * ‖b p‖ ^ 2) := fun p => by
    have h := norm_sub_sq_le (a p) (b p)
    have := hw p
    simp only [Pi.sub_apply]
    nlinarith
  have hs := ne_memHsN_sub ha hb
  unfold normHsSqN
  rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  exact Summable.tsum_le_tsum hle hs ((ha.mul_left 2).add (hb.mul_left 2))

section Field

variable [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D}
  {T c : ℝ}

/-- **Lemma 3.11, the energy step, the former input `nls_energy`**: for `D ≤ 3`, Assumption 2.1
and the data of Theorem 2.6, two solutions `Ψ, Ψ'` of (2.6) with density `ρ` have, for some
`K ≥ 0`, an energy `E = Re ⟨δ, H₀ δ⟩ + K ‖δ‖²` (`δ = Ψ - Ψ'`) that is continuous, has a right
derivative `E' ≤ C E` and dominates `‖δ‖²`. -/
theorem DensityData.nls_energy (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ T'' ∈ Ioc 0 T, ∀ (Ψ Ψ' : ℝ → Wf N D) (V V' : ℝ → Fn D),
    IsNLSV Vee ρ ρ'' Ψ₀ T'' Ψ V → IsNLSV Vee ρ ρ'' Ψ₀ T'' Ψ' V' →
    (∀ t ∈ Icc 0 T'', density (Ψ t) = ρ t ∧ density (Ψ' t) = ρ t) →
    ∃ (C K : ℝ) (E' : ℝ → ℝ), 0 ≤ K ∧
      let E : ℝ → ℝ := fun t =>
        (innerN (Ψ t - Ψ' t) (hamAct Vee 0 (Ψ t - Ψ' t))).re + K * normL2SqN (Ψ t - Ψ' t)
      ContinuousOn E (Icc 0 T'') ∧
      (∀ t ∈ Ico 0 T'', HasDerivWithinAt E (E' t) (Ici t) t) ∧
      (∀ t ∈ Ico 0 T'', E' t ≤ C * E t) ∧
      (∀ t ∈ Icc 0 T'', normL2SqN (Ψ t - Ψ' t) ≤ E t) := by
  intro T'' hT'' Ψ Ψ' V V' hΨ hΨ' hdens
  have hT0 : 0 < T'' := hT''.1
  have hsub : Icc 0 T'' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT''.2
  obtain ⟨hcl, ⟨BV, hBV⟩, hVv, hsol⟩ := hΨ
  obtain ⟨hcl', -, hVv', hsol'⟩ := hΨ'
  obtain ⟨B1, hB1⟩ := hcl.2.1
  obtain ⟨B2, hB2⟩ := hcl'.2.1
  set B := max (max B1 B2) 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBΨ : ∀ t ∈ Icc 0 T'', normH12Sq (Ψ t) ≤ B := fun t ht =>
    (hB1 t ht).2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBΨ' : ∀ t ∈ Icc 0 T'', normH12Sq (Ψ' t) ≤ B := fun t ht =>
    (hB2 t ht).2.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hW : ∀ t ∈ Icc 0 T'', IsReal (V t) ∧ MemHs 0 (V t) := fun t ht =>
    ⟨(hVv t ht).1, memHs_mono (Nat.zero_le _) (hVv t ht).2.1⟩
  have hW' : ∀ t ∈ Icc 0 T'', IsReal (V' t) ∧ MemHs 0 (V' t) := fun t ht =>
    ⟨(hVv' t ht).1, memHs_mono (Nat.zero_le _) (hVv' t ht).2.1⟩
  have hsym := IsSolution.isSymm hD hVee hW hdata.symm hsol
  have hsym' := IsSolution.isSymm hD hVee hW' hdata.symm hsol'
  -- equal densities give equal currents (continuity equation)
  have hdiv : ∀ t ∈ Icc 0 T'', divCurrent (Ψ t) = divCurrent (Ψ' t) := by
    intro t ht
    funext m
    have h1 : HasDerivWithinAt (fun u => ρ u m) (-divCurrent (Ψ t) m) (Icc 0 T'') t :=
      (continuity_equation hD hVee hW hsol m t ht).congr (fun u hu => by rw [(hdens u hu).1])
        (by rw [(hdens t ht).1])
    have h2 : HasDerivWithinAt (fun u => ρ u m) (-divCurrent (Ψ' t) m) (Icc 0 T'') t :=
      (continuity_equation hD hVee hW' hsol' m t ht).congr (fun u hu => by rw [(hdens u hu).2])
        (by rw [(hdens t ht).2])
    exact neg_inj.mp (((uniqueDiffOn_Icc hT0) t ht).eq_deriv _ h1 h2)
  -- the Lipschitz bound for the potentials
  obtain ⟨CLip, hCLip, hlip⟩ := hdata.ne_vpsi_lip hD hVee
  have hlipt : ∀ t ∈ Icc 0 T'', normL2Sq (V t - V' t)
      ≤ CLip * (2 * B) * normHsSqN 1 (Ψ t - Ψ' t) := by
    intro t ht
    refine (hlip t (hsub ht) (Ψ t) (Ψ' t) (V t) (V' t) (hB1 t ht).1 (hB2 t ht).1
      (hVv t ht).2 (hVv' t ht).2).trans ?_
    have he := ne_normHsSqN_nonneg 1 (Ψ t - Ψ' t)
    have h1 := hBΨ t ht
    have h2 := hBΨ' t ht
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hCLip he)
    nlinarith
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨C0, hC0, hbd⟩ := ne_deriv_bound (N := N) hD hVee (BV := max BV 0) (B := B)
    (CL := CLip * (2 * B)) (K := 2 + Cv) (le_max_right _ _) hB0 (by positivity) (by positivity)
  -- the derivatives
  obtain ⟨hc2, -, P, ⟨hPL, hPd⟩, -, hPeq⟩ := hsol
  obtain ⟨hc2', -, P', ⟨hP'L, hP'd⟩, -, hP'eq⟩ := hsol'
  have hδc : ContHsN 2 (fun t => Ψ t - Ψ' t) T'' := by
    refine ⟨fun t ht => ne_memHsN_sub (hc2.1 t ht) (hc2'.1 t ht), fun t ht => ?_⟩
    have hlim : Tendsto (fun u => 2 * normHsSqN 2 (Ψ u - Ψ t) + 2 * normHsSqN 2 (Ψ' u - Ψ' t))
        (𝓝[Icc 0 T''] t) (𝓝 0) := by
      simpa using ((hc2.2 t ht).const_mul 2).add ((hc2'.2 t ht).const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg 2 _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have e : (Ψ u - Ψ' u) - (Ψ t - Ψ' t) = (Ψ u - Ψ t) - (Ψ' u - Ψ' t) := by abel
    rw [e]
    exact ne_normHsSqN_sub_le (ne_memHsN_sub (hc2.1 u hu) (hc2.1 t ht))
      (ne_memHsN_sub (hc2'.1 u hu) (hc2'.1 t ht))
  have hδd : HasDerivL2N (fun t => Ψ t - Ψ' t) (fun t => P t - P' t) T'' := by
    refine ⟨fun t ht => (hPL t ht).sub (hP'L t ht), fun t ht => ?_⟩
    have hmem : ∀ᶠ u in 𝓝[Icc 0 T'' \ {t}] t, u ∈ Icc 0 T'' :=
      Filter.mem_of_superset self_mem_nhdsWithin fun u hu => hu.1
    have := fb_tendsto_sub (hmem.mono fun u hu =>
        (((hc2.1 u hu).memL2N.sub (hc2.1 t ht).memL2N).smul _).sub (hPL t ht))
      (hmem.mono fun u hu =>
        (((hc2'.1 u hu).memL2N.sub (hc2'.1 t ht).memL2N).smul _).sub (hP'L t ht))
      (hPd t ht) (hP'd t ht)
    refine this.congr fun u => ?_
    congr 1
    simp only [smul_sub]
    abel
  obtain ⟨CH, -, hHb⟩ := ne_ham0_bound (N := N) hVee
  have hA := ne_quad_deriv (A := hamAct Vee 0) (CA := CH)
    (fun a b ha hb => ne_ham0_sub hVee ha hb) hHb (fun a b ha hb => ne_ham0_sym hVee ha hb)
    hδc hδd
  have hI := ne_quad_deriv (A := id) (CA := 1) (fun _ _ _ _ => rfl)
    (fun a ha => ⟨ha.memL2N, by simpa using ne_normL2SqN_le_H2 ha⟩) (fun _ _ _ _ => rfl)
    hδc hδd
  have hEq : ∀ a : Wf N D, (innerN a (id a)).re = normL2SqN a := fun a => by
    simp [ne_inner_self]
  have hfun : (fun u => (innerN (Ψ u - Ψ' u) (hamAct Vee 0 (Ψ u - Ψ' u))).re
      + (2 + Cv) * normL2SqN (Ψ u - Ψ' u))
      = fun u => (innerN (Ψ u - Ψ' u) (hamAct Vee 0 (Ψ u - Ψ' u))).re
        + (2 + Cv) * (innerN (Ψ u - Ψ' u) (id (Ψ u - Ψ' u))).re := by
    funext u; rw [hEq]
  refine ⟨2 * C0, 2 + Cv, fun t => 2 * (innerN (P t - P' t) (hamAct Vee 0 (Ψ t - Ψ' t))).re
    + (2 + Cv) * (2 * (innerN (P t - P' t) (id (Ψ t - Ψ' t))).re), by positivity, ?_⟩
  dsimp only
  have hklmn : ∀ t ∈ Icc 0 T'', _ := fun t ht => ne_klmn hCv hv (ne_memHsN_sub (hc2.1 t ht)
    (hc2'.1 t ht))
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun t ht => (hklmn t ht).1⟩
  · rw [hfun]
    exact hA.1.add (hI.1.const_mul _)
  · have ht' : t ∈ Icc 0 T'' := Ico_subset_Icc_self ht
    rw [hfun]
    exact ((hA.2 t ht').add ((hI.2 t ht').const_mul _)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  · have ht' : t ∈ Icc 0 T'' := Ico_subset_Icc_self ht
    have h1 := hbd (Ψ t) (Ψ' t) (P t) (P' t) (V t) (V' t) (hc2.1 t ht') (hc2'.1 t ht')
      (hB1 t ht').1 (hB2 t ht').1 (hBΨ t ht') (hBΨ' t ht') (hVv t ht').2.1 (hVv' t ht').2.1
      ((hBV t ht').2.trans (le_max_left _ _)) (hVv t ht').1 (hVv' t ht').1 (hsym t ht')
      (hsym' t ht') (hdiv t ht') (hPeq t ht') (hP'eq t ht') (hlipt t ht')
    have h2 := (hklmn t ht').2
    have h3 := mul_le_mul_of_nonneg_left h2 hC0
    simp only [id] at h1 ⊢
    linarith

end Field

end DFT.Continuum.Torus.TDDFT
