/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyLip
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Lemma 3.5 (3.3)–(3.4): continuity in time of `t ↦ V_{Ψ(t)}(t)` in `H²`

For the data of Theorem 2.6 of arXiv:2611.22942 (`D ≤ 3`, `DensityData`), let `V(t)` be the
nonlinear potential `V_{Ψ(t)}(t)` (`IsVPsi`: mean zero, in `H²`,
`2K_{ρ(t)}V(t) = F(t) := -∂ₜ²ρ(t) - Δ²ρ(t) + Q_{Ψ(t)}`). If `t ↦ Q_{Ψ(t)}` is continuous in `L²`,
then `t ↦ V(t)` is continuous in `H²`. The proof follows that of (3.4) in the paper:
`2K_{ρ(t')}(V(t') - V(t)) = F(t') - F(t) - 2K_{ρ(t')-ρ(t)}V(t)`, then the `H²` estimate of
Lemma 3.2 (`kAct_H2_estimate`, with constants uniform on `[0,T]`) and the bound
`‖K_σ V‖₂ ≤ C ‖σ‖_{H⁴} ‖V‖_{H²}` (`ke_kAct_bound`, `ke_l1_le_H4`).

## Main results

* `DensityData.contHs_two_of_contHs_qPsi`: the reduction to `L²` continuity of `Q_{Ψ(t)}`.
* `DensityData.vpsi_continuous`: replaces the former analytic input `vpsi_continuous`, with
  the `L²` continuity of `Q_{Ψ(t)}` from `contHs_zero_qPsi` (Lemma 3.5 (3.3)).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology

variable {D N : ℕ} [NeZero N]

variable {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- Continuous dependence for a prescribed elliptic source in L² and a positive
density in D. Sources can in particular be spin-summed forces. -/
theorem elliptic_field_continuous (hD : D ≤ 3) (hc : 0 < c) (hd : InD ρ ρ' ρ'' T)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re) {T'' : ℝ} (hT'' : T'' ∈ Ioc 0 T)
    {Q V : ℝ → Fn D} (hQ : ContHs 0 Q T'')
    (hV : ∀ t ∈ Icc 0 T'', MemHs 2 (V t) ∧ V t 0 = 0 ∧
      ∀ m, 2 * kAct (ρ t) (V t) m = -ρ'' t m - bilap (ρ t) m + Q t m) :
    ContHs 2 V T'' := by
  have hsub : Icc 0 T'' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT''.2
  obtain ⟨h4, -, -, -, h0''⟩ := hd
  obtain ⟨C₄, hC₄, hl1⟩ := ke_l1_le_H4 (D := D) hD
  obtain ⟨B, hB⟩ := h4.bdd
  set A := √(C₄ * B) with hA
  obtain ⟨C, hC0, hest⟩ := kAct_H2_estimate (D := D) hc A
  have hAt : ∀ t ∈ Icc 0 T, ∑' m, (1 + kSq m) * ‖ρ t m‖ ≤ A := fun t ht => by
    have h0 : 0 ≤ ∑' m, (1 + kSq m) * ‖ρ t m‖ :=
      tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (norm_nonneg _)
    rw [hA, ← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt (((hl1 _ (hB t ht).1).2).trans
      (mul_le_mul_of_nonneg_left (hB t ht).2 hC₄))
  refine ⟨fun t ht => (hV t ht).1, fun t ht => ?_⟩
  have htT := hsub ht
  have hVt := (hV t ht).1
  set H := normHsSq 2 (V t) with hH
  have hH0 : 0 ≤ H :=
    tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _)
  -- the bound
  set g : ℝ → ℝ := fun t' => C * (2 * normL2Sq (ρ'' t' - ρ'' t)
      + 2 * normHsSq 4 (ρ t' - ρ t) + normL2Sq (Q t' - Q t)
      + 2 * (2 * (1 + (D : ℝ) ^ 2) * (C₄ * normHsSq 4 (ρ t' - ρ t)) * H)) with hg
  have hbound : ∀ t' ∈ Icc 0 T'', normHsSq 2 (V t' - V t) ≤ g t' := by
    intro t' ht'
    have ht'T := hsub ht'
    have hVt' := (hV t' ht').1
    have hW := hVt'.sub hVt
    have hW0 : (V t' - V t) 0 = 0 := by simp [(hV t' ht').2.1, (hV t ht).2.1]
    have hρ4 := (h4.1 t' ht'T).sub (h4.1 t htT)
    obtain ⟨hl, hlb⟩ := hl1 _ (h4.1 t' ht'T)
    obtain ⟨hKL2, hKle⟩ := hest (ρ t') hl (hAt t' ht'T) (hp t' ht'T) _ hW hW0
    refine hKle.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    -- `2 K_{ρ(t')} W = ΔF - 2 K_{δρ} V(t)`
    have hρ1 : ∀ s ∈ Icc 0 T, MemHs 1 (ρ s) := fun s hs => memHs_mono (by norm_num) (h4.1 s hs)
    have hK : ∀ m, kAct (ρ t') (V t' - V t) m = ((-ρ'' t' m - bilap (ρ t') m
        + Q t' m) - (-ρ'' t m - bilap (ρ t) m + Q t m)) / 2
        - kAct (ρ t' - ρ t) (V t) m := by
      intro m
      have e1 := (hV t' ht').2.2 m
      have e2 := (hV t ht).2.2 m
      rw [ne_kAct_sub_right (hρ1 t' ht'T) (memHs_mono (by norm_num) hVt')
        (memHs_mono (by norm_num) hVt),
        ← kAct_sub_left (hρ1 t' ht'T) (hρ1 t htT) (memHs_mono (by norm_num) hVt)]
      simp only [Pi.sub_apply]
      rw [← e1, ← e2]
      ring
    have hδ : MemHs 4 (ρ t' - ρ t) := hρ4
    obtain ⟨hδl, hδb⟩ := hl1 _ hδ
    obtain ⟨hKδ, hKδb⟩ := ke_kAct_bound hδl hVt
    have hρ''L : MemL2 (ρ'' t' - ρ'' t) :=
      ((h0''.1 t' ht'T).sub (h0''.1 t htT)).memL2
    obtain ⟨hbl, hblb⟩ := vc_bilap_bound hδ
    have hQL : MemL2 (Q t' - Q t) :=
      ((hQ.1 t' ht').sub (hQ.1 t ht)).memL2
    have hpt : ∀ m, ‖kAct (ρ t') (V t' - V t) m‖ ^ 2 ≤
        2 * ‖(ρ'' t' - ρ'' t) m‖ ^ 2 + 2 * ‖bilap (ρ t' - ρ t) m‖ ^ 2
          + ‖(Q t' - Q t) m‖ ^ 2
          + 2 * ‖kAct (ρ t' - ρ t) (V t) m‖ ^ 2 := by
      intro m
      rw [hK m]
      have hb : bilap (ρ t' - ρ t) m = bilap (ρ t') m - bilap (ρ t) m := by
        simp only [bilap, Pi.sub_apply]; ring
      have e : ((-ρ'' t' m - bilap (ρ t') m + Q t' m) -
          (-ρ'' t m - bilap (ρ t) m + Q t m)) / 2 - kAct (ρ t' - ρ t) (V t) m
          = (-(ρ'' t' - ρ'' t) m + -(bilap (ρ t' - ρ t) m)
            + (Q t' - Q t) m) / 2 - kAct (ρ t' - ρ t) (V t) m := by
        rw [hb]; simp only [Pi.sub_apply]; ring
      rw [e]
      have h1 := norm_sub_sq_le ((-(ρ'' t' - ρ'' t) m + -(bilap (ρ t' - ρ t) m)
            + (Q t' - Q t) m) / 2) (kAct (ρ t' - ρ t) (V t) m)
      have h2 := vc_norm_sq_le3 (-(ρ'' t' - ρ'' t) m) (-(bilap (ρ t' - ρ t) m))
        ((Q t' - Q t) m)
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow, norm_neg, norm_neg] at *
      nlinarith
    have hR : Summable fun m => 2 * ‖(ρ'' t' - ρ'' t) m‖ ^ 2
        + 2 * ‖bilap (ρ t' - ρ t) m‖ ^ 2
        + ‖(Q t' - Q t) m‖ ^ 2
        + 2 * ‖kAct (ρ t' - ρ t) (V t) m‖ ^ 2 :=
      (((hρ''L.mul_left 2).add (hbl.mul_left 2)).add hQL).add (hKδ.mul_left 2)
    refine (Summable.tsum_le_tsum hpt hKL2 hR).trans ?_
    have S1 := (hρ''L.mul_left 2).add (hbl.mul_left 2)
    rw [(S1.add hQL).tsum_add (hKδ.mul_left 2), S1.tsum_add hQL,
      (hρ''L.mul_left 2).tsum_add (hbl.mul_left 2), tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have hKδ' : normL2Sq (kAct (ρ t' - ρ t) (V t))
        ≤ 2 * (1 + (D : ℝ) ^ 2) * (C₄ * normHsSq 4 (ρ t' - ρ t)) * H :=
      hKδb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδb (by positivity))
        hH0)
    change 2 * normL2Sq (ρ'' t' - ρ'' t) + 2 * normL2Sq (bilap (ρ t' - ρ t))
        + normL2Sq (Q t' - Q t) + 2 * normL2Sq (kAct (ρ t' - ρ t) (V t))
      ≤ _
    linarith
  -- the limit
  have hlim : Tendsto g (𝓝[Icc 0 T''] t) (𝓝 0) := by
    have l1 : Tendsto (fun t' => normL2Sq (ρ'' t' - ρ'' t)) (𝓝[Icc 0 T''] t) (𝓝 0) := by
      have := ((h0''.2 t htT).mono_left (nhdsWithin_mono t hsub)).const_mul (1 / 2)
      simp only [vc_normHsSq_zero, mul_zero] at this
      refine this.congr fun t' => ?_
      ring
    have l2 : Tendsto (fun t' => normHsSq 4 (ρ t' - ρ t)) (𝓝[Icc 0 T''] t) (𝓝 0) :=
      (h4.2 t htT).mono_left (nhdsWithin_mono t hsub)
    have l3 : Tendsto (fun t' => normL2Sq (Q t' - Q t))
        (𝓝[Icc 0 T''] t) (𝓝 0) := by
      have := (hQ.2 t ht).const_mul (1 / 2)
      simp only [vc_normHsSq_zero, mul_zero] at this
      refine this.congr fun t' => ?_
      ring
    have := ((((l1.const_mul 2).add (l2.const_mul 2)).add l3).add
      ((((l2.const_mul C₄).const_mul (2 * (1 + (D : ℝ) ^ 2))).mul_const H).const_mul 2)).const_mul C
    simp only [mul_zero, add_zero, zero_mul] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun t' => ?_) ?_ hlim
  · exact tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity) (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with t' ht'
    exact hbound t' ht'

/-- **Lemma 3.5 (3.4), reduction**: if `t ↦ Q_{Ψ(t)}` is continuous in `L²` on `[0,T'']`, then
`t ↦ V_{Ψ(t)}(t)` is continuous in `H²` there. -/
theorem DensityData.contHs_two_of_contHs_qPsi (hD : D ≤ 3)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T'' : ℝ} (hT'' : T'' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hQ : ContHs 0 (fun t => qPsi Vee (Ψ t)) T'')
    (hV : ∀ t ∈ Icc 0 T'', IsVPsi Vee ρ ρ'' t (Ψ t) (V t)) : ContHs 2 V T'' := by
  exact elliptic_field_continuous hD hdata.c_pos hdata.mem_D hdata.positivity hT'' hQ hV

/-- **Lemma 3.5 (3.3)–(3.4), the former input `vpsi_continuous`**: for `D ≤ 3`, Assumption 2.1
and the data of Theorem 2.6, if `Ψ ∈ C⁰([0,T'']; H¹₂)` and `V(t) = V_{Ψ(t)}(t)` for
`t ∈ [0,T'']`, then `V ∈ C⁰([0,T'']; H²)`. -/
theorem DensityData.vpsi_continuous (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ T'' ∈ Ioc 0 T, ∀ (Ψ : ℝ → Wf N D) (V : ℝ → Fn D),
      ContH12 Ψ T'' → (∀ t ∈ Icc 0 T'', IsVPsi Vee ρ ρ'' t (Ψ t) (V t)) → ContHs 2 V T'' :=
  fun _T'' hT'' _Ψ _V hΨ hV =>
    hdata.contHs_two_of_contHs_qPsi hD hT'' (contHs_zero_qPsi hD hVee hΨ) hV

end DFT.Continuum.Torus.TimeDependent.Density
