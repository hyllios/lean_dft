/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Pot
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Current
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.EnergyPropagation
import ForMathlib.Analysis.ODE.NormPreserving
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Global solutions of the truncated equations (Lemma 3.6 with a momentum cutoff)

On `ℂ^S` (`S` a finite set of momenta) we consider `x' = -i P_S H_{G(t,x)} x` (`nxLin`) for a
potential `G(t, x)` that is real, in `H²`, locally Lipschitz in `x` and continuous in `t` (in `L²`).
Since `H_G` is symmetric the field is norm preserving, so `exists_unique_global_of_norm_preserving`
(the abstract Lemma 3.6) gives a unique global solution on `[0,T]` (`nx_ode_exists`).

## Main results

* `nx_norm_coeff_veeAct_le`, `nx_norm_coeff_hamAct_le`: coefficient bounds for `H_W`.
* `nx_lin_sub_le`: `‖P_S H_W x - P_S H_{W'} x'‖ ≤ √|S| (A(1 + ‖W‖)‖x - x'‖ + N ‖W - W'‖ ‖x'‖)`.
* `nx_re_inner_lin`: the field is norm preserving.
* `nx_ode_exists`: global existence and uniqueness.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Elementary estimates -/

/-- A weighted norm of a function supported in `S` is at most `(∑_S w) ‖Φ‖²`. -/
theorem nx_weighted_le {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ)
    {w : (Fin N → Mom D) → ℝ} (hw : ∀ p, 0 ≤ w p) :
    ∑' p, w p * ‖Φ p‖ ^ 2 ≤ (∑ p ∈ S, w p) * normL2SqN Φ := by
  rw [hΦ.tsum_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (nx_norm_coeff_le Φ hΦ.memL2N p) (hw p)

section NeZero

variable [NeZero N]

/-! ## Coefficient bounds for the Hamiltonian -/

omit [NeZero N] in
/-- One coefficient of the interaction: `‖(V_ee Φ)^(p⃗)‖ ≤ N² ‖V̂_ee‖₂ ‖Φ‖₂`. -/
theorem nx_norm_coeff_veeAct_le {Vee : Fn D} (hV : Summable fun q => ‖Vee q‖ ^ 2) {Φ : Wf N D}
    (hΦ : MemL2N Φ) (p : Fin N → Mom D) :
    ‖veeAct Vee Φ p‖ ≤ N * N * (√(∑' q, ‖Vee q‖ ^ 2) * √(normL2SqN Φ)) := by
  rw [veeAct]
  have hjk : ∀ j k : Fin N, ‖if j < k then ∑' q, Vee q * Φ (Function.update
      (Function.update p j (p j - q)) k (p k + q)) else 0‖
      ≤ √(∑' q, ‖Vee q‖ ^ 2) * √(normL2SqN Φ) := by
    intro j k
    split_ifs with h
    · rw [← Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le (nx_norm_slice_sq_le hV hΦ (nx_update2_injective p h))
    · simp only [norm_zero]; positivity
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => hjk j k)).trans_eq ?_
  simp [mul_assoc]

/-- `K_S = ∑_{p⃗ ∈ S} |p⃗|²`, a bound for `|p⃗|²` on `S`. -/
noncomputable def nxKS (S : Finset (Fin N → Mom D)) : ℝ := ∑ p ∈ S, kSqN p

omit [NeZero N] in
theorem nx_kSqN_le_KS {S : Finset (Fin N → Mom D)} {p : Fin N → Mom D} (hp : p ∈ S) :
    kSqN p ≤ nxKS S :=
  Finset.single_le_sum (f := kSqN) (fun q _ => kSqN_nonneg q) hp

omit [NeZero N] in
theorem nx_KS_nonneg (S : Finset (Fin N → Mom D)) : 0 ≤ nxKS S :=
  Finset.sum_nonneg fun q _ => kSqN_nonneg q

omit [NeZero N] in
/-- One coefficient of `H_W Φ` at `p⃗ ∈ S`. -/
theorem nx_norm_coeff_hamAct_le {Vee W : Fn D} (hV : Summable fun q => ‖Vee q‖ ^ 2)
    (hW : Summable fun q => ‖W q‖ ^ 2) {Φ : Wf N D} (hΦ : MemL2N Φ)
    {S : Finset (Fin N → Mom D)} {p : Fin N → Mom D} (hp : p ∈ S) :
    ‖hamAct Vee W Φ p‖ ≤ (nxKS S + N * √(∑' q, ‖W q‖ ^ 2) + N * N * √(∑' q, ‖Vee q‖ ^ 2))
      * √(normL2SqN Φ) := by
  have h1 : ‖kinAct Φ p‖ ≤ nxKS S * √(normL2SqN Φ) := by
    rw [kinAct, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSqN_nonneg p)]
    exact mul_le_mul (nx_kSqN_le_KS hp) (Real.le_sqrt_of_sq_le (nx_norm_coeff_le Φ hΦ p))
      (norm_nonneg _) (nx_KS_nonneg S)
  have h2 := nx_norm_coeff_potAct_le hW hΦ p
  have h3 := nx_norm_coeff_veeAct_le hV hΦ p
  simp only [hamAct, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  nlinarith

omit [NeZero N] in
theorem nx_potAct_sub_left {W W' : Fn D} (hW : Summable fun q => ‖W q‖ ^ 2)
    (hW' : Summable fun q => ‖W' q‖ ^ 2) {Φ : Wf N D} (hΦ : MemL2N Φ) :
    potAct W Φ - potAct W' Φ = potAct (W - W') Φ :=
  (ne_potAct_sub_left hW hW' hΦ).symm

omit [NeZero N] in
/-- The norm of a restriction with bounded coefficients. -/
theorem nx_norm_res_le_card {S : Finset (Fin N → Mom D)} {Y : Wf N D} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ S, ‖Y p‖ ≤ c) : ‖nxRes S Y‖ ≤ √(S.card) * c := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (nxRes S Y))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ i : S, ‖nxRes S Y i‖ ^ 2 ≤ ∑ _i : S, c ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i.1 i.2) 2
    _ = S.card * c ^ 2 := by simp

/-! ## The truncated generator -/

/-- The truncated generator `x ↦ -i P_S H_W x` on `ℂ^S`. -/
noncomputable def nxLin (Vee : Fn D) (S : Finset (Fin N → Mom D)) (W : Fn D) (x : NxE S) :
    NxE S :=
  nxRes S (-I • hamAct Vee W (nxExt S x))

omit [NeZero N] in
theorem nx_norm_ext_sub {S : Finset (Fin N → Mom D)} (x y : NxE S) :
    √(normL2SqN (nxExt S x - nxExt S y)) = ‖x - y‖ := by
  rw [← nxExt_sub, ← nx_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [NeZero N] in
theorem nx_norm_ext {S : Finset (Fin N → Mom D)} (x : NxE S) :
    √(normL2SqN (nxExt S x)) = ‖x‖ := by
  rw [← nx_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [NeZero N] in
/-- **The Lipschitz bound for the truncated generator.** -/
theorem nx_lin_sub_le {Vee : Fn D} (hVee : VeeAssumption Vee) {S : Finset (Fin N → Mom D)}
    {W W' : Fn D} (hW : MemL2 W) (hW' : MemL2 W') (x x' : NxE S) :
    ‖nxLin Vee S W x - nxLin Vee S W' x'‖ ≤ √(S.card) *
      ((nxKS S + N * √(normL2Sq W) + N * N * √(normL2Sq Vee)) * ‖x - x'‖
        + N * √(normL2Sq (W - W')) * ‖x'‖) := by
  have hV := hVee.summable_sq
  have hx := (nx_supp_ext x).memL2N
  have hx' := (nx_supp_ext x').memL2N
  have hWW : MemL2 (W - W') := summable_weighted_sub (w := fun _ => 1) (fun _ => zero_le_one)
    (hW.congr fun _ => (one_mul _).symm) (hW'.congr fun _ => (one_mul _).symm) |>.congr
      fun _ => one_mul _
  have heq : hamAct Vee W (nxExt S x) - hamAct Vee W' (nxExt S x')
      = hamAct Vee W (nxExt S x - nxExt S x') + potAct (W - W') (nxExt S x') := by
    rw [hamAct_sub hV hW hx hx', ← nx_potAct_sub_left hW hW' hx']
    simp only [hamAct]
    abel
  have hdiff : nxLin Vee S W x - nxLin Vee S W' x'
      = nxRes S (-I • (hamAct Vee W (nxExt S x - nxExt S x') + potAct (W - W') (nxExt S x'))) := by
    rw [nxLin, nxLin, ← nxRes_sub, ← smul_sub, heq]
  rw [hdiff]
  have hK := nx_KS_nonneg S
  refine nx_norm_res_le_card (by positivity) fun p hp => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← nx_norm_ext_sub]
    exact nx_norm_coeff_hamAct_le hV hW (hx.sub hx') hp
  · rw [← nx_norm_ext, mul_assoc]
    exact nx_norm_coeff_potAct_le hWW hx' p

/-- **The truncated field is norm preserving**: `Re ⟨x, -i P_S H_W x⟩ = 0` for real `W ∈ H²`. -/
theorem nx_re_inner_lin (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {S : Finset (Fin N → Mom D)} {W : Fn D} (hWr : IsReal W) (hW : MemHs 2 W) (x : NxE S) :
    (inner ℂ x (nxLin Vee S W x)).re = 0 := by
  set a := nxExt S x
  have ha : NxSupp S a := nx_supp_ext x
  set b : Wf N D := -I • hamAct Vee W a with hb
  have hHa : MemL2N (hamAct Vee W a) := by
    obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
    have hk : MemL2N (kinAct a) := by
      have hs : NxSupp S (kinAct a) := fun p hp => by simp [kinAct, ha p hp]
      exact hs.memL2N
    exact (hk.add (rg_potAct_memL2N hD hW (ha.memHsN 2))).add (hv a (ha.memHsN 1)).1
  have hbL : MemL2N b := by
    rw [hb]
    exact hHa.congr fun p => by simp
  have hIb : I • b = hamAct Vee W a := by
    rw [hb, smul_smul]; simp
  have h := fb_pairS_zero_of_ham hD hVee hWr (memHs_mono (Nat.zero_le _) hW) (ha.memHsN 2) hbL hIb
  have e1 : inner ℂ x (nxLin Vee S W x) = pairS 0 a b := by
    rw [nxLin, nx_inner_res]
    simp only [innerN, pairS, add_zero, hb]
    rfl
  have e2 : pairS 0 b a = conj (pairS 0 a b) := by
    simp only [pairS, add_zero, Complex.conj_tsum, map_mul, Complex.conj_conj]
    exact tsum_congr fun p => mul_comm _ _
  rw [e1]
  rw [e2] at h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
  linarith

/-! ## Global solutions -/

/-- **Global existence and uniqueness for the truncated equation** `x' = -i P_S H_{G(t,x)} x`
on `[0,T]`, for `G` real, in `H²`, locally Lipschitz in `x` uniformly in `t` and continuous in `t`
(in `L²`). -/
theorem nx_ode_exists (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {S : Finset (Fin N → Mom D)} {G : ℝ → NxE S → Fn D}
    (hGm : ∀ t x, MemHs 2 (G t x)) (hGr : ∀ t x, IsReal (G t x))
    (hG1 : ∀ R : ℝ, ∃ L ≥ 0, ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (G t x - G t y) ≤ L * ‖x - y‖ ^ 2)
    (hG2 : ∀ R : ℝ, ∃ M ≥ 0, ∀ t x, ‖x‖ ≤ R → normL2Sq (G t x) ≤ M)
    (hG3 : ∀ x t₀, Tendsto (fun t => normL2Sq (G t x - G t₀ x)) (𝓝 t₀) (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : NxE S) :
    ∃ ψ : ℝ → NxE S, ψ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (nxLin Vee S (G t (ψ t)) (ψ t)) (Icc 0 T) t) ∧
      ∀ φ : ℝ → NxE S, φ 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (G t (φ t)) (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  have hGL : ∀ t x, MemL2 (G t x) := fun t x => (hGm t x).memL2
  have hGsub : ∀ t x t' x', MemL2 (G t x - G t' x') := fun t x t' x' =>
    (summable_weighted_sub (w := fun _ => 1) (fun _ => zero_le_one)
      ((hGL t x).congr fun _ => (one_mul _).symm) ((hGL t' x').congr fun _ => (one_mul _).symm)
      ).congr fun _ => one_mul _
  set A : ℝ := nxKS S + N * N * √(normL2Sq Vee) with hA
  have hA0 : 0 ≤ A := by have := nx_KS_nonneg S; positivity
  set sS : ℝ := √(S.card) with hsS
  have hsS0 : 0 ≤ sS := Real.sqrt_nonneg _
  -- the bound used for continuity and the Lipschitz property
  have key : ∀ R : ℝ, ∃ L ≥ 0, ∃ M ≥ 0, ∀ t x t' x', ‖x‖ ≤ R → ‖x'‖ ≤ R →
      ‖nxLin Vee S (G t x) x - nxLin Vee S (G t' x') x'‖
        ≤ sS * ((A + N * √M) * ‖x - x'‖ + N * √(2 * L * ‖x - x'‖ ^ 2
          + 2 * normL2Sq (G t x' - G t' x')) * ‖x'‖) := by
    intro R
    obtain ⟨L, hL0, hL⟩ := hG1 R
    obtain ⟨M, hM0, hM⟩ := hG2 R
    refine ⟨L, hL0, M, hM0, fun t x t' x' hx hx' => ?_⟩
    refine (nx_lin_sub_le hVee (hGL t x) (hGL t' x') x x').trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hsS0
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := Real.sqrt_le_sqrt (hM t x hx)
      rw [hA]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (Nat.cast_nonneg N)) (norm_nonneg _)
      refine (nx_normL2Sq_sub_le (hGsub t x t x') (hGsub t x' t' x')).trans ?_
      have := hL t x x' hx hx'
      linarith
  refine ForMathlib.exists_unique_global_of_norm_preserving (F := fun t x => nxLin Vee S (G t x) x)
    ?_ hT ?_ (fun t x => nx_re_inner_lin hD hVee (hGr t x) (hGm t x) x) x₀
  · -- continuity
    refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀'⟩ => ?_
    obtain ⟨L, hL0, M, hM0, hb⟩ := key (‖x₀'‖ + 1)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hx : Tendsto (fun p : ℝ × NxE S => ‖p.2 - x₀'‖) (𝓝 (t₀, x₀')) (𝓝 0) := by
      have := ((continuous_snd (X := ℝ) (Y := NxE S)).sub
        (continuous_const (y := x₀'))).norm.tendsto (t₀, x₀')
      simpa using this
    have hG : Tendsto (fun p : ℝ × NxE S => normL2Sq (G p.1 x₀' - G t₀ x₀')) (𝓝 (t₀, x₀'))
        (𝓝 0) := (hG3 x₀' t₀).comp continuous_fst.continuousAt
    have hlim : Tendsto (fun p : ℝ × NxE S => sS * ((A + N * √M) * ‖p.2 - x₀'‖
        + N * √(2 * L * ‖p.2 - x₀'‖ ^ 2 + 2 * normL2Sq (G p.1 x₀' - G t₀ x₀')) * ‖x₀'‖))
        (𝓝 (t₀, x₀')) (𝓝 0) := by
      have h1 := ((hx.pow 2).const_mul (2 * L)).add (hG.const_mul 2)
      have h2 := (h1.sqrt.const_mul (N : ℝ)).mul_const ‖x₀'‖
      have h3 := ((hx.const_mul (A + N * √M)).add h2).const_mul sS
      simpa using h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    have hev : ∀ᶠ p : ℝ × NxE S in 𝓝 (t₀, x₀'), ‖p.2‖ ≤ ‖x₀'‖ + 1 := by
      have := (continuous_snd.norm.tendsto (t₀, x₀')).eventually
        (eventually_le_nhds (show ‖x₀'‖ < ‖x₀'‖ + 1 by linarith))
      exact this
    filter_upwards [hev] with p hp
    exact hb p.1 p.2 t₀ x₀' hp (by linarith)
  · -- local Lipschitz
    intro R
    obtain ⟨L, hL0, M, hM0, hb⟩ := key R
    refine ⟨Real.toNNReal (sS * (A + N * √M + N * √(2 * L) * R)), fun t _ => ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [mem_closedBall_zero_iff] at hx hy
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by
      have hR : 0 ≤ R := (norm_nonneg _).trans hx
      positivity)]
    refine (hb t x t y hx hy).trans ?_
    simp only [sub_self]
    have hz : normL2Sq (0 : Fn D) = 0 := by simp [normL2Sq]
    rw [hz, mul_zero, add_zero, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    have hR : ‖y‖ ≤ R := hy
    have : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h2 : (N : ℝ) * (√(2 * L) * ‖x - y‖) * ‖y‖ ≤ N * √(2 * L) * R * ‖x - y‖ := by
      have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ N * √(2 * L) * ‖x - y‖)
      nlinarith
    nlinarith

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
