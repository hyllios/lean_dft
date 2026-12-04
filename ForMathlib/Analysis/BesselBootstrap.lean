/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.MeasureTheory.Young
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Bootstrap for convolution equations with integrable singular kernels

Stage K4 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`), stated abstractly. On a real inner
product space of dimension `n ≥ 2`, let `G` (scalar) and `K` (vector) be kernels in `L^q` for
every `1 ≤ q < n/(n-1)` (the integrability of the Bessel kernel and its gradient). If
`u = f ⋆ G`, `v = f ⋆ K`, `u, v ∈ L²` and `|f| ≤ A (|u| + |v|)`, then `u, v, f ∈ L^∞`, and
`f ⋆ G`, `f ⋆ K` are bounded and continuous.

The proof raises the integrability with Young's inequality (`ForMathlib.memLp_convolution_young`)
along `p_k = 2n/(n - k)`, `k = 0, …, n - 1`, with the fixed kernel exponent
`q₀ = 2n/(2n - 1) < n/(n - 1)`. At `p = 2n` the exponents `2n` and `q₀` are conjugate, and the
convolution is bounded (`eNorm_convolution_le`) and continuous (approximation of `f` by continuous
functions with compact support).

Convolutions are written data first: `f ⋆[lsmul ℝ ℝ] G (x) = ∫ f(t) G(x - t) dt`.

## Main results

* `ForMathlib.exists_bound_convolution_of_holderConjugate`,
  `ForMathlib.continuous_convolution_of_holderConjugate`: the conjugate endpoint.
* `ForMathlib.bootstrap_convolution`: **the bootstrap** (K4.2–K4.3).
* `ForMathlib.norm_sub_kernel_le`, `ForMathlib.holder_convolution`: **Hölder continuity** (K4.4).
  If `‖K x‖ ≤ C ‖x‖^{1-n} e^{-c‖x‖}` and `‖K x - K x'‖ ≤ C ‖x - x'‖ ‖x‖^{-n} e^{-c‖x‖}` for
  `‖x - x'‖ ≤ ‖x‖/2`, and `f` is bounded, then `f ⋆ K` is `α`-Hölder for every `0 < α < 1`.
  The proof bounds `‖K z - K(z + h)‖ ≤ 4C ‖h‖^α (W(z) + W(z + h))` with the integrable weight
  `W(w) = ‖w‖^{1-n-α} e^{-(c/2)‖w‖}`.
-/

namespace ForMathlib

open MeasureTheory ENNReal Filter Topology Module
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Endpoint

variable {E' F : Type*} [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedSpace ℝ E']
  [NormedSpace ℝ F] (L : ℝ →L[ℝ] E' →L[ℝ] F)

/-- At conjugate exponents the convolution is bounded. -/
theorem exists_bound_convolution_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : E → ℝ} {g : E → E'} (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal q)) :
    ∃ C, ∀ x, ‖(f ⋆[L] g) x‖ ≤ C := by
  have := hpq.ennrealOfReal
  set M := ‖L‖ₑ * eLpNorm f (ENNReal.ofReal p) * eLpNorm g (ENNReal.ofReal q)
  have hM : M ≠ ⊤ := mul_ne_top (mul_ne_top eNorm_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top
  refine ⟨M.toReal, fun x => ?_⟩
  have h := eNorm_convolution_le (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) L
    hf.aestronglyMeasurable hg.aestronglyMeasurable x
  rw [← ofReal_norm] at h
  exact (ofReal_le_iff_le_toReal hM).mp h

/-- At conjugate exponents with `p < ∞` the convolution is continuous. -/
theorem continuous_convolution_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : E → ℝ} {g : E → E'} (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal q)) :
    Continuous (f ⋆[L] g) := by
  have := hpq.ennrealOfReal
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hgloc : LocallyIntegrable g volume :=
    hg.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hq1)
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  -- choose `φ` continuous with compact support and `‖L‖ ‖f - φ‖_p ‖g‖_q < ε`
  obtain ⟨D, hD_def⟩ : ∃ D, D = ‖L‖ₑ * eLpNorm g (ENNReal.ofReal q) + 1 := ⟨_, rfl⟩
  have hD : D ≠ ⊤ := by
    rw [hD_def]; exact add_ne_top.mpr ⟨mul_ne_top eNorm_ne_top hg.eLpNorm_ne_top, one_ne_top⟩
  have hD0 : D ≠ 0 := by rw [hD_def]; simp
  have hδ : ENNReal.ofReal (ε / 2) / D ≠ 0 := by
    simp only [ne_eq, ENNReal.div_eq_zero_iff, ofReal_eq_zero, not_or, not_le]
    exact ⟨by linarith, hD⟩
  obtain ⟨φ, hφc, hφ, hφcont, hφL⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ofReal_ne_top hδ
  refine ⟨φ ⋆[L] g, hφc.continuous_convolution_left L hφcont hgloc, fun x => hεU ?_⟩
  -- `f ⋆ g = (f - φ) ⋆ g + φ ⋆ g`
  have hex1 : ConvolutionExistsAt (f - φ) g x L volume :=
    ConvolutionExists.of_memLp_memLp L (hf.sub hφL) hg x
  have hex2 : ConvolutionExistsAt φ g x L volume := ConvolutionExists.of_memLp_memLp L hφL hg x
  have hsplit := hex1.add_distrib hex2
  rw [sub_add_cancel] at hsplit
  rw [hsplit, dist_eq_norm, add_sub_cancel_right]
  have h := eNorm_convolution_le (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) L
    (hf.sub hφL).aestronglyMeasurable hg.aestronglyMeasurable x
  have h1 : ‖L‖ₑ * eLpNorm (f - φ) (ENNReal.ofReal p) * eLpNorm g (ENNReal.ofReal q) ≤
      eLpNorm (f - φ) (ENNReal.ofReal p) * D := by
    rw [mul_comm ‖L‖ₑ, mul_assoc, hD_def]
    exact mul_le_mul_right le_self_add _
  have h2 : eLpNorm (f - φ) (ENNReal.ofReal p) * D ≤ ENNReal.ofReal (ε / 2) := by
    have h3 : eLpNorm (f - φ) (ENNReal.ofReal p) * D ≤ ENNReal.ofReal (ε / 2) / D * D :=
      mul_le_mul' hφ le_rfl
    rwa [ENNReal.div_mul_cancel hD0 hD] at h3
  have hb := (h.trans h1).trans h2
  rw [← ofReal_norm] at hb
  have := (ofReal_le_ofReal_iff (by linarith)).mp hb
  linarith

end Endpoint

/-! ### The bootstrap -/

/-- The fixed kernel exponent `q₀ = 2n/(2n - 1)`. -/
noncomputable def kernelExp (n : ℕ) : ℝ := 2 * n / (2 * n - 1)

/-- The integrability ladder `p_k = 2n/(n - k)`. -/
noncomputable def ladderExp (n k : ℕ) : ℝ := 2 * n / (n - k)

lemma kernelExp_lt {n : ℕ} (hn : 2 ≤ n) : kernelExp n < n / (n - 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold kernelExp
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma one_le_kernelExp {n : ℕ} (hn : 2 ≤ n) : 1 ≤ kernelExp n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold kernelExp
  rw [le_div_iff₀ (by linarith)]; linarith

lemma holderConjugate_ladder_last {n : ℕ} (hn : 2 ≤ n) :
    (ladderExp n (n - 1)).HolderConjugate (kernelExp n) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : ladderExp n (n - 1) = 2 * n := by
    unfold ladderExp
    rw [Nat.cast_sub (by omega), Nat.cast_one]; simp
  rw [hl]
  have hk : kernelExp n = Real.conjExponent (2 * n) := by
    unfold kernelExp Real.conjExponent; rfl
  rw [hk]
  exact Real.HolderConjugate.conjExponent (by linarith)

/-- **The bootstrap** (K4.2–K4.3). Let `n = dim E ≥ 2`, and let the kernels `G` (scalar) and `K`
(vector) be in `L^q` for every `1 ≤ q < n/(n-1)`. Suppose `u, v ∈ L²`, `f` is a.e. strongly
measurable with `|f| ≤ A (|u| + |v|)` a.e., `u = f ⋆ G` and `v = f ⋆ K` a.e. Then `u, v, f ∈ L^∞`,
and `f ⋆ G`, `f ⋆ K` are bounded and continuous. -/
theorem bootstrap_convolution (hn : 2 ≤ finrank ℝ E) {G : E → ℝ} {K : E → E}
    (hG : ∀ q : ℝ, 1 ≤ q → q < finrank ℝ E / (finrank ℝ E - 1) → MemLp G (ENNReal.ofReal q))
    (hK : ∀ q : ℝ, 1 ≤ q → q < finrank ℝ E / (finrank ℝ E - 1) → MemLp K (ENNReal.ofReal q))
    {u : E → ℝ} {v : E → E} {f : E → ℝ} {A : ℝ} (hu : MemLp u 2) (hv : MemLp v 2)
    (hf : AEStronglyMeasurable f) (hfb : ∀ᵐ x, ‖f x‖ ≤ A * (‖u x‖ + ‖v x‖))
    (huG : u =ᵐ[volume] f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G)
    (hvK : v =ᵐ[volume] f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) :
    MemLp u ⊤ ∧ MemLp v ⊤ ∧ MemLp f ⊤ ∧
      Continuous (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) ∧
      Continuous (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) ∧
      (∃ C, ∀ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x‖ ≤ C) ∧
      (∃ C, ∀ x, ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) x‖ ≤ C) := by
  set n := finrank ℝ E
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set q₀ := kernelExp n
  have hG₀ := hG q₀ (one_le_kernelExp hn) (kernelExp_lt hn)
  have hK₀ := hK q₀ (one_le_kernelExp hn) (kernelExp_lt hn)
  -- `f ∈ L^p` whenever `u, v ∈ L^p`
  have hfp : ∀ {p : ℝ≥0∞}, MemLp u p → MemLp v p → MemLp f p := fun hup hvp =>
    ((hup.norm.add hvp.norm).const_mul A).of_le hf (hfb.mono fun x hx => by
      refine hx.trans (le_trans (le_abs_self _) ?_)
      simp [Real.norm_eq_abs])
  -- the ladder
  have hladder : ∀ k : ℕ, k ≤ n - 1 →
      MemLp u (ENNReal.ofReal (ladderExp n k)) ∧ MemLp v (ENNReal.ofReal (ladderExp n k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : ENNReal.ofReal (ladderExp n 0) = 2 := by
        unfold ladderExp; simp only [Nat.cast_zero, sub_zero]
        rw [mul_div_assoc, div_self (by linarith), mul_one]; simp
      rw [this]; exact ⟨hu, hv⟩
    | succ k ih =>
      intro hk
      obtain ⟨huk, hvk⟩ := ih (by omega)
      have hfk := hfp huk hvk
      have hnk : (0 : ℝ) < n - (k + 1) := by
        have : k + 1 < n := by omega
        have : ((k + 1 : ℕ) : ℝ) < n := by exact_mod_cast this
        push_cast at this; linarith
      have hp1 : 1 ≤ ladderExp n k := by
        unfold ladderExp; rw [le_div_iff₀ (by linarith)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hr : 0 < ladderExp n (k + 1) := by
        unfold ladderExp; push_cast; positivity
      have hexp : 1 / ladderExp n k + 1 / q₀ = 1 + 1 / ladderExp n (k + 1) := by
        simp only [ladderExp, q₀, kernelExp]; push_cast
        field_simp
        ring
      refine ⟨(memLp_convolution_young _ hfk hG₀ hp1 (one_le_kernelExp hn) hr hexp).ae_eq
        huG.symm, (memLp_convolution_young _ hfk hK₀ hp1 (one_le_kernelExp hn) hr hexp).ae_eq
        hvK.symm⟩
  obtain ⟨hun, hvn⟩ := hladder (n - 1) le_rfl
  have hfn := hfp hun hvn
  have hconj := holderConjugate_ladder_last hn
  obtain ⟨CG, hCG⟩ :=
    exists_bound_convolution_of_holderConjugate (ContinuousLinearMap.lsmul ℝ ℝ) hconj hfn hG₀
  obtain ⟨CK, hCK⟩ := exists_bound_convolution_of_holderConjugate
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hconj hfn hK₀
  have huinf : MemLp u ⊤ := by
    refine memLp_top_of_bound hu.aestronglyMeasurable CG ?_
    filter_upwards [huG] with x hx; rw [hx]; exact hCG x
  have hvinf : MemLp v ⊤ := by
    refine memLp_top_of_bound hv.aestronglyMeasurable CK ?_
    filter_upwards [hvK] with x hx; rw [hx]; exact hCK x
  exact ⟨huinf, hvinf, hfp huinf hvinf,
    continuous_convolution_of_holderConjugate (ContinuousLinearMap.lsmul ℝ ℝ) hconj hfn hG₀,
    continuous_convolution_of_holderConjugate
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hconj hfn hK₀, ⟨CG, hCG⟩, ⟨CK, hCK⟩⟩

/-! ### Hölder continuity (K4.4) -/

section Holder

variable [Nontrivial E]

/-- The weight `W(w) = ‖w‖^{1-n-α} e^{-β‖w‖}`. -/
noncomputable def holderWeight (n α β : ℝ) (w : E) : ℝ :=
  ‖w‖ ^ (1 - n - α) * Real.exp (-(β * ‖w‖))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
lemma holderWeight_nonneg (n α β : ℝ) (w : E) : 0 ≤ holderWeight n α β w := by
  unfold holderWeight; positivity

lemma integrable_holderWeight {α β : ℝ} (hα : α < 1) (hβ : 0 < β) :
    Integrable (holderWeight (finrank ℝ E : ℝ) α β : E → ℝ) := by
  have hn1 : 1 ≤ finrank ℝ E := Module.finrank_pos
  refine (integrable_fun_norm_addHaar (volume : Measure E)
    (f := fun y : ℝ => y ^ (1 - (finrank ℝ E : ℝ) - α) * Real.exp (-(β * y)))).mpr ?_
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -α) (b := β) (by linarith)
    one_pos hβ
  refine hI.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy : 0 < y := hy
  simp only [smul_eq_mul, Real.rpow_one, neg_mul]
  rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hy, Nat.cast_sub hn1, Nat.cast_one]
  ring_nf

variable {K : E → E} {C c : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- **The kernel-difference bound**: `‖K z - K(z + h)‖ ≤ 4C ‖h‖^α (W(z) + W(z + h))`, with
`W = holderWeight n α (c/2)`, for `z ≠ 0`, `z + h ≠ 0` and `0 < α ≤ 1`. -/
theorem norm_sub_kernel_le (hC : 0 ≤ C) (hc : 0 < c)
    (hK1 : ∀ x : E, x ≠ 0 → ‖K x‖ ≤ C * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) * Real.exp (-(c * ‖x‖)))
    (hK2 : ∀ x x' : E, x ≠ 0 → ‖x - x'‖ ≤ ‖x‖ / 2 →
      ‖K x - K x'‖ ≤ C * ‖x - x'‖ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * Real.exp (-(c * ‖x‖)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z h : E} (hz : z ≠ 0) (hzh : z + h ≠ 0) :
    ‖K z - K (z + h)‖ ≤ 4 * C * ‖h‖ ^ α *
      (holderWeight (finrank ℝ E) α (c / 2) z + holderWeight (finrank ℝ E) α (c / 2) (z + h)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set W := holderWeight (E := E) n α (c / 2)
  have hW0 : ∀ w, 0 ≤ W w := holderWeight_nonneg n α (c / 2)
  have hh0 : 0 ≤ ‖h‖ ^ α := by positivity
  have hexp : ∀ w : E, Real.exp (-(c * ‖w‖)) ≤ Real.exp (-(c / 2 * ‖w‖)) := fun w => by
    gcongr; nlinarith [norm_nonneg w]
  by_cases hin : ‖z‖ < 2 * ‖h‖
  · -- inner region: both terms are small
    have hw : ∀ w : E, w ≠ 0 → ‖w‖ ≤ 3 * ‖h‖ → ‖K w‖ ≤ 3 * C * ‖h‖ ^ α * W w := by
      intro w hw0 hw3
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hsplit : ‖w‖ ^ (1 - n) = ‖w‖ ^ α * ‖w‖ ^ (1 - n - α) := by
        rw [← Real.rpow_add hwp]; ring_nf
      have h3 : ‖w‖ ^ α ≤ 3 * ‖h‖ ^ α := by
        calc ‖w‖ ^ α ≤ (3 * ‖h‖) ^ α := Real.rpow_le_rpow hwp.le hw3 hα0.le
          _ = 3 ^ α * ‖h‖ ^ α := Real.mul_rpow (by norm_num) (norm_nonneg _)
          _ ≤ 3 * ‖h‖ ^ α := by
              gcongr
              calc (3 : ℝ) ^ α ≤ 3 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
                _ = 3 := Real.rpow_one 3
      calc ‖K w‖ ≤ C * ‖w‖ ^ (1 - n) * Real.exp (-(c * ‖w‖)) := hK1 w hw0
        _ = C * ‖w‖ ^ α * (‖w‖ ^ (1 - n - α) * Real.exp (-(c * ‖w‖))) := by
            rw [hsplit]; ring
        _ ≤ C * (3 * ‖h‖ ^ α) * (‖w‖ ^ (1 - n - α) * Real.exp (-(c / 2 * ‖w‖))) := by
            gcongr; linarith
        _ = 3 * C * ‖h‖ ^ α * W w := by simp only [W, holderWeight]; ring
    have h1 := hw z hz (by linarith [norm_nonneg h])
    have h2 := hw (z + h) hzh (by linarith [norm_add_le z h])
    calc ‖K z - K (z + h)‖ ≤ ‖K z‖ + ‖K (z + h)‖ := norm_sub_le _ _
      _ ≤ 3 * C * ‖h‖ ^ α * W z + 3 * C * ‖h‖ ^ α * W (z + h) := add_le_add h1 h2
      _ ≤ 4 * C * ‖h‖ ^ α * (W z + W (z + h)) := by
          have := hW0 z; have := hW0 (z + h)
          nlinarith [mul_nonneg hC hh0]
  · -- outer region: the difference bound
    push Not at hin
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hd := hK2 z (z + h) hz (by
      rw [sub_add_cancel_left, norm_neg]; linarith)
    rw [sub_add_cancel_left, norm_neg] at hd
    have hratio : ‖h‖ / ‖z‖ ≤ (‖h‖ / ‖z‖) ^ α := by
      have h01 : ‖h‖ / ‖z‖ ≤ 1 := by rw [div_le_one hzp]; linarith [norm_nonneg h]
      rcases (div_nonneg (norm_nonneg h) hzp.le).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne']
      calc ‖h‖ / ‖z‖ = (‖h‖ / ‖z‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (‖h‖ / ‖z‖) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos h01 hα1
    have key : ‖h‖ * ‖z‖ ^ (-n) ≤ ‖h‖ ^ α * ‖z‖ ^ (1 - n - α) := by
      have e1 : ‖h‖ * ‖z‖ ^ (-n) = ‖h‖ / ‖z‖ * ‖z‖ ^ (1 - n) := by
        rw [show (1 : ℝ) - n = 1 + -n by ring, Real.rpow_add hzp, Real.rpow_one]
        field_simp
      have e2 : (‖h‖ / ‖z‖) ^ α * ‖z‖ ^ (1 - n) = ‖h‖ ^ α * ‖z‖ ^ (1 - n - α) := by
        rw [Real.div_rpow (norm_nonneg _) hzp.le, Real.rpow_sub hzp (1 - n) α]
        ring
      rw [e1, ← e2]
      gcongr
    calc ‖K z - K (z + h)‖ ≤ C * ‖h‖ * ‖z‖ ^ (-n) * Real.exp (-(c * ‖z‖)) := hd
      _ = C * (‖h‖ * ‖z‖ ^ (-n)) * Real.exp (-(c * ‖z‖)) := by ring
      _ ≤ C * (‖h‖ ^ α * ‖z‖ ^ (1 - n - α)) * Real.exp (-(c / 2 * ‖z‖)) := by
          gcongr; linarith
      _ = C * ‖h‖ ^ α * W z := by simp only [W, holderWeight]; ring
      _ ≤ 4 * C * ‖h‖ ^ α * (W z + W (z + h)) := by
          have := hW0 z; have := hW0 (z + h)
          nlinarith [mul_nonneg hC hh0]

/-- **Hölder continuity of `f ⋆ K`** (K4.4): under the kernel bounds of `norm_sub_kernel_le`,
for `K` integrable and `f` essentially bounded, `f ⋆ K` is `α`-Hölder for every `0 < α < 1`. -/
theorem holder_convolution (hC : 0 ≤ C) (hc : 0 < c) (hKi : Integrable K)
    (hK1 : ∀ x : E, x ≠ 0 → ‖K x‖ ≤ C * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) * Real.exp (-(c * ‖x‖)))
    (hK2 : ∀ x x' : E, x ≠ 0 → ‖x - x'‖ ≤ ‖x‖ / 2 →
      ‖K x - K x'‖ ≤ C * ‖x - x'‖ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * Real.exp (-(c * ‖x‖)))
    {f : E → ℝ} {B : ℝ} (hfm : AEStronglyMeasurable f) (hfB : ∀ᵐ t, ‖f t‖ ≤ B)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C', ∀ x x', ‖(f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) x -
      (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)] K) x'‖ ≤ C' * ‖x - x'‖ ^ α := by
  set L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  set W := holderWeight (E := E) (finrank ℝ E) α (c / 2)
  have hWi : Integrable W := integrable_holderWeight hα1 (by linarith)
  set B' := max B 0
  have hfB' : ∀ᵐ t, ‖f t‖ ≤ B' := hfB.mono fun t ht => ht.trans (le_max_left _ _)
  refine ⟨B' * (4 * C * (2 * ∫ w, W w)), fun x x' => ?_⟩
  set h := x' - x
  have hfinf : MemLp f ⊤ := memLp_top_of_bound hfm B' hfB'
  have hK1' : MemLp K 1 := memLp_one_iff_integrable.mpr hKi
  have hex : ∀ y, ConvolutionExistsAt f K y L volume := fun y =>
    ConvolutionExists.of_memLp_memLp L hfinf hK1' y
  -- the difference as one integral
  have hdiff : (f ⋆[L] K) x - (f ⋆[L] K) x' =
      ∫ t, f t • (K (x - t) - K (x' - t)) := by
    rw [convolution_def, convolution_def, ← integral_sub (hex x) (hex x')]
    congr 1; funext t; simp [L, smul_sub]
  have hg : Integrable (fun t => B' * ‖K (x - t) - K (x' - t)‖) :=
    ((hKi.comp_sub_left x).sub (hKi.comp_sub_left x')).norm.const_mul B'
  have hbound : ‖(f ⋆[L] K) x - (f ⋆[L] K) x'‖ ≤ ∫ t, B' * ‖K (x - t) - K (x' - t)‖ := by
    rw [hdiff]
    refine norm_integral_le_of_norm_le hg ?_
    filter_upwards [hfB'] with t ht
    rw [norm_smul]; gcongr
  have hshift : ∫ t, B' * ‖K (x - t) - K (x' - t)‖ = B' * ∫ z, ‖K z - K (z + h)‖ := by
    rw [integral_const_mul]
    congr 1
    have := integral_sub_left_eq_self (fun z => ‖K z - K (z + h)‖) volume x
    rw [← this]
    congr 1; funext t; simp only [h]; congr 3; abel
  have hae : ∀ᵐ z : E, z ≠ 0 ∧ z + h ≠ 0 := by
    have h1 : ∀ᵐ z : E, z ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    have h2 : ∀ᵐ z : E, z ≠ -h := by
      rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, fun hzh => hz2 (eq_neg_of_add_eq_zero_left hzh)⟩
  have hWh : Integrable (fun z => W (z + h)) := hWi.comp_add_right h
  have hint : ∫ z, ‖K z - K (z + h)‖ ≤ 4 * C * ‖h‖ ^ α * (2 * ∫ w, W w) := by
    calc ∫ z, ‖K z - K (z + h)‖
        ≤ ∫ z, 4 * C * ‖h‖ ^ α * (W z + W (z + h)) := by
          refine integral_mono_ae (hKi.sub (hKi.comp_add_right h)).norm
            ((hWi.add hWh).const_mul _) ?_
          filter_upwards [hae] with z hz
          exact norm_sub_kernel_le hC hc hK1 hK2 hα0 hα1.le hz.1 hz.2
      _ = 4 * C * ‖h‖ ^ α * (2 * ∫ w, W w) := by
          rw [integral_const_mul, integral_add hWi hWh, integral_add_right_eq_self W h]
          ring
  have hB'0 : 0 ≤ B' := le_max_right _ _
  calc ‖(f ⋆[L] K) x - (f ⋆[L] K) x'‖ ≤ B' * ∫ z, ‖K z - K (z + h)‖ := hbound.trans hshift.le
    _ ≤ B' * (4 * C * ‖h‖ ^ α * (2 * ∫ w, W w)) := by gcongr
    _ = B' * (4 * C * (2 * ∫ w, W w)) * ‖x - x'‖ ^ α := by
        rw [show ‖h‖ = ‖x - x'‖ from norm_sub_rev _ _]; ring

end Holder

end ForMathlib
