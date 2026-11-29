/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import ForMathlib.Analysis.ODE.Linear

/-!
# Global solutions of norm-preserving ODEs in finite dimension

If `F : ℝ → E → E` on a finite-dimensional complex inner product space is continuous, locally
Lipschitz in the state uniformly for `t ∈ [0,T]`, and *norm preserving* (`Re ⟨ψ, F t ψ⟩ = 0`), then
`ψ' = F(t, ψ)` has a unique solution on all of `[0,T]` from every initial state, and `‖ψ(t)‖` is
constant. Local solutions exist by Picard–Lindelöf; since the norm is conserved they stay in a
fixed ball, so the local existence time is uniform and finitely many steps reach `T`.

This is the finite-dimensional step (Lemma 3.6) of Lauritsen–Lewin–Oldenburg, arXiv:2611.22942:
the spectrally truncated nonlinear Schrödinger equation `i∂ₜΨ_L = Π_L H_{U_{Ψ_L}} Π_L Ψ_L` is of
this form with `F(t, Ψ) = -i Π_L H_{U_Ψ(t)} Π_L Ψ` and a Hermitian generator, so
`Re ⟨Ψ, F⟩ = Im ⟨Ψ, H Ψ⟩ = 0`.

## Main results

* `ForMathlib.norm_sq_const_of_norm_preserving`: solutions conserve the norm.
* `ForMathlib.exists_unique_global_of_norm_preserving`: global existence and uniqueness on `[0,T]`.
-/

namespace ForMathlib

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A derivative within `Icc a b` at a point of `Ico a b` is also a right derivative. -/
lemma hasDerivWithinAt_Ici_of_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {f' : G} {a b t : ℝ} (hf : HasDerivWithinAt f f' (Icc a b) t)
    (ht : t ∈ Ico a b) : HasDerivWithinAt f f' (Ici t) t :=
  hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Every vector is a derivative within a singleton. -/
private lemma hasDerivWithinAt_singleton {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → G) (f' : G) (x : ℝ) : HasDerivWithinAt f f' {x} x := by
  rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton, Asymptotics.isLittleO_pure]
  simp

/-- **Picard–Lindelöf** (from Mathlib's proof), as a solution on `Icc tmin tmax` with derivatives
within that interval. -/
lemma exists_hasDerivWithinAt_of_isPicardLindelof {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {f : ℝ → G → G} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : G} {a L K : NNReal} (hf : IsPicardLindelof f t₀ x₀ a 0 L K) :
    ∃ α : ℝ → G, α t₀ = x₀ ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  have hx : x₀ ∈ closedBall x₀ ((0 : NNReal) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht ↦ ?_⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x₀ ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- One Picard–Lindelöf step on `[s, c] ⊆ [0, T]` from a state `x` whose unit ball lies in the ball
`closedBall 0 R` where `F` is `L`-Lipschitz and bounded by `M`, provided `M (c - s) ≤ 1`. -/
lemma exists_local_step_of_bound [FiniteDimensional ℂ E] {F : ℝ → E → E}
    (hcont : Continuous fun p : ℝ × E => F p.1 p.2) {T R M : ℝ} {L : NNReal}
    (hlip : ∀ t ∈ Icc 0 T, LipschitzOnWith L (F t) (closedBall 0 R))
    (hM : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : E) R, ‖F t x‖ ≤ M) (hM0 : 0 ≤ M)
    {s c : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c) (hcT : c ≤ T) (hstep : M * (c - s) ≤ 1)
    {x : E} (hx : ‖x‖ + 1 ≤ R) :
    ∃ α : ℝ → E, α s = x ∧ ∀ t ∈ Icc s c, HasDerivWithinAt α (F t (α t)) (Icc s c) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hball : closedBall x ((1 : NNReal) : ℝ) ⊆ closedBall (0 : E) R := by
    intro y hy
    rw [NNReal.coe_one, mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have hsub : Icc s c ⊆ Icc 0 T := Icc_subset_Icc hs hcT
  have hPL : IsPicardLindelof F (⟨s, left_mem_Icc.2 hsc⟩ : Icc s c) x 1 0 ⟨M, hM0⟩ L :=
    { lipschitzOnWith := fun t ht => (hlip t (hsub ht)).mono hball
      continuousOn := fun y _ =>
        (hcont.comp (Continuous.prodMk continuous_id continuous_const)).continuousOn
      norm_le := fun t ht y hy => hM t (hsub ht) y (hball hy)
      mul_max_le := by
        simp only [sub_self, max_eq_left (sub_nonneg.2 hsc), NNReal.coe_zero, sub_zero,
          NNReal.coe_one]
        exact hstep }
  exact exists_hasDerivWithinAt_of_isPicardLindelof hPL

/-- Solutions of a norm-preserving equation conserve `‖ψ‖²` on `[0,T]`. -/
theorem norm_sq_const_of_norm_preserving {F : ℝ → E → E} (hskew : ∀ t ψ, (inner ℂ ψ (F t ψ)).re = 0)
    {T : ℝ} {ψ : ℝ → E} (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (F t (ψ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ‖ψ s‖ ^ 2) 0 (Icc 0 T) s := by
    intro s hs
    have h := (hψ s hs).norm_sq
    have h0 : (2 : ℝ) * inner ℝ (ψ s) (F s (ψ s)) = 0 := by
      rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, hskew, mul_zero]
    rwa [h0] at h
  have hc : ContinuousOn (fun s => ‖ψ s‖ ^ 2) (Icc 0 T) := fun s hs =>
    (hd s hs).continuousWithinAt
  exact constant_of_has_deriv_right_zero hc fun s hs =>
    hasDerivWithinAt_Ici_of_Icc (hd s (Ico_subset_Icc_self hs)) hs

/-- **Lemma 3.6 (abstract)**: global existence and uniqueness on `[0,T]` for a continuous,
locally Lipschitz, norm-preserving vector field on a finite-dimensional complex inner product
space. -/
theorem exists_unique_global_of_norm_preserving [FiniteDimensional ℂ E] {F : ℝ → E → E}
    (hcont : Continuous fun p : ℝ × E => F p.1 p.2)
    {T : ℝ} (hT : 0 ≤ T)
    (hlip : ∀ R : ℝ, ∃ L : NNReal, ∀ t ∈ Icc 0 T, LipschitzOnWith L (F t) (closedBall 0 R))
    (hskew : ∀ t ψ, (inner ℂ ψ (F t ψ)).re = 0) (ψ₀ : E) :
    ∃ ψ : ℝ → E, ψ 0 = ψ₀ ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (F t (ψ t)) (Icc 0 T) t) ∧
      ∀ φ : ℝ → E, φ 0 = ψ₀ → (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (F t (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  set R : ℝ := ‖ψ₀‖ + 1 with hR
  obtain ⟨L, hL⟩ := hlip R
  -- a bound for `F` on the compact set `[0,T] × closedBall 0 R`
  obtain ⟨M₁, hM₁⟩ : ∃ M, ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : E) R, ‖F t x‖ ≤ M := by
    have hK : IsCompact (Icc 0 T ×ˢ closedBall (0 : E) R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M, fun t ht x hx => hM (t, x) ⟨ht, hx⟩⟩
  set M : ℝ := max M₁ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : E) R, ‖F t x‖ ≤ M := fun t ht x hx =>
    (hM₁ t ht x hx).trans (le_max_left _ _)
  set h : ℝ := 1 / (M + 1) with hh
  have hh0 : 0 < h := by positivity
  have hMh : M * h ≤ 1 := by
    rw [hh, mul_one_div, div_le_one (by positivity)]
    linarith
  -- solutions conserve the norm, hence stay in `closedBall 0 R`
  have hnorm : ∀ {b : ℝ} {φ : ℝ → E}, φ 0 = ψ₀ →
      (∀ t ∈ Icc 0 b, HasDerivWithinAt φ (F t (φ t)) (Icc 0 b) t) →
      ∀ t ∈ Icc 0 b, ‖φ t‖ = ‖ψ₀‖ := by
    intro b φ hφ0 hφ t ht
    have h2 := norm_sq_const_of_norm_preserving hskew hφ t ht
    rw [hφ0] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  -- existence on `[0, min T (n h)]` by induction on `n`
  have hstep : ∀ n : ℕ, ∃ ψ : ℝ → E, ψ 0 = ψ₀ ∧ ∀ t ∈ Icc 0 (min T (n * h)),
      HasDerivWithinAt ψ (F t (ψ t)) (Icc 0 (min T (n * h))) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => ψ₀, rfl, ?_⟩
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT, Icc_self, mem_singleton_iff]
      rintro t rfl
      exact hasDerivWithinAt_singleton _ _ _
    | succ n ih =>
      obtain ⟨ψ, hψ0, hψ⟩ := ih
      set b := min T (n * h) with hb
      have hb0 : 0 ≤ b := le_min hT (by positivity)
      have hbT : b ≤ T := min_le_left _ _
      set c := min T (b + h) with hc
      have hbc : b ≤ c := le_min hbT (by linarith)
      have hcb : c - b ≤ h := by linarith [min_le_right T (b + h)]
      have hc' : min T (((n + 1 : ℕ) : ℝ) * h) = c := by
        push_cast
        rw [add_mul, one_mul, hc, hb]
        rcases le_total T (n * h) with h1 | h1
        · rw [min_eq_left h1, min_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [min_eq_right h1]
      have hxb : ‖ψ b‖ + 1 ≤ R := by rw [hnorm hψ0 hψ b ⟨hb0, le_rfl⟩]
      obtain ⟨α, hα0, hα⟩ := exists_local_step_of_bound hcont hL hM hM0 hb0 hbc
        (min_le_left _ _) ((mul_le_mul_of_nonneg_left hcb hM0).trans hMh) hxb
      refine ⟨fun t => if t ≤ b then ψ t else α t, by simp [hb0, hψ0], ?_⟩
      rw [hc']
      intro t ht
      have hg := hasDerivWithinAt_glue (f' := fun t => F t (ψ t)) (g' := fun t => F t (α t))
        hψ hα hα0.symm (by simp only [hα0]) hb0 hbc t ht
      convert hg using 1
      split_ifs with htb <;> simp [htb]
  obtain ⟨N, hN⟩ := exists_nat_ge (T / h)
  have hNT : min T (N * h) = T := min_eq_left ((div_le_iff₀ hh0).1 hN)
  obtain ⟨ψ, hψ0, hψ⟩ := hstep N
  rw [hNT] at hψ
  refine ⟨ψ, hψ0, hψ, fun φ hφ0 hφ t ht => ?_⟩
  -- uniqueness by Grönwall in `closedBall 0 R`
  have hball : ∀ {φ : ℝ → E}, φ 0 = ψ₀ →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (F t (φ t)) (Icc 0 T) t) →
      ∀ t ∈ Ico 0 T, φ t ∈ closedBall (0 : E) R := by
    intro φ hφ0 hφ t ht
    rw [mem_closedBall_zero_iff, hnorm hφ0 hφ t (Ico_subset_Icc_self ht)]
    linarith
  have hd := dist_le_of_trajectories_ODE_of_mem (v := F) (s := fun _ => closedBall (0 : E) R)
    (K := L) (δ := 0) (fun t ht => hL t (Ico_subset_Icc_self ht))
    (fun t ht => (hφ t ht).continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (hφ t (Ico_subset_Icc_self ht)) ht)
    (hball hφ0 hφ) (fun t ht => (hψ t ht).continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (hψ t (Ico_subset_Icc_self ht)) ht)
    (hball hψ0 hψ) (by rw [hφ0, hψ0, dist_self]) t ht
  rw [zero_mul] at hd
  exact dist_le_zero.1 hd

end ForMathlib
