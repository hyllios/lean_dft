/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebThirring.Exchange

/-!
# Continuum orbital contraction

## Main results

* `tensor_skew` adjoins an orbital while preserving exclusion in the old slots.
* `occupation` bounds the contraction of a normalized antisymmetric state
  against an arbitrary square-integrable test orbital.
-/

namespace QM.ManyBody.LiebThirring
open MeasureTheory Marginal Equiv Filter
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

abbrev splitFirst (n : ℕ) : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => X) 0

lemma split_apply (x : Fin (n + 1) → X) :
    splitFirst n x = (x 0, fun j => x j.succ) := by
  simp only [splitFirst, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
    Fin.removeNth_zero]
  rfl

lemma join_apply (x : X) (y : Fin n → X) :
    (splitFirst n).symm (x, y) = Fin.cons x y := by
  apply (splitFirst n).injective
  simp [split_apply]

lemma split_preserving (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (splitFirst n) (configMeasure μ (n + 1)) (μ.prod (configMeasure μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ => μ) 0

lemma integral_split {g : (Fin (n + 1) → X) → ℝ}
    (hi : Integrable g (configMeasure μ (n + 1))) :
    (∫ x, g x ∂configMeasure μ (n + 1)) =
      ∫ t, ∫ y, g (Fin.cons t y) ∂configMeasure μ n ∂μ := by
  have he := (split_preserving μ n).symm _
  rw [← he.integral_comp' g, integral_prod (fun z => g ((splitFirst n).symm z))
    (he.integrable_comp_of_integrable hi)]
  simp only [join_apply]

def Skew (ψ : ConfigL2 μ n) := ∀ i j : Fin n, i ≠ j →
  ∀ᵐ x ∂configMeasure μ n, ψ (x ∘ swap i j) = -ψ x

variable {f : X → ℂ}

omit [SigmaFinite μ] in
private lemma product_mem (hf : MemLp f 2 μ) (ψ : ConfigL2 μ n) :
    MemLp (fun z => star (f z.1) * ψ z.2) 2 (μ.prod (configMeasure μ n)) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact hf.aestronglyMeasurable.comp_fst.star.mul (Lp.aestronglyMeasurable ψ).comp_snd
  simp only [norm_mul, norm_star, mul_pow]
  exact hf.norm.integrable_sq.mul_prod (Lp.memLp ψ).norm.integrable_sq

def tensor (hf : MemLp f 2 μ) (ψ : ConfigL2 μ n) : ConfigL2 μ (n + 1) :=
  ((product_mem hf ψ).comp_measurePreserving (split_preserving μ n)).toLp _

lemma tensor_ae (hf : MemLp f 2 μ) (ψ : ConfigL2 μ n) :
    ∀ᵐ x ∂configMeasure μ (n + 1),
      tensor hf ψ x = star (f (x 0)) * ψ (fun j => x j.succ) := by
  filter_upwards [((product_mem hf ψ).comp_measurePreserving
    (split_preserving μ n)).coeFn_toLp] with x hx
  simpa only [Function.comp_apply, split_apply] using! hx

lemma tensor_norm (hf : MemLp f 2 μ) (ψ : ConfigL2 μ n) :
    ‖tensor hf ψ‖ ^ 2 = (∫ x, ‖f x‖ ^ 2 ∂μ) * ‖ψ‖ ^ 2 := by
  have hh (m : ℕ) (u : ConfigL2 μ m) :
      ‖u‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 ∂configMeasure μ m := by
    rw [← real_inner_self_eq_norm_sq (x := u), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hh, hh, ← integral_prod_mul, ← (split_preserving μ n).integral_comp']
  apply integral_congr_ae
  filter_upwards [tensor_ae hf ψ] with x hx
  simp [hx, split_apply, mul_pow]

theorem tensor_skew (hf : MemLp f 2 μ) {ψ : ConfigL2 μ n} (hs : Skew ψ) :
    TailSkew (tensor hf ψ) := by
  intro i j hij
  let σ := swap i.succ j.succ
  have hp := Measure.quasiMeasurePreserving_snd.comp (split_preserving μ n).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [action_ae σ (tensor hf ψ), tensor_ae hf ψ,
    (permuting μ σ).quasiMeasurePreserving.ae (tensor_ae hf ψ),
    hp.ae (hs i j hij), Lp.coeFn_neg (tensor hf ψ)] with x he hx hy hz hn
  change tensor hf ψ (x ∘ σ) = _ at hy
  have hσ : σ 0 = 0 := swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
    (Fin.succ_ne_zero _).symm
  have hτ (l : Fin n) : σ l.succ = (swap i j l).succ := by
    simp [σ, swap_apply_def, apply_ite Fin.succ]
  simp only [Function.comp_apply, split_apply] at hz
  change action σ (tensor hf ψ) x = _
  rw [he, hy, hn, Pi.neg_apply, hx]
  simp only [Function.comp_apply, hσ, hτ]
  unfold Function.comp at hz
  rw [hz, mul_neg]

/-- A representative of the field obtained by singling out one coordinate. -/
def Sections (ψ : ConfigL2 μ (n + 1)) (U : Lp (ConfigL2 μ n) 2 μ) :=
  ∀ᵐ x ∂μ, ∀ᵐ y ∂configMeasure μ n, ψ (Fin.cons x y) = U x y

private lemma conjugates (a b c d : ℂ) :
    ⟪star a * d, star b * c⟫ = ⟪b * d, a * c⟫ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.inner_apply]
  congr 1
  simp only [map_mul, starRingEnd_apply, star_star]
  ring

omit [MeasurableSpace X] in
private lemma swap_first (x y : X) (z : Fin n → X) :
    (Fin.cons x (Fin.cons y z) : Fin (n + 2) → X) ∘ swap 0 (Fin.succ 0) =
      Fin.cons y (Fin.cons x z) := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : i.succ.succ ≠ (0 : Fin (n+1)).succ := fun he =>
        (Fin.succ_ne_zero i) (Fin.succ_injective _ he)
      simp only [Function.comp_apply, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h,
        Fin.cons_succ]

variable {ψ : ConfigL2 μ (n + 1)} {U : Lp (ConfigL2 μ n) 2 μ}

lemma overlap (hf : MemLp f 2 μ) (hu : Sections ψ U) :
    ⟪tensor hf ψ, exchange 0 (Fin.succ 0) (tensor hf ψ)⟫ =
      ‖∫ x, f x • U x ∂μ‖ ^ 2 := by
  let σ : Perm (Fin (n + 2)) := swap 0 (Fin.succ 0)
  let A (w : Fin (n + 2) → X) := star (f (w 0)) * ψ (fun j => w j.succ)
  let g (w : Fin (n + 2) → X) := ⟪A w, A (w ∘ σ)⟫
  have he : (fun w => ⟪tensor hf ψ w, exchange 0 (Fin.succ 0) (tensor hf ψ) w⟫) =ᵐ[
      configMeasure μ (n + 2)] g := by
    filter_upwards [tensor_ae hf ψ, action_ae σ (tensor hf ψ),
      (permuting μ σ).quasiMeasurePreserving.ae (tensor_ae hf ψ)] with w hw ha hb
    exact congrArg₂ (inner ℝ) hw (ha.trans hb)
  have hi := (L2.integrable_inner (𝕜 := ℝ) (tensor hf ψ)
    (exchange 0 (Fin.succ 0) (tensor hf ψ))).congr he
  have hj : ∀ᵐ x ∂μ, Integrable (fun y => g (Fin.cons x y)) (configMeasure μ (n + 1)) := by
    have hh := ((split_preserving μ (n + 1)).symm _).integrable_comp_of_integrable hi
    simpa only [Function.comp_apply, join_apply] using hh.prod_right_ae
  have ht : Integrable (fun x => f x • U x) μ :=
    memLp_one_iff_integrable.mp (hf.smul (Lp.memLp U))
  rw [L2.inner_def, integral_congr_ae he, integral_split hi,
    ← real_inner_self_eq_norm_sq, ← integral_inner ht]
  apply integral_congr_ae
  filter_upwards [hu, hj] with x hx hxi
  rw [integral_split hxi, real_inner_comm, ← integral_inner ht]
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  rw [real_inner_comm, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy, Lp.coeFn_smul (f x) (U x), Lp.coeFn_smul (f y) (U y)]
    with z hxz hyz hx' hy'
  dsimp only [g, σ]
  rw [swap_first, hx', hy']
  simp only [A, Fin.cons_zero, Fin.cons_succ, hxz, hyz, Pi.smul_apply, smul_eq_mul]
  exact conjugates _ _ _ _

theorem occupation (hf : MemLp f 2 μ) (hs : Skew ψ) (hu : Sections ψ U) (hn : ‖ψ‖ = 1) :
    ((n : ℝ) + 1) * ‖∫ x, f x • U x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have he := exchange_bound (tensor_skew hf hs) 0
  rwa [overlap hf hu, tensor_norm, hn, one_pow, mul_one, Nat.cast_succ] at he

end
end QM.ManyBody.LiebThirring
