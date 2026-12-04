/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Lower
import QM.Schrodinger.HVZ.Local
import ForMathlib.Analysis.Hardy

/-!
# Separated-electron trial functions for Zhislin’s inequality

One electron occupies a dilated annular bump, with the others in a Schwartz state.

## Main results

* `tensorS` constructs the trial state and `sum_norm_dB_tensorS_sq` splits its kinetic density.
* The product-form estimates bound its nuclear attraction and electron repulsion.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### The other electrons as a continuous linear map -/

/-- `x ↦ x_{≠ i}` as a continuous linear map. -/
noncomputable def restCLM (i : Fin (n + 1)) : Space ((n + 1) * 3) →L[ℝ] Space (n * 3) :=
  ∑ j, (ContinuousLinearMap.adjoint (posCLM (N := n) j)).comp (posCLM (i.succAbove j))

lemma restCLM_apply (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) :
    restCLM i x = restPos i x := by
  simp [restCLM, restPos, adjoint_posCLM]

lemma norm_le_norm_pos_add_norm_restPos (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) :
    ‖x‖ ≤ ‖pos i x‖ + ‖restPos i x‖ := by
  conv_lhs => rw [← splitPos_pos_restPos i x, splitPos_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_posAdj, LinearIsometry.norm_map]

lemma pos_splitLin (i : Fin (n + 1)) (z : Space (n * 3)) : pos i (splitLin i z) = 0 :=
  pos_splitPos_self i 0 z

lemma restPos_splitLin (i : Fin (n + 1)) (z : Space (n * 3)) : restPos i (splitLin i z) = z :=
  restPos_splitPos i 0 z

lemma restPos_posAdj (i : Fin (n + 1)) (w : R3) : restPos i (posAdj i w) = 0 := by
  refine pos_injective fun j => ?_
  rw [pos_restPos, pos_posAdj, ite_eq_right (Fin.succAbove_ne i j)]
  ext β; simp [pos, coord]

/-! ### Products of Schwartz functions in separate variables -/

section Tensor

variable {E₁ E₂ V : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma pow_add_le_two_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> simp [h] <;> linarith
  have h2 : max a b ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha k]
    · rw [max_eq_left h]; linarith [pow_nonneg hb k]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * max a b ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma norm_iteratedFDeriv_comp_clm_le {f : E₁ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (P : V →L[ℝ] E₁)
    (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ i (f ∘ P) x‖ ≤ ‖iteratedFDeriv ℝ i f (P x)‖ * ‖P‖ ^ i := by
  rw [P.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- **Products of Schwartz functions in separate variables decay.** -/
lemma decay_mul_comp (P : V →L[ℝ] E₁) (S : V →L[ℝ] E₂) (hPS : ∀ x, ‖x‖ ≤ ‖P x‖ + ‖S x‖)
    (g : 𝓢(E₁, ℂ)) (φ : 𝓢(E₂, ℂ)) (k m : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => g (P x) * φ (S x)) x‖ ≤ C := by
  set sg := fun j l => SchwartzMap.seminorm ℝ j l g
  set sφ := fun j l => SchwartzMap.seminorm ℝ j l φ
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (2 ^ k * (‖P‖ ^ i * ‖S‖ ^ (m - i) *
    (sg k i * sφ 0 (m - i) + sg 0 i * sφ k (m - i)))), fun x => ?_⟩
  have hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ P) := (g.smooth ⊤).comp P.contDiff
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ S) := (φ.smooth ⊤).comp S.contDiff
  have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hg hφ x (n := m) (by exact_mod_cast le_top)
  have hx : ‖x‖ ^ k ≤ 2 ^ k * (‖P x‖ ^ k + ‖S x‖ ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hPS x) k).trans
      (pow_add_le_two_pow _ _ (norm_nonneg _) (norm_nonneg _) k)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => g (P x) * φ (S x)) x‖
      ≤ (2 ^ k * (‖P x‖ ^ k + ‖S x‖ ^ k)) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (g ∘ P) x‖ * ‖iteratedFDeriv ℝ (m - i) (φ ∘ S) x‖ :=
        mul_le_mul hx hL (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (2 ^ k * ((‖P x‖ ^ k + ‖S x‖ ^ k) *
          (‖iteratedFDeriv ℝ i (g ∘ P) x‖ * ‖iteratedFDeriv ℝ (m - i) (φ ∘ S) x‖))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        have e1 := norm_iteratedFDeriv_comp_clm_le (g.smooth ⊤) P i x
        have e2 := norm_iteratedFDeriv_comp_clm_le (φ.smooth ⊤) S (m - i) x
        have a1 := SchwartzMap.le_seminorm ℝ k i g (P x)
        have a2 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ (m - i) (S x)
        have a3 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g i (P x)
        have a4 := SchwartzMap.le_seminorm ℝ k (m - i) φ (S x)
        set u := ‖iteratedFDeriv ℝ i (⇑g) (P x)‖
        set v := ‖iteratedFDeriv ℝ (m - i) (⇑φ) (S x)‖
        have hu : 0 ≤ u := norm_nonneg _
        have hv : 0 ≤ v := norm_nonneg _
        have hp1 : 0 ≤ ‖P x‖ ^ k := by positivity
        have hp2 : 0 ≤ ‖S x‖ ^ k := by positivity
        have hP : 0 ≤ ‖P‖ ^ i := by positivity
        have hS : 0 ≤ ‖S‖ ^ (m - i) := by positivity
        have hprod : ‖iteratedFDeriv ℝ i (g ∘ P) x‖ * ‖iteratedFDeriv ℝ (m - i) (φ ∘ S) x‖ ≤
            (u * ‖P‖ ^ i) * (v * ‖S‖ ^ (m - i)) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
        have hsg0 : 0 ≤ sg k i := apply_nonneg _ _
        have hsφ0 : 0 ≤ sφ 0 (m - i) := apply_nonneg _ _
        calc (‖P x‖ ^ k + ‖S x‖ ^ k) *
              (‖iteratedFDeriv ℝ i (g ∘ P) x‖ * ‖iteratedFDeriv ℝ (m - i) (φ ∘ S) x‖)
            ≤ (‖P x‖ ^ k + ‖S x‖ ^ k) * ((u * ‖P‖ ^ i) * (v * ‖S‖ ^ (m - i))) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = ‖P‖ ^ i * ‖S‖ ^ (m - i) * ((‖P x‖ ^ k * u) * v + u * (‖S x‖ ^ k * v)) := by ring
          _ ≤ ‖P‖ ^ i * ‖S‖ ^ (m - i) * (sg k i * sφ 0 (m - i) + sg 0 i * sφ k (m - i)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
              · exact mul_le_mul a1 a2 hv hsg0
              · exact mul_le_mul a3 a4 (by positivity) (apply_nonneg _ _)

end Tensor

/-- **The product `g(x_i) φ(x_{≠ i})`** of Schwartz functions of electron `i` and of the others. -/
noncomputable def tensorS (i : Fin (n + 1)) (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ)) :
    𝓢(Space ((n + 1) * 3), ℂ) where
  toFun x := g (posCLM i x) * φ (restCLM i x)
  smooth' := ((g.smooth ⊤).comp (posCLM i).contDiff).mul ((φ.smooth ⊤).comp (restCLM i).contDiff)
  decay' k m := decay_mul_comp (posCLM i) (restCLM i) (fun x => by
    rw [posCLM_apply, restCLM_apply]; exact norm_le_norm_pos_add_norm_restPos i x) g φ k m

lemma tensorS_apply (i : Fin (n + 1)) (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ))
    (x : Space ((n + 1) * 3)) : tensorS i g φ x = g (pos i x) * φ (restPos i x) := by
  change g (posCLM i x) * φ (restCLM i x) = _
  rw [posCLM_apply, restCLM_apply]

lemma tensorS_splitPos (i : Fin (n + 1)) (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ)) (r : R3)
    (z : Space (n * 3)) : tensorS i g φ (splitPos i r z) = g r * φ z := by
  rw [tensorS_apply, pos_splitPos_self, restPos_splitPos]

lemma hasFDerivAt_tensorS (i : Fin (n + 1)) (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ))
    (x : Space ((n + 1) * 3)) :
    HasFDerivAt (⇑(tensorS i g φ))
      (g (pos i x) • (fderiv ℝ (⇑φ) (restPos i x)).comp (restCLM i) +
        φ (restPos i x) • (fderiv ℝ (⇑g) (pos i x)).comp (posCLM i)) x := by
  have hg : HasFDerivAt (fun y => g (posCLM i y)) ((fderiv ℝ (⇑g) (pos i x)).comp (posCLM i)) x :=
    (g.differentiableAt.hasFDerivAt).comp x (posCLM i).hasFDerivAt
  have hφ : HasFDerivAt (fun y => φ (restCLM i y))
      ((fderiv ℝ (⇑φ) (restPos i x)).comp (restCLM i)) x := by
    have := (φ.differentiableAt (x := restCLM i x)).hasFDerivAt.comp x (restCLM i).hasFDerivAt
    rwa [restCLM_apply] at this
  have h := hg.mul hφ
  have hfun : (⇑(tensorS i g φ)) = (fun y => g (posCLM i y)) * fun y => φ (restCLM i y) := rfl
  rw [hfun]
  convert h using 2
  · simp
  · rw [restCLM_apply]

/-! ### The kinetic density of a product -/

/-- The orthonormal basis vectors adapted to the split: those of electron `i`, then those of the
other electrons. -/
noncomputable def splitVec (i : Fin (n + 1)) : Fin 3 ⊕ Fin (n * 3) → Space ((n + 1) * 3) :=
  Sum.elim (fun α => posAdj i (EuclideanSpace.single α (1 : ℝ))) fun k => splitLin i (Space.basis k)

lemma inner_posAdj_splitLin (i : Fin (n + 1)) (w : R3) (z : Space (n * 3)) :
    inner ℝ (posAdj i w) (splitLin i z) = 0 := by
  change inner ℝ (posAdj i w) (splitPos i 0 z) = 0
  rw [splitPos, inner_add_right, inner_sum, inner_posAdj, ite_eq_left rfl, inner_zero_right,
    zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_posAdj, ite_eq_right (Ne.symm (Fin.succAbove_ne i j))]

lemma orthonormal_splitVec (i : Fin (n + 1)) : Orthonormal ℝ (splitVec i) := by
  rw [orthonormal_iff_ite]
  rintro (α | k) (β | l)
  · simp only [splitVec, Sum.elim_inl, inner_posAdj, ↓reduceIte, Sum.inl.injEq]
    exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single α β
  · simp [splitVec, inner_posAdj_splitLin]
  · simp [splitVec, real_inner_comm, inner_posAdj_splitLin]
  · simp only [splitVec, Sum.elim_inr, LinearIsometry.inner_map_map, Sum.inr.injEq]
    exact orthonormal_iff_ite.mp Space.basis.orthonormal k l

/-- The orthonormal basis adapted to the split. -/
noncomputable def splitONB (i : Fin (n + 1)) :
    OrthonormalBasis (Fin 3 ⊕ Fin (n * 3)) ℝ (Space ((n + 1) * 3)) :=
  OrthonormalBasis.mk (orthonormal_splitVec i)
    ((orthonormal_splitVec i).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [Space.finrank_eq_dim]; ring)).ge

lemma sum_norm_sq_eq_of_onb {ι ι' : Type*} [Fintype ι] [Fintype ι'] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : OrthonormalBasis ι ℝ V)
    (b' : OrthonormalBasis ι' ℝ V) (D : V →L[ℝ] ℂ) :
    ∑ k, ‖D (b k)‖ ^ 2 = ∑ k, ‖D (b' k)‖ ^ 2 := by
  have hsplit : ∀ v, ‖D v‖ ^ 2 = (Complex.reCLM.comp D) v ^ 2 + (Complex.imCLM.comp D) v ^ 2 :=
    fun v => by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [← b.norm_dual, ← b.norm_dual, ← b'.norm_dual, ← b'.norm_dual]

/-- The derivative of a product along the split basis. -/
lemma sum_norm_sq_basis_split (i : Fin (n + 1)) (D : Space ((n + 1) * 3) →L[ℝ] ℂ) :
    ∑ b, ‖D (Space.basis b)‖ ^ 2 = ∑ α, ‖D (posAdj i (EuclideanSpace.single α (1 : ℝ)))‖ ^ 2 +
      ∑ k, ‖D (splitLin i (Space.basis k))‖ ^ 2 := by
  rw [sum_norm_sq_eq_of_onb Space.basis (splitONB i) D, Fintype.sum_sum_type]
  simp [splitONB, OrthonormalBasis.coe_mk, splitVec]

/-- `Σ_α |∂_α g(r)|²` for a function of one electron. -/
noncomputable def gradSqR (g : 𝓢(R3, ℂ)) (r : R3) : ℝ :=
  ∑ α, ‖fderiv ℝ (⇑g) r (EuclideanSpace.single α (1 : ℝ))‖ ^ 2

/-- **The kinetic density of a product**:
`Σ_b |∂_b (g ⊗ φ)|² = Σ_α |∂_α g|² |φ|² + |g|² Σ_k |∂_k φ|²`. -/
lemma sum_norm_dB_tensorS_sq (i : Fin (n + 1)) (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ))
    (x : Space ((n + 1) * 3)) :
    ∑ b, ‖dB b (tensorS i g φ) x‖ ^ 2 = gradSqR g (pos i x) * ‖φ (restPos i x)‖ ^ 2 +
      ‖g (pos i x)‖ ^ 2 * ∑ k, ‖dB k φ (restPos i x)‖ ^ 2 := by
  simp_rw [dB_apply, (hasFDerivAt_tensorS i g φ x).fderiv]
  rw [sum_norm_sq_basis_split i]
  congr 1
  · rw [gradSqR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      restCLM_apply, restPos_posAdj, posCLM_apply, pos_posAdj, ↓reduceIte, _root_.map_zero,
      mul_zero, zero_add, smul_eq_mul, norm_mul, mul_pow]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      restCLM_apply, restPos_splitLin, posCLM_apply, pos_splitLin, _root_.map_zero, mul_zero,
      add_zero, smul_eq_mul, norm_mul, mul_pow]

/-! ### Integrals of functions of separate variables -/

lemma comp_splitPos_sep (i : Fin (n + 1)) (a : R3 → ℝ) (b : Space (n * 3) → ℝ) :
    (fun x => a (pos i x) * b (restPos i x)) ∘ (fun p : R3 × Space (n * 3) => splitPos i p.1 p.2) =
      fun p => a p.1 * b p.2 := by
  funext p; simp [pos_splitPos_self, restPos_splitPos]

/-- **Separate variables**: `∫ a(x_i) b(x_{≠i}) dx = (∫ a)(∫ b)`. -/
lemma integrable_integral_sep (i : Fin (n + 1)) {a : R3 → ℝ} {b : Space (n * 3) → ℝ}
    (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun x => a (pos i x) * b (restPos i x)) ∧
      ∫ x, a (pos i x) * b (restPos i x) = (∫ r, a r) * ∫ z, b z := by
  have hint : Integrable (fun x => a (pos i x) * b (restPos i x)) := by
    rw [← (measurePreserving_splitPos i).integrable_comp_emb (measurableEmbedding_splitPos i),
      comp_splitPos_sep]
    exact ha.mul_prod hb
  refine ⟨hint, ?_⟩
  rw [integral_comp_splitPos i hint]
  simp only [pos_splitPos_self, restPos_splitPos]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

/-! ### The far electron: a bump on the annulus `L ≤ |r| ≤ 2L` -/

/-- The profile `(1 - χ(|s|²)) χ(|s|²/2)`, supported in `1 ≤ |s| ≤ 2`. -/
noncomputable def bumpProfile (s : R3) : ℝ :=
  (1 - cutoff (‖s‖ ^ 2)) * cutoff (‖s‖ ^ 2 / 2)

lemma contDiff_bumpProfile : ContDiff ℝ (⊤ : ℕ∞) bumpProfile := by
  unfold bumpProfile
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun s : R3 => ‖s‖ ^ 2 := contDiff_norm_sq ℝ
  exact (contDiff_const.sub (contDiff_cutoff.comp h2)).mul
    (contDiff_cutoff.comp (h2.div_const 2))

lemma bumpProfile_ne_zero {s : R3} (h : bumpProfile s ≠ 0) : 1 < ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 < 4 := by
  unfold bumpProfile at h
  constructor
  · by_contra h1
    exact h (by rw [cutoff_of_le_one (not_lt.mp h1), sub_self, zero_mul])
  · by_contra h1
    exact h (by rw [cutoff_of_two_le (s := ‖s‖ ^ 2 / 2) (by linarith [not_lt.mp h1]), mul_zero])

lemma hasCompactSupport_bumpProfile : HasCompactSupport bumpProfile := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun s hs => ?_
  by_contra h
  have := (bumpProfile_ne_zero h).2
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs
  nlinarith [norm_nonneg s]

/-- The bump `g₁` as a Schwartz function. -/
noncomputable def bump1 : 𝓢(R3, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun s => (bumpProfile s : ℂ))
    (hasCompactSupport_bumpProfile.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (contDiff_bumpProfile.of_le (by simp)))

lemma bump1_apply (s : R3) : bump1 s = (bumpProfile s : ℂ) := rfl

/-- Scaling by `L⁻¹` as a continuous linear equivalence. -/
noncomputable def scaleCLE {L : ℝ} (hL : L ≠ 0) : R3 ≃L[ℝ] R3 :=
  (LinearEquiv.smulOfNeZero ℝ R3 L⁻¹ (inv_ne_zero hL)).toContinuousLinearEquiv

/-- `g_L(r) = g₁(r/L)`. -/
noncomputable def bumpL {L : ℝ} (hL : L ≠ 0) : 𝓢(R3, ℂ) :=
  compCLMOfContinuousLinearEquiv ℝ (scaleCLE hL) bump1

lemma bumpL_apply {L : ℝ} (hL : L ≠ 0) (r : R3) : bumpL hL r = bump1 (L⁻¹ • r) := rfl

lemma bumpL_ne_zero {L : ℝ} (hL : 0 < L) {r : R3} (h : bumpL hL.ne' r ≠ 0) :
    L < ‖r‖ ∧ ‖r‖ < 2 * L := by
  rw [bumpL_apply, bump1_apply, Complex.ofReal_ne_zero] at h
  obtain ⟨h1, h2⟩ := bumpProfile_ne_zero h
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, mul_pow, inv_pow] at h1 h2
  have hL2 : 0 < L ^ 2 := by positivity
  rw [lt_inv_mul_iff₀ hL2, mul_one] at h1
  rw [inv_mul_lt_iff₀ hL2] at h2
  constructor
  · nlinarith [norm_nonneg r]
  · nlinarith [norm_nonneg r]

lemma integral_norm_bumpL_sq {L : ℝ} (hL : 0 < L) :
    ∫ r, ‖bumpL hL.ne' r‖ ^ 2 = L ^ 3 * ∫ r, ‖bump1 r‖ ^ 2 := by
  simp_rw [bumpL_apply]
  rw [Measure.integral_comp_inv_smul volume (fun r => ‖bump1 r‖ ^ 2) L, finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul]

lemma fderiv_bumpL_apply {L : ℝ} (hL : L ≠ 0) (r v : R3) :
    fderiv ℝ (⇑(bumpL hL)) r v = L⁻¹ * fderiv ℝ (⇑bump1) (L⁻¹ • r) v := by
  have h : (⇑(bumpL hL) : R3 → ℂ) = (⇑bump1) ∘ (scaleCLE hL) := rfl
  rw [h, (scaleCLE hL).comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  change fderiv ℝ (⇑bump1) (L⁻¹ • r) (L⁻¹ • v) = _
  rw [(fderiv ℝ (⇑bump1) (L⁻¹ • r)).map_smul, Complex.real_smul]

lemma gradSqR_bumpL {L : ℝ} (hL : L ≠ 0) (r : R3) :
    gradSqR (bumpL hL) r = (L⁻¹) ^ 2 * gradSqR bump1 (L⁻¹ • r) := by
  simp only [gradSqR, fderiv_bumpL_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

lemma integrable_gradSqR (g : 𝓢(R3, ℂ)) : Integrable (gradSqR g) :=
  integrable_finsetSum _ fun _ _ => SchwartzMap.integrable_norm_fderiv_sq g _

lemma integral_gradSqR_bumpL {L : ℝ} (hL : 0 < L) :
    ∫ r, gradSqR (bumpL hL.ne') r = L * ∫ r, gradSqR bump1 r := by
  simp_rw [gradSqR_bumpL]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume (gradSqR bump1) L,
    finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

lemma integral_norm_bump1_sq_pos : 0 < ∫ r, ‖bump1 r‖ ^ 2 := by
  have hc : Continuous fun r => ‖bump1 r‖ ^ 2 := bump1.continuous.norm.pow 2
  rw [integral_pos_iff_support_of_nonneg (fun r => by positivity)
    (SchwartzMap.integrable_norm_sq bump1)]
  refine (hc.isOpen_support).measure_pos volume ⟨EuclideanSpace.single 0 (Real.sqrt (3 / 2)), ?_⟩
  rw [Function.mem_support, bump1_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn : ‖EuclideanSpace.single (0 : Fin 3) (Real.sqrt (3 / 2))‖ ^ 2 = 3 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.isValue, Nat.ofNat_nonneg, Real.sqrt_div, PiLp.single_apply, ite_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  have hb : bumpProfile (EuclideanSpace.single (0 : Fin 3) (Real.sqrt (3 / 2))) ≠ 0 := by
    unfold bumpProfile
    rw [hn, cutoff_of_le_one (s := 3 / 2 / 2) (by norm_num)]
    have : cutoff (3 / 2) < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
    have : (1 - cutoff (3 / 2)) * 1 ≠ 0 := by rw [mul_one]; linarith
    exact this
  exact pow_ne_zero 2 hb

/-! ### The repulsion felt by a spread-out electron (Hardy) -/

lemma partialSq_univ_eq (a x : R3) : SchwartzMap.partialSq Finset.univ a x = ‖x - a‖ ^ 2 := by
  simp [SchwartzMap.partialSq, EuclideanSpace.real_norm_sq_eq]

lemma div_norm_le (u s t : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s) (ht : 0 < t) :
    u / s ≤ t * u + (1 / (4 * t)) * (u / s ^ 2) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [div_zero, zero_pow two_ne_zero, mul_zero, add_zero]; positivity
  have key : 1 / s ≤ t + 1 / (4 * t) * (1 / s ^ 2) := by
    rw [div_le_iff₀ hs]
    have h4 : 0 < 4 * t := by positivity
    have : (t + 1 / (4 * t) * (1 / s ^ 2)) * s = t * s + 1 / (4 * t * s) := by
      field_simp
    rw [this]
    have h : 0 ≤ (2 * t * s - 1) ^ 2 / (4 * t * s) := by positivity
    have e : (2 * t * s - 1) ^ 2 / (4 * t * s) = t * s + 1 / (4 * t * s) - 1 := by
      field_simp; ring
    linarith
  calc u / s = u * (1 / s) := by ring
    _ ≤ u * (t + 1 / (4 * t) * (1 / s ^ 2)) := mul_le_mul_of_nonneg_left key hu
    _ = _ := by ring

/-- **The repulsion felt by a spread-out electron**: for every `a` and `t > 0`,
`∫ |g(r)|² / |r - a| ≤ t ∫ |g|² + t⁻¹ ∫ |∇g|²` (Hardy's inequality). -/
lemma integral_div_norm_sub_le (g : 𝓢(R3, ℂ)) (a : R3) {t : ℝ} (ht : 0 < t) :
    Integrable (fun r => ‖g r‖ ^ 2 / ‖r - a‖) ∧
      ∫ r, ‖g r‖ ^ 2 / ‖r - a‖ ≤ t * (∫ r, ‖g r‖ ^ 2) + (1 / t) * ∫ r, gradSqR g r := by
  have hH := SchwartzMap.hardy_inequality_partial (S := Finset.univ) (a := a) (by simp) g
  have hHi := SchwartzMap.integrable_norm_sq_div_partialSq (S := Finset.univ) (a := a)
    (by simp) g
  simp_rw [partialSq_univ_eq] at hH hHi
  have hg2 := SchwartzMap.integrable_norm_sq g
  have hR : Integrable fun r => t * ‖g r‖ ^ 2 + (1 / (4 * t)) * (‖g r‖ ^ 2 / ‖r - a‖ ^ 2) :=
    (hg2.const_mul t).add (hHi.const_mul _)
  have hpt : ∀ r, ‖g r‖ ^ 2 / ‖r - a‖ ≤
      t * ‖g r‖ ^ 2 + (1 / (4 * t)) * (‖g r‖ ^ 2 / ‖r - a‖ ^ 2) :=
    fun r => div_norm_le _ _ _ (by positivity) (norm_nonneg _) ht
  have hmeas : AEStronglyMeasurable (fun r => ‖g r‖ ^ 2 / ‖r - a‖) volume :=
    ((g.continuous.norm.pow 2).measurable.div
      (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable
  have hint : Integrable fun r => ‖g r‖ ^ 2 / ‖r - a‖ :=
    hR.mono' hmeas (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt r)
  refine ⟨hint, (integral_mono hint hR hpt).trans ?_⟩
  rw [integral_add (hg2.const_mul t) (hHi.const_mul _), integral_const_mul, integral_const_mul]
  have h3 : ((2 : ℝ) / ((Finset.univ : Finset (Fin 3)).card - 2)) ^ 2 = 4 := by simp; norm_num
  rw [h3] at hH
  have hgr : ∫ r, ∑ i, ‖fderiv ℝ (⇑g) r (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      ∫ r, gradSqR g r := rfl
  rw [hgr] at hH
  have h4 : 0 < 1 / (4 * t) := by positivity
  have := mul_le_mul_of_nonneg_left hH h4.le
  have e : 1 / (4 * t) * (4 * ∫ r, gradSqR g r) = 1 / t * ∫ r, gradSqR g r := by
    field_simp
  linarith

/-! ### The quadratic form of a product -/

section ProductForm

variable (i : Fin (n + 1)) (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ))

lemma norm_tensorS_sq (x : Space ((n + 1) * 3)) :
    ‖tensorS i g φ x‖ ^ 2 = ‖g (pos i x)‖ ^ 2 * ‖φ (restPos i x)‖ ^ 2 := by
  rw [tensorS_apply, norm_mul, mul_pow]

/-- `∫ |g ⊗ φ|² = ∫ |g|² ∫ |φ|²`. -/
lemma integral_norm_tensorS_sq :
    ∫ x, ‖tensorS i g φ x‖ ^ 2 = (∫ r, ‖g r‖ ^ 2) * ∫ z, ‖φ z‖ ^ 2 := by
  simp_rw [norm_tensorS_sq]
  exact (integrable_integral_sep i (SchwartzMap.integrable_norm_sq g)
    (integrable_norm_sq_schwartz φ)).2

/-- **The kinetic energy of a product**: `T(g ⊗ φ) = ½ ∫|∇g|² ∫|φ|² + ∫|g|² T(φ)`. -/
lemma kinForm_tensorS :
    kinForm (tensorS i g φ) = (1 / 2) * (∫ r, gradSqR g r) * (∫ z, ‖φ z‖ ^ 2) +
      (∫ r, ‖g r‖ ^ 2) * kinForm φ := by
  have hk : Integrable fun z => ∑ k, ‖dB k φ z‖ ^ 2 :=
    integrable_finsetSum _ fun k _ => integrable_norm_sq_schwartz _
  obtain ⟨h1i, h1⟩ := integrable_integral_sep i (integrable_gradSqR g)
    (integrable_norm_sq_schwartz φ)
  obtain ⟨h2i, h2⟩ := integrable_integral_sep i (SchwartzMap.integrable_norm_sq g) hk
  have hsum : ∑ b, ∫ x, ‖dB b (tensorS i g φ) x‖ ^ 2 =
      ∫ x, ∑ b, ‖dB b (tensorS i g φ) x‖ ^ 2 :=
    (integral_finsetSum _ fun b _ => integrable_norm_sq_schwartz _).symm
  rw [kinForm, hsum]
  simp_rw [sum_norm_dB_tensorS_sq]
  rw [integral_add h1i h2i, h1, h2, kinForm,
    ← integral_finsetSum _ fun k _ => integrable_norm_sq_schwartz _]
  ring

/-- The `n`-electron potential of the product: `∫ V(x_{≠i}) |g ⊗ φ|² = ∫ |g|² ∫ V |φ|²`. -/
lemma integral_potRest_tensorS {V : Space (n * 3) → ℝ}
    (hV : Integrable fun z => V z * ‖φ z‖ ^ 2) :
    Integrable (fun x => V (restPos i x) * ‖tensorS i g φ x‖ ^ 2) ∧
      ∫ x, V (restPos i x) * ‖tensorS i g φ x‖ ^ 2 = (∫ r, ‖g r‖ ^ 2) * potForm V φ := by
  have hfun : (fun x => V (restPos i x) * ‖tensorS i g φ x‖ ^ 2) =
      fun x => ‖g (pos i x)‖ ^ 2 * (V (restPos i x) * ‖φ (restPos i x)‖ ^ 2) := by
    funext x; rw [norm_tensorS_sq]; ring
  obtain ⟨h1, h2⟩ := integrable_integral_sep i (SchwartzMap.integrable_norm_sq g) hV
  rw [hfun, potForm]
  exact ⟨h1, h2⟩

end ProductForm

/-! ### Pointwise bounds on the interaction of the far electron -/

lemma nuc_term_le {L : ℝ} (hL : 0 < L) {Zk : ℝ} {Rk r : R3} (hR : ‖Rk‖ ≤ L / 2) (hr : L < ‖r‖) :
    -Zk / ‖r - Rk‖ ≤ -Zk / ‖r‖ + 2 * (|Zk| * ‖Rk‖) / L ^ 2 := by
  set s := ‖r‖
  set d := ‖r - Rk‖
  set e := ‖Rk‖
  have hs : 0 < s := hL.trans hr
  have hd : s / 2 ≤ d := by
    have := norm_sub_norm_le r Rk
    linarith
  have hd0 : 0 < d := by linarith
  have hsd : |s - d| ≤ e := by
    rw [abs_sub_le_iff]
    constructor
    · have := norm_sub_norm_le r Rk; linarith
    · have := norm_sub_le r Rk; linarith
  have hdiff : |1 / d - 1 / s| ≤ 2 * e / L ^ 2 := by
    have e1 : 1 / d - 1 / s = (s - d) / (d * s) := by field_simp
    rw [e1, abs_div, abs_of_pos (mul_pos hd0 hs)]
    have he : 0 ≤ e := norm_nonneg _
    calc |s - d| / (d * s) ≤ e / (s / 2 * s) :=
          div_le_div₀ he hsd (by positivity) (mul_le_mul_of_nonneg_right hd hs.le)
      _ = 2 * e / s ^ 2 := by field_simp
      _ ≤ 2 * e / L ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hL.le hr.le 2)
  have key : -Zk / d = -Zk / s - Zk * (1 / d - 1 / s) := by field_simp; ring
  rw [key]
  have : -(Zk * (1 / d - 1 / s)) ≤ |Zk| * (2 * e / L ^ 2) := by
    calc -(Zk * (1 / d - 1 / s)) ≤ |Zk * (1 / d - 1 / s)| := neg_le_abs _
      _ = |Zk| * |1 / d - 1 / s| := abs_mul _ _
      _ ≤ |Zk| * (2 * e / L ^ 2) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  have e2 : |Zk| * (2 * e / L ^ 2) = 2 * (|Zk| * e) / L ^ 2 := by ring
  linarith

lemma rep_term_le {L η : ℝ} (hL : 0 < L) (hη0 : 0 ≤ η) (hη1 : η < 1) {r a : R3}
    (hr : L < ‖r‖) :
    1 / ‖r - a‖ ≤ 1 / ((1 - η) * ‖r‖) + if η * L < ‖a‖ then 1 / ‖r - a‖ else 0 := by
  have hs : 0 < ‖r‖ := hL.trans hr
  have h1 : 0 ≤ 1 / ((1 - η) * ‖r‖) := by
    have : 0 < 1 - η := by linarith
    positivity
  split_ifs with ha
  · linarith
  · push Not at ha
    have hra : (1 - η) * ‖r‖ ≤ ‖r - a‖ := by
      have := norm_sub_norm_le r a
      have : η * L ≤ η * ‖r‖ := mul_le_mul_of_nonneg_left hr.le hη0
      linarith
    have hpos : 0 < (1 - η) * ‖r‖ := by
      have : 0 < 1 - η := by linarith
      positivity
    rw [add_zero]
    exact one_div_le_one_div_of_le hpos hra

section Trial

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- The net charge seen by an electron far away, `c = Σ_k Z_k - n`. -/
noncomputable def netCharge (n : ℕ) : ℝ := (∑ k, Z k) - n

/-- The fraction `η` of `L` within which the other electrons count as near the nuclei. -/
noncomputable def nearFrac (n : ℕ) : ℝ := netCharge Z n / (2 * (n + netCharge Z n))

/-- The tail mass of electron `j` beyond `η L`. -/
noncomputable def tailMass (n : ℕ) (L : ℝ) (φ : 𝓢(Space (n * 3), ℂ)) (j : Fin n) : ℝ :=
  ∫ z, if nearFrac Z n * L < ‖pos j z‖ then ‖φ z‖ ^ 2 else 0

variable {Z}

lemma nearFrac_pos (hc : 0 < netCharge Z n) : 0 < nearFrac Z n := by
  unfold nearFrac; have : (0 : ℝ) ≤ n := n.cast_nonneg; positivity

lemma nearFrac_lt_one (hc : 0 < netCharge Z n) : nearFrac Z n < 1 := by
  unfold nearFrac
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [div_lt_one (by positivity)]; linarith

lemma n_div_le_aux (m c : ℝ) (hm : 0 ≤ m) (hc : 0 < c) :
    m * (1 / (1 - c / (2 * (m + c)))) ≤ m + c / 2 := by
  have h1 : 1 - c / (2 * (m + c)) = (2 * m + c) / (2 * (m + c)) := by
    field_simp; ring
  rw [h1, one_div_div, ← sub_nonneg]
  have : m + c / 2 - m * (2 * (m + c) / (2 * m + c)) = c ^ 2 / (2 * (2 * m + c)) := by
    field_simp; ring
  rw [this]; positivity

lemma n_div_le (hc : 0 < netCharge Z n) :
    (n : ℝ) * (1 / (1 - nearFrac Z n)) ≤ n + netCharge Z n / 2 :=
  n_div_le_aux _ _ n.cast_nonneg hc

/-- The singular part of the repulsion: electron `j` farther than `η L` from the origin. -/
noncomputable def singRep (L : ℝ) (Ψ : 𝓢(Space ((n + 1) * 3), ℂ)) (j : Fin n)
    (x : Space ((n + 1) * 3)) : ℝ :=
  if nearFrac Z n * L < ‖pos (Fin.succAbove 0 j) x‖ then
    ‖Ψ x‖ ^ 2 / ‖pos 0 x - pos (Fin.succAbove 0 j) x‖ else 0

variable (Z)

/-- **The interaction of the far electron, pointwise.** On the annulus it is at most
`-c/(4L) + K/L²` plus the singular repulsion from electrons beyond `η L`. -/
lemma interaction_le (hc : 0 < netCharge Z n) (g : 𝓢(R3, ℂ)) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ r, g r ≠ 0 → L < ‖r‖ ∧ ‖r‖ < 2 * L) (hρ : ∀ k, ‖R k‖ ≤ L / 2)
    (φ : 𝓢(Space (n * 3), ℂ)) (x : Space ((n + 1) * 3)) :
    (nucOf R Z 0 x + repOf 0 x) * ‖tensorS 0 g φ x‖ ^ 2 ≤
      (-(netCharge Z n) / (4 * L) + 2 * (∑ k, |Z k| * ‖R k‖) / L ^ 2) *
          ‖tensorS 0 g φ x‖ ^ 2 + ∑ j, singRep (Z := Z) L (tensorS 0 g φ) j x := by
  set Ψ := tensorS 0 g φ
  set r := pos 0 x
  by_cases hg : g r = 0
  · have hΨ : ‖Ψ x‖ ^ 2 = 0 := by rw [norm_tensorS_sq]; simp [r, hg]
    have hs : ∀ j, singRep (Z := Z) L Ψ j x = 0 := fun j => by
      unfold singRep; rw [hΨ]; simp
    simp [hΨ, hs]
  obtain ⟨hr1, hr2⟩ := hsupp r hg
  have hs : 0 < ‖r‖ := hL.trans hr1
  set η := nearFrac Z n
  have hη0 := (nearFrac_pos hc).le
  have hη1 := nearFrac_lt_one hc
  have hnuc : nucOf R Z 0 x ≤ -(∑ k, Z k) / ‖r‖ + 2 * (∑ k, |Z k| * ‖R k‖) / L ^ 2 := by
    unfold nucOf
    calc ∑ k, -Z k / ‖pos 0 x - R k‖ ≤ ∑ k, (-Z k / ‖r‖ + 2 * (|Z k| * ‖R k‖) / L ^ 2) :=
          Finset.sum_le_sum fun k _ => nuc_term_le hL (hρ k) hr1
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
            Finset.sum_neg_distrib, neg_div]
  have hrep : repOf 0 x ≤ n * (1 / ((1 - η) * ‖r‖)) +
      ∑ j, (if η * L < ‖pos (Fin.succAbove 0 j) x‖ then
        1 / ‖r - pos (Fin.succAbove 0 j) x‖ else 0) := by
    unfold repOf
    calc ∑ j, 1 / ‖pos 0 x - pos (Fin.succAbove 0 j) x‖ ≤
          ∑ j : Fin n, (1 / ((1 - η) * ‖r‖) + if η * L < ‖pos (Fin.succAbove 0 j) x‖ then
            1 / ‖r - pos (Fin.succAbove 0 j) x‖ else 0) :=
          Finset.sum_le_sum fun j _ => rep_term_le hL hη0 hη1 hr1
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hcoef : -(∑ k, Z k) / ‖r‖ + n * (1 / ((1 - η) * ‖r‖)) ≤ -(netCharge Z n) / (4 * L) := by
    have hnd := n_div_le hc
    have e1 : -(∑ k, Z k) / ‖r‖ + n * (1 / ((1 - η) * ‖r‖)) =
        -((∑ k, Z k) - n * (1 / (1 - η))) / ‖r‖ := by
      have : 0 < 1 - η := by linarith
      field_simp
      ring
    rw [e1]
    have hpos : netCharge Z n / 2 ≤ (∑ k, Z k) - n * (1 / (1 - η)) := by
      unfold netCharge at hnd ⊢; linarith
    have h2 : (netCharge Z n / 2) / (2 * L) ≤ ((∑ k, Z k) - n * (1 / (1 - η))) / ‖r‖ :=
      div_le_div₀ (by linarith) hpos hs (by linarith)
    have e2 : -(netCharge Z n) / (4 * L) = -((netCharge Z n / 2) / (2 * L)) := by ring
    rw [e2, neg_div]
    linarith
  have hΨ0 : 0 ≤ ‖Ψ x‖ ^ 2 := by positivity
  have hsing : (∑ j, (if η * L < ‖pos (Fin.succAbove 0 j) x‖ then
      1 / ‖r - pos (Fin.succAbove 0 j) x‖ else 0)) * ‖Ψ x‖ ^ 2 =
      ∑ j, singRep (Z := Z) L Ψ j x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold singRep
    split_ifs <;> simp [r, div_eq_mul_inv, mul_comm]
  calc (nucOf R Z 0 x + repOf 0 x) * ‖Ψ x‖ ^ 2
      ≤ ((-(∑ k, Z k) / ‖r‖ + 2 * (∑ k, |Z k| * ‖R k‖) / L ^ 2) +
          (n * (1 / ((1 - η) * ‖r‖)) + ∑ j, (if η * L < ‖pos (Fin.succAbove 0 j) x‖ then
            1 / ‖r - pos (Fin.succAbove 0 j) x‖ else 0))) * ‖Ψ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add hnuc hrep) hΨ0
    _ = (-(∑ k, Z k) / ‖r‖ + n * (1 / ((1 - η) * ‖r‖)) + 2 * (∑ k, |Z k| * ‖R k‖) / L ^ 2) *
          ‖Ψ x‖ ^ 2 + (∑ j, (if η * L < ‖pos (Fin.succAbove 0 j) x‖ then
            1 / ‖r - pos (Fin.succAbove 0 j) x‖ else 0)) * ‖Ψ x‖ ^ 2 := by ring
    _ ≤ _ := by
        rw [hsing]
        gcongr

lemma one_div_le_repOf (x : Space ((n + 1) * 3)) (j : Fin n) :
    1 / ‖pos 0 x - pos (Fin.succAbove 0 j) x‖ ≤ repOf 0 x := by
  unfold repOf
  exact Finset.single_le_sum (f := fun j => 1 / ‖pos 0 x - pos (Fin.succAbove 0 j) x‖)
    (fun j _ => by positivity) (Finset.mem_univ j)

variable {Z}

lemma integrable_singRep (L : ℝ) (Ψ : 𝓢(Space ((n + 1) * 3), ℂ)) (j : Fin n) :
    Integrable (singRep (Z := Z) L Ψ j) := by
  have hmeas : Measurable (singRep (Z := Z) L Ψ j) := by
    unfold singRep
    refine Measurable.ite (measurableSet_lt measurable_const
      ((contDiff_pos _).continuous.norm.measurable)) ?_ measurable_const
    exact (Ψ.continuous.norm.pow 2).measurable.div
      (((contDiff_pos 0).continuous.sub (contDiff_pos _).continuous).norm.measurable)
  refine (integrable_repOf_mul 0 Ψ).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hΨ : 0 ≤ ‖Ψ x‖ ^ 2 := by positivity
  unfold singRep
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity), div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_repOf x j) hΨ
  · simp only [norm_zero]
    exact mul_nonneg (repOf_nonneg 0 x) hΨ

/-- **The singular repulsion is controlled by the tail mass**:
`∫ S_j ≤ (t ∫|g|² + t⁻¹ ∫|∇g|²) · ∫_{|z_j| > ηL} |φ|²`. -/
lemma integral_singRep_le (g : 𝓢(R3, ℂ)) (φ : 𝓢(Space (n * 3), ℂ)) (L : ℝ) {t : ℝ}
    (ht : 0 < t) (j : Fin n) :
    ∫ x, singRep (Z := Z) L (tensorS 0 g φ) j x ≤
      (t * (∫ r, ‖g r‖ ^ 2) + (1 / t) * ∫ r, gradSqR g r) * tailMass Z n L φ j := by
  set C := t * (∫ r, ‖g r‖ ^ 2) + (1 / t) * ∫ r, gradSqR g r
  set S := singRep (Z := Z) L (tensorS 0 g φ) j
  have hmp := measurePreserving_splitPos (n := n) 0
  have hemb := measurableEmbedding_splitPos (n := n) 0
  have hSi := integrable_singRep (Z := Z) L (tensorS 0 g φ) j
  have hcomp : Integrable (fun p : R3 × Space (n * 3) => S (splitPos 0 p.1 p.2))
      (volume.prod volume) := (hmp.integrable_comp_emb hemb).mpr hSi
  have hval : ∀ r z, S (splitPos 0 r z) =
      if nearFrac Z n * L < ‖pos j z‖ then ‖φ z‖ ^ 2 * (‖g r‖ ^ 2 / ‖r - pos j z‖) else 0 := by
    intro r z
    simp only [S, singRep, pos_splitPos_self, pos_splitPos_succAbove, tensorS_splitPos,
      norm_mul, mul_pow]
    split_ifs <;> ring
  have hφi : Integrable fun z => if nearFrac Z n * L < ‖pos j z‖ then ‖φ z‖ ^ 2 else 0 := by
    refine (integrable_norm_sq_schwartz φ).mono'
      ((Measurable.ite (measurableSet_lt measurable_const
        ((contDiff_pos j).continuous.norm.measurable))
        (φ.continuous.norm.pow 2).measurable measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    split_ifs <;> simp
  rw [← hmp.integral_comp hemb, show (volume : Measure (R3 × Space (n * 3))) =
    volume.prod volume from rfl, integral_prod_symm _ hcomp, tailMass, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun r => ?_)
    (hφi.const_mul C) (ae_of_all _ fun z => ?_)
  · rw [hval]; split_ifs <;> positivity
  · simp only [hval]
    split_ifs with h
    · rw [integral_const_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (integral_div_norm_sub_le g (pos j z) ht).2
        (by positivity)
    · simp

variable (Z)

/-- **The form of the trial function.** For `g` supported in the annulus `L < |r| < 2L`, nuclei in
`|R_k| ≤ L/2`, and any `t > 0`,
`q_{n+1}(g ⊗ φ) ≤ ∫|g|² q_n(φ) + ½ ∫|∇g|² ∫|φ|² + (-c/(4L) + K/L²) ∫|g|² ∫|φ|²
  + (t ∫|g|² + t⁻¹ ∫|∇g|²) Σ_j τ_j(φ)`. -/
theorem form_tensorS_le (hc : 0 < netCharge Z n) (g : 𝓢(R3, ℂ)) {L : ℝ} (hL : 0 < L)
    (hsupp : ∀ r, g r ≠ 0 → L < ‖r‖ ∧ ‖r‖ < 2 * L) (hρ : ∀ k, ‖R k‖ ≤ L / 2)
    (φ : 𝓢(Space (n * 3), ℂ)) {t : ℝ} (ht : 0 < t) :
    kinForm (tensorS 0 g φ) + potForm (molecule (n + 1) R Z).potential (tensorS 0 g φ) ≤
      (∫ r, ‖g r‖ ^ 2) * (kinForm φ + potForm (molecule n R Z).potential φ) +
        (1 / 2) * (∫ r, gradSqR g r) * (∫ z, ‖φ z‖ ^ 2) +
        (-(netCharge Z n) / (4 * L) + 2 * (∑ k, |Z k| * ‖R k‖) / L ^ 2) *
          ((∫ r, ‖g r‖ ^ 2) * ∫ z, ‖φ z‖ ^ 2) +
        (t * (∫ r, ‖g r‖ ^ 2) + (1 / t) * ∫ r, gradSqR g r) * ∑ j, tailMass Z n L φ j := by
  set Ψ := tensorS 0 g φ
  set W := -(netCharge Z n) / (4 * L) + 2 * (∑ k, |Z k| * ‖R k‖) / L ^ 2
  set C := t * (∫ r, ‖g r‖ ^ 2) + (1 / t) * ∫ r, gradSqR g r
  obtain ⟨hPi, hP⟩ := integral_potRest_tensorS 0 g φ
    (integrable_molecule_potential_mul R Z n φ)
  have hNR : Integrable fun x => (nucOf R Z 0 x + repOf 0 x) * ‖Ψ x‖ ^ 2 :=
    ((integrable_nucOf_mul R Z 0 Ψ).add (integrable_repOf_mul 0 Ψ)).congr
      (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have hsplit : ∀ x, (molecule (n + 1) R Z).potential x * ‖Ψ x‖ ^ 2 =
      (molecule n R Z).potential (restPos 0 x) * ‖Ψ x‖ ^ 2 +
        (nucOf R Z 0 x + repOf 0 x) * ‖Ψ x‖ ^ 2 := fun x => by
    rw [molecule_potential_split R Z 0 x]; ring
  have hpot : potForm (molecule (n + 1) R Z).potential Ψ =
      (∫ r, ‖g r‖ ^ 2) * potForm (molecule n R Z).potential φ +
        ∫ x, (nucOf R Z 0 x + repOf 0 x) * ‖Ψ x‖ ^ 2 := by
    rw [potForm]
    simp_rw [hsplit]
    rw [integral_add hPi hNR, hP]
  have hsingi : Integrable fun x => ∑ j, singRep (Z := Z) L Ψ j x :=
    integrable_finsetSum _ fun j _ => integrable_singRep L Ψ j
  have hRi : Integrable fun x => W * ‖Ψ x‖ ^ 2 + ∑ j, singRep (Z := Z) L Ψ j x :=
    ((integrable_norm_sq_schwartz Ψ).const_mul W).add hsingi
  have hint := integral_mono hNR hRi fun x => interaction_le R Z hc g hL hsupp hρ φ x
  rw [integral_add ((integrable_norm_sq_schwartz Ψ).const_mul W) hsingi, integral_const_mul,
    integral_norm_tensorS_sq, integral_finsetSum _ fun j _ => integrable_singRep L Ψ j] at hint
  have hsing : ∑ j, ∫ x, singRep (Z := Z) L Ψ j x ≤ C * ∑ j, tailMass Z n L φ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => integral_singRep_le g φ L ht j
  rw [hpot, kinForm_tensorS]
  linarith

end Trial

end QM.Schrodinger.HVZ
