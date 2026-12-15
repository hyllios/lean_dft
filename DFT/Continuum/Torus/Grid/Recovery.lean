/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Interaction

/-! # The Fourier box parametrizes the entire site space -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

/-- Physical position of a tuple of site labels. -/
def position (b : ℕ) (j : Fin N → Fin (sites b)) : UnitAddTorus (Fin N) :=
  fun i ↦ ↑(((j i).val : ℝ) / sites b)

lemma snap_position (b : ℕ) (x : UnitAddTorus (Fin N)) :
    ∃ j, position b j = snap b x := by
  have he (i) : ∃ t : Fin (sites b), (↑((t.val : ℝ) / sites b) : UnitAddCircle) = snap b x i := by
    obtain ⟨k, hk, h⟩ := (AddCircle.nsmul_eq_zero_iff (show 0 < sites b by unfold sites; omega)).mp
      (node_grid b (x i))
    exact ⟨⟨k, hk⟩, by simpa [snap] using h⟩
  choose j hj using he
  exact ⟨j, funext hj⟩

private def extend (c : ↥(modes N b) → ℂ) (k : Fin N → ℤ) :=
  if hk : k ∈ modes N b then c ⟨k, hk⟩ else 0

/-- Site evaluation with a centered symmetric choice of frequencies. -/
def evaluate (N b : ℕ) :
    (↥(modes N b) → ℂ) →ₗ[ℂ] ((Fin N → Fin (sites b)) → ℂ) where
  toFun c j := ∑ k ∈ modes N b, extend c k * mFourier k (position b j)
  map_add' c d := by
    funext j
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    simp [extend, hk, add_mul]
  map_smul' t c := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp [extend, hk, mul_assoc]

lemma eval_injective (N b : ℕ) : Function.Injective (evaluate N b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have he : ∑ k ∈ modes N b, extend c k • mode b k = 0 := by
    apply Lp.ext
    have hh (k : Fin N → ℤ) : ⇑(extend c k • mode b k) =ᵐ[torusMeasure _]
        fun x ↦ extend c k * mFourier k (snap b x) := by
      filter_upwards [Lp.coeFn_smul (extend c k) (mode b k), mode_ae b k] with x hs hk
      rw [hs, Pi.smul_apply, hk, smul_eq_mul]
    refine (Lp.coeFn_finsetSum (modes N b) _).trans ?_
    filter_upwards [ae_all_iff.mpr hh, Lp.coeFn_zero ℂ 2 (torusMeasure (Fin N))] with x hx hz
    obtain ⟨j, hj⟩ := snap_position b x
    rw [Finset.sum_apply, hz]
    refine Eq.trans (sum_congr rfl fun k _ ↦ hx k) ?_
    rw [← hj]
    exact congrFun hc j
  have hh := parseval b (extend c)
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hh
  funext k
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hh.symm k.val k.prop
  simpa [extend, k.prop] using hz

lemma eval_bijective (N b : ℕ) : Function.Bijective (evaluate N b) := by
  refine ⟨eval_injective N b,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (eval_injective N b)⟩
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe, modes, Fintype.card_piFinset]
  have h : (Icc (-(b : ℤ)) b).card = sites b := by rw [Int.card_Icc, sites]; omega
  simp [h]


lemma polynomial_sites (u : TorusL2 (Fin N)) (b : ℕ) (j : Fin N → Fin (sites b)) :
    boxPolynomial u b (position b j) =
      evaluate N b (fun k ↦ mFourierCoeff u k.val) j := by
  rw [box_eval]
  exact sum_congr rfl fun k hk ↦ by simp [extend, hk]

lemma interpolation (b : ℕ) (f : (Fin N → Fin (sites b)) → ℂ) :
    ∃! u : TorusL2 (Fin N), Band b u ∧ ∀ j, boxPolynomial u b (position b j) = f j := by
  obtain ⟨c, hc⟩ := (eval_bijective N b).2 f
  let v : TorusL2 (Fin N) := ∑ k ∈ modes N b, extend c k • torusBasis k
  have he (k : ↥(modes N b)) : mFourierCoeff v k.val = c k := by
    simp only [v, ← torusBasis_repr, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply, smul_eq_mul]
    simp [Pi.single_apply, k.prop, extend]
  have hv : (fun k : ↥(modes N b) ↦ mFourierCoeff (boxWave v b) k.val) = c := by
    funext k
    rw [coeff_boxWave, ite_eq_left k.prop, he]
  refine ⟨boxWave v b, ⟨projection_band b v, fun j ↦ ?_⟩, ?_⟩
  · rw [polynomial_sites, hv, hc]
  intro u hu
  have he' : (fun k : ↥(modes N b) ↦ mFourierCoeff u k.val) = c := by
    apply eval_injective
    funext j
    rw [← polynomial_sites, hu.2 j, hc]
  apply eq_of_mFourierCoeff_eq
  intro k
  conv_lhs => rw [← (show boxWave u b = u from hu.1)]
  rw [coeff_boxWave, coeff_boxWave]
  split
  · rename_i h
    exact (congrFun he' ⟨k, h⟩).trans (he ⟨k, h⟩).symm
  rfl

lemma site_exchange (u v : TorusL2 (Fin N)) (b : ℕ) (σ : Equiv.Perm (Fin N)) (c : ℂ)
    (h : ∀ j, boxPolynomial u b (position b (j ∘ σ)) = c * boxPolynomial v b (position b j))
    (x : UnitAddTorus (Fin N)) :
    boxPolynomial u b (x ∘ σ) = c * boxPolynomial v b x := by
  let d : ↥(modes N b) → ℂ := fun k ↦ mFourierCoeff u (k.val ∘ σ)
  let e : ↥(modes N b) → ℂ := fun k ↦ c * mFourierCoeff v k.val
  have he (z : UnitAddTorus (Fin N)) : boxPolynomial u b (z ∘ σ) =
      ∑ k ∈ modes N b, extend d k * mFourier k z := by
    rw [box_eval]
    symm
    apply sum_equiv (σ.symm.arrowCongr (Equiv.refl ℤ))
    · intro k
      change k ∈ modes _ b ↔ k ∘ σ ∈ modes _ b
      simp only [modes, Fintype.mem_piFinset, Function.comp_apply]
      exact σ.surjective.forall
    intro k hk
    change _ = mFourierCoeff u (k ∘ σ) * mFourier (k ∘ σ) (z ∘ σ)
    simp [extend, hk, d, mFourier_comp_equiv]
  have hv (z : UnitAddTorus (Fin N)) : c * boxPolynomial v b z =
      ∑ k ∈ modes N b, extend e k * mFourier k z := by
    rw [box_eval, mul_sum]
    exact sum_congr rfl fun k hk ↦ by simp [extend, hk, e, mul_assoc]
  have hd : d = e := by
    apply eval_injective
    funext j
    exact (he (position b j)).symm.trans ((h j).trans (hv (position b j)))
  rw [he, hv, hd]

/-- The labels of the cell containing a configuration. -/
def labels (b : ℕ) (x : UnitAddTorus (Fin N)) := (snap_position b x).choose

theorem complete (b : ℕ)
    (f : (Fin (n + 1) → Fin (spin + 1)) → (Fin (n + 1) → Fin (sites b)) → ℂ)
    (ha : ∀ s j (σ : Equiv.Perm (Fin (n + 1))),
      f (s ∘ σ) (j ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * f s j)
    (hn : ∑ s, ∫ z, ‖f s (labels b z)‖ ^ 2 ∂torusMeasure _ = 1) :
    ∃ u : UnitFermion n spin, OnGrid b u ∧
      (∀ s j, boxPolynomial (u.val.val s) b (position b j) = f s j) ∧
      ∀ s, ⇑(samples b u s) =ᵐ[torusMeasure _] fun z ↦ f s (labels b z) := by
  choose v hb hv using fun s ↦ (interpolation b (f s)).exists
  have he (s) : ⇑(v s) =ᵐ[torusMeasure _] boxPolynomial (v s) b := by
    have hh := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (torusMeasure _) (boxPolynomial (v s) b)
    change ⇑(boxWave (v s) b) =ᵐ[torusMeasure _] _ at hh
    rwa [show boxWave (v s) b = v s from hb s] at hh
  have hD : v ∈ fermionDomain (n + 1) spin := by
    refine mem_fermionDomain_of_repr v (fun s ↦ ?_) he fun s x σ ↦ ?_
    · exact (show boxWave (v s) b = v s from hb s) ▸ boxWave_memWs (v s) b 1
    exact site_exchange _ _ b σ _ (fun j ↦ by rw [hv, hv, ha]) x
  have hs (s) : ⇑(sample b (v s)) =ᵐ[torusMeasure _] fun z ↦ f s (labels b z) := by
    filter_upwards [sample_ae b (v s)] with z hz
    exact hz.trans (by rw [← (snap_position b z).choose_spec]; exact hv _ _)
  have hm : ∑ s, ‖v s‖ ^ 2 = 1 := by
    refine Eq.trans (sum_congr rfl fun s _ ↦ ?_) hn
    rw [← (show ‖sample b (v s)‖ ^ 2 = ‖v s‖ ^ 2 by
      rw [sample_sq, show boxWave (v s) b = v s from hb s]),
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hs s] with z hz
    rw [real_inner_self_eq_norm_sq, hz]
  exact ⟨⟨⟨v, hD⟩, hm⟩, hb, hv, hs⟩

end
end DFT.Continuum.Torus.Grid
