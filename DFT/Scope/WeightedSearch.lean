/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.WeightedPurification
import DFT.Scope.Representability
import QM.Finite.Ensemble.Variational
import ForMathlib.Analysis.Convex.CompactHull

/-!
# Density minimization at fixed ensemble weights

## Main results

* `fixed_minimum` and `relaxed_minimum` give the same spectral minimum.
* `supports_iff` characterizes the densities where a relaxed supporting
  potential also supports the exact search.
* `exists_support` supplies a relaxed supporting potential in the relative interior.
-/

namespace DFT.Scope
open Matrix Set QM.Finite QM.Finite.Ensemble
open scoped ComplexOrder
noncomputable section

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] {n : ℕ}
local notation "Mat" => Matrix d d ℂ
local notation "ONB " k => OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ d)

/-- The spectrum includes all multiplicities, even at zero. -/
def fixedSpectrum (ν : Mat) : Set (Mat) :=
  {Γ ∈ densMats | Γ.charpoly = ν.charpoly}

variable {ν : Matrix d d ℂ}

theorem compact_spectrum (hν : ν ∈ densMats) : IsCompact (fixedSpectrum ν) := by
  have hc : Continuous (ptrace (𝕜 := ℂ) (d := d)) := by
    apply continuous_matrix
    intro i j
    simp only [ptrace, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    fun_prop
  have ha : Continuous (auxMarginal (𝕜 := ℂ) (d := d)) := by
    unfold auxMarginal
    exact hc.comp (continuous_pi fun i => continuous_apply _)
  have he : fixedSpectrum ν = ptrace '' (unitVecs ∩ {Ψ | auxMarginal Ψ = ν}) := by
    ext Γ
    constructor
    · rintro ⟨hg, hs⟩
      obtain ⟨Ψ, hu, rfl, he⟩ := (exists_purification_marginals_iff hg hν).mpr hs
      exact ⟨Ψ, ⟨hu, he⟩, rfl⟩
    · rintro ⟨Ψ, ⟨hu, he⟩, rfl⟩
      have hg := ptrace_mem_densMats hu
      exact ⟨hg, (exists_purification_marginals_iff hg hν).mp ⟨Ψ, hu, rfl, he⟩⟩
  rw [he]
  exact (isCompact_unitVecs.inter_right (isClosed_eq ha continuous_const)).image hc

private lemma state_mem (hν : ν ∈ densMats) (w : Weights n) (e : Fin n ≃ d)
    (hw : ∀ i, hν.1.isHermitian.eigenvalues (e i) = w.w i) (b : ONB n) :
    state w b ∈ fixedSpectrum ν := by
  let U : Mat := fun i j => (b (e.symm j)) i
  let D := diagonal fun i => (hν.1.isHermitian.eigenvalues i : ℂ)
  have hU : Uᴴ * U = 1 := by
    ext i j
    change star (b (e.symm i)).ofLp ⬝ᵥ (b (e.symm j)).ofLp = _
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
    simp only [e.symm.injective.eq_iff]
  have hs : state w b = U * D * Uᴴ := by
    ext i j
    rw [state, Matrix.sum_apply, Matrix.mul_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold D
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [U, e.symm_apply_apply, hw, proj,
      vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
    ring
  refine ⟨is_state w b, ?_⟩
  rw [hs, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    hν.1.isHermitian.charpoly_eq, charpoly_diagonal]
  rfl

private lemma in_basis (hν : ν ∈ densMats) (w : Weights n) (e : Fin n ≃ d)
    (hw : ∀ i, hν.1.isHermitian.eigenvalues (e i) = w.w i)
    {Γ : Mat} (hg : Γ ∈ fixedSpectrum ν) : ∃ b : ONB n, Γ = state w b := by
  have h := hg.1.1.isHermitian
  have he := (h.eigenvalues_eq_eigenvalues_iff hν.1.isHermitian).mpr hg.2
  refine ⟨h.eigenvectorBasis.reindex e.symm, ?_⟩
  refine h.eq_sum_vecMulVec.trans ?_
  rw [← e.sum_comp, state]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he, hw, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  rfl

/-- Fixed spectrum and fixed frame weights give exactly the same trial states. -/
theorem fixedSpectrum_eq_range (hν : ν ∈ densMats) (w : Weights n) (e : Fin n ≃ d)
    (hw : ∀ i, hν.1.isHermitian.eigenvalues (e i) = w.w i) :
    fixedSpectrum ν = Set.range (state w : (ONB n) → _) := by
  ext Γ
  constructor
  · intro h
    obtain ⟨b,hb⟩ := in_basis hν w e hw h
    exact ⟨b,hb.symm⟩
  · rintro ⟨b,rfl⟩
    exact state_mem hν w e hw b

private lemma ofFn_reindex {k : ℕ} (h : k = n) (f : Fin k → ℝ) (g : Fin n → ℝ)
    (he : List.ofFn f = List.ofFn g) : ∃ e : Fin n ≃ Fin k, ∀ i, f (e i) = g i := by
  subst k
  rw [List.ofFn_inj] at he
  exact ⟨Equiv.refl _, fun i => congrFun he i⟩

/-- A diagonal representative, with an explicit reindexing of the ordered weights. -/
theorem weights_realization (w : Weights n) :
    ∃ (ν : Matrix (Fin n) (Fin n) ℂ) (hν : ν ∈ densMats) (e : Fin n ≃ Fin n),
      ∀ i, hν.1.isHermitian.eigenvalues (e i) = w.w i := by
  let A := diagonal (fun i => (w.w i : ℂ))
  have h : A ∈ densMats := by
    refine ⟨PosSemidef.diagonal (fun i => ?_), ?_⟩
    · change (0 : ℂ) ≤ (w.w i : ℂ)
      exact_mod_cast w.nonneg i
    · unfold A
      rw [trace_diagonal, ← Complex.ofReal_sum, w.total, Complex.ofReal_one]
  let H := h.1.isHermitian
  have hr : A.charpoly.roots =
      Multiset.map (fun i => (w.w i : ℂ)) Finset.univ.val := by
    unfold A
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hs : List.ofFn H.eigenvalues₀ = List.ofFn w.w := by
    rw [← H.sort_roots_charpoly_eq_eigenvalues₀, hr, Fin.univ_val_map,
      Multiset.map_coe, List.map_ofFn]
    change ((↑(List.ofFn (fun i => (w.w i : ℂ).re)) : Multiset ℝ).sort (· ≥ ·)) = _
    simp only [Complex.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact w.ordered.sortedGE_ofFn
  obtain ⟨e,he⟩ := ofFn_reindex (Fintype.card_fin n) _ _ hs
  let f : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨A,h,e.trans f,fun i => ?_⟩
  change H.eigenvalues₀ (f.symm (f (e i))) = _
  rw [Equiv.symm_apply_apply, he]

variable (S : Scope ℂ d m)

/-- Constrained search over a specified trial set. -/
def search (K : Set (Mat)) (ρ : m → ℝ) : EReal :=
  ⨅ Γ ∈ {Γ ∈ K | S.dens Γ = ρ}, (trv S.H0 Γ : EReal)

omit [Fintype m] in
theorem search_fixed (ν : Mat) : S.search (fixedSpectrum ν) = S.weightedFunctional ν := by
  funext ρ
  unfold search weightedFunctional fixedSpectrum
  congr 1
  funext Γ
  simp only [mem_ofPred_eq, and_assoc, and_left_comm, and_comm]

variable {K : Set (Matrix d d ℂ)} {ρ : m → ℝ}

omit [Fintype m] [DecidableEq d] in
theorem search_attained (hc : IsCompact K) (hr : ρ ∈ S.dens '' K) :
    ∃ Γ ∈ K, S.dens Γ = ρ ∧ S.search K ρ = trv S.H0 Γ :=
  hc.exists_eq_iInf_fiber S.continuous_dens.continuousOn (continuous_trv _).continuousOn hr

omit [Fintype m] [DecidableEq d] in
theorem search_empty (hr : ρ ∉ S.dens '' K) : S.search K ρ = ⊤ :=
  iInf_fiber_eq_top hr

/-- The external potential contributes a linear energy on each density fibre. -/
def cost (K : Set (Mat)) (v ρ : m → ℝ) : EReal :=
  S.search K ρ + ↑(ρ ⬝ᵥ v)

/-- A supporting field makes the prescribed density a global minimizer. -/
def Supports (K : Set (Mat)) (v ρ : m → ℝ) : Prop :=
  ∀ x, S.cost K v ρ ≤ S.cost K v x

omit [DecidableEq d] in
private lemma cost_le (v : m → ℝ) {Γ : Mat} (hΓ : Γ ∈ K) :
    S.cost K v (S.dens Γ) ≤ trv (S.ham v) Γ := by
  rw [cost, trv_ham, EReal.coe_add]
  exact add_le_add_left (iInf₂_le Γ ⟨hΓ, rfl⟩) _

omit [DecidableEq d] in
private lemma le_cost (hc : IsCompact K) {v : m → ℝ} {a : ℝ}
    (h : ∀ Γ ∈ K, a ≤ trv (S.ham v) Γ) (x : m → ℝ) : ↑a ≤ S.cost K v x := by
  by_cases hx : x ∈ S.dens '' K
  · obtain ⟨Γ, hΓ, rfl, he⟩ := S.search_attained hc hx
    rw [cost, he, ← EReal.coe_add, ← trv_ham]
    exact EReal.coe_le_coe_iff.mpr (h Γ hΓ)
  · rw [cost, S.search_empty hx, EReal.top_add_coe]
    exact le_top

omit [DecidableEq d] in
private lemma lift_minimum (hc : IsCompact K) {v : m → ℝ} {a : ℝ}
    (h : IsLeast (trv (S.ham v) '' K) a) :
    IsLeast (range (S.cost K v)) (a : EReal) := by
  have hl := S.le_cost hc (v := v) (a := a) (fun Γ hΓ => h.2 ⟨Γ, hΓ, rfl⟩)
  obtain ⟨Γ, hΓ, rfl⟩ := h.1
  refine ⟨⟨_, le_antisymm (S.cost_le v hΓ) (hl _)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hl x

omit [DecidableEq d] in
theorem supports_matrix_iff (hc : IsCompact K) (hne : K.Nonempty) (v : m → ℝ) :
    S.Supports K v ρ ↔ ∃ Γ ∈ K, S.dens Γ = ρ ∧ ∀ Δ ∈ K, trv (S.ham v) Γ ≤ trv (S.ham v) Δ := by
  constructor
  · intro h
    have hr : ρ ∈ S.dens '' K := by
      by_contra he
      obtain ⟨Γ, hg⟩ := hne
      have hh := (h _).trans (S.cost_le v hg)
      rw [cost, S.search_empty he, EReal.top_add_coe] at hh
      exact (EReal.coe_lt_top _).not_ge hh
    obtain ⟨Γ, hg, rfl, he⟩ := S.search_attained hc hr
    refine ⟨Γ, hg, rfl, fun Δ hd => ?_⟩
    have hh := (h _).trans (S.cost_le v hd)
    rwa [cost, he, ← EReal.coe_add, ← trv_ham, EReal.coe_le_coe_iff] at hh
  · rintro ⟨Γ, hg, rfl, hm⟩ x
    exact (S.cost_le v hg).trans (S.le_cost hc hm x)

omit [DecidableEq d] in
private lemma hull_minimum {H : Mat} {a : ℝ} (h : IsLeast (trv H '' K) a) :
    IsLeast (trv H '' convexHull ℝ K) a := by
  have hl : IsLinearMap ℝ (trv H) := ⟨trv_add_right H, fun r => trv_smul_right r H⟩
  refine ⟨image_mono (subset_convexHull ℝ K) h.1, ?_⟩
  rintro _ ⟨Γ, hΓ, rfl⟩
  exact convexHull_min (fun Δ hd => h.2 ⟨Δ, hd, rfl⟩) (convex_halfSpace_ge hl a) hΓ

omit [DecidableEq d] [Fintype d] in
theorem compact_hull [Finite d] (hc : IsCompact K) : IsCompact (convexHull ℝ K) := by
  let := Fintype.ofFinite d
  exact ForMathlib.isCompact_convexHull_of_finiteDimensional (E := d → d → ℂ) hc

section Spectrum

variable (hν : ν ∈ densMats) (w : Weights (n + 1)) (e : Fin (n + 1) ≃ d)
  (hw : ∀ i, hν.1.isHermitian.eigenvalues (e i) = w.w i)
  (v : m → ℝ) (E : Fin (n + 1) → ℝ)
  (u : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ d))
  (hE : Monotone E) (hu : ∀ j, S.ham v *ᵥ (u j).ofLp = (E j : ℂ) • (u j).ofLp)

include hν e hw u hE hu

private lemma matrix_minimum :
    IsLeast (trv (S.ham v) '' fixedSpectrum ν) (∑ i, w.w i * E i) := by
  have hm := Ensemble.minimum (S.isHermitian_ham v) hE hu w
  constructor
  · obtain ⟨b, hb⟩ := hm.1
    exact ⟨_, state_mem hν w e hw b, hb⟩
  · rintro _ ⟨Γ, hΓ, rfl⟩
    obtain ⟨b, rfl⟩ := in_basis hν w e hw hΓ
    exact hm.2 ⟨b, rfl⟩

/-- Fixed-spectrum minimization over densities recovers the ordered spectral sum. -/
theorem fixed_minimum :
    IsLeast (range fun x => S.weightedFunctional ν x + ↑(x ⬝ᵥ v)) ↑(∑ i, w.w i * E i) := by
  rw [← S.search_fixed]
  exact S.lift_minimum (compact_spectrum hν) (S.matrix_minimum hν w e hw v E u hE hu)

/-- Convexification leaves the minimum at each potential unchanged. -/
theorem relaxed_minimum :
    IsLeast (range (S.cost (convexHull ℝ (fixedSpectrum ν)) v)) ↑(∑ i, w.w i * E i) :=
  S.lift_minimum (compact_hull (compact_spectrum hν))
    (hull_minimum (S.matrix_minimum hν w e hw v E u hE hu))

end Spectrum

omit [DecidableEq d] [Fintype m] in
theorem relaxed_le (K : Set (Mat)) (ρ : m → ℝ) :
    S.search (convexHull ℝ K) ρ ≤ S.search K ρ :=
  le_iInf₂ fun Γ h => iInf₂_le Γ ⟨subset_convexHull ℝ K h.1, h.2⟩

omit [DecidableEq d] in
/-- The same potential supports the exact search precisely at contact with the relaxation. -/
theorem supports_iff (hc : IsCompact K) (hne : K.Nonempty) (v : m → ℝ) :
    S.Supports K v ρ ↔ S.Supports (convexHull ℝ K) v ρ ∧
      S.search K ρ = S.search (convexHull ℝ K) ρ := by
  have hle (x) : S.cost (convexHull ℝ K) v x ≤ S.cost K v x :=
    add_le_add_left (S.relaxed_le K x) _
  constructor
  · intro h
    obtain ⟨Γ, hΓ, rfl, hm⟩ := (S.supports_matrix_iff hc hne v).mp h
    have hh := hull_minimum (K := K) (H := S.ham v) (a := trv (S.ham v) Γ)
      ⟨⟨Γ, hΓ, rfl⟩, by rintro _ ⟨Δ, hd, rfl⟩; exact hm Δ hd⟩
    have hb (x) := (S.cost_le v hΓ).trans
      (S.le_cost (compact_hull hc)
        (v := v) (fun Δ hd => hh.2 ⟨Δ, hd, rfl⟩) x)
    refine ⟨fun x => (hle _).trans (hb x), le_antisymm ?_ (S.relaxed_le K _)⟩
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (hb _)
  · rintro ⟨hm, he⟩ x
    unfold cost
    rw [he]
    exact (hm x).trans (hle x)

omit [DecidableEq d] in
private lemma separate_below (hc : IsCompact K) (hv : Convex ℝ K) {c : ℝ}
    {Γ : Mat} (hg : Γ ∈ K) (he : S.dens Γ = ρ) (ht : c < trv S.H0 Γ)
    (hm : ∀ Δ ∈ K, S.dens Δ = ρ → c < trv S.H0 Δ) :
    ∃ (w : m → ℝ) (r : ℝ), c < r ∧ ∀ Δ ∈ K, r ≤ trv S.H0 Δ + (S.dens Δ - ρ) ⬝ᵥ w := by
  classical
  let f := fun Δ => (S.dens Δ, trv S.H0 Δ)
  have hl : IsLinearMap ℝ f :=
    ⟨fun x y => by simp [f, S.dens_add, trv_add_right],
      fun r x => by simp [f, S.dens_smul, trv_smul_right]⟩
  have hn : (ρ, c) ∉ f '' K := by
    rintro ⟨Δ, hd, heq⟩
    exact (hm Δ hd (congrArg Prod.fst heq)).ne (congrArg Prod.snd heq).symm
  obtain ⟨g, t, hg₁, hg₂⟩ := geometric_hahn_banach_point_closed (hv.is_linear_image hl)
    (hc.image (S.continuous_dens.prodMk (continuous_trv _))).isClosed hn
  let a := g (0, 1)
  let v : m → ℝ := fun i => g (fun j => if i = j then 1 else 0, 0)
  have hsplit (x : m → ℝ) (y : ℝ) : g (x, y) = x ⬝ᵥ v + y * a := by
    rw [clm_prod_apply, clm_fst_apply]
  have hb (Δ) (hd : Δ ∈ K) : t < S.dens Δ ⬝ᵥ v + trv S.H0 Δ * a := by
    rw [← hsplit]
    exact hg₂ _ ⟨Δ, hd, rfl⟩
  rw [hsplit] at hg₁
  have ha : 0 < a := by
    have hu := hb Γ hg
    rw [he] at hu
    by_contra! h
    nlinarith
  refine ⟨a⁻¹ • v, (t - ρ ⬝ᵥ v) / a, (lt_div_iff₀ ha).mpr (by linarith), fun Δ hd => ?_⟩
  rw [dotProduct_smul, smul_eq_mul, sub_dotProduct, div_le_iff₀ ha]
  field_simp
  linarith [hb Δ hd]

omit [DecidableEq d] in
/-- Every relative-interior density of a compact convex trial set admits a supporting field. -/
theorem exists_support (hc : IsCompact K) (hv : Convex ℝ K)
    (hr : ρ ∈ intrinsicInterior ℝ (S.dens '' K)) :
    ∃ v, S.Supports K v ρ := by
  have hx := intrinsicInterior_subset (𝕜 := ℝ) hr
  obtain ⟨Γ, hg, he, hf⟩ := S.search_attained hc hx
  have hn : K.Nonempty := ⟨Γ, hg⟩
  obtain ⟨v, hmax⟩ := hc.exists_isMaxOn_sInf_affine hn
    (a := fun Δ => S.dens Δ - ρ) (b := trv S.H0) (S.continuous_dens.sub continuous_const)
    (continuous_trv _) fun Δ hd => by
      obtain ⟨ε, hε, Λ, hΛ, h⟩ :=
        exists_add_smul_sub_mem_of_mem_intrinsicInterior hr (mem_image_of_mem S.dens hd)
      exact ⟨ε, hε, Λ, hΛ, by rw [h]; module⟩
  refine ⟨v, (S.supports_matrix_iff hc hn v).mpr ⟨Γ, hg, he, fun Δ hd => ?_⟩⟩
  rw [trv_ham, trv_ham, he]
  by_contra! h
  let c := trv S.H0 Δ + (S.dens Δ - ρ) ⬝ᵥ v
  have ht : c < trv S.H0 Γ := by unfold c; rw [sub_dotProduct]; linarith
  obtain ⟨w, r, hr, hw⟩ := S.separate_below hc hv hg he ht fun Λ hΛ hρ => by
    have hle : S.search K ρ ≤ trv S.H0 Λ := iInf₂_le Λ ⟨hΛ, hρ⟩
    rw [hf, EReal.coe_le_coe_iff] at hle
    exact ht.trans_le hle
  have hb := (hc.image ((continuous_trv S.H0).add
    ((S.continuous_dens.sub (continuous_const (y := ρ))).dotProduct
      (continuous_const (y := v))))).bddBelow
  apply hr.not_ge
  refine le_trans (le_csInf (hn.image _) ?_) ((hmax w).trans (csInf_le hb ⟨Δ, hd, rfl⟩))
  rintro _ ⟨Λ, hΛ, rfl⟩
  exact hw Λ hΛ

end

end DFT.Scope
