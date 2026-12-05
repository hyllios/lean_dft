/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.SlaterTests
import QM.ManyBody.Klyachko.VertexPolynomials
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Configuration witnesses for Schubert flags and polynomial weights

## Main results

* `hasSchubertFlag_of_label_support` constructs a common flag by a permutation when the
  supported configurations have zero total label for distinct orbital labels.
* `isPolynomialWeight_slater` gives the degree-one polynomial at the determinant spectrum.
-/

namespace QM.ManyBody.Klyachko

open Matrix Equiv.Perm MvPolynomial

variable {d N : ℕ}

/-- Configuration entries of an orbital map are its ordered exterior minors. -/
lemma modeRot_minor (b : Matrix (Fin d) (Fin d) ℂ) (t s : Finset (Fin d))
    (ht : t.card = N) (hs : s.card = N) :
    modeRot b t s = (b.submatrix (t.orderEmbOfFin ht) (s.orderEmbOfFin hs)).det := by
  cases hs
  have H := strV_overlap (fun k => Pi.single (t.orderEmbOfFin ht k) (1 : ℂ)) (rotOrb b s rfl)
  rw [strV_single, slaterVec_orderEmbOfFin] at H
  simpa [modeRot, rotOrb, Matrix.submatrix, Matrix.of_apply] using H

private lemma modeRot_prefix (hNd : N ≤ d) {b : Matrix (Fin d) (Fin d) ℂ}
    (hl : b.IsLowerTriangular) (s : Finset (Fin d)) :
    modeRot b (orbitalPrefix d N) s =
      if s = orbitalPrefix d N then ∏ i ∈ orbitalPrefix d N, b i i else 0 := by
  classical
  let t := orbitalPrefix d N
  have ht : t.card = N := card_orbitalPrefix hNd
  by_cases hs : s.card = N
  · rw [modeRot_minor b t s ht hs]
    split_ifs with h
    · subst s
      rw [det_of_isLowerTriangular (b.submatrix (t.orderEmbOfFin ht) (t.orderEmbOfFin ht))
        (fun {i j} hij => hl ((t.orderEmbOfFin ht).strictMono (show i < j from hij)))]
      exact (t.orderIsoOfFin ht).toEquiv.prod_comp (fun i : t => b i i) |>.trans
        (Finset.prod_coe_sort t (fun i => b i i))
    · obtain ⟨j, hjs, hjt⟩ : ∃ j ∈ s, j ∉ t := by
        by_contra! hsub
        exact h (Finset.eq_of_subset_of_card_le hsub (ht.trans hs.symm).le)
      obtain ⟨k, hk⟩ := (s.range_orderEmbOfFin hs).ge hjs
      apply det_eq_zero_of_column_eq_zero k
      intro i
      have hi := (Finset.mem_filter.mp (t.orderEmbOfFin_mem ht i)).2
      have hj : N ≤ j.val := by simpa [t, orbitalPrefix] using hjt
      change b _ _ = 0
      rw [hk]
      exact hl (show (t.orderEmbOfFin ht i).val < j.val by omega)
  · have ne : s ≠ orbitalPrefix d N := fun e => hs (e ▸ ht)
    simp only [ne, ↓reduceIte]
    exact strV_apply_eq_zero _ (by omega : t.card ≠ s.card)

/-- The coordinate of the first determinant transforms by the product of the first
`N` diagonal entries. It witnesses the Slater spectrum at every filling. -/
theorem isPolynomialWeight_slater (hNd : N ≤ d) :
    IsPolynomialWeight d N (fun i => if i.val < N then 1 else 0) := by
  classical
  let t := orbitalPrefix d N
  let c : Conf d N := ⟨t, card_orbitalPrefix hNd⟩
  let k (i : Fin d) : ℕ := if i.val < N then 1 else 0
  refine ⟨1, k, X c, zero_lt_one, X_ne_zero _, isHomogeneous_X _ _ , ?_, fun i => ?_⟩
  · intro b hl _ z _
    simp only [sectorEval, eval_X]
    change (∑ s, modeRot b t s * z s) = (∏ i, b i i ^ k i) * z t
    simp only [t, modeRot_prefix hNd hl, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp [k, orbitalPrefix, Finset.prod_filter, apply_ite]
  · by_cases hi : i.val < N <;> simp [k, hi]

/-- If row `i` is supported at columns at most `u i`, the northeast block has at
most the number of active rows prescribed by `u`. -/
lemma rank_block_of_row_support (u : Equiv.Perm (Fin d)) (b : Matrix (Fin d) (Fin d) ℂ)
    (support : ∀ i k, u i < k → b i k = 0) (j l : Fin d) :
    (b.submatrix ((↑) : ↥(Finset.Iic j) → Fin d)
      ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤
      ((Finset.Iic j).filter fun i => l < u i).card := by
  let S := Finset.Iic j
  let rows := S.attach.filter (fun i => l < u i.val)
  have hc : rows.card = (S.filter fun i => l < u i).card := by
    rw [show rows = _ from Finset.filter_attach (fun i => l < u i) S]
    simp
  rw [← hc]
  apply rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro i hi
  ext k
  have h : ¬ l < u i.val := by simpa [rows] using hi
  have hk : l < k.val := by simpa only [Finset.mem_compl, Finset.mem_Iic, not_le] using k.property
  exact support i.val k.val ((le_of_not_gt h).trans_lt hk)

private lemma perm_minor_zero (u : Equiv.Perm (Fin d)) {t s : Finset (Fin d)}
    (ht : t.card = N) (hne : t.map u.toEmbedding ≠ s) :
    modeRot (u.permMatrix ℂ) t s = 0 := by
  by_cases hs : s.card = N
  · rw [modeRot_minor _ t s ht hs]
    obtain ⟨i, hit, hi⟩ : ∃ i ∈ t, u i ∉ s := by
      by_contra! h
      apply hne
      apply Finset.eq_of_subset_of_card_le _ (by simp [ht, hs])
      intro j hj
      obtain ⟨i, hit, rfl⟩ := Finset.mem_map.mp hj
      exact h i hit
    obtain ⟨i', h'⟩ := (t.range_orderEmbOfFin ht).ge hit
    apply det_eq_zero_of_row_eq_zero i'
    intro k
    have ne : u i ≠ s.orderEmbOfFin hs k := fun e => hi (e ▸ s.orderEmbOfFin_mem hs k)
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h', ne]
  · exact strV_apply_eq_zero _ (by omega : t.card ≠ s.card)

/-- The northeast block row counts of a subword are bounded by those of the full
reduced word. -/
lemma subword_block_count {vw q : List (AdjacentPair d)} {v : Equiv.Perm (Fin d)}
    (hv : IsReducedWord vw v) (hq : q.Sublist vw) (j l : Fin d) :
    ((Finset.Iic j).filter fun i => l < wordPermutation q i).card ≤
      ((Finset.Iic j).filter fun i => l < v i).card := by
  let u := wordPermutation q
  have h := subword_prefix_count hv hq j (l.val + 1)
  have counts (p : Equiv.Perm (Fin d)) := (Finset.Iic j).card_filter_add_card_filter_not
    (fun i => (p i).val < l.val + 1)
  have eq (p : Equiv.Perm (Fin d)) : ((Finset.Iic j).filter fun i => ¬ (p i).val < l.val + 1) =
      ((Finset.Iic j).filter fun i => l < p i) := by
    apply Finset.filter_congr
    intro i _
    change (¬ (p i).val < l.val + 1) ↔ l.val < (p i).val
    omega
  have hu := counts u
  have hv' := counts v
  rw [eq] at hu hv'
  change ((Finset.Iic j).filter fun i => (v i).val < _).card ≤
    ((Finset.Iic j).filter fun i => (u i).val < _).card at h
  change ((Finset.Iic j).filter fun i => l < u i).card ≤ _
  omega

/-- If distinct integer labels sum to zero on every supported configuration, every
nonzero Schubert coefficient supplies an actual permutation matrix meeting the rank and
vanishing conditions simultaneously. No assumption on the test ordering is needed. -/
theorem hasSchubertFlag_of_label_support (hNd : N ≤ d) (Ψ : Fock d) (label : Fin d → ℤ)
    (hinj : Function.Injective label)
    (support : ∀ s : Conf d N, Ψ s.val ≠ 0 → ∑ i ∈ s.val, label i = 0)
    (o : Fin (d.choose N) ≃ Conf d N) (v : Equiv.Perm (Fin d))
    (w : Equiv.Perm (Fin (d.choose N))) (vw sw)
    (hv : IsReducedWord vw v) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : schubertCoefficient o vw sw ≠ 0) :
    HasSchubertFlag Ψ o v (w.symm ⟨0, Nat.choose_pos hNd⟩) := by
  obtain ⟨q, hq, hnz⟩ := exists_subword_nonzero hNd label hinj o w vw sw hw hc
  let u := wordPermutation q
  refine ⟨u.permMatrix ℂ, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change u.permMatrix ℂ * (u.permMatrix ℂ)ᴴ = 1
    simp [← permMatrix_mul]
  · intro j l
    apply (rank_block_of_row_support u _ (fun i k h => ?_) j l).trans
      (subword_block_count hv hq j l)
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h.ne]
  · intro k hk
    let t := (o k).val
    change (∑ s, modeRot (u.permMatrix ℂ) t s * Ψ s) = 0
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : t.map u.toEmbedding = s
    · subst s
      apply mul_eq_zero_of_right
      by_contra h
      have hz := support ⟨_, by simp [t, (o k).property]⟩ h
      exact hnz k hk (by simpa [Finset.sum_map, u, t] using hz)
    · rw [perm_minor_zero u (o k).property hs, zero_mul]

/-- An admissible ordered occupation vector with at most one distinct fractional
value is a vertex. The endpoint and ordering constraints force any segment through
it to have the same endpoints on each level, and the trace fixes the remaining level. -/
theorem mem_vertices_of_single_fractional_level (hNd : N ≤ d) {x : Fin d → ℝ}
    (hx : x ∈ occupationPolytope hNd) (c : ℝ) (levels : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = c) :
    x ∈ (occupationPolytope hNd).extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
  have mix (i) : a * y i + b * z i = x i := congrFun hmix i
  have tight {u v u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v')
      (h : a * u + b * v = a * u' + b * v') : u = u' :=
    hu.eq_of_not_lt fun hlt => (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
      (mul_le_mul_of_nonneg_left hv hb.le)).ne h
  have fixed (i) (hi : x i = 0 ∨ x i = 1) : y i = x i := by
    rcases hi with h | h <;> rw [h]
    · apply Eq.symm (tight (hy.2.1 i).1 (hz.2.1 i).1 ?_)
      simp [mix, h]
    · apply tight (hy.2.1 i).2 (hz.2.1 i).2
      simp [mix, h, hab]
  have equal (i j) (h : x i = x j) : y i = y j := by
    rcases le_total i j with hij | hji
    · exact (tight (hy.1 hij) (hz.1 hij) (by rw [mix, mix]; exact h.symm)).symm
    · exact tight (hy.1 hji) (hz.1 hji) (by rwa [mix, mix])
  funext i
  rcases levels i with hi | hi | hi
  · exact fixed i (Or.inl hi)
  · exact fixed i (Or.inr hi)
  have both (j) : y j = x j ∨ (y j = y i ∧ x j = x i) := by
    rcases levels j with hj | hj | hj
    · exact Or.inl (fixed _ (Or.inl hj))
    · exact Or.inl (fixed _ (Or.inr hj))
    · exact Or.inr ⟨equal j i (hj.trans hi.symm), hj.trans hi.symm⟩
  rcases lt_trichotomy (y i) (x i) with h | h | h
  · have H := Finset.sum_lt_sum (s := Finset.univ) (f := y) (g := x)
        (fun j _ => (both j).elim Eq.le fun e => by rw [e.1, e.2]; exact h.le)
        ⟨i, Finset.mem_univ _, h⟩
    exact False.elim (H.ne (hy.2.2.1.trans hx.2.2.1.symm))
  · exact h
  · have H := Finset.sum_lt_sum (s := Finset.univ) (f := x) (g := y)
        (fun j _ => (both j).elim (fun e => e.ge) fun e => by rw [e.1, e.2]; exact h.le)
        ⟨i, Finset.mem_univ _, h⟩
    exact False.elim (H.ne (hx.2.2.1.trans hy.2.2.1.symm))

end QM.ManyBody.Klyachko
