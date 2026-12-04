/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Geometry.Convex.RationalHalfspaces
import QM.ManyBody.Klyachko.Criterion

/-!
# Finite rational generalized Pauli inequalities

## Main results

* `exists_finset_klyachko_inequalities` expresses the generalized Pauli constraints at
  fixed filling as a finite intersection of rational affine halfspaces in occupation space.
* `exists_rdm1_of_rat_klyachko` reduces sufficiency to admissible rational occupations.
-/

namespace QM.ManyBody.Klyachko

open Equiv.Perm

private abbrev WeightForm (d : ℕ) := (Fin d → ℚ) →ₗ[ℚ] ℚ

private noncomputable def subsetWeight {d N : ℕ} (s : QM.ManyBody.Conf d N) : WeightForm d :=
  ∑ i ∈ s.val, LinearMap.proj i

private lemma subsetWeight_apply {d N : ℕ} (s : QM.ManyBody.Conf d N) (a : Fin d → ℚ) :
    subsetWeight s a = ∑ i ∈ s.val, a i := by
  simp [subsetWeight, LinearMap.sum_apply]

private noncomputable def differences {ι : Type*} [Fintype ι] [LinearOrder ι]
    {d : ℕ} (A : ι → WeightForm d) : Finset (WeightForm d) := by
  classical
  exact Finset.univ.image (fun p : {p : ι × ι // p.1 < p.2} => A p.val.1 - A p.val.2)

private lemma differences_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    {d : ℕ} (A : ι → WeightForm d) (q : Fin d → ℚ) :
    (∀ L ∈ differences A, 0 < L q) ↔ StrictAnti (fun i => A i q) := by
  classical
  constructor
  · intro h i j hij
    let p : {p : ι × ι // p.1 < p.2} := ⟨(i, j), hij⟩
    exact sub_pos.mp (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  · intro h L hL
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
    exact sub_pos.mpr (h p.property)

private noncomputable def chamberRows {d N D : ℕ} (order : Fin D ≃ QM.ManyBody.Conf d N) :
    Finset (WeightForm d) := by
  classical
  exact differences (fun i : Fin d => (LinearMap.proj i : WeightForm d)) ∪
    differences (fun k => subsetWeight (order k))

private lemma chamberRows_pos {d N D : ℕ} (order : Fin D ≃ QM.ManyBody.Conf d N) (q : Fin d → ℚ) :
    (∀ L ∈ chamberRows order, 0 < L q) ↔ StrictAnti (fun i => (q i : ℝ)) ∧
      StrictAnti (fun k => ∑ i ∈ (order k).val, (q i : ℝ)) := by
  classical
  rw [chamberRows, Finset.forall_mem_union, differences_pos, differences_pos]
  simp only [LinearMap.proj_apply, subsetWeight_apply, StrictAnti, ← Rat.cast_sum, Rat.cast_lt]

/-- Passing from a strict rational chamber to its closed halfspaces preserves homogeneous
inequalities. If the inequality fails at a wall vector, adding enough of that vector
to any interior witness gives a strict counterexample. -/
private lemma nonneg_on_walls {d : ℕ} {R : Finset (WeightForm d)}
    {u x : Fin d → ℚ} (hu : ∀ L ∈ R, 0 < L u) (hx : ∀ L ∈ R, 0 ≤ L x)
    (f : (Fin d → ℚ) →ₗ[ℚ] ℝ) (hf : ∀ a, (∀ L ∈ R, 0 < L a) → 0 ≤ f a) : 0 ≤ f x := by
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (f u / -f x)
  have hlt := (div_lt_iff₀ (neg_pos.mpr h)).mp hm
  have H := hf (u + m • x) (fun L hL => by
    rw [map_add, map_nsmul, nsmul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hu L hL) (mul_nonneg (Nat.cast_nonneg _) (hx L hL)))
  rw [map_add, map_nsmul, nsmul_eq_mul] at H
  linarith

private noncomputable def slack {d N : ℕ} (s : QM.ManyBody.Conf d N) (v : Equiv.Perm (Fin d))
    (n : Fin d → ℝ) : (Fin d → ℚ) →ₗ[ℚ] ℝ :=
  (Algebra.linearMap ℚ ℝ).comp (subsetWeight s) -
    ∑ i, (LinearMap.proj i : WeightForm d).smulRight (n (v i))

private lemma slack_nonneg {d N : ℕ} (s : QM.ManyBody.Conf d N) (v : Equiv.Perm (Fin d))
    (n : Fin d → ℝ) (q : Fin d → ℚ) :
    0 ≤ slack s v n q ↔ ∑ i, (q i : ℝ) * n (v i) ≤ ∑ i ∈ s.val, (q i : ℝ) := by
  simp [slack, subsetWeight_apply, LinearMap.sum_apply, Rat.smul_def]

/-- A nonzero Schubert coefficient gives the same inequality at a rational wall of
an attained chamber. Ties in either the orbital or the determinant weights are allowed. -/
theorem test_le_on_chamber_wall {d N : ℕ} (hNd : N ≤ d) {n : Fin d → ℝ}
    (hn : SatisfiesKlyachko hNd n) (o : Fin (d.choose N) ≃ QM.ManyBody.Conf d N)
    (u a : Fin d → ℚ) (hu : StrictAnti u)
    (hou : StrictAnti (fun k => ∑ i ∈ (o k).val, u i))
    (ha : Antitone a) (hoa : Antitone (fun k => ∑ i ∈ (o k).val, a i))
    (v : Equiv.Perm (Fin d)) (w : Equiv.Perm (Fin (d.choose N)))
    (hlen : inversionCount v = inversionCount w) (vw sw)
    (hv : IsReducedWord vw v) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : schubertCoefficient o vw sw ≠ 0) :
    ∑ i, (a i : ℝ) * n (v i) ≤ ∑ i ∈ (o (w.symm ⟨0, Nat.choose_pos hNd⟩)).val, (a i : ℝ) := by
  classical
  apply (slack_nonneg ..).mp
  have H := (chamberRows_pos o u).mpr (by
    simp only [StrictAnti, ← Rat.cast_sum, Rat.cast_lt]
    exact ⟨hu, hou⟩)
  apply nonneg_on_walls H
  · intro L hL
    rcases Finset.mem_union.mp hL with hL | hL
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
      exact sub_nonneg.mpr (ha p.property.le)
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
      simp only [LinearMap.sub_apply, subsetWeight_apply]
      exact sub_nonneg.mpr (hoa p.property.le)
  · intro q hq
    obtain ⟨h₁,h₂⟩ := (chamberRows_pos o q).mp hq
    exact (slack_nonneg ..).mpr (hn _ h₁ o h₂ v w hlen vw sw hv hw hc)

private def activeTest {d N : ℕ} (order : Fin (d.choose N) ≃ QM.ManyBody.Conf d N)
    (v : Equiv.Perm (Fin d)) (w : Equiv.Perm (Fin (d.choose N))) : Prop :=
  (∃ q, ∀ L ∈ chamberRows order, 0 < L q) ∧ inversionCount v = inversionCount w ∧
    ∃ vw sw, IsReducedWord vw v ∧ IsReducedWord sw (w⁻¹ * Fin.revPerm) ∧
      schubertCoefficient order vw sw ≠ 0

/-- At fixed particle and orbital counts the entire system of generalized Pauli tests is
equivalent, for every real occupation vector, to finitely many rational affine inequalities.
The finite normals may lie on walls of determinant-ordering chambers. -/
theorem exists_finset_klyachko_inequalities {d N : ℕ} (hNd : N ≤ d) :
    ∃ H : Finset ((Fin d → ℚ) × ℚ), ∀ n : Fin d → ℝ, SatisfiesKlyachko hNd n ↔
      ∀ h ∈ H, ∑ i, (h.1 i : ℝ) * n i ≤ (h.2 : ℝ) := by
  classical
  let D := d.choose N
  let first : Fin D := ⟨0, Nat.choose_pos hNd⟩
  let T := (Fin D ≃ QM.ManyBody.Conf d N) × Equiv.Perm (Fin d) × Equiv.Perm (Fin D)
  choose G hG htest using fun o : Fin D ≃ QM.ManyBody.Conf d N =>
    LinearMap.exists_finset_nonneg_tests (chamberRows o)
  let tests : Finset T := Finset.univ.filter (fun t => activeTest t.1 t.2.1 t.2.2)
  let row (t : T) (q : Fin d → ℚ) : (Fin d → ℚ) × ℚ :=
    (fun i => q (t.2.1.symm i), subsetWeight (t.1 (t.2.2.symm first)) q)
  refine ⟨tests.biUnion (fun t => (G t.1).image (row t)), ?_⟩
  intro n
  have hrow (t : T) (q : Fin d → ℚ) :
      (∑ i, ((row t q).1 i : ℝ) * n i ≤ ((row t q).2 : ℝ)) ↔
        0 ≤ slack (t.1 (t.2.2.symm first)) t.2.1 n q := by
    rw [slack_nonneg, ← Equiv.sum_comp t.2.1 (fun i => ((row t q).1 i : ℝ) * n i)]
    simp [row, subsetWeight_apply]
  rw [satisfiesKlyachko_iff_rat_tests]
  constructor
  · intro hn h hh
    obtain ⟨t, ht, hh⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨⟨u, hu⟩, hlen, vw, sw, hv, hw, hc⟩ := (Finset.mem_filter.mp ht).2
    apply (hrow t g).mpr
    apply nonneg_on_walls hu (hG t.1 g hg)
    intro a ha
    obtain ⟨ha', hb⟩ := (chamberRows_pos t.1 a).mp ha
    exact (slack_nonneg ..).mpr (hn a ha' t.1 hb t.2.1 t.2.2 hlen vw sw hv hw hc)
  · intro hn q ha order
    dsimp only
    intro hb v w hlen vw sw hv hw hc
    let t : T := (order, v, w)
    have hq := (chamberRows_pos order q).mpr ⟨ha, hb⟩
    have ht : t ∈ tests := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨⟨q, hq⟩, hlen, vw, sw, hv, hw, hc⟩⟩
    apply (slack_nonneg (order (w.symm first)) v n q).mp
    apply htest order _ _ q (fun L hL => (hq L hL).le)
    intro g hg
    exact (hrow t g).mp (hn _ (Finset.mem_biUnion.mpr
      ⟨t, ht, Finset.mem_image_of_mem (row t) hg⟩))

open Filter Topology

/-- Every admissible occupation spectrum is a limit of admissible rational spectra at
the same filling, including on faces cut out by saturated inequalities. -/
theorem mem_closure_rat_klyachko {d N : ℕ} (hNd : N ≤ d) {n : Fin d → ℝ}
    (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = N)
    (hK : SatisfiesKlyachko hNd n) :
    n ∈ closure ((fun (q : Fin d → ℚ) i => (q i : ℝ)) ''
      {q | Antitone q ∧ (∀ i, q i ∈ Set.Icc (0 : ℚ) 1) ∧ ∑ i, q i = N ∧
        SatisfiesKlyachko hNd (fun i => (q i : ℝ))}) := by
  classical
  obtain ⟨H, hH⟩ := exists_finset_klyachko_inequalities hNd
  obtain ⟨f, hone, hlim⟩ := Rat.exists_linearMap_approximation
  have cmp (x y : ℝ) (h : x ≤ y) : ∀ᶠ k in atTop, f k x ≤ f k y := by
    rcases h.lt_or_eq with h | rfl
    · filter_upwards [(hlim x).eventually_lt (hlim y) h] with k hk
      exact_mod_cast hk.le
    · exact .of_forall fun _ => le_rfl
  have horder : ∀ᶠ k in atTop, Antitone (fun i => f k (n i)) := by
    have hh := (eventually_all (ι := {p : Fin d × Fin d // p.1 ≤ p.2})).mpr
      (fun p => cmp _ _ (hn p.property))
    exact hh.mono fun k h i j hij => h ⟨(i, j), hij⟩
  have hbounds : ∀ᶠ k in atTop, ∀ i, f k (n i) ∈ Set.Icc (0 : ℚ) 1 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [cmp _ _ (hb i).1, cmp _ _ (hb i).2, hone] with k hlo hhi h1
    exact ⟨by simpa using hlo, by simpa [h1] using hhi⟩
  have hhalf := (H.eventually_all).mpr (fun h hh => cmp _ _ ((hH n).mp hK h hh))
  apply mem_closure_of_tendsto (tendsto_pi_nhds.mpr (fun i => hlim (n i)))
  filter_upwards [hone, horder, hbounds, hhalf] with k h1 hanti hb' hh
  have hcast (r : ℚ) : f k (r : ℝ) = r := by
    rw [← Rat.smul_one_eq_cast ℝ, map_smul, h1, smul_eq_mul, mul_one]
  refine ⟨fun i => f k (n i), ⟨hanti, hb', ?_, (hH _).mpr ?_⟩, rfl⟩
  · rw [← map_sum, hs]
    simpa using hcast N
  · intro h hmem
    have hh' := hh h hmem
    rw [map_sum, hcast] at hh'
    have hmul (i) : f k ((h.1 i : ℝ) * n i) = h.1 i * f k (n i) := by
      rw [← Rat.smul_def, map_smul, smul_eq_mul]
    simp only [hmul] at hh'
    exact_mod_cast hh'

/-- For the sufficiency direction at fixed filling, constructing a pure realization for
each admissible rational occupation vector gives pure realizations for all real ones. -/
theorem exists_rdm1_of_rat_klyachko {d N : ℕ} (hNd : N ≤ d)
    (realize : ∀ q : Fin d → ℚ, Antitone q → (∀ i, q i ∈ Set.Icc (0 : ℚ) 1) →
      ∑ i, q i = N → SatisfiesKlyachko hNd (fun i => (q i : ℝ)) →
      ∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (q i : ℂ)))
    {n : Fin d → ℝ} (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i, n i = N) (hK : SatisfiesKlyachko hNd n) :
    ∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ)) := by
  apply exists_rdm1_of_mem_closure _ (mem_closure_rat_klyachko hNd hn hb hs hK)
  rintro _ ⟨q, ⟨hq, hbq, hsq, hKq⟩, rfl⟩
  simpa using realize q hq hbq hsq hKq

end QM.ManyBody.Klyachko
