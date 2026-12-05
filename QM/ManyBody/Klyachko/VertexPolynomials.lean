/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Geometry.Convex.PolyhedronVertices
import QM.ManyBody.Klyachko.PolynomialRealization
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Polynomial realization from the vertices of the occupation polytope

## Main results

* `exists_rdm1_of_vertex_weightPolynomials` reduces pure-state sufficiency to the vertices.
-/

namespace QM.ManyBody.Klyachko

open Matrix Set

variable {d N : ℕ}

/-- Rational occupations obtained by normalizing the weight of a nonzero polynomial. -/
def IsPolynomialWeight (d N : ℕ) (q : Fin d → ℚ) : Prop :=
  ∃ (m : ℕ) (k : Fin d → ℕ) (P : MvPolynomial (Conf d N) ℂ),
    0 < m ∧ P ≠ 0 ∧ P.IsHomogeneous m ∧ HasOrbitalWeight P k ∧ ∀ i, (k i : ℚ) / m = q i

private lemma common_denominator {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (A B D : ℕ), 0 < D ∧ (A : ℚ) = D * a ∧ (B : ℚ) = D * b := by
  have clear (q : ℚ) (hq : 0 ≤ q) : (q.num.toNat : ℚ) = q.den * q := by
    have e := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp q.num_div_den
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq), e, mul_comm]
  refine ⟨a.num.toNat * b.den, b.num.toNat * a.den, a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos, ?_, ?_⟩ <;> push_cast
  · rw [clear a ha]
    ring
  · rw [clear b hb]
    ring

private lemma weight_pow_mul {P Q : MvPolynomial (Conf d N) ℂ} {k l : Fin d → ℕ}
    (hP : HasOrbitalWeight P k) (hQ : HasOrbitalWeight Q l) (A B : ℕ) :
    HasOrbitalWeight (P ^ A * Q ^ B) (fun i => k i * A + l i * B) := by
  intro b hl hu z hz
  have eP := hP b hl hu z hz
  have eQ := hQ b hl hu z hz
  simp only [sectorEval, map_mul, map_pow] at eP eQ ⊢
  rw [eP, eQ, mul_pow, mul_pow]
  simp only [pow_add, pow_mul, Finset.prod_mul_distrib, Finset.prod_pow]
  ring

/-- Products of powers realize rational convex combinations of normalized weights. -/
theorem convex_isPolynomialWeight (d N : ℕ) : Convex ℚ {q | IsPolynomialWeight d N q} := by
  rintro x ⟨m, k, P, hm, hp, hP, hwP, hx⟩ y ⟨n, l, Q, hn, hq, hQ, hwQ, hy⟩ a b ha hb hab
  obtain ⟨A, B, D, hD, hA, hB⟩ := common_denominator
    (div_nonneg ha (Nat.cast_nonneg m)) (div_nonneg hb (Nat.cast_nonneg n))
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdeg : m * A + n * B = D := by
    have e : (m : ℚ) * A + n * B = D := calc
      _ = D * (a + b) := by rw [hA, hB]; field_simp
      _ = D := by rw [hab, mul_one]
    exact_mod_cast e
  refine ⟨D, fun i => k i * A + l i * B, P ^ A * Q ^ B, hD,
    mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq), hdeg ▸ (hP.pow A).mul (hQ.pow B),
    weight_pow_mul hwP hwQ A B, fun i => ?_⟩
  change _ = a * x i + b * y i
  rw [← hx i, ← hy i, div_eq_iff (Nat.cast_ne_zero.mpr hD.ne')]
  push_cast
  rw [hA, hB]
  ring

/-- The ordered, trace-normalized generalized Pauli polytope at a fixed filling. -/
def occupationPolytope (hNd : N ≤ d) : Set (Fin d → ℝ) :=
  {x | Antitone x ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, x i = N ∧ SatisfiesKlyachko hNd x}

private lemma occupation_halfspaces (hNd : N ≤ d) :
    ∃ R : Finset (((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ),
      ∀ x, x ∈ occupationPolytope hNd ↔ ∀ r ∈ R, r.1 x ≤ r.2 := by
  classical
  obtain ⟨H, hH⟩ := exists_finset_klyachko_inequalities hNd
  let e (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let tr := ∑ i, e i
  let row (h : (Fin d → ℚ) × ℚ) := (∑ i, (h.1 i : ℝ) • e i, (h.2 : ℝ))
  let ord (p : {p : Fin d × Fin d // p.1 ≤ p.2}) := (e p.val.2 - e p.val.1, (0 : ℝ))
  refine ⟨Finset.univ.image ord ∪ Finset.univ.image (fun i => (-e i, (0 : ℝ))) ∪
    Finset.univ.image (fun i => (e i, (1 : ℝ))) ∪ {(tr, (N : ℝ)), (-tr, -(N : ℝ))} ∪
    H.image row, fun x => ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ, forall_const,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, row, ord, tr, e,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, sub_nonpos, neg_nonpos, neg_le_neg_iff]
  constructor
  · rintro ⟨ho, hb, hs, ht⟩
    exact ⟨⟨⟨⟨fun p => ho p.property, fun i => (hb i).1⟩, fun i => (hb i).2⟩,
      hs.le, hs.ge⟩, (hH x).mp ht⟩
  · rintro ⟨⟨⟨⟨ho, hlo⟩, hhi⟩, ht, ht'⟩, htests⟩
    exact ⟨fun i j hij => @ho ⟨(i, j), hij⟩, fun i => ⟨@hlo i, @hhi i⟩,
      le_antisymm ht ht', (hH x).mpr htests⟩


/-- The occupation polytope has finitely many vertices and equals their real convex hull. -/
theorem occupationPolytope_vertices (hNd : N ≤ d) :
    ((occupationPolytope hNd).extremePoints ℝ).Finite ∧
      convexHull ℝ ((occupationPolytope hNd).extremePoints ℝ) = occupationPolytope hNd := by
  classical
  obtain ⟨R, hr⟩ := occupation_halfspaces hNd
  have hA : occupationPolytope hNd = {x | ∀ r : R, r.val.1 x ≤ r.val.2} := by
    ext x
    simpa using hr x
  have hfinite : ((occupationPolytope hNd).extremePoints ℝ).Finite := by
    rw [hA]
    exact Set.finite_extremePoints_of_halfspaces (fun r : R => r.val.1) (fun r => r.val.2)
  have hinter : occupationPolytope hNd = ⋂ r : R, {x | r.val.1 x ≤ r.val.2} := by
    ext x
    simp [hA]
  have hclosed : IsClosed (occupationPolytope hNd) := by
    rw [hinter]
    exact isClosed_iInter fun r =>
      isClosed_le r.val.1.continuous_of_finiteDimensional continuous_const
  have hconv : Convex ℝ (occupationPolytope hNd) := by
    rw [hinter]
    exact convex_iInter fun r => convex_halfSpace_le r.val.1.isLinear _
  have hcomp : IsCompact (occupationPolytope hNd) :=
    (isCompact_Icc (α := Fin d → ℝ) (a := 0) (b := 1)).of_isClosed_subset hclosed
      (fun _ hx => ⟨fun i => (hx.2.1 i).1, fun i => (hx.2.1 i).2⟩)
  exact ⟨hfinite, (hfinite.isClosed_convexHull ℝ).closure_eq.symm.trans
    (closure_convexHull_extremePoints hcomp hconv)⟩

/-- Every extreme point has rational coordinates, independently of whether a
weight polynomial has been constructed for it. -/
theorem exists_rat_of_occupation_vertex (hNd : N ≤ d) {x : Fin d → ℝ}
    (hx : x ∈ (occupationPolytope hNd).extremePoints ℝ) :
    ∃ q : Fin d → ℚ, ∀ i, (q i : ℝ) = x i := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨f, hone, hlim⟩ := Rat.exists_linearMap_approximation
  let F (k : ℕ) := (Algebra.linearMap ℚ ℝ).comp (f k)
  let G (k : ℕ) := (2 : ℕ) • LinearMap.id (R := ℚ) (M := ℝ) - F k
  have H := eventually_klyachko_of_linearMap hNd hx.1.1 hx.1.2.1 hx.1.2.2.1 hx.1.2.2.2
  have hp := H F (hone.mono fun k h => by simp [F, h]) hlim
  have hm := H G (hone.mono fun k h => by simp [G, F, h, two_smul]) (fun t => by
    have e := (tendsto_const_nhds (x := t + t)).sub (hlim t)
    simpa [G, F, two_smul] using e)
  obtain ⟨k, hk, hk'⟩ := (hp.and hm).exists
  let y (i : Fin d) := F k (x i)
  let z (i : Fin d) := G k (x i)
  have he : x ∈ openSegment ℝ y z := by
    convert mem_openSegment_add_sub (𝕜 := ℝ) x (y - x) using 2
    · abel
    · ext i
      simp [z, y, G, two_smul]
      ring
  exact ⟨fun i => f k (x i), congrFun (hx.2 (show y ∈ occupationPolytope hNd from hk)
    (show z ∈ occupationPolytope hNd from hk') he)⟩

/-- At fixed filling, polynomial weights at the vertices give a polynomial weight for
each admissible rational occupation vector. -/
theorem isPolynomialWeight_of_vertices (hNd : N ≤ d)
    (weights : ∀ x ∈ (occupationPolytope hNd).extremePoints ℝ,
      ∃ v, IsPolynomialWeight d N v ∧ ∀ i, (v i : ℝ) = x i)
    {q : Fin d → ℚ} (hq : (fun i => (q i : ℝ)) ∈ occupationPolytope hNd) :
    IsPolynomialWeight d N q := by
  classical
  obtain ⟨hfin, hull⟩ := occupationPolytope_vertices hNd
  let s := hfin.toFinset
  have mem : (fun i => (q i : ℝ)) ∈ convexHull ℝ (s : Set (Fin d → ℝ)) := by
    simpa [s, hull] using hq
  obtain ⟨w, hw, hs, hsum⟩ := Finset.mem_convexHull'.mp mem
  have witnesses (x : Fin d → ℝ) :
      ∃ v, x ∈ s → IsPolynomialWeight d N v ∧ ∀ i, (v i : ℝ) = x i := by
    by_cases hx : x ∈ s
    · obtain ⟨v, hv⟩ := weights x (by simpa [s] using hx)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose v hv using witnesses
  obtain ⟨a, ha, ha1, haq⟩ := Rat.exists_convex_weights_of_real s v q w hw hs (fun j => by
    calc
      _ = ∑ x ∈ s, w x * x j := Finset.sum_congr rfl fun x hx => by rw [(hv x hx).2 j]
      _ = _ := by simpa [Finset.sum_apply] using congrFun hsum j)
  have e : ∑ x ∈ s, a x • v x = q := by
    ext j
    simpa [Finset.sum_apply] using haq j
  rw [← e]
  exact (convex_isPolynomialWeight d N).sum_mem ha ha1 (fun x hx => (hv x hx).1)

/-- Polynomial weights at the finitely many vertices suffice for pure realization
of every real occupation vector passing the generalized Pauli tests. -/
theorem exists_rdm1_of_vertex_weightPolynomials (hNd : N ≤ d)
    (weights : ∀ x ∈ (occupationPolytope hNd).extremePoints ℝ,
      ∃ v, IsPolynomialWeight d N v ∧ ∀ i, (v i : ℝ) = x i)
    {n : Fin d → ℝ} (hn : n ∈ occupationPolytope hNd) :
    ∃ ψ : Fock d, IsNState N ψ ∧ rdm1 ψ = diagonal fun i => (n i : ℂ) := by
  apply exists_rdm1_of_rational_weightPolynomials hNd _ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  intro q hq hb hs ht
  apply isPolynomialWeight_of_vertices hNd weights
  refine ⟨fun _ _ hij => Rat.cast_le.mpr (hq hij), fun i => ⟨?_, ?_⟩, ?_, ht⟩
  · exact Rat.cast_nonneg.mpr (hb i).1
  · change (q i : ℝ) ≤ 1
    exact_mod_cast (hb i).2
  · change ∑ i, (q i : ℝ) = N
    rw [← Rat.cast_sum, hs, Rat.cast_natCast]

end QM.ManyBody.Klyachko
