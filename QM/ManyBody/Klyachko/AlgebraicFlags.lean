/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.LinearAlgebra.Matrix.CauchyBinet
import QM.ManyBody.Klyachko.ConfigurationWitnesses
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Invertible witnesses for Schubert incidence

## Main results

* `hasSchubertFlag_iff_exists_isUnit` replaces the unitary witness by an invertible
  complex matrix without changing the rank inequalities or the amplitude cutoff.
-/

namespace QM.ManyBody.Klyachko

open Matrix Set InnerProductSpace

variable {d N D : ℕ}

private lemma orthonormalize_rows {b : Matrix (Fin d) (Fin d) ℂ} (hb : IsUnit b) :
    ∃ L : Matrix (Fin d) (Fin d) ℂ, L.IsLowerTriangular ∧ L * b ∈ unitaryGroup _ ℂ := by
  classical
  let e := (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
  let f (i : Fin d) := e (b.row i)
  let g := gramSchmidtNormed ℂ f
  have hf : LinearIndependent ℂ f := (Matrix.linearIndependent_rows_of_isUnit hb).map'
    e.toLinearMap e.ker
  have hg := gramSchmidtNormed_orthonormal hf
  have mem (i : Fin d) : g i ∈ Submodule.span ℂ (Set.range (fun j : ↥(Finset.Iic i) => f j)) := by
    have hr : Set.range (fun j : ↥(Finset.Iic i) => f j) = f '' Set.Iic i := by
      ext z
      simp [Set.mem_image, Set.mem_range, Subtype.exists]
    rw [hr]
    exact Submodule.smul_mem _ _ (gramSchmidt_mem_span ℂ f (le_refl i))
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem i)
  let L : Matrix (Fin d) (Fin d) ℂ := of fun i j =>
    if hj : j ∈ Finset.Iic i then c i ⟨j, hj⟩ else 0
  have hLb (i j) : (L * b) i j = g i j := by
    have H := congrArg (fun z : EuclideanSpace ℂ (Fin d) => z j) (hc i)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at H
    rw [Matrix.mul_apply, ← H]
    calc
      _ = ∑ k ∈ Finset.Iic i, L i k * b k j :=
        (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
          simp only [L, of_apply, hk, ↓reduceDIte, zero_mul])).symm
      _ = ∑ k : ↥(Finset.Iic i), L i k.val * b k.val j :=
        (Finset.sum_coe_sort (Finset.Iic i) (fun k => L i k * b k j)).symm
      _ = _ := Finset.sum_congr rfl fun k _ => by
        simp only [L, of_apply, k.property, ↓reduceDIte]
        rfl
  refine ⟨L, fun {i j} hij => ?_, ?_⟩
  · have hij' : ¬ j ≤ i := not_le.mpr (show i < j from hij)
    simp [L, hij']
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have H := orthonormal_iff_ite.mp hg j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at H
    change (∑ k, (L * b) i k * star ((L * b) j k)) = if i = j then 1 else 0
    simp_rw [hLb]
    simpa only [dotProduct, Pi.star_apply, Eq.comm (a := j) (b := i)] using H

private lemma rank_left_lower {L : Matrix (Fin d) (Fin d) ℂ} (hl : L.IsLowerTriangular)
    (b : Matrix (Fin d) (Fin d) ℂ) (j l : Fin d) :
    ((L * b).submatrix ((↑) : ↥(Finset.Iic j) → Fin d) ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤
      (b.submatrix ((↑) : ↥(Finset.Iic j) → Fin d) ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank := by
  let r := ((↑) : ↥(Finset.Iic j) → Fin d)
  let c := ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)
  have he : (L * b).submatrix r c = L.submatrix r r * b.submatrix r c := by
    ext i s
    change (∑ k, L i.val k * b k s.val) = ∑ k : ↥(Finset.Iic j), L i.val k.val * b k.val s.val
    rw [Finset.sum_coe_sort (Finset.Iic j) (fun k => L i.val k * b k s.val)]
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ hk
    have hik := (Finset.mem_Iic.mp i.property).trans_lt (lt_of_not_ge (Finset.mem_Iic.not.mp hk))
    rw [hl hik, zero_mul]
  change ((L * b).submatrix r c).rank ≤ _
  rw [he]
  exact rank_mul_le_right _ _

/-- All complex orbital maps compose on Fock space. Cauchy–Binet computes each fixed-sector
entry, and entries between different sectors vanish. -/
theorem modeRot_mul_arbitrary (A B : Matrix (Fin d) (Fin d) ℂ) :
    modeRot (A * B) = modeRot A * modeRot B := by
  classical
  ext t s
  rw [Matrix.mul_apply]
  by_cases hs : s.card = t.card
  · rw [modeRot_minor _ t s rfl hs, submatrix_mul _ _ _ id _ Function.bijective_id,
      det_mul_eq_sum_det_mul_det,
      ← Fintype.sum_subtype_add_sum_subtype (fun k : Finset (Fin d) => k.card = t.card)]
    have hz (k : {k : Finset (Fin d) // ¬ k.card = t.card}) :
        modeRot A t k.val = 0 := strV_apply_eq_zero _ (Ne.symm k.property)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [modeRot_minor A t k.val rfl k.property, modeRot_minor B k.val s k.property hs]
    rfl
  · have hts : modeRot (A * B) t s = 0 := strV_apply_eq_zero _ (Ne.symm hs)
    rw [hts]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : t.card = k.card
    · exact mul_eq_zero_of_right _ (strV_apply_eq_zero _ (by omega : k.card ≠ s.card))
    · exact mul_eq_zero_of_left (strV_apply_eq_zero _ hk) _

/-- Composition of arbitrary complex orbital maps on the Fock space. -/
theorem modeRotOp_mul_arbitrary (A B : Matrix (Fin d) (Fin d) ℂ) :
    modeRotOp (A * B) = modeRotOp A * modeRotOp B := by
  unfold modeRotOp
  rw [modeRot_mul_arbitrary, map_mul]

/-- A nonzero exterior minor of a lower triangular matrix can only move weight down for
a decreasing test vector. -/
private lemma weight_le_of_lower_minor {L : Matrix (Fin d) (Fin d) ℂ} (hl : L.IsLowerTriangular)
    {t s : Finset (Fin d)} (ht : t.card = N) (hs : s.card = N) (hn : modeRot L t s ≠ 0)
    {a : Fin d → ℝ} (ha : Antitone a) :
    ∑ i ∈ t, a i ≤ ∑ j ∈ s, a j := by
  rw [modeRot_minor _ t s ht hs, det_apply] at hn
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hp : (∏ i, L (t.orderEmbOfFin ht (σ i)) (s.orderEmbOfFin hs i)) ≠ 0 := by
    intro h
    exact hσ (by simp [h, submatrix_apply])
  have he (i) : s.orderEmbOfFin hs i ≤ t.orderEmbOfFin ht (σ i) := by
    by_contra! h
    exact hp (Finset.prod_eq_zero (Finset.mem_univ i) (hl h))
  have enum (u : Finset (Fin d)) (hu : u.card = N) :
      ∑ i : Fin N, a (u.orderEmbOfFin hu i) = ∑ i ∈ u, a i :=
    ((u.orderIsoOfFin hu).toEquiv.sum_comp (fun i : u => a i)).trans (Finset.sum_coe_sort _ _)
  rw [← enum t ht, ← enum s hs, ← Equiv.sum_comp σ (fun i => a (t.orderEmbOfFin ht i))]
  exact Finset.sum_le_sum fun i _ => ha (he i)

/-- The algebraic flag equations may be solved with any invertible orbital matrix.
Row orthonormalization preserves the northeast rank bounds and all prefix zeros. -/
theorem hasSchubertFlag_iff_exists_isUnit (ψ : Fock d) (o : Fin D ≃ Conf d N)
    (v : Equiv.Perm (Fin d)) (cut : Fin D) {a : Fin d → ℝ} (ha : Antitone a)
    (ho : StrictAnti fun k => ∑ i ∈ (o k).val, a i) :
    HasSchubertFlag ψ o v cut ↔ ∃ b : Matrix (Fin d) (Fin d) ℂ, IsUnit b ∧
      (∀ j l : Fin d, (b.submatrix ((↑) : ↥(Finset.Iic j) → Fin d)
        ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤ ((Finset.Iic j).filter fun i => l < v i).card) ∧
      ∀ k < cut, (modeRotOp b ψ) (o k).val = 0 := by
  constructor
  · rintro ⟨b, hb, hr, hz⟩
    exact ⟨b, Unitary.isUnit_coe (U := ⟨b, hb⟩), hr, hz⟩
  · rintro ⟨b, hb, hr, hz⟩
    obtain ⟨L, hl, hu⟩ := orthonormalize_rows hb
    refine ⟨L * b, hu, fun j l => (rank_left_lower hl b j l).trans (hr j l), ?_⟩
    intro k hk
    change (modeRot (L * b) *ᵥ ψ.ofLp) (o k).val = 0
    rw [modeRot_mul_arbitrary, ← mulVec_mulVec]
    change ∑ s, modeRot L (o k).val s * (modeRot b *ᵥ ψ.ofLp) s = 0
    apply Finset.sum_eq_zero
    intro s _
    by_cases hN : s.card = N
    · let j := o.symm ⟨s, hN⟩
      have es : (o j).val = s := congrArg Subtype.val (o.apply_symm_apply _)
      by_cases hn : modeRot L (o k).val s = 0
      · rw [hn, zero_mul]
      have h := weight_le_of_lower_minor hl (o k).property hN hn ha
      rw [← es] at h
      have hj := ho.le_iff_ge.mp h
      exact mul_eq_zero_of_right _ (es ▸ hz j (hj.trans_lt hk))
    · have hcard : (o k).val.card ≠ s.card := by simpa [(o k).property] using Ne.symm hN
      exact mul_eq_zero_of_left (strV_apply_eq_zero _ hcard) _

end QM.ManyBody.Klyachko
