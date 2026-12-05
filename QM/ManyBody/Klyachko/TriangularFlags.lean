/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.AlgebraicFlags

/-!
# Triangular changes of state and one-fermion Schubert incidence

## Main results

* `hasSchubertFlag_of_lower_action` pulls back a flag along an invertible lower triangular map.
* `hasSchubertFlag_one_fermion` proves incidence for all cutoffs and arbitrary one-particle
  amplitudes in any orbital dimension.
-/

namespace QM.ManyBody.Klyachko

open Matrix Equiv.Perm

variable {d N D : ℕ}

private lemma rank_right_lower {L : Matrix (Fin d) (Fin d) ℂ} (hl : L.IsLowerTriangular)
    (b : Matrix (Fin d) (Fin d) ℂ) (j l : Fin d) :
    ((b * L).submatrix ((↑) : ↥(Finset.Iic j) → Fin d) ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤
      (b.submatrix ((↑) : ↥(Finset.Iic j) → Fin d) ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank := by
  let r := ((↑) : ↥(Finset.Iic j) → Fin d)
  let c := ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)
  have he : (b * L).submatrix r c = b.submatrix r c * L.submatrix c c := by
    ext i s
    change (∑ k, b i.val k * L k s.val) = ∑ k : ↥((Finset.Iic l)ᶜ), b i.val k.val * L k.val s.val
    rw [Finset.sum_coe_sort ((Finset.Iic l)ᶜ) (fun k => b i.val k * L k s.val)]
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ hk
    have hk' : k ≤ l := by simpa using hk
    have hs : l < s.val := by
      simpa only [Finset.mem_compl, Finset.mem_Iic, not_le] using s.property
    rw [hl (hk'.trans_lt hs), mul_zero]
  change ((b * L).submatrix r c).rank ≤ _
  rw [he]
  exact rank_mul_le_left _ _

/-- An invertible lower triangular change of orbital amplitudes preserves solvability
when pulling a Schubert flag back to the original state. -/
theorem hasSchubertFlag_of_lower_action {ψ : Fock d} {L : Matrix (Fin d) (Fin d) ℂ}
    (hl : L.IsLowerTriangular) (hu : IsUnit L) {o : Fin D ≃ Conf d N} {v : Equiv.Perm (Fin d)}
    {cut : Fin D} {a : Fin d → ℝ} (ha : Antitone a)
    (ho : StrictAnti fun k => ∑ i ∈ (o k).val, a i)
    (hf : HasSchubertFlag (modeRotOp L ψ) o v cut) : HasSchubertFlag ψ o v cut := by
  obtain ⟨b, hb, hr, hz⟩ := (hasSchubertFlag_iff_exists_isUnit _ o v cut ha ho).mp hf
  apply (hasSchubertFlag_iff_exists_isUnit _ o v cut ha ho).mpr
  refine ⟨b * L, hb.mul hu, fun j l => (rank_right_lower hl b j l).trans (hr j l), ?_⟩
  simpa only [modeRotOp_mul_arbitrary, _root_.mul_apply_eq_comp] using hz

private lemma singleton_rotation (b : Matrix (Fin d) (Fin d) ℂ) (ψ : Fock d) (i : Fin d) :
    (modeRotOp b ψ) {i} = ∑ j, b i j * ψ {j} := by
  classical
  let e (j : Fin d) : Finset (Fin d) := {j}
  change (∑ s, modeRot b (e i) s * ψ s) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun s _ hs => ?_)]
  · have inj : Function.Injective e := fun _ _ h => Finset.singleton_inj.mp h
    rw [Finset.sum_image inj.injOn]
    apply Finset.sum_congr rfl
    intro j _
    rw [modeRot_minor _ _ _ (by simp [e] : (e i).card = 1) (by simp [e] : (e j).card = 1),
      Matrix.det_fin_one]
    have singleton (t : Fin d) : (e t).orderEmbOfFin (by simp [e] : (e t).card = 1) 0 = t :=
      Finset.mem_singleton.mp ((e t).orderEmbOfFin_mem _ 0)
    simp only [Matrix.submatrix_apply, singleton]
    rfl
  · have ne : s.card ≠ 1 := by
      intro h
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
      exact hs (Finset.mem_image_of_mem e (Finset.mem_univ j))
    exact mul_eq_zero_of_left (strV_apply_eq_zero _ (by simpa [e] using Ne.symm ne)) _

/-- Every nonzero Schubert coefficient at one particle supplies an actual unitary
flag at any cutoff, for arbitrary amplitudes and any positive orbital count. -/
theorem hasSchubertFlag_one_fermion (hd : 1 ≤ d) (ψ : Fock d)
    (o : Fin (d.choose 1) ≃ Conf d 1) {a : Fin d → ℝ} (ha : Antitone a)
    (ho : StrictAnti fun k => ∑ i ∈ (o k).val, a i) (v : Equiv.Perm (Fin d))
    (w : Equiv.Perm (Fin (d.choose 1))) (vw sw)
    (hv : IsReducedWord vw v) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : schubertCoefficient o vw sw ≠ 0) :
    HasSchubertFlag ψ o v (w.symm ⟨0, Nat.choose_pos hd⟩) := by
  classical
  let S := Finset.univ.filter fun i : Fin d => ψ {i} ≠ 0
  by_cases hS : S.Nonempty
  · let p := S.min' hS
    have hp : ψ {p} ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    let L : Matrix (Fin d) (Fin d) ℂ := of fun i j =>
      if i = j then 1 else if j = p ∧ p < i then -ψ {i} / ψ {p} else 0
    have lower : L.IsLowerTriangular := by
      intro i j h
      change i < j at h
      by_cases hj : j = p
      · subst j; simp [L, h.ne, not_lt_of_gt h]
      · simp [L, h.ne, hj]
    have unit : IsUnit L := by
      rw [Matrix.isUnit_iff_isUnit_det, det_of_isLowerTriangular _ lower]
      simp [L]
    apply hasSchubertFlag_of_lower_action lower unit ha ho
    obtain ⟨label, inj, zero⟩ := exists_injective_label_sum_zero ({p} : Finset (Fin d))
    apply hasSchubertFlag_of_label_support hd _ label inj _ o v w vw sw hv hw hc
    intro s hn
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
    rw [hi] at hn ⊢
    by_cases hip : i = p
    · simpa only [hip] using zero
    exfalso
    apply hn
    rw [singleton_rotation]
    by_cases hpi : p < i
    · have he (j) : L i j * ψ {j} =
          (if j = i then ψ {i} else 0) + (if j = p then -ψ {i} else 0) := by
        by_cases hji : j = i
        · subst j; simp [L, hip]
        by_cases hjp : j = p
        · subst j; simp [L, hip, hpi, hp, hji]
        · simp [L, hji, Ne.symm hji, hjp]
      simp [he, Finset.sum_add_distrib]
    · have hz : ψ {i} = 0 := by
        by_contra h
        have hle := S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact hip (le_antisymm (le_of_not_gt hpi) hle)
      have he (j) : L i j * ψ {j} = 0 := by
        by_cases h : i = j
        · subst j; rw [hz, mul_zero]
        · simp [L, h, hpi]
      simp [he]
  · apply hasSchubertFlag_of_label_support hd ψ (fun i => (i.val : ℤ))
      (fun i j h => Fin.ext (by exact_mod_cast (show (i.val : ℤ) = j.val from h)))
      _ o v w vw sw hv hw hc
    intro s hn
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
    exact (hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hn⟩⟩).elim

end QM.ManyBody.Klyachko
