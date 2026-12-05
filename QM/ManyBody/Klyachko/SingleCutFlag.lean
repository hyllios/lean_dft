/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.AlgebraicFlags

/-!
# Schubert incidence for a single forbidden determinant

## Main results

* `hasSchubertFlag_of_cut_le_one` constructs a unitary flag for every state when
  at most the first determinant must vanish.
-/

namespace QM.ManyBody.Klyachko

open Matrix Equiv.Perm

variable {d N : ℕ}

private lemma map_word_eq_self (t : Finset (Fin d)) (q : List (AdjacentPair d))
    (h : ∀ p ∈ q, p.val.1 ∈ t ↔ p.val.2 ∈ t) : t.map (wordPermutation q).toEmbedding = t := by
  have preserve (p : AdjacentPair d) (hp : p.val.1 ∈ t ↔ p.val.2 ∈ t) (i : Fin d) :
      Equiv.swap p.val.1 p.val.2 i ∈ t ↔ i ∈ t := by
    by_cases h₁ : i = p.val.1
    · simpa [h₁] using hp.symm
    by_cases h₂ : i = p.val.2
    · simpa [h₂] using hp
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have mem (i : Fin d) : wordPermutation q i ∈ t ↔ i ∈ t := by
    induction q generalizing i with
    | nil => simp [wordPermutation]
    | cons p q ih =>
      change Equiv.swap p.val.1 p.val.2 (wordPermutation q i) ∈ t ↔ i ∈ t
      exact (preserve p (h p List.mem_cons_self) _).trans
        (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) i)
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  rintro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact (mem j).mpr hj

private lemma first_downward (hNd : N ≤ d) (o : Fin (d.choose N) ≃ Conf d N)
    {a : Fin d → ℝ} (ha : Antitone a) (ho : StrictAnti fun k => ∑ i ∈ (o k).val, a i)
    {i j : Fin d} (hij : i ≤ j) (hj : j ∈ (o ⟨0, Nat.choose_pos hNd⟩).val) :
    i ∈ (o ⟨0, Nat.choose_pos hNd⟩).val := by
  let first : Fin (d.choose N) := ⟨0, Nat.choose_pos hNd⟩
  let t := (o first).val
  change j ∈ t at hj
  change i ∈ t
  by_contra hi
  have hi' : i ∉ t.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  let s : Conf d N := ⟨insert i (t.erase j), by
    rw [Finset.card_insert_of_notMem hi', Finset.card_erase_add_one hj]
    exact (o first).property⟩
  have hsum : ∑ k ∈ t, a k ≤ ∑ k ∈ s.val, a k := by
    change _ ≤ ∑ k ∈ insert i (t.erase j), a k
    rw [Finset.sum_insert hi', ← Finset.add_sum_erase t a hj]
    exact add_le_add_left (ha hij) _
  let m := o.symm s
  have hm : o m = s := o.apply_symm_apply _
  have bound : m ≤ first := ho.le_iff_ge.mp (by simpa only [hm] using hsum)
  have he : m = first := le_antisymm bound (Nat.zero_le m.val)
  exact hi (show i ∈ (o first).val from he ▸ hm ▸ Finset.mem_insert_self _ _)

private lemma swap_row_amplitude (ψ : Fock d) (t : Finset (Fin d)) {i j : Fin d}
    (hi : i ∈ t) (hj : j ∉ t) (c : ℂ) :
    let S := (Equiv.swap i j).permMatrix ℂ
    (modeRotOp (S.updateRow i (S i + c • S j)) ψ) t =
      (modeRotOp S ψ) t + c * (modeRotOp 1 ψ) t := by
  classical
  let S := (Equiv.swap i j).permMatrix ℂ
  let B := S.updateRow i (S i + c • S j)
  let I : Matrix (Fin d) (Fin d) ℂ := 1
  have sj : S j = I i := by
    funext k
    simp [S, I, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.one_apply]
  have minor (s : Finset (Fin d)) : modeRot B t s = modeRot S t s + c * modeRot I t s := by
    by_cases hs : s.card = t.card
    · let r := t.orderEmbOfFin (rfl : t.card = t.card)
      let f := s.orderEmbOfFin hs
      obtain ⟨k, hk⟩ := (t.range_orderEmbOfFin rfl).ge hi
      change r k = i at hk
      let A := S.submatrix r f
      let J := I.submatrix r f
      have hB : B.submatrix r f = A.updateRow k (A k + c • J k) := by
        ext u v
        by_cases h : u = k
        · subst u
          simp [B, A, J, hk, sj, submatrix_apply]
        · have hn : r u ≠ i := hk ▸ r.injective.ne h
          simp [B, A, submatrix_apply, updateRow_ne h, updateRow_ne hn]
      have hJ : A.updateRow k (J k) = J := by
        ext u v
        by_cases h : u = k
        · simp [h]
        · have hn : r u ≠ i := hk ▸ r.injective.ne h
          have hm : r u ≠ j := fun e => hj (e ▸ t.orderEmbOfFin_mem rfl u)
          simp [A, J, S, I, updateRow_ne h, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Equiv.swap_apply_of_ne_of_ne hn hm, Matrix.one_apply]
      simp only [modeRot_minor _ t s rfl hs]
      change (B.submatrix r f).det = A.det + c * J.det
      rw [hB, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, hJ]
    · have h := Ne.symm hs
      simp only [show modeRot B t s = 0 from strV_apply_eq_zero _ h,
        show modeRot S t s = 0 from strV_apply_eq_zero _ h,
        show modeRot I t s = 0 from strV_apply_eq_zero _ h, mul_zero, add_zero]
  change (∑ s, modeRot B t s * ψ s) = (∑ s, modeRot S t s * ψ s) + c * ∑ s, modeRot I t s * ψ s
  simp only [minor, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- Every state admits the required unitary Schubert flag when the nonzero coefficient
asks for at most one amplitude to vanish, at any particle number and orbital dimension. -/
theorem hasSchubertFlag_of_cut_le_one (hNd : N ≤ d) (ψ : Fock d)
    (o : Fin (d.choose N) ≃ Conf d N) {a : Fin d → ℝ} (ha : Antitone a)
    (ho : StrictAnti fun k => ∑ i ∈ (o k).val, a i) (v : Equiv.Perm (Fin d))
    (w : Equiv.Perm (Fin (d.choose N))) (vw sw)
    (hv : IsReducedWord vw v) (hw : IsReducedWord sw (w⁻¹ * Fin.revPerm))
    (hc : schubertCoefficient o vw sw ≠ 0) (hcut : (w.symm ⟨0, Nat.choose_pos hNd⟩).val ≤ 1) :
    HasSchubertFlag ψ o v (w.symm ⟨0, Nat.choose_pos hNd⟩) := by
  classical
  let first : Fin (d.choose N) := ⟨0, Nat.choose_pos hNd⟩
  let cut := w.symm first
  let t := (o first).val
  change cut.val ≤ 1 at hcut
  have onlyFirst (k : Fin (d.choose N)) (hk : k < cut) : k = first := by
    apply Fin.ext
    change k.val = 0
    exact Nat.le_zero.mp (Nat.le_of_lt_succ (lt_of_lt_of_le hk hcut))
  apply (hasSchubertFlag_iff_exists_isUnit ψ o v _ ha ho).mpr
  by_cases hz : ∀ k < cut, (modeRotOp 1 ψ) (o k).val = 0
  · refine ⟨1, isUnit_one, fun u l => ?_, hz⟩
    have H := subword_block_count hv (List.nil_sublist vw) u l
    apply (rank_block_of_row_support 1 1 (fun i j h => ?_) u l).trans H
    exact Matrix.one_apply_ne h.ne
  obtain ⟨k, hk⟩ := not_forall.mp hz
  obtain ⟨hk, hn⟩ := not_imp.mp hk
  have hk' := onlyFirst k hk
  subst k
  obtain ⟨label, hinj, hsum⟩ := exists_injective_label_sum_zero t
  obtain ⟨q, hq, hnz⟩ := exists_subword_nonzero hNd label hinj o w vw sw hw hc
  obtain ⟨p, hp, hcross⟩ : ∃ p ∈ q, ¬ (p.val.1 ∈ t ↔ p.val.2 ∈ t) := by
    by_contra! h
    have H := map_word_eq_self t q h
    have Z := congrArg (fun s : Finset (Fin d) => ∑ i ∈ s, label i) H
    exact hnz first hk (by
      simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using Z.trans hsum)
  let i := p.val.1
  let j := p.val.2
  have hij : i < j := by have H := p.property; change p.val.1.val < p.val.2.val; omega
  have down : j ∈ t → i ∈ t := first_downward hNd o ha ho hij.le
  have hj : j ∉ t := fun h => hcross ⟨fun _ => h, down⟩
  have hi : i ∈ t := by by_contra h; exact hcross ⟨fun x => (h x).elim, down⟩
  let u := Equiv.swap i j
  let S := u.permMatrix ℂ
  let c := -((modeRotOp S ψ) t) / ((modeRotOp 1 ψ) t)
  let B := S.updateRow i (S i + c • S j)
  refine ⟨B, ?_, ?_, ?_⟩
  · have hs : S ∈ unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change u.permMatrix ℂ * (u.permMatrix ℂ)ᴴ = 1
      simp [← permMatrix_mul]
    have he : B.det = S.det := det_updateRow_add_smul_self S hij.ne c
    rw [Matrix.isUnit_iff_isUnit_det, he]
    exact (Matrix.isUnit_iff_isUnit_det S).mp (Unitary.isUnit_coe (U := ⟨S, hs⟩))
  · intro m l
    have hp' : [p].Sublist vw := List.singleton_sublist.mpr (hq.subset hp)
    have H := subword_block_count hv hp' m l
    apply (rank_block_of_row_support u B (fun r k hr => ?_) m l).trans
      (by simpa [wordPermutation, u, i, j] using H)
    by_cases h : r = i
    · subst r
      change Equiv.swap i j i < k at hr
      rw [Equiv.swap_apply_left] at hr
      simp [B, S, u, hr.ne, (hij.trans hr).ne]
    · simp [B, updateRow_ne h, S, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hr.ne]
  · intro k hk
    rw [onlyFirst k hk]
    change (modeRotOp B ψ) t = 0
    rw [show (modeRotOp B ψ) t = _ from swap_row_amplitude ψ t hi hj c]
    change (modeRotOp S ψ) t + (-((modeRotOp S ψ) t) / ((modeRotOp 1 ψ) t)) * _ = 0
    rw [div_mul_cancel₀ _ hn, add_neg_cancel]

end QM.ManyBody.Klyachko
