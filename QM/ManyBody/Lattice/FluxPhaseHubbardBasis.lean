/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseHubbard

/-!
# Spatial tensor coordinates for Hubbard reflection

A diagonal sign on the left cancels the fermion parity carried by hopping across
the cut. Complementing the right occupations turns the physical charge condition
into equality of the two occupation numbers.

## Main results

* `spatialCoordinates_inner` identifies the Fock inner product with the matrix trace.
-/

namespace QM.ManyBody

open Matrix Finset
variable {M : ℕ}

private def twistSign : ℕ → ℂ
  | 0 => 1
  | n + 1 => -(-1 : ℂ) ^ n * twistSign n

private lemma twist_sq (n : ℕ) : twistSign n * twistSign n = 1 := by
  induction n with
  | zero => simp [twistSign]
  | succ n ih =>
    simp only [twistSign, mul_mul_mul_comm _ _ _ (twistSign n), neg_mul_neg, ih,
      ← mul_pow, one_pow, mul_one]

private lemma twist_star (n : ℕ) : star (twistSign n) = twistSign n := by
  induction n with
  | zero => simp [twistSign]
  | succ n ih => simp [twistSign, ih]

/-- Pull a wavefunction into the left-particle/right-hole occupation basis with the
left parity twist. Both coordinates are ordinary spinful half-system configurations. -/
noncomputable def spatialCoordinates (f : Finset (Fin (M + M)) → ℂ) : FockOp M :=
  fun u v => twistSign u.card * (phDn univ *ᵥ f) (spinConf u v)

private def holeIndex (M : ℕ) :
    Finset (Fin M) × Finset (Fin M) ≃ Finset (Fin (M + M)) where
  toFun p := spinConf p.1 p.2ᶜ
  invFun w := (upPart w, (dnPart w)ᶜ)
  left_inv := by rintro ⟨u, v⟩; simp
  right_inv w := by simp [spinConf_parts]

private lemma coord_eval (f : Finset (Fin (M + M)) → ℂ) (u v : Finset (Fin M)) :
    spatialCoordinates f u v = (twistSign u.card * dnPhase univ v) * f (spinConf u vᶜ) := by
  simp [spatialCoordinates, phDn_mulVec, mul_assoc]

theorem spatialCoordinates_surjective :
    Function.Surjective (spatialCoordinates (M := M)) := by
  intro W
  refine ⟨fun w => W (upPart w) (dnPart w)ᶜ /
    (twistSign (upPart w).card * dnPhase univ (dnPart w)ᶜ), ?_⟩
  ext u v
  have ht : twistSign u.card ≠ 0 := left_ne_zero_of_mul (by rw [twist_sq]; norm_num)
  simp only [coord_eval, upPart_spinConf, dnPart_spinConf, compl_compl]
  field_simp [ht, dnPhase_ne_zero]

theorem spatialCoordinates_inner (f g : Finset (Fin (M + M)) → ℂ) :
    ((spatialCoordinates f)ᴴ * spatialCoordinates g).trace = ∑ w, star (f w) * g w := by
  rw [← (holeIndex M).sum_comp (fun w => star (f w) * g w), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  change star (spatialCoordinates f u v) * spatialCoordinates g u v = _
  rw [coord_eval, coord_eval]
  have hs := star_dnPhase (univ : Finset (Fin M)) v
  simp only [star_mul', twist_star, hs]
  change _ = star (f (spinConf u vᶜ)) * g (spinConf u vᶜ)
  calc
    _ = (twistSign u.card * twistSign u.card) * (dnPhase univ v * dnPhase univ v) *
      (star (f (spinConf u vᶜ)) * g (spinConf u vᶜ)) := by ring
    _ = _ := by rw [twist_sq, dnPhase_mul_self, one_mul, one_mul]

theorem spatialCoordinates_charge (Ψ : Fock (M + M)) :
    Commute (spatialCoordinates Ψ.ofLp) numTot ↔ Ψ ∈ numSector (M + M) M := by
  rw [spatialHole_half_filling, commute_number_iff, commute_number_iff]
  have hn (u : Finset (Fin M)) : twistSign u.card ≠ 0 :=
    left_ne_zero_of_mul (by rw [twist_sq]; norm_num)
  simp [spatialCoordinates, spatialHoleCoefficients, hn]

private def raw (f : Finset (Fin (M + M)) → ℂ) : FockOp M := fun u v => f (spinConf u v)

/-- Left fermion parity in the occupation basis. -/
def spatialParity : FockOp M := diagonal fun u => (-1 : ℂ) ^ u.card
private def twist : FockOp M := diagonal fun u => twistSign u.card

private lemma raw_creL (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    raw (cre (upM i) *ᵥ f) = cre i * raw f := by
  ext u v
  change _ = (cre i *ᵥ (fun w => f (spinConf w v))) u
  simp only [raw, cre_mulVec, upM_mem_spinConf]
  split_ifs with h
  · rw [spinConf_erase_upM, jwSign_upM]
  · rfl

private lemma raw_annL (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    raw (ann (upM i) *ᵥ f) = ann i * raw f := by
  ext u v
  change _ = (ann i *ᵥ (fun w => f (spinConf w v))) u
  simp only [raw, ann_mulVec, upM_mem_spinConf]
  split_ifs with h
  · rfl
  · rw [insert_upM_spinConf, jwSign_upM]

private lemma cre_trans (i : Fin M) : (cre i)ᵀ = ann i := by
  ext u v
  simp only [transpose_apply, cre, ann_apply]
private lemma ann_trans (i : Fin M) : (ann i)ᵀ = cre i := by rw [← cre_trans, transpose_transpose]

private lemma raw_creR (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    raw (cre (dnM i) *ᵥ f) = spatialParity * (raw f * ann i) := by
  ext u v
  rw [spatialParity, diagonal_mul, ← cre_trans]
  have he : (raw f * (cre i)ᵀ) u v = (cre i *ᵥ (fun w => f (spinConf u w))) v := by
    simp [Matrix.mul_apply, mulVec, dotProduct, raw, mul_comm]
  rw [he]
  simp only [raw, cre_mulVec, dnM_mem_spinConf]
  split_ifs with h
  · rw [spinConf_erase_dnM, jwSign_dnM, mul_assoc]
  · simp

private lemma raw_annR (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    raw (ann (dnM i) *ᵥ f) = spatialParity * (raw f * cre i) := by
  ext u v
  rw [spatialParity, diagonal_mul, ← ann_trans]
  have he : (raw f * (ann i)ᵀ) u v = (ann i *ᵥ (fun w => f (spinConf u w))) v := by
    simp [Matrix.mul_apply, mulVec, dotProduct, raw, mul_comm]
  rw [he]
  simp only [raw, ann_mulVec, dnM_mem_spinConf]
  split_ifs with h
  · simp
  · rw [insert_dnM_spinConf, jwSign_dnM, mul_assoc]

private lemma twist_cre (i : Fin M) : twist * cre i = -(cre i * spatialParity) * twist := by
  ext u v
  simp only [twist, spatialParity, diagonal_mul, mul_diagonal, Matrix.neg_apply, cre]
  split_ifs with h
  · rw [h.2, card_insert_of_notMem h.1, twistSign]; ring
  · ring

theorem spatialParity_sq : (spatialParity : FockOp M) * spatialParity = 1 := by
  rw [spatialParity, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext u
  simp [← mul_pow]

private lemma twist_ann (i : Fin M) : twist * ann i = -(spatialParity * ann i) * twist := by
  ext u v
  simp only [twist, spatialParity, diagonal_mul, mul_diagonal, Matrix.neg_apply, ann_apply]
  split_ifs with h
  · rw [h.2, card_insert_of_notMem h.1, twistSign]
    have he : (-1 : ℂ) ^ u.card * (-1 : ℂ) ^ u.card = 1 := by simp [← mul_pow]
    linear_combination -(twistSign u.card * jwSign i u) * he
  · ring

private lemma twist_par : (twist : FockOp M) * spatialParity = spatialParity * twist := by
  simp [twist, spatialParity, diagonal_mul_diagonal, mul_comm]

private lemma coords_raw (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates f = twist * raw (phDn univ *ᵥ f) := by
  ext u v
  simp [twist, spatialCoordinates, raw, diagonal_mul]

private lemma move_ph {A B : FockOp (M + M)} (h : phDn univ * A * (phDn univ)ᴴ = B)
    (f : Finset (Fin (M + M)) → ℂ) :
    phDn univ *ᵥ (A *ᵥ f) = B *ᵥ (phDn univ *ᵥ f) := by
  rw [← h, mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc, phDn_conjTranspose_mul, mul_one]

@[simp] theorem coordinates_cre_left (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (cre (upM i) *ᵥ f) = -(cre i * spatialParity) * spatialCoordinates f := by
  simp only [coords_raw, move_ph (phDn_cre_upM univ i), raw_creL, ← Matrix.mul_assoc, twist_cre]

@[simp] theorem coordinates_ann_left (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (ann (upM i) *ᵥ f) = -(spatialParity * ann i) * spatialCoordinates f := by
  simp only [coords_raw, move_ph (phDn_ann_upM univ i), raw_annL, ← Matrix.mul_assoc, twist_ann]

@[simp] theorem coordinates_cre_right (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (cre (dnM i) *ᵥ f) = spatialParity * spatialCoordinates f * cre i := by
  have h := phDn_cre_dnM (univ : Finset (Fin M)) i
  simp [sublatticeSign] at h
  rw [coords_raw, move_ph h, raw_annR, coords_raw, ← Matrix.mul_assoc, twist_par]
  simp only [Matrix.mul_assoc]

@[simp] theorem coordinates_ann_right (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (ann (dnM i) *ᵥ f) = spatialParity * spatialCoordinates f * ann i := by
  have h := phDn_ann_dnM (univ : Finset (Fin M)) i
  simp [sublatticeSign] at h
  rw [coords_raw, move_ph h, raw_creR, coords_raw, ← Matrix.mul_assoc, twist_par]
  simp only [Matrix.mul_assoc]

@[simp] theorem coordinates_add (f g : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (f+g) = spatialCoordinates f + spatialCoordinates g := by
  ext u v
  simp [coord_eval, mul_add]

@[simp] theorem coordinates_sub (f g : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (f-g) = spatialCoordinates f - spatialCoordinates g := by
  ext u v
  simp [coord_eval, mul_sub]

@[simp] theorem coordinates_smul (c : ℂ) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (c • f) = c • spatialCoordinates f := by
  ext u v
  simp [coord_eval, mul_left_comm]

@[simp] theorem coordinates_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (∑ i ∈ s, f i) = ∑ i ∈ s, spatialCoordinates (f i) := by
  ext u v
  simp [coord_eval, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]

theorem coordinates_hop_left (i j : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates ((cre (upM i) * ann (upM j)) *ᵥ f) =
      (cre i * ann j) * spatialCoordinates f := by
  rw [← mulVec_mulVec, coordinates_cre_left, coordinates_ann_left]
  simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc spatialParity spatialParity, spatialParity_sq, one_mul]

theorem coordinates_hop_right (i j : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates ((cre (dnM i) * ann (dnM j)) *ᵥ f) =
      spatialCoordinates f * (ann j * cre i) := by
  rw [← mulVec_mulVec, coordinates_cre_right, coordinates_ann_right]
  simp only [← Matrix.mul_assoc, spatialParity_sq, one_mul]

theorem coordinates_cut (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates ((cre (upM i) * ann (dnM i)) *ᵥ f) =
      -(cre i * spatialCoordinates f * ann i) ∧
    spatialCoordinates ((cre (dnM i) * ann (upM i)) *ᵥ f) =
      -(ann i * spatialCoordinates f * cre i) := by
  simp only [← mulVec_mulVec, coordinates_cre_left, coordinates_ann_left,
    coordinates_cre_right, coordinates_ann_right, neg_mul, mul_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc spatialParity spatialParity, spatialParity_sq, one_mul,
    ← Matrix.mul_assoc spatialParity spatialParity, spatialParity_sq, one_mul]
  exact ⟨rfl, rfl⟩

end QM.ManyBody
