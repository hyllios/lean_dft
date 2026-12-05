/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.ConfigurationWitnesses
import QM.ManyBody.SeparatedConfigurations

/-!
# A quadratic polynomial witness for three particles

Contract the three-form with the first coordinate and restrict to the next four
coordinates. The Pfaffian of the resulting alternating form supplies the weight
`(2,1,1,1,1,0,…)` in degree two.

## Main results

* `threeParticle_half_weight` constructs the polynomial for every orbital count at least five.
-/

namespace QM.ManyBody.Klyachko

open Matrix MvPolynomial

variable {d : ℕ}

private def triple : Fin 6 → Fin 3 → Fin 5 :=
  ![![0,1,2], ![0,1,3], ![0,1,4], ![0,2,3], ![0,2,4], ![0,3,4]]

private lemma triple_mono : ∀ k, StrictMono (triple k) := by decide
private lemma triple_inj : Function.Injective triple := by decide

private def modes (h : 5 ≤ d) (k : Fin 6) : Fin 3 → Fin d := Fin.castLE h ∘ triple k

private def cfg (h : 5 ≤ d) (k : Fin 6) : Conf d 3 :=
  ⟨Finset.univ.image (modes h k), by
    unfold modes
    rw [Finset.card_image_of_injective _ ((Fin.castLE_injective h).comp (triple_mono k).injective)]
    simp⟩

private lemma sorted (h : 5 ≤ d) (k : Fin 6) :
    (modes h k) = (cfg h k).val.orderEmbOfFin (cfg h k).property :=
  Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    ((Fin.strictMono_castLE h).comp (triple_mono k))

private lemma cfg_inj (h : 5 ≤ d) : Function.Injective (fun k => (cfg h k).val) := by
  intro i j he
  apply triple_inj
  funext k
  apply Fin.castLE_injective h
  change modes h i k = modes h j k
  simp only [sorted, he]

-- The finite check enumerates the maps from three indices to five.
set_option maxRecDepth 8192 in
private lemma cover (h : 5 ≤ d) (s : Conf d 3)
    (small : ∀ j, (s.val.orderEmbOfFin s.property j).val < 5)
    (first : (s.val.orderEmbOfFin s.property 0).val = 0) : ∃ k, (cfg h k).val = s.val := by
  let f := s.val.orderEmbOfFin s.property
  let r (i : Fin 3) : Fin 5 := ⟨(f i).val, small i⟩
  have listAll : ∀ r : Fin 3 → Fin 5, StrictMono r → r 0 = 0 → ∃ k, triple k = r := by decide
  obtain ⟨k, hk⟩ := listAll r (fun i j e => f.strictMono e) (Fin.ext first)
  have he : modes h k = f := by funext i; exact Fin.ext (congrArg (fun z => (z i : Fin 5).val) hk)
  refine ⟨k, ?_⟩
  change Finset.univ.image (modes h k) = s.val
  rw [he]
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact Set.ext_iff.mp (s.val.range_orderEmbOfFin s.property) i

private lemma entry (h : 5 ≤ d) {b : Matrix (Fin d) (Fin d) ℂ} (hl : b.IsLowerTriangular)
    (z : Fock d) (k : Fin 6) :
    (modeRotOp b z) (cfg h k).val = ∑ j : Fin 6,
      (b.submatrix (modes h k) (modes h j)).det * z (cfg h j).val := by
  classical
  let t := (cfg h k).val
  let S := Finset.univ.image (fun j => (cfg h j).val)
  change (∑ s, modeRot b t s * z s) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun s _ hs => ?_)]
  · rw [Finset.sum_image (cfg_inj h).injOn]
    apply Finset.sum_congr rfl
    intro j _
    rw [modeRot_minor b t (cfg h j).val (cfg h k).property (cfg h j).property,
      ← sorted, ← sorted]
  · suffices modeRot b t s = 0 by rw [this, zero_mul]
    by_cases hcard : s.card = 3
    · let f := s.orderEmbOfFin hcard
      rw [modeRot_minor b t s (cfg h k).property hcard, ← sorted]
      by_cases small : ∀ j, (f j).val < 5
      · have first : (f 0).val ≠ 0 := by
          intro e
          obtain ⟨j, hj⟩ := cover h ⟨s, hcard⟩ small e
          exact hs (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        apply det_eq_zero_of_row_eq_zero 0
        intro j
        have h0 := f.monotone (Fin.zero_le j)
        have hz : (triple k 0).val = 0 := (by decide : ∀ i, (triple i 0).val = 0) k
        apply hl
        change (triple k 0).val < (f j).val
        change (f 0).val ≤ (f j).val at h0
        omega
      · obtain ⟨j, hj⟩ := not_forall.mp small
        apply det_eq_zero_of_column_eq_zero j
        exact fun i => hl (show (triple k i).val < (f j).val by have := (triple k i).isLt; omega)
    · exact strV_apply_eq_zero _ (fun e => hcard (e.symm.trans (cfg h k).property))

private def pf {R : Type*} [CommRing R] (x : Fin 6 → R) : R := x 0 * x 5 - x 1 * x 4 + x 2 * x 3

private def wt (i : Fin d) : ℕ := if i.val = 0 then 2 else if i.val < 5 then 1 else 0

private lemma pf_transform (A : Matrix (Fin 5) (Fin 5) ℂ) (hl : A.IsLowerTriangular)
    (x : Fin 6 → ℂ) :
    pf (fun k => ∑ j, (A.submatrix (triple k) (triple j)).det * x j) =
      (A 0 0 ^ 2 * A 1 1 * A 2 2 * A 3 3 * A 4 4) * pf x := by
  let L : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j => if i < j then 0 else A i j
  have he : A = L := by
    ext i j
    by_cases h : i < j
    · simpa [L, h] using hl h
    · simp [L, h]
  conv_lhs => rw [he]
  simp only [pf, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.sum_univ_succ, triple, L]
  ring

/-- The Pfaffian in the six amplitudes containing orbital zero and two of the next four. -/
noncomputable def threeParticlePfaffian (h : 5 ≤ d) : MvPolynomial (Conf d 3) ℂ :=
  pf fun i => X (cfg h i)

/-- The explicit Pfaffian is a nonzero quadratic with weight `(2,1,1,1,1,0,…)`. -/
theorem threeParticlePfaffian_spec (h : 5 ≤ d) :
    threeParticlePfaffian h ≠ 0 ∧ (threeParticlePfaffian h).IsHomogeneous 2 ∧
      HasOrbitalWeight (threeParticlePfaffian h)
        (fun i => if i.val = 0 then 2 else if i.val < 5 then 1 else 0) := by
  classical
  let c := cfg h
  let P : MvPolynomial (Conf d 3) ℂ := pf fun i => X (c i)
  have hc : Function.Injective c := fun _ _ e => cfg_inj h (congrArg Subtype.val e)
  have hn : P ≠ 0 := by
    intro e
    let x (s : Conf d 3) : ℂ := if s = c 0 ∨ s = c 5 then 1 else 0
    have H := congrArg (eval x) e
    norm_num [P, pf, x, hc.eq_iff] at H
  have hom (i j) : ((X (c i) : MvPolynomial _ ℂ) * X (c j)).IsHomogeneous 2 :=
    (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  change P ≠ 0 ∧ P.IsHomogeneous 2 ∧ HasOrbitalWeight P wt
  refine ⟨hn, ((hom 0 5).sub (hom 1 4)).add (hom 2 3), ?_⟩
  intro b hl _ z _
  let e := Fin.castLE h
  let A := b.submatrix e e
  have ha : A.IsLowerTriangular := fun {i j} hij =>
    hl (Fin.strictMono_castLE h (show i < j from hij))
  have H := pf_transform A ha (fun i => z (c i).val)
  have entry' (k : Fin 6) : (modeRotOp b z) (c k).val =
      ∑ j, (A.submatrix (triple k) (triple j)).det * z (c j).val := entry h hl z k
  have hw : (∏ i : Fin d, b i i ^ wt i) = ∏ j : Fin 5, A j j ^ wt (e j) := by
    change _ = ∏ j : Fin 5, b (Fin.castLE h j) (Fin.castLE h j) ^ wt (Fin.castLE h j)
    rw [← Finset.prod_image (f := fun i => b i i ^ wt i) (Fin.castLE_injective h).injOn]
    apply (Finset.prod_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    have hi' : ¬ i.val < 5 := fun hi' => hi (Finset.mem_image.mpr ⟨⟨i.val, hi'⟩, by simp, rfl⟩)
    have hz : i.val ≠ 0 := by omega
    simp [wt, hz, hi']
  simp only [P, pf, sectorEval, map_add, map_sub, map_mul, MvPolynomial.eval_X, entry', hw]
  simpa [pf, Fin.prod_univ_succ, wt, e, A, Matrix.submatrix_apply, mul_assoc] using H

/-- A three-particle fractional weight in every dimension at least five. -/
theorem threeParticle_half_weight (h : 5 ≤ d) :
    IsPolynomialWeight d 3 (fun i => if i.val = 0 then 1 else if i.val < 5 then 1 / 2 else 0) := by
  obtain ⟨hn, hom, hw⟩ := threeParticlePfaffian_spec h
  refine ⟨2, wt, threeParticlePfaffian h, by decide, hn, hom, hw, fun i => ?_⟩
  by_cases hi : i.val = 0 <;> by_cases hj : i.val < 5 <;> norm_num [wt, hi, hj]

/-- The quadratic weight is a vertex of the Schubert polytope for three particles,
including for the six-orbital Borland–Dennis filling. -/
theorem threeParticle_half_vertex (h : 5 ≤ d) :
    (fun i : Fin d => if i.val = 0 then 1 else if i.val < 5 then 1 / 2 else 0) ∈
      (occupationPolytope (by omega : 3 ≤ d)).extremePoints ℝ := by
  let x (i : Fin d) : ℝ := if i.val = 0 then 1 else if i.val < 5 then 1 / 2 else 0
  let A : Fin 2 → Finset (Fin 5) := ![{0,1,2}, {0,3,4}]
  let e := Fin.castLEEmb h
  let C (k : Fin 2) := (A k).map e
  have sep (k l) (hne : k ≠ l) : 2 ≤ ((C k) \ (C l)).card := by
    simpa [C, ← Finset.map_sdiff] using
      (show ∀ k l, k ≠ l → 2 ≤ ((A k) \ (A l)).card by decide) k l hne
  obtain ⟨ψ, hψ, hd, supp⟩ := exists_rdm1_of_separated_configs C
    (N := 3) (fun k => by simpa [C] using (show ∀ k, (A k).card = 3 by decide) k) sep
    (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_succ])
  have coord (i : Fin d) : (∑ k : Fin 2, (1 / 2 : ℝ) * (if i ∈ C k then 1 else 0)) = x i := by
    by_cases hi : i.val < 5
    · let j : Fin 5 := ⟨i.val, hi⟩
      have he : i = e j := rfl
      rw [he]
      simp only [C, Finset.mem_map']
      have small (j : Fin 5) : (∑ k : Fin 2, (1 / 2 : ℝ) * (if j ∈ A k then 1 else 0)) =
          (if j.val = 0 then 1 else if j.val < 5 then 1 / 2 else 0) := by
        fin_cases j <;> norm_num [A, Fin.sum_univ_succ]
      exact small j
    · have outside (k) : i ∉ C k := by
        rintro hi'
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi'
        exact hi j.isLt
      have ne : i.val ≠ 0 := by omega
      simp [outside, x, hi, ne]
  simp only [coord] at hd
  have ho : Antitone x := by
    intro i j hij
    change i.val ≤ j.val at hij
    simp only [x]
    split_ifs <;> norm_num <;> omega
  have hb (i) : x i ∈ Set.Icc (0 : ℝ) 1 := by unfold x; split_ifs <;> constructor <;> norm_num
  have ht := congrArg Complex.re (trace_rdm1 hψ)
  rw [hd, Matrix.trace_diagonal] at ht
  have hs : ∑ i, x i = 3 := by simpa using ht
  let L : Fin 5 → ℤ := ![0,1,-1,2,-2]
  let label (i : Fin d) : ℤ := if hi : i.val < 5 then L ⟨i.val, hi⟩ else i.val
  have inject : Function.Injective label := by
    intro i j eq
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · simp only [label, hi, hj, ↓reduceDIte] at eq
      exact Fin.ext (congrArg (Fin.val (n := 5)) ((show Function.Injective L by decide) eq))
    · have bound := (show ∀ a, L a < 5 by decide) ⟨i.val, hi⟩
      simp only [label, hi, hj, ↓reduceDIte] at eq
      omega
    · have bound := (show ∀ a, L a < 5 by decide) ⟨j.val, hj⟩
      simp only [label, hi, hj, ↓reduceDIte] at eq
      omega
    · simp only [label, hi, hj, ↓reduceDIte, Nat.cast_inj] at eq
      exact Fin.ext eq
  have support (s : Conf d 3) (hn : ψ s.val ≠ 0) : ∑ i ∈ s.val, label i = 0 := by
    obtain ⟨k, hk⟩ : s.val ∈ Set.range C := Classical.byContradiction (fun hh => hn (supp _ hh))
    rw [← hk]
    simp only [C, Finset.sum_map]
    change ∑ j ∈ A k, (if hi : j.val < 5 then L ⟨j.val, hi⟩ else (j.val : ℤ)) = 0
    simpa only [Fin.isLt, ↓reduceDIte] using (show ∀ k, ∑ j ∈ A k, L j = 0 by decide) k
  refine mem_vertices_of_single_fractional_level (x := x) (by omega : 3 ≤ d) ?_ (1 / 2) ?_
  · refine ⟨ho, hb, hs, satisfiesKlyachko_of_exists_flag _ hψ hd ho ?_⟩
    exact fun _ _ o _ v w _ vw sw hv hw hc =>
      hasSchubertFlag_of_label_support (by omega : 3 ≤ d) ψ label inject support
        o v w vw sw hv hw hc
  · intro i
    unfold x
    split_ifs <;> simp

end QM.ManyBody.Klyachko
