/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# Canonical flux across a spatial mirror

Mirror partners have the same index on the two halves. Only partner sites can be
joined by a cut bond, and a zero bond removes that edge. The hopping graph inside
either half is arbitrary.

## Main results

* `exists_mirror_flux_minimum` gives a minimizing reflected hopping at fixed moduli.
* `mirror_circuit_product` computes the flux of all circuits bisected by that cut.
-/

namespace QM.ManyBody

open Matrix Complex Set
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hermitian hoppings with fixed moduli, including the zero entries of the support. -/
def hoppingModuli (T : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {D | D.IsHermitian ∧ ∀ i j, ‖D i j‖ = ‖T i j‖}

omit [Fintype ι] [DecidableEq ι] in
theorem isCompact_hoppingModuli (T : Matrix ι ι ℂ) : IsCompact (hoppingModuli T) := by
  let row := fun i : ι => (univ : Set ι).pi (fun j => Metric.sphere (0 : ℂ) ‖T i j‖)
  have hc : IsCompact ((univ : Set ι).pi row) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_sphere _ _
  have he : hoppingModuli T = ((univ : Set ι).pi row) ∩ {D : Matrix ι ι ℂ | D.IsHermitian} := by
    ext D
    change (_ ∧ _) ↔ ((∀ i ∈ (univ : Set ι), ∀ j ∈ (univ : Set ι),
      D i j ∈ Metric.sphere (0 : ℂ) ‖T i j‖) ∧ D.IsHermitian)
    simp [and_comm]
  rw [he]
  exact hc.inter_right isClosed_setOfPred_isHermitian

theorem continuousOn_fermiSeaEnergy :
    ContinuousOn (fermiSeaEnergy (ι := ι)) {D | D.IsHermitian} := by
  have hc := continuousOn_id (s := {D : Matrix ι ι ℂ | D.IsHermitian}) |>.cfc_of_mem_nhdsSet
    (s := univ) (fun x : ℝ => min x 0) Filter.univ_mem (fun _ h => h) (by fun_prop)
  exact Complex.continuous_re.comp_continuousOn (Continuous.matrix_trace continuous_id
    |>.comp_continuousOn hc)

/-- A finite hopping graph admits a free-electron energy minimizer over all bond phases. -/
theorem exists_hopping_flux_minimum {T : Matrix ι ι ℂ} (ht : T.IsHermitian) :
    ∃ D ∈ hoppingModuli T, ∀ C ∈ hoppingModuli T, fermiSeaEnergy D ≤ fermiSeaEnergy C :=
  (isCompact_hoppingModuli T).exists_isMinOn ⟨T, ht, fun _ _ => rfl⟩
    (continuousOn_fermiSeaEnergy.mono fun _ h => h.1)

/-- Relabeling a finite set of sites preserves the energy. -/
theorem fermiSeaEnergy_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) {T : Matrix ι ι ℂ} (ht : T.IsHermitian) :
    fermiSeaEnergy (T.submatrix e e) = fermiSeaEnergy T := by
  let φ := reindexStarAlgEquiv ℂ ℂ e.symm
  have hc : Continuous φ := continuous_matrix fun i j => continuous_apply_apply (e i) (e j)
  have he := StarAlgHomClass.map_cfc φ (fun x : ℝ => min x 0) T (by fun_prop) hc
    ht.isSelfAdjoint (ht.submatrix e).isSelfAdjoint
  unfold fermiSeaEnergy
  change (cfc (fun x : ℝ => min x 0) (φ T)).trace.re = _
  rw [← he]
  exact congrArg Complex.re (Equiv.sum_comp e (fun i => (cfc (fun x : ℝ => min x 0) T) i i))

private lemma reflection_any {A B C : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (hc : C.IsHermitian) (hb : B.PosSemidef) :
    fermiSeaEnergy (fromBlocks A B B (-A)) + fermiSeaEnergy (fromBlocks (-C) B B C) +
      (A.trace + C.trace).re ≤ 2 * fermiSeaEnergy (fromBlocks A B B C) := by
  let e := (Fintype.equivFin ι).symm
  let ee := e.sumCongr e
  have eqb (X Y : Matrix ι ι ℂ) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
      fermiSeaEnergy (fromBlocks (X.submatrix e e) (B.submatrix e e)
        (B.submatrix e e) (Y.submatrix e e)) = fermiSeaEnergy (fromBlocks X B B Y) := by
    have hh := fermiSeaEnergy_submatrix_equiv ee (hx.fromBlocks hb.isHermitian hy)
    convert hh using 2
    ext (i | i) (j | j) <;> rfl
  have h := fermiSeaEnergy_reflection (ha.submatrix e) (hc.submatrix e) (hb.submatrix e)
  have hn (X : Matrix ι ι ℂ) : -(X.submatrix e e) = (-X).submatrix e e := rfl
  rw [hn, hn, eqb A (-A) ha ha.neg, eqb (-C) C hc.neg hc, eqb A C ha hc] at h
  have tr (D : Matrix ι ι ℂ) : (D.submatrix e e).trace = D.trace :=
    Equiv.sum_comp e (fun i => D i i)
  simpa only [tr] using h

private abbrev Half (ι : Type*) := Matrix ι ι ℂ

/-- Two mirrored halves before gauge fixing the complex bonds that join partner sites. -/
def mirrorHop (A C : Half ι) (r : ι → ℂ) :=
  fromBlocks A (diagonal r) (diagonal (star r)) C

omit [Fintype ι] in
private lemma mirrorHermitian {A C : Half ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (r : ι → ℂ) : (mirrorHop A C r).IsHermitian :=
  hA.fromBlocks (diagonal_conjTranspose _) hC

private lemma gaugeCut (A C : Half ι) (r : ι → ℂ) (hA : A.IsHermitian)
    (hC : C.IsHermitian) :
    ∃ C' ∈ hoppingModuli C, C'.trace = C.trace ∧
      fermiSeaEnergy (mirrorHop A C' (fun i => (‖r i‖ : ℂ))) =
        fermiSeaEnergy (mirrorHop A C r) := by
  let u := fun i => exp (arg (r i) * I)
  let C' := diagonal u * C * (diagonal u)ᴴ
  have hu (i) : ‖u i‖ = 1 := norm_exp_ofReal_mul_I _
  have hc (i j) : C' i j = u i * C i j * star (u j) := by
    simp [C', diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  have huu (i) : u i * star (u i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hr (i) : r i * star (u i) = (‖r i‖ : ℂ) := by
    calc
      _ = ((‖r i‖ : ℂ) * u i) * star (u i) :=
        congrArg (· * star (u i)) (norm_mul_exp_arg_mul_I (r i)).symm
      _ = _ := by rw [mul_assoc, huu, mul_one]
  refine ⟨C', ⟨isHermitian_mul_mul_conjTranspose _ hC, fun i j => by simp [hc, hu]⟩, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    change C' i i = C i i
    rw [hc, mul_right_comm, huu, one_mul]
  let φ := Sum.elim (fun _ : ι => (1 : ℂ)) u
  have hφ : ∀ i, ‖φ i‖ = 1 := fun i => by cases i <;> simp [φ, hu]
  rw [← fermiSeaEnergy_gauge (mirrorHermitian hA hC r) hφ]
  congr 1
  ext i j
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [mirrorHop, φ]
    | inr j =>
      by_cases hij : i = j
      · subst j; simpa [mirrorHop, φ] using (hr i).symm
      · simp [mirrorHop, φ, hij]
  | inr i =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst j
        simpa [mirrorHop, φ, mul_comm] using congrArg star (hr i).symm
      · simp [mirrorHop, φ, hij]
    | inr j => simp [mirrorHop, φ, hc]

/-- A reflected hopping with the prescribed half-graph and real cut-bond magnitudes. -/
noncomputable def reflectedHop (D : Half ι) (r : ι → ℂ) :=
  mirrorHop D (-D) fun i => (‖r i‖ : ℂ)

omit [Fintype ι] in
private lemma reflected_eq (D : Half ι) (r : ι → ℂ) :
    reflectedHop D r = fromBlocks D (diagonal fun i => (‖r i‖ : ℂ))
      (diagonal fun i => (‖r i‖ : ℂ)) (-D) := rfl

/-- A single reflection can impose the canonical cut flux without raising the energy. -/
theorem exists_reflectedHop_le (A C : Half ι) (r : ι → ℂ)
    (hA : A.IsHermitian) (hC : C ∈ hoppingModuli A) (ha : A.trace = 0) (hc : C.trace = 0) :
    ∃ D ∈ hoppingModuli A,
      fermiSeaEnergy (reflectedHop D r) ≤ fermiSeaEnergy (mirrorHop A C r) := by
  obtain ⟨C', hc', htrace, he⟩ := gaugeCut A C r hA hC.1
  have hpos : (diagonal fun i => (‖r i‖ : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun _ => by simp [Complex.zero_le_real]
  have h := reflection_any hA hc'.1 hpos
  rw [htrace, hc, ha, add_zero, Complex.zero_re, add_zero] at h
  have hright : fromBlocks (-C') (diagonal fun i => (‖r i‖ : ℂ))
      (diagonal fun i => (‖r i‖ : ℂ)) C' = reflectedHop (-C') r := by rw [reflected_eq, neg_neg]
  rw [hright] at h
  change fermiSeaEnergy (reflectedHop A r) + fermiSeaEnergy (reflectedHop (-C') r) ≤
    2 * fermiSeaEnergy (mirrorHop A C' fun i => (‖r i‖ : ℂ)) at h
  rw [he] at h
  rcases le_total (fermiSeaEnergy (reflectedHop A r)) (fermiSeaEnergy (reflectedHop (-C') r)) with
    hl | hl
  · exact ⟨A, ⟨hA, fun _ _ => rfl⟩, by linarith⟩
  · refine ⟨-C', ⟨hc'.1.neg, fun i j => ?_⟩, by linarith⟩
    simpa using (hc'.2 i j).trans (hC.2 i j)

/-- Both sides of the cut have the same bond magnitudes, on-site terms vanish,
and each cut bond joins mirror partners. -/
def MirrorBonds (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Prop :=
  (∀ i, T i i = 0) ∧ (∀ i j, ‖T (.inl i) (.inl j)‖ = ‖T (.inr i) (.inr j)‖) ∧
    ∀ i j, i ≠ j → T (.inl i) (.inr j) = 0

/-- Keeping the left half, copy it with opposite sign onto the right. -/
noncomputable def foldLeft (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :=
  reflectedHop T.toBlocks₁₁ fun i => T (.inl i) (.inr i)

omit [Fintype ι] [DecidableEq ι] in
theorem MirrorBonds.of_moduli {T H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (h : MirrorBonds T) (hh : H ∈ hoppingModuli T) : MirrorBonds H :=
  ⟨fun i => norm_eq_zero.mp (by rw [hh.2, h.1, norm_zero]),
    fun i j => by rw [hh.2, hh.2, h.2.1], fun i j hn =>
      norm_eq_zero.mp (by rw [hh.2, h.2.2 i j hn, norm_zero])⟩

omit [Fintype ι] in
lemma mirrorHop_reconstruct {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (ht : T.IsHermitian) (h : MirrorBonds T) :
    mirrorHop T.toBlocks₁₁ T.toBlocks₂₂ (fun i => T (.inl i) (.inr i)) = T := by
  ext (i | i) (j | j)
  · rfl
  · by_cases he : i = j
    · subst j; simp [mirrorHop]
    · simp [mirrorHop, he, h.2.2 i j he]
  · have hs := ht.apply (.inr i) (.inl j)
    by_cases he : i = j
    · subst j; simpa [mirrorHop] using hs
    · simpa [mirrorHop, he, h.2.2 j i (Ne.symm he)] using hs
  · rfl

omit [Fintype ι] in
lemma reflected_mem {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (ht : T.IsHermitian)
    (h : MirrorBonds T) {D : Half ι} (hd : D ∈ hoppingModuli T.toBlocks₁₁) :
    reflectedHop D (fun i => T (.inl i) (.inr i)) ∈ hoppingModuli T := by
  refine ⟨mirrorHermitian hd.1 hd.1.neg _, ?_⟩
  intro i j
  conv_rhs => rw [← mirrorHop_reconstruct ht h]
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hd.2 i j
    | inr j => by_cases he : i = j <;> simp [reflectedHop, mirrorHop, he]
  | inr i =>
    cases j with
    | inl j => by_cases he : i = j <;> simp [reflectedHop, mirrorHop, he]
    | inr j => simpa [reflectedHop, mirrorHop, toBlocks₂₂, toBlocks₁₁] using
        (hd.2 i j).trans (h.2.1 i j)

omit [Fintype ι] in
theorem foldLeft_mem {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (ht : T.IsHermitian) (h : MirrorBonds T) :
    foldLeft T ∈ hoppingModuli T :=
  reflected_mem ht h ⟨ht.submatrix Sum.inl, fun _ _ => rfl⟩

/-- Starting at a global minimum permits a prescribed choice of half to keep. This
retains all hopping phases on that half, even when the minimizer is degenerate. -/
theorem foldLeft_min {T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (ht : T.IsHermitian)
    (h : MirrorBonds T) (hm : ∀ X ∈ hoppingModuli T, fermiSeaEnergy T ≤ fermiSeaEnergy X) :
    fermiSeaEnergy (foldLeft T) = fermiSeaEnergy T := by
  let r := fun i => T (.inl i) (.inr i)
  let A := T.toBlocks₁₁
  let C := T.toBlocks₂₂
  have ha : A.IsHermitian := ht.submatrix Sum.inl
  have hc : C.IsHermitian := ht.submatrix Sum.inr
  obtain ⟨C', hc', htrace, he⟩ := gaugeCut A C r ha hc
  have hp : (diagonal fun i => (‖r i‖ : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun _ => by simp [Complex.zero_le_real]
  have hR := reflection_any ha hc'.1 hp
  have hright : fromBlocks (-C') (diagonal fun i => (‖r i‖ : ℂ))
      (diagonal fun i => (‖r i‖ : ℂ)) C' = reflectedHop (-C') r := by rw [reflected_eq, neg_neg]
  have ha0 : A.trace = 0 := Finset.sum_eq_zero fun i _ => h.1 (.inl i)
  have hc0 : C.trace = 0 := Finset.sum_eq_zero fun i _ => h.1 (.inr i)
  rw [hright, htrace, ha0, hc0, add_zero, Complex.zero_re, add_zero] at hR
  change fermiSeaEnergy (foldLeft T) + _ ≤ 2 * fermiSeaEnergy (mirrorHop A C' _) at hR
  rw [he, show mirrorHop A C r = T from mirrorHop_reconstruct ht h] at hR
  have hd : -C' ∈ hoppingModuli A := by
    refine ⟨hc'.1.neg, fun i j => ?_⟩
    change ‖-C' i j‖ = ‖T (.inl i) (.inl j)‖
    rw [norm_neg, hc'.2]
    exact (h.2.1 i j).symm
  have hlo := hm _ (reflected_mem ht h hd)
  exact le_antisymm (by linarith) (hm _ (foldLeft_mem ht h))

/-- A single minimizer realizes the canonical phases on all circuits bisected by the
mirror. All complex hoppings of the given magnitudes on both halves are competitors. -/
theorem exists_mirror_flux_minimum (T : Half ι) (r : ι → ℂ) (hT : T.IsHermitian)
    (hzero : ∀ i, T i i = 0) :
    ∃ D ∈ hoppingModuli T, ∀ A ∈ hoppingModuli T, ∀ C ∈ hoppingModuli T,
      ∀ s : ι → ℂ, (∀ i, ‖s i‖ = ‖r i‖) →
      fermiSeaEnergy (reflectedHop D r) ≤ fermiSeaEnergy (mirrorHop A C s) := by
  have hcont : Continuous fun D : Half ι => reflectedHop D r := by
    simp only [reflected_eq]
    exact continuous_id.matrix_fromBlocks continuous_const continuous_const continuous_id.neg
  have hh : ∀ D ∈ hoppingModuli T, (reflectedHop D r).IsHermitian :=
    fun D h => mirrorHermitian h.1 h.1.neg _
  have ⟨D, hD, hmin⟩ := (isCompact_hoppingModuli T).exists_isMinOn
    (f := fun D => fermiSeaEnergy (reflectedHop D r)) ⟨T, hT, fun _ _ => rfl⟩
    (continuousOn_fermiSeaEnergy.comp hcont.continuousOn hh)
  refine ⟨D, hD, ?_⟩
  intro A hA C hC s hs
  have tr {X : Half ι} (h : X ∈ hoppingModuli T) : X.trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact norm_eq_zero.mp (by simpa [hzero] using h.2 i i)
  obtain ⟨D', hD', he⟩ := exists_reflectedHop_le A C s hA.1
    ⟨hC.1, fun i j => (hC.2 i j).trans (hA.2 i j).symm⟩ (tr hA) (tr hC)
  have heq : reflectedHop D' s = reflectedHop D' r := by simp only [reflected_eq, hs]
  rw [heq] at he
  exact (hmin ⟨hD'.1, fun i j => (hD'.2 i j).trans (hA.2 i j)⟩).trans he

/-- Product of hoppings along a left path, across the cut, back along the mirror image
of the path, and across the cut at the initial vertex. -/
def mirrorCircuitProduct {d : ℕ} (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (p : Fin (d + 1) → ι) : ℂ :=
  H (.inr (p 0)) (.inl (p 0)) * H (.inl (p (Fin.last d))) (.inr (p (Fin.last d))) *
    ∏ k : Fin d, (H (.inl (p k.castSucc)) (.inl (p k.succ)) *
      H (.inr (p k.succ)) (.inr (p k.castSucc)))

omit [Fintype ι] in
/-- A path of length `d` gives a circuit of length `2*d+2`. Its signed magnitude is
positive on occupied bonds, so the flux is π for odd `d` and zero for even `d`. -/
theorem mirror_circuit_product {d : ℕ} (D : Half ι) (hD : D.IsHermitian) (r : ι → ℂ)
    (p : Fin (d + 1) → ι) :
    mirrorCircuitProduct (reflectedHop D r) p =
      (-1 : ℂ) ^ d * (‖r (p 0)‖ * ‖r (p (Fin.last d))‖ *
        ∏ k : Fin d, ‖D (p k.castSucc) (p k.succ)‖ ^ 2 : ℝ) := by
  have hp (i j : ι) : D i j * -D j i = -((‖D i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hD.apply j i, mul_neg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [mirrorCircuitProduct, reflected_eq, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
    fromBlocks_apply₂₁, fromBlocks_apply₁₂, diagonal_apply_eq, Matrix.neg_apply, hp,
    Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

end QM.ManyBody
