/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Wavefunction.Brillouin
import QM.Finite.Perturbation

/-!
# Double substitutions in canonical MP2 theory

## Main results

* `canonical_mp2` computes the second-order coefficient of the fixed-sector ground energy.
* `mp2_ordered_sum` counts the four orderings of each double substitution.
* `mp2_nonpos` gives the sign of the canonical orbital sum under a gap.
-/

namespace QM.ManyBody

open Finset Matrix

variable {M : ℕ}

/-- The antisymmetrized double-excitation integral in the convention of `ham`. -/
noncomputable def antisymIntegral (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b i j : Fin M) : ℂ :=
  2⁻¹ * (V (a,b) (i,j) - V (a,b) (j,i) - V (b,a) (i,j) + V (b,a) (j,i))

/-- The CAR sign disappears from the squared double-excitation matrix element. -/
theorem norm_ham_double (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) {S : Finset (Fin M)}
    {i j a b : Fin M} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    ‖ham h V (insert a (insert b ((S.erase i).erase j))) S‖ = ‖antisymIntegral V a b i j‖ := by
  rw [ham_apply_double h V hi hj hij ha hb hab, norm_mul]
  simp [doubleSign, jwSign, antisymIntegral]

/-- The nonnegative summand before the overall MP2 minus sign. -/
noncomputable def mp2Term (ε : Fin M → ℝ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b : Fin M) : ℝ :=
  ‖antisymIntegral V a b i j‖ ^ 2 / (ε a + ε b - ε i - ε j)

private lemma sum_ordered_pair (S : Finset (Fin M)) (f : Fin M → Fin M → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i ∈ S, ∑ j ∈ S, f i j = 2 * ∑ i ∈ S, ∑ j ∈ S, if i < j then f i j else 0 := by
  let g := fun i j => if i < j then f i j else 0
  have he (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, hij.asymm]
    · simp [g, hd]
    · simp [g, hji, hji.asymm, hs i j]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (g i j + g j i) := by simp_rw [← he]
    _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => g j i)]; ring

/-- Each pair of unordered occupied and virtual pairs has four orderings. -/
theorem mp2_ordered_sum (O A : Finset (Fin M)) (ε : Fin M → ℝ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (∑ i ∈ O, ∑ j ∈ O, ∑ a ∈ A, ∑ b ∈ A, mp2Term ε V i j a b) / 4 =
      ∑ i ∈ O, ∑ j ∈ O, if i < j then
        ∑ a ∈ A, ∑ b ∈ A, if a < b then mp2Term ε V i j a b else 0 else 0 := by
  have si (a b i j) : antisymIntegral V a b i j = -antisymIntegral V a b j i := by
    unfold antisymIntegral; ring
  have sa (a b i j) : antisymIntegral V a b i j = -antisymIntegral V b a i j := by
    unfold antisymIntegral; ring
  have hi (i j a b) : mp2Term ε V i j a b = mp2Term ε V j i a b := by
    unfold mp2Term; rw [si a b i j, norm_neg]; ring_nf
  have ha (i j a b) : mp2Term ε V i j a b = mp2Term ε V i j b a := by
    unfold mp2Term; rw [sa a b i j, norm_neg]; ring_nf
  have di (i a b) : mp2Term ε V i i a b = 0 := by simp [mp2Term, antisymIntegral]
  have da (i j a) : mp2Term ε V i j a a = 0 := by
    simp [mp2Term, antisymIntegral]
  let g := fun i j => ∑ a ∈ A, ∑ b ∈ A, mp2Term ε V i j a b
  have h := sum_ordered_pair O g (fun i j => by simp only [g, hi i j])
    (fun i => by simp [g, di])
  change (∑ i ∈ O, ∑ j ∈ O, g i j) / 4 = _
  rw [h]
  have hg (i j) := sum_ordered_pair A (mp2Term ε V i j) (ha i j) (da i j)
  have factor (c : Prop) [Decidable c] (x : ℝ) :
      (if c then 2 * x else 0) = 2 * (if c then x else 0) := by split_ifs <;> simp
  simp only [g, hg, factor, ← mul_sum]
  ring

/-- A positive occupied--virtual gap gives a nonpositive MP2 orbital sum. -/
theorem mp2_nonpos (O A : Finset (Fin M)) (ε : Fin M → ℝ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hgap : ∀ i ∈ O, ∀ a ∈ A, ε i < ε a) :
    -(∑ i ∈ O, ∑ j ∈ O, ∑ a ∈ A, ∑ b ∈ A, mp2Term ε V i j a b) / 4 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply neg_nonpos.mpr
  refine sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun a ha =>
    sum_nonneg fun b hb => div_nonneg (sq_nonneg _) ?_
  linarith [hgap i hi a ha, hgap j hj b hb]

private def doubleDet (O : Finset (Fin M)) (p : (Fin M × Fin M) × (Fin M × Fin M)) :=
  insert p.2.1 (insert p.2.2 ((O.erase p.1.1).erase p.1.2))

private def pairs (S : Finset (Fin M)) := (S ×ˢ S).filter fun p => p.1 < p.2

private lemma diffs_doubleDet {O : Finset (Fin M)} {p} (hp : p ∈ pairs O ×ˢ pairs Oᶜ) :
    O \ doubleDet O p = {p.1.1, p.1.2} ∧ doubleDet O p \ O = {p.2.1, p.2.2} := by
  simp [pairs] at hp
  constructor <;> ext x <;> simp [doubleDet] <;> grind

private lemma doubles_bij (O : Finset (Fin M)) :
    Set.BijOn (doubleDet O) (↑(pairs O ×ˢ pairs Oᶜ))
      (↑(Finset.univ.filter fun T => T.card = O.card ∧ (O \ T).card = 2) :
        Set (Finset (Fin M))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h₁, h₂⟩ := diffs_doubleDet hp
    simp [pairs] at hp
    apply mem_filter.mpr
    refine ⟨mem_univ _, card_sdiff_eq_card_sdiff_iff.mp ?_, ?_⟩
    · rw [h₁, h₂]; simp [ne_of_lt hp.1.2, ne_of_lt hp.2.2]
    · rw [h₁]; simp [ne_of_lt hp.1.2]
  · intro p hp q hq he
    obtain ⟨h₁, h₂⟩ := diffs_doubleDet hp
    obtain ⟨h₃, h₄⟩ := diffs_doubleDet hq
    have holes := (he ▸ h₁).symm.trans h₃
    have parts := (he ▸ h₂).symm.trans h₄
    simp [pairs] at hp hq
    have uniq {i j k l : Fin M} (h : ({i,j} : Finset _) = {k,l}) (hij : i < j) (hkl : k < l) :
        i = k ∧ j = l := by
      have hi : i ∈ ({k,l} : Finset _) := h ▸ mem_insert_self ..
      have hj : j ∈ ({k,l} : Finset _) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp at hi hj; grind
    obtain ⟨hi,hj⟩ := uniq holes hp.1.2 hq.1.2
    obtain ⟨ha,hb⟩ := uniq parts hp.2.2 hq.2.2
    exact Prod.ext (Prod.ext hi hj) (Prod.ext ha hb)
  · intro T hT
    obtain ⟨hcard, hholes⟩ := (mem_filter.mp hT).2
    have sorted (S : Finset (Fin M)) (hs : S.card = 2) :
        ∃ i j, i < j ∧ S = {i,j} := by
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨_,_,h,rfl⟩
      · exact ⟨_,_,h,pair_comm ..⟩
    obtain ⟨i,j,hij,hh⟩ := sorted _ hholes
    obtain ⟨a,b,hab,ha⟩ := sorted (T \ O) ((card_sdiff_comm hcard).trans hholes)
    have hmem (x) := Finset.ext_iff.mp hh x
    have hmem' (x) := Finset.ext_iff.mp ha x
    simp only [mem_sdiff, mem_insert, mem_singleton] at hmem hmem'
    refine ⟨((i,j),(a,b)), ?_, ?_⟩
    · simp [pairs]; grind
    · ext x; simp [doubleDet]; grind

/-- Reindex the double-excitation part of the fixed-particle-number spectral sum
by occupied and virtual orbitals. This includes the canonical energy denominators. -/
theorem mp2_determinant_sum (O : Finset (Fin M)) (ε : Fin M → ℝ)
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (∑ T ∈ Finset.univ.filter (fun T => T.card = O.card ∧ (O \ T).card = 2),
      ‖ham h V T O‖^2 / ((∑ k ∈ T, ε k) - ∑ k ∈ O, ε k)) =
      (∑ i ∈ O, ∑ j ∈ O, ∑ a ∈ Oᶜ, ∑ b ∈ Oᶜ, mp2Term ε V i j a b) / 4 := by
  classical
  rw [mp2_ordered_sum]
  let term := fun (p : (Fin M × Fin M) × (Fin M × Fin M)) => mp2Term ε V p.1.1 p.1.2 p.2.1 p.2.2
  calc
    _ = ∑ p ∈ pairs O ×ˢ pairs Oᶜ, term p := by
      symm
      obtain ⟨hm, hi, hs⟩ := doubles_bij O
      refine Finset.sum_nbij (doubleDet O) (fun _ hp => hm hp) hi hs ?_
      rintro ⟨⟨i,j⟩,a,b⟩ hp
      simp [pairs] at hp
      obtain ⟨⟨⟨hi,hj⟩, hij⟩, ⟨⟨ha,hb⟩, hab⟩⟩ := hp
      have haj : a ∉ (O.erase i).erase j := fun h => ha (mem_of_mem_erase (mem_of_mem_erase h))
      have hbj : b ∉ (O.erase i).erase j := fun h => hb (mem_of_mem_erase (mem_of_mem_erase h))
      have hji : j ∈ O.erase i := mem_erase.mpr ⟨hij.ne', hj⟩
      simp only [term, doubleDet, norm_ham_double h V hi hj hij.ne ha hb hab.ne, mp2Term]
      rw [sum_insert (by simpa [hab.ne] using haj), sum_insert hbj]
      have h₁ := Finset.sum_erase_add O ε hi
      have h₂ := Finset.sum_erase_add (O.erase i) ε hji
      congr 1
      linarith
    _ = _ := by
      simp only [sum_product, pairs, sum_filter, term]

/-- For canonical Fock orbitals only doubles contribute to the fixed-number
Rayleigh--Schrödinger sum. The reference term is excluded. -/
theorem mp2_spectral_sum (O : Finset (Fin M)) (ε : Fin M → ℝ)
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hF : fockMatrix h V O = diagonal (fun k => (ε k : ℂ))) :
    (∑ T ∈ Finset.univ.filter (fun T => T.card = O.card ∧ T ≠ O),
      ‖ham h V T O‖^2 / ((∑ k ∈ T, ε k) - ∑ k ∈ O, ε k)) =
      (∑ i ∈ O, ∑ j ∈ O, ∑ a ∈ Oᶜ, ∑ b ∈ Oᶜ, mp2Term ε V i j a b) / 4 := by
  rw [← mp2_determinant_sum O ε h V]
  symm
  apply sum_subset_zero_on_sdiff
  · intro T ht
    simp at ht ⊢
    grind [sdiff_self, card_empty]
  · intro T ht
    simp at ht
    obtain ⟨⟨hc, hn⟩, h2⟩ := ht
    have hcard := card_sdiff_comm hc
    have hpos : 0 < (O \ T).card := by
      by_contra! hz
      have hs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
      exact hn (eq_of_subset_of_card_le hs hc.le).symm
    have h3 := ham_apply_eq_zero h V (S := O) (T := T)
    by_cases h1 : (O \ T).card = 1
    · obtain ⟨i, hi⟩ := card_eq_one.mp h1
      obtain ⟨a, ha⟩ := card_eq_one.mp (hcard.trans h1)
      have hh (k) := Finset.ext_iff.mp hi k
      have hp (k) := Finset.ext_iff.mp ha k
      simp only [mem_sdiff, mem_singleton] at hh hp
      have hio := ((hh i).2 rfl).1
      have hao := ((hp a).2 rfl).2
      have he : T = insert a (O.erase i) := by ext k; simp; grind
      have hf := congrFun (congrFun hF a) i
      have hai : a ≠ i := fun e => hao (e ▸ hio)
      simp [hai] at hf
      rw [he, ham_apply_single h V hio hao]
      change ‖singleSign O i a * fockMatrix h V O a i‖ ^ 2 / _ = 0
      simp [hf]
    · have hnot : (O \ T).card ≠ 2 := fun hk => h2 hc hk
      simp [h3 (by omega)]
  · intros; rfl

/-- Filling the occupied orbitals gives the unique unperturbed ground determinant in
its particle-number sector under a strict occupied--virtual gap. -/
theorem canonical_det_gap (O T : Finset (Fin M)) (ε : Fin M → ℝ)
    (hc : T.card = O.card) (hne : T ≠ O) (hg : ∀ i ∈ O, ∀ a ∉ O, ε i < ε a) :
    ∑ i ∈ O, ε i < ∑ i ∈ T, ε i := by
  classical
  have he : (O \ T).card = (T \ O).card := card_sdiff_comm hc.symm
  let e : (O \ T : Finset _) ≃ (T \ O : Finset _) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using he)
  have hn : (O \ T).Nonempty := by
    by_contra! h
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp h) hc.le).symm
  have : Nonempty (O \ T : Finset _) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  have hlt : ∑ i : (O \ T : Finset _), ε i < ∑ i : (O \ T : Finset _), ε (e i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      hg _ (mem_sdiff.mp i.property).1 _ (mem_sdiff.mp (e i).property).2
  rw [e.sum_comp (fun i => ε i.val)] at hlt
  simp only [Finset.sum_coe_sort] at hlt
  have h₁ := Finset.sum_sdiff (s₁ := O ∩ T) (s₂ := O) (f := ε) (inter_subset_left)
  have h₂ := Finset.sum_sdiff (s₁ := O ∩ T) (s₂ := T) (f := ε) (inter_subset_right)
  have he₁ : O \ (O ∩ T) = O \ T := by ext; simp
  have he₂ : T \ (O ∩ T) = T \ O := by ext; simp
  rw [he₁] at h₁
  rw [he₂] at h₂
  linarith

/-- Canonical MP2 in the fixed-number determinant basis. The perturbing operator
is the restriction of the full Hamiltonian minus the diagonal Fock Hamiltonian. -/
theorem canonical_mp2 (O : Finset (Fin M)) (ε : Fin M → ℝ)
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hH : (ham h V).IsHermitian) (hF : fockMatrix h V O = diagonal (fun k => (ε k : ℂ)))
    (hg : ∀ i ∈ O, ∀ a ∉ O, ε i < ε a) :
    let D := {T : Finset (Fin M) // T.card = O.card}
    let F : Matrix D D ℂ := diagonal fun T => ((∑ k ∈ T.val, ε k : ℝ) : ℂ)
    let W := (ham h V).submatrix Subtype.val Subtype.val - F
    let G := fun t : ℝ => QM.Finite.groundEnergy (F + (t : ℂ) • W)
    deriv (deriv G) 0 / 2 =
      -(∑ i ∈ O, ∑ j ∈ O, ∑ a ∈ Oᶜ, ∑ b ∈ Oᶜ, mp2Term ε V i j a b) / 4 ∧
      deriv (deriv G) 0 / 2 ≤ 0 := by
  intro D F W G
  let o : D := ⟨O,rfl⟩
  let E := fun T : D => ∑ k ∈ T.val, ε k
  have herm : F.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  have hermW : W.IsHermitian := (hH.submatrix _).sub herm
  have gap (T : D) (hne : T ≠ o) : E o < E T :=
    canonical_det_gap O T.val ε T.property (fun h => hne (Subtype.ext h)) hg
  have hd := (QM.Finite.groundEnergy_perturbation E o W hermW gap).2
  have sumEq : (∑ T ∈ univ.erase o, ‖W T o‖^2 / (E T - E o)) =
      ∑ T ∈ Finset.univ.filter (fun T => T.card = O.card ∧ T ≠ O),
        ‖ham h V T O‖^2 / ((∑ k ∈ T, ε k) - ∑ k ∈ O, ε k) := by
    refine sum_nbij Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
    · intro T ht
      exact mem_filter.mpr ⟨mem_univ _, T.property, fun he => (mem_erase.mp ht).1 (Subtype.ext he)⟩
    · intro T ht
      obtain ⟨hc, hn⟩ := (mem_filter.mp ht).2
      exact ⟨⟨T,hc⟩, mem_erase.mpr ⟨fun he => hn (congrArg Subtype.val he), mem_univ _⟩, rfl⟩
    · intro T ht
      simp [W, F, E, o, submatrix_apply, (mem_erase.mp ht).1]
  change deriv (deriv G) 0 / 2 = _ at hd
  rw [hd, sumEq, mp2_spectral_sum O ε h V hF, neg_div]
  exact ⟨rfl, by simpa only [neg_div] using mp2_nonpos O Oᶜ ε V (by simpa using hg)⟩

end QM.ManyBody
