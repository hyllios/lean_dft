/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.HartreeFock

/-!
# Slater–Condon rules

Matrix elements of the second-quantized Hamiltonian
`H = Σ_pq h_pq c_p† c_q + ½ Σ V_{pq,rs} c_p† c_q† c_s c_r` (`ham h V`) between determinants
`Φ_S = |S⟩` (`det S`). The two-body tensor is not assumed antisymmetric, so the rules come in the
direct-minus-exchange form. The signs are the explicit Jordan–Wigner signs of the canonical
anticommutation relations.

* `⟨Φ_S, H Φ_S⟩ = Σ_{i∈S} h_ii + ½ Σ_{i,j∈S} (V_{ij,ij} - V_{ij,ji})`.
* Single substitution `i → a`: `singleSign S i a · (h_ai + ½ Σ_{j∈S} (V_{aj,ij} - V_{aj,ji}
  - V_{ja,ij} + V_{ja,ji}))`.
* Double substitution `i, j → a, b`: `doubleSign S i j a b · ½ (V_{ab,ij} - V_{ab,ji} - V_{ba,ij}
  + V_{ba,ji})`.
* Three or more substitutions: `0`.

The proof writes each matrix element of `c_p† c_q† c_s c_r` in closed form (`quartic_apply`),
reads off which index tuples can contribute (`quartic_support`) and collapses the four-fold sums.

## Main definitions

* `singleSign S i a`, `doubleSign S i j a b`: the CAR signs of single and double substitutions.
* `det S`: the determinant `|S⟩` as a Fock vector.

## Main results

* `slaterCondon_diag`, `slaterCondon_single`, `slaterCondon_double`, `slaterCondon_eq_zero`.
* `ham_apply_eq_zero_of_card_ne`: the Hamiltonian conserves the particle number.
-/

namespace QM.ManyBody

open Matrix Finset

variable {M : ℕ}

lemma single_apply_one (S T : Finset (Fin M)) :
    (Pi.single S (1 : ℂ) : Finset (Fin M) → ℂ) T = if T = S then 1 else 0 := by
  by_cases h : T = S
  · subst h; simp
  · simp [h]

lemma mulVec_single_apply (A : FockOp M) (S T : Finset (Fin M)) :
    (A *ᵥ Pi.single S 1) T = A T S := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Matrix element of a hopping term `c_p† c_q` between configurations. -/
theorem hop_apply (p q : Fin M) (S T : Finset (Fin M)) :
    (cre p * ann q) T S =
      if q ∈ S ∧ p ∉ S.erase q ∧ T = insert p (S.erase q) then
        jwSign p (S.erase q) * jwSign q (S.erase q) else 0 := by
  rw [← mulVec_single_apply (cre p * ann q), ← Matrix.mulVec_mulVec, ann_mulVec_single]
  by_cases hq : q ∈ S
  swap
  · rw [ite_eq_right hq, ite_eq_right (fun h => hq h.1)]; simp
  rw [ite_eq_left hq, Matrix.mulVec_smul, cre_mulVec_single]
  by_cases hp : p ∉ S.erase q
  swap
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2.1)]; simp
  rw [ite_eq_left hp]
  simp only [Pi.smul_apply, single_apply_one, smul_eq_mul]
  by_cases hT : T = insert p (S.erase q)
  · rw [ite_eq_left hT, ite_eq_left ⟨hq, hp, hT⟩]; ring
  · rw [ite_eq_right hT, ite_eq_right (fun h => hT h.2.2)]; ring

/-- Matrix element of `c_p† c_q† c_s c_r` between configurations. -/
theorem quartic_apply (p q r s : Fin M) (S T : Finset (Fin M)) :
    (cre p * cre q * ann s * ann r) T S =
      if r ∈ S ∧ s ∈ S.erase r ∧ q ∉ (S.erase r).erase s ∧
          p ∉ insert q ((S.erase r).erase s) ∧
          T = insert p (insert q ((S.erase r).erase s)) then
        jwSign p (insert q ((S.erase r).erase s)) * jwSign q ((S.erase r).erase s) *
          jwSign s ((S.erase r).erase s) * jwSign r (S.erase r) else 0 := by
  rw [← mulVec_single_apply (cre p * cre q * ann s * ann r), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ann_mulVec_single]
  by_cases hr : r ∈ S
  swap
  · rw [ite_eq_right hr, ite_eq_right (fun h => hr h.1)]; simp
  rw [ite_eq_left hr, Matrix.mulVec_smul, ann_mulVec_single]
  by_cases hs : s ∈ S.erase r
  swap
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.2.1)]; simp
  rw [ite_eq_left hs]
  simp only [Matrix.mulVec_smul]
  rw [cre_mulVec_single]
  by_cases hq : q ∉ (S.erase r).erase s
  swap
  · rw [ite_eq_right hq, ite_eq_right (fun h => hq h.2.2.1)]; simp
  rw [ite_eq_left hq]
  simp only [Matrix.mulVec_smul]
  rw [cre_mulVec_single]
  by_cases hp : p ∉ insert q ((S.erase r).erase s)
  swap
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2.2.2.1)]; simp
  rw [ite_eq_left hp]
  simp only [Pi.smul_apply, single_apply_one, smul_eq_mul]
  by_cases hT : T = insert p (insert q ((S.erase r).erase s))
  · rw [ite_eq_left hT, ite_eq_left ⟨hr, hs, hq, hp, hT⟩]; ring
  · rw [ite_eq_right hT, ite_eq_right (fun h => hT h.2.2.2.2)]; ring

lemma quartic_swap_cre (p q r s : Fin M) :
    cre q * cre p * ann s * ann r = -(cre p * cre q * ann s * ann r) := by
  rw [cre_mul_cre_eq q p]; noncomm_ring

lemma quartic_swap_ann (p q r s : Fin M) :
    cre p * cre q * ann r * ann s = -(cre p * cre q * ann s * ann r) := by
  rw [mul_assoc _ (ann r), ann_mul_ann_eq r s]; noncomm_ring

/-- Necessary conditions for a nonzero matrix element of `c_p† c_q† c_s c_r`. -/
lemma quartic_support {p q r s : Fin M} {S T : Finset (Fin M)}
    (h : (cre p * cre q * ann s * ann r) T S ≠ 0) :
    r ∈ S ∧ s ∈ S ∧ s ≠ r ∧ p ≠ q ∧ (p ∉ S ∨ p = r ∨ p = s) ∧ (q ∉ S ∨ q = r ∨ q = s) ∧
      ∀ x, x ∈ T ↔ (x = p ∨ x = q ∨ (x ∈ S ∧ x ≠ r ∧ x ≠ s)) := by
  rw [quartic_apply] at h
  split_ifs at h with hc
  · obtain ⟨hr, hs, hq, hp, hT⟩ := hc
    subst hT
    simp only [mem_erase, mem_insert, not_or, not_and] at hs hq hp
    refine ⟨hr, hs.2, hs.1, hp.1, ?_, ?_, fun x => ?_⟩
    · by_contra hc; push Not at hc; exact hp.2 hc.2.2 hc.2.1 hc.1
    · by_contra hc; push Not at hc; exact hq hc.2.2 hc.2.1 hc.1
    · simp only [mem_insert, mem_erase]; tauto
  · exact absurd rfl h

/-- Necessary conditions for a nonzero matrix element of `c_p† c_q`. -/
lemma hop_support {p q : Fin M} {S T : Finset (Fin M)} (h : (cre p * ann q) T S ≠ 0) :
    q ∈ S ∧ (p ∉ S ∨ p = q) ∧ ∀ x, x ∈ T ↔ (x = p ∨ (x ∈ S ∧ x ≠ q)) := by
  rw [hop_apply] at h
  split_ifs at h with hc
  · obtain ⟨hq, hp, hT⟩ := hc
    subst hT
    simp only [mem_erase, not_and] at hp
    refine ⟨hq, ?_, fun x => ?_⟩
    · by_contra hc; push Not at hc; exact hp hc.2 hc.1
    · simp only [mem_insert, mem_erase]; tauto
  · exact absurd rfl h


lemma hop_mulVec_single (a i : Fin M) (R : Finset (Fin M)) :
    (cre a * ann i) *ᵥ Pi.single R 1 =
      if i ∈ R ∧ a ∉ R.erase i then
        (jwSign a (R.erase i) * jwSign i (R.erase i)) • Pi.single (insert a (R.erase i)) 1
      else 0 := by
  rw [← Matrix.mulVec_mulVec, ann_mulVec_single]
  by_cases hi : i ∈ R
  · rw [ite_eq_left hi, Matrix.mulVec_smul, cre_mulVec_single]
    by_cases ha : a ∉ R.erase i
    · rw [ite_eq_left ha, ite_eq_left ⟨hi, ha⟩, smul_smul, mul_comm]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2), smul_zero]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), Matrix.mulVec_zero]

lemma jwSign_ne_zero (i : Fin M) (R : Finset (Fin M)) : jwSign i R ≠ 0 := by
  intro h
  have := jwSign_mul_self i R
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-! ### Collapsing the sums -/

lemma sum4_comm (f : Fin M → Fin M → Fin M → Fin M → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := Finset.sum_congr rfl fun k _ => Finset.sum_comm

lemma oneBody_apply' (h : Matrix (Fin M) (Fin M) ℂ) (S T : Finset (Fin M)) :
    oneBody h T S = ∑ p, ∑ q, h p q * (cre p * ann q) T S := by
  simp [oneBody, Matrix.sum_apply, Matrix.smul_apply]

lemma twoBody_apply' (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (S T : Finset (Fin M)) :
    twoBody V T S =
      2⁻¹ * ∑ r, ∑ s, ∑ p, ∑ q, V (p, q) (r, s) * (cre p * cre q * ann s * ann r) T S := by
  rw [twoBody, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum4_comm fun p q r s => V (p, q) (r, s) * (cre p * cre q * ann s * ann r) T S

/-- A double sum supported on `{(x, y), (y, x)}`. -/
lemma sum_sum_pair {x y : Fin M} (hxy : x ≠ y) (F : Fin M → Fin M → ℂ)
    (hF : ∀ p q, F p q ≠ 0 → (p = x ∧ q = y) ∨ (p = y ∧ q = x)) :
    ∑ p, ∑ q, F p q = F x y + F y x := by
  rw [Fintype.sum_eq_add x y hxy]
  · congr 1
    · refine Fintype.sum_eq_single y fun q hq => ?_
      by_contra hc
      rcases hF x q hc with h | h
      · exact hq h.2
      · exact hxy h.1
    · refine Fintype.sum_eq_single x fun q hq => ?_
      by_contra hc
      rcases hF y q hc with h | h
      · exact hxy h.1.symm
      · exact hq h.2
  · intro p hp
    refine Finset.sum_eq_zero fun q _ => ?_
    by_contra hc
    rcases hF p q hc with h | h
    · exact hp.1 h.1
    · exact hp.2 h.1

/-- If a double sum is nonzero, so is some term. -/
lemma exists_of_sum_sum_ne_zero {g : Fin M → Fin M → ℂ}
    (h : ∑ p, ∑ q, g p q ≠ 0) : ∃ p q, g p q ≠ 0 := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact ⟨p, q, hq⟩

/-- A double sum supported on `{i} × S' ∪ S' × {i}`. -/
lemma sum_sum_cross {i : Fin M} {S' : Finset (Fin M)} (hi : i ∉ S') (F : Fin M → Fin M → ℂ)
    (hF : ∀ r s, F r s ≠ 0 → (r = i ∧ s ∈ S') ∨ (s = i ∧ r ∈ S')) :
    ∑ r, ∑ s, F r s = ∑ s ∈ S', F i s + ∑ r ∈ S', F r i := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  congr 1
  · refine (Finset.sum_subset (subset_univ _) fun s _ hs => ?_).symm
    by_contra hc
    rcases hF i s hc with h | h
    · exact hs h.2
    · exact hi (h.1 ▸ h.2)
  · calc ∑ r ∈ univ.erase i, ∑ s, F r s = ∑ r ∈ univ.erase i, F r i := by
          refine Finset.sum_congr rfl fun r hr => Fintype.sum_eq_single i fun s hs => ?_
          by_contra hc
          rcases hF r s hc with h | h
          · exact (mem_erase.1 hr).1 h.1
          · exact hs h.1
      _ = ∑ r ∈ S', F r i := by
          refine (Finset.sum_subset (fun r hr => mem_erase.2 ⟨fun h => hi (h ▸ hr :),
            mem_univ r⟩) fun r hr hrS => ?_).symm
          by_contra hc
          rcases hF r i hc with h | h
          · exact (mem_erase.1 hr).1 h.1
          · exact hrS h.2

lemma sum_sum_univ_eq {S : Finset (Fin M)} {F G : Fin M → Fin M → ℂ}
    (hF : ∀ r s, F r s = if r ∈ S ∧ s ∈ S then G r s else 0) :
    ∑ r, ∑ s, F r s = ∑ r ∈ S, ∑ s ∈ S, G r s := by
  calc ∑ r, ∑ s, F r s = ∑ r ∈ S, ∑ s, F r s :=
        (Finset.sum_subset (subset_univ S) fun r _ hr => Finset.sum_eq_zero fun s _ => by
          rw [hF, ite_eq_right fun h => hr h.1]).symm
    _ = ∑ r ∈ S, ∑ s ∈ S, F r s := Finset.sum_congr rfl fun r _ =>
        (Finset.sum_subset (subset_univ S) fun s _ hs => by
          rw [hF, ite_eq_right fun h => hs h.2]).symm
    _ = ∑ r ∈ S, ∑ s ∈ S, G r s := Finset.sum_congr rfl fun r hr =>
        Finset.sum_congr rfl fun s hs => by rw [hF, ite_eq_left ⟨hr, hs⟩]

/-- The CAR sign of a single substitution, `⟨Φ_{S \ {i} ∪ {a}}, c_a† c_i Φ_S⟩`. -/
def singleSign (S : Finset (Fin M)) (i a : Fin M) : ℂ :=
  jwSign a (S.erase i) * jwSign i (S.erase i)

/-- The CAR sign of a double substitution, `⟨Φ_{S \ {i, j} ∪ {a, b}}, c_a† c_b† c_j c_i Φ_S⟩`. -/
def doubleSign (S : Finset (Fin M)) (i j a b : Fin M) : ℂ :=
  jwSign a (insert b ((S.erase i).erase j)) * jwSign b ((S.erase i).erase j) *
    jwSign j ((S.erase i).erase j) * jwSign i (S.erase i)

lemma hop_apply_single {S : Finset (Fin M)} {i a : Fin M} (hi : i ∈ S) (ha : a ∉ S) :
    (cre a * ann i) (insert a (S.erase i)) S = singleSign S i a := by
  rw [hop_apply, ite_eq_left ⟨hi, fun h => ha (mem_of_mem_erase h), rfl⟩, singleSign]

lemma hop_apply_diag {S : Finset (Fin M)} {i : Fin M} :
    (cre i * ann i) S S = if i ∈ S then 1 else 0 := by
  rw [hop_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left ⟨hi, notMem_erase i S, (insert_erase hi).symm⟩, ite_eq_left hi,
      jwSign_mul_self]
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi]

lemma quartic_apply_diag {S : Finset (Fin M)} {r s : Fin M} (hr : r ∈ S) (hs : s ∈ S)
    (hsr : s ≠ r) : (cre r * cre s * ann s * ann r) S S = 1 := by
  have hs' : s ∈ S.erase r := mem_erase.2 ⟨hsr, hs⟩
  have hR : insert s ((S.erase r).erase s) = S.erase r := insert_erase hs'
  rw [quartic_apply, ite_eq_left ⟨hr, hs', notMem_erase s _, by rw [hR]; exact notMem_erase r S,
    by rw [hR, insert_erase hr]⟩, hR]
  linear_combination (jwSign s ((S.erase r).erase s) * jwSign s ((S.erase r).erase s)) *
    jwSign_mul_self r (S.erase r) + jwSign_mul_self s ((S.erase r).erase s)

lemma quartic_apply_single {S : Finset (Fin M)} {i j a : Fin M} (hi : i ∈ S) (ha : a ∉ S)
    (hj : j ∈ S) (hji : j ≠ i) :
    (cre a * cre j * ann j * ann i) (insert a (S.erase i)) S = singleSign S i a := by
  have hj' : j ∈ S.erase i := mem_erase.2 ⟨hji, hj⟩
  have hR : insert j ((S.erase i).erase j) = S.erase i := insert_erase hj'
  rw [quartic_apply, ite_eq_left ⟨hi, hj', notMem_erase j _,
    by rw [hR]; exact fun h => ha (mem_of_mem_erase h), by rw [hR]⟩, hR, singleSign]
  linear_combination (jwSign a (S.erase i) * jwSign i (S.erase i)) *
    jwSign_mul_self j ((S.erase i).erase j)

lemma quartic_apply_double {S : Finset (Fin M)} {i j a b : Fin M} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    (cre a * cre b * ann j * ann i) (insert a (insert b ((S.erase i).erase j))) S =
      doubleSign S i j a b := by
  rw [quartic_apply, ite_eq_left, doubleSign]
  refine ⟨hi, mem_erase.2 ⟨hij.symm, hj⟩, fun h => hb (mem_of_mem_erase (mem_of_mem_erase h)),
    ?_, rfl⟩
  simp only [mem_insert, not_or]
  exact ⟨hab, fun h => ha (mem_of_mem_erase (mem_of_mem_erase h))⟩

lemma quartic_apply_swap_cre (p q r s : Fin M) (S T : Finset (Fin M)) :
    (cre q * cre p * ann s * ann r) T S = -(cre p * cre q * ann s * ann r) T S := by
  rw [quartic_swap_cre, Matrix.neg_apply]

lemma quartic_apply_swap_ann (p q r s : Fin M) (S T : Finset (Fin M)) :
    (cre p * cre q * ann r * ann s) T S = -(cre p * cre q * ann s * ann r) T S := by
  rw [quartic_swap_ann, Matrix.neg_apply]


/-! ### The rules for matrix entries -/

variable (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

theorem ham_apply_diag (S : Finset (Fin M)) :
    ham h V S S = ∑ i ∈ S, h i i + 2⁻¹ * ∑ i ∈ S, ∑ j ∈ S, (V (i, j) (i, j) - V (i, j) (j, i)) := by
  rw [ham, Matrix.add_apply, oneBody_apply', twoBody_apply']
  congr 1
  · have : ∀ p, ∑ q, h p q * (cre p * ann q) S S = if p ∈ S then h p p else 0 := by
      intro p
      rw [Fintype.sum_eq_single p, hop_apply_diag]
      · split_ifs <;> simp
      · intro q hq
        by_contra hc
        obtain ⟨hqS, hp, hT⟩ := hop_support (right_ne_zero_of_mul hc)
        have h1 := hT p
        have h2 := hT q
        simp only at h1 h2
        grind
    simp only [this, Finset.sum_ite_mem, univ_inter]
  · congr 1
    have key : ∀ r s, ∑ p, ∑ q, V (p, q) (r, s) * (cre p * cre q * ann s * ann r) S S =
        if r ∈ S ∧ s ∈ S then V (r, s) (r, s) - V (s, r) (r, s) else 0 := by
      intro r s
      by_cases hrs : r ∈ S ∧ s ∈ S ∧ s ≠ r
      · rw [sum_sum_pair hrs.2.2.symm, quartic_apply_swap_cre r s r s,
          quartic_apply_diag hrs.1 hrs.2.1 hrs.2.2, ite_eq_left ⟨hrs.1, hrs.2.1⟩]
        · ring
        · intro p q hc
          obtain ⟨hr, hs, hsr, hpq, hp, hq, hT⟩ := quartic_support (right_ne_zero_of_mul hc)
          have h1 := hT p
          have h2 := hT q
          simp only at h1 h2
          grind
      · have h0 : ∑ p, ∑ q, V (p, q) (r, s) * (cre p * cre q * ann s * ann r) S S = 0 := by
          by_contra hc
          obtain ⟨p, q, hpq⟩ := exists_of_sum_sum_ne_zero hc
          obtain ⟨hr, hs, hsr, -⟩ := quartic_support (right_ne_zero_of_mul hpq)
          exact hrs ⟨hr, hs, hsr⟩
        rw [h0]
        by_cases hrs' : r ∈ S ∧ s ∈ S
        · have : s = r := by tauto
          subst this
          simp
        · rw [ite_eq_right hrs']
    rw [sum_sum_univ_eq key]
    simp only [Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm

theorem ham_apply_single {S : Finset (Fin M)} {i a : Fin M} (hi : i ∈ S) (ha : a ∉ S) :
    ham h V (insert a (S.erase i)) S = singleSign S i a * (h a i + 2⁻¹ * ∑ j ∈ S,
      (V (a, j) (i, j) - V (a, j) (j, i) - V (j, a) (i, j) + V (j, a) (j, i))) := by
  have hai : a ≠ i := fun h => ha (h ▸ hi)
  rw [ham, Matrix.add_apply, oneBody_apply', twoBody_apply', mul_add]
  congr 1
  · rw [Fintype.sum_eq_single a, Fintype.sum_eq_single i, hop_apply_single hi ha, mul_comm]
    · intro q hq
      by_contra hc
      obtain ⟨hqS, hp, hT⟩ := hop_support (right_ne_zero_of_mul hc)
      have h1 := hT i
      simp only [mem_insert, mem_erase] at h1
      grind
    · intro p hp
      refine Finset.sum_eq_zero fun q _ => ?_
      by_contra hc
      obtain ⟨hqS, hp', hT⟩ := hop_support (right_ne_zero_of_mul hc)
      have h1 := hT i
      have h2 := hT p
      have h3 := hT a
      simp only [mem_insert, mem_erase] at h1 h2 h3
      grind
  · have hiS : i ∉ S.erase i := notMem_erase i S
    rw [sum_sum_cross hiS]
    · rw [← Finset.sum_erase S (a := i) (by ring), ← Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hji, hjS⟩ := mem_erase.1 hj
      have haj : a ≠ j := fun h => ha (h ▸ hjS)
      rw [sum_sum_pair haj, sum_sum_pair haj, quartic_apply_swap_cre, quartic_apply_swap_ann,
        quartic_apply_swap_cre, quartic_apply_swap_ann, quartic_apply_single hi ha hjS hji]
      · ring
      all_goals
        intro p q hc
        obtain ⟨hr, hs, hsr, hpq, hp, hq, hT⟩ := quartic_support (right_ne_zero_of_mul hc)
        have h1 := hT p
        have h2 := hT q
        have h3 := hT a
        have h4 := hT j
        have h5 := hT i
        simp only [mem_insert, mem_erase] at h1 h2 h3 h4 h5
        grind
    · intro r s hc
      obtain ⟨p, q, hpq⟩ := exists_of_sum_sum_ne_zero hc
      obtain ⟨hr, hs, hsr, hpq, hp, hq, hT⟩ := quartic_support (right_ne_zero_of_mul hpq)
      have h1 := hT i
      have h2 := hT r
      have h3 := hT s
      simp only [mem_insert, mem_erase] at h1 h2 h3 ⊢
      grind

theorem ham_apply_double {S : Finset (Fin M)} {i j a b : Fin M} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    ham h V (insert a (insert b ((S.erase i).erase j))) S = doubleSign S i j a b *
      (2⁻¹ * (V (a, b) (i, j) - V (a, b) (j, i) - V (b, a) (i, j) + V (b, a) (j, i))) := by
  rw [ham, Matrix.add_apply, oneBody_apply', twoBody_apply']
  have h0 : ∑ p, ∑ q, h p q * (cre p * ann q) (insert a (insert b ((S.erase i).erase j))) S
      = 0 := by
    by_contra hc
    obtain ⟨p, q, hpq⟩ := exists_of_sum_sum_ne_zero hc
    obtain ⟨hqS, hp, hT⟩ := hop_support (right_ne_zero_of_mul hpq)
    have h1 := hT i
    have h2 := hT j
    simp only [mem_insert, mem_erase] at h1 h2
    grind
  rw [h0, zero_add, sum_sum_pair hij, sum_sum_pair hab, sum_sum_pair hab,
    quartic_apply_swap_cre, quartic_apply_swap_ann, quartic_apply_swap_cre,
    quartic_apply_swap_ann, quartic_apply_double hi hj hij ha hb hab]
  · ring
  all_goals
    first
    | (intro p q hc
       obtain ⟨hr, hs, hsr, hpq, hp, hq, hT⟩ := quartic_support (right_ne_zero_of_mul hc)
       have h1 := hT p
       have h2 := hT q
       have h3 := hT a
       have h4 := hT b
       have h5 := hT i
       have h6 := hT j
       simp only [mem_insert, mem_erase] at h1 h2 h3 h4 h5 h6
       grind)
    | (intro r s hc
       obtain ⟨p, q, hpq⟩ := exists_of_sum_sum_ne_zero hc
       obtain ⟨hr, hs, hsr, hpq, hp, hq, hT⟩ := quartic_support (right_ne_zero_of_mul hpq)
       have h5 := hT i
       have h6 := hT j
       simp only [mem_insert, mem_erase] at h5 h6
       grind)

theorem ham_apply_eq_zero {S T : Finset (Fin M)} (h3 : 3 ≤ (S \ T).card) : ham h V T S = 0 := by
  rw [ham, Matrix.add_apply, oneBody_apply', twoBody_apply']
  have hA : ∑ p, ∑ q, h p q * (cre p * ann q) T S = 0 := by
    by_contra hc
    obtain ⟨p, q, hpq⟩ := exists_of_sum_sum_ne_zero hc
    obtain ⟨hqS, hp, hT⟩ := hop_support (right_ne_zero_of_mul hpq)
    have hsub : S \ T ⊆ {q} := by
      intro x hx
      rw [mem_sdiff] at hx
      simp only [mem_singleton]
      by_contra hc
      exact hx.2 ((hT x).2 (Or.inr ⟨hx.1, hc⟩))
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hB : ∀ r s, ∑ p, ∑ q, V (p, q) (r, s) * (cre p * cre q * ann s * ann r) T S = 0 := by
    intro r s
    by_contra hc
    obtain ⟨p, q, hpq⟩ := exists_of_sum_sum_ne_zero hc
    obtain ⟨-, -, -, -, -, -, hT⟩ := quartic_support (right_ne_zero_of_mul hpq)
    have hsub : S \ T ⊆ {r, s} := by
      intro x hx
      rw [mem_sdiff] at hx
      simp only [mem_insert, mem_singleton]
      by_contra hc
      push Not at hc
      exact hx.2 ((hT x).2 (Or.inr (Or.inr ⟨hx.1, hc.1, hc.2⟩)))
    have := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_singleton] at this
    omega
  rw [hA, zero_add]
  simp only [hB, Finset.sum_const_zero, mul_zero]


omit h V in
lemma quartic_card {p q r s : Fin M} {S T : Finset (Fin M)}
    (h : (cre p * cre q * ann s * ann r) T S ≠ 0) : T.card = S.card := by
  rw [quartic_apply] at h
  split_ifs at h with hc
  · obtain ⟨hr, hs, hq, hp, rfl⟩ := hc
    have h1 := card_erase_of_mem hr
    have h2 := card_erase_of_mem hs
    have h3 := card_pos.2 ⟨r, hr⟩
    have h4 := card_pos.2 ⟨s, hs⟩
    rw [card_insert_of_notMem hp, card_insert_of_notMem hq]
    omega
  · exact absurd rfl h

/-- **The Hamiltonian conserves the particle number.** -/
theorem ham_apply_eq_zero_of_card_ne {S T : Finset (Fin M)} (hST : T.card ≠ S.card) :
    ham h V T S = 0 := by
  rw [ham, Matrix.add_apply, oneBody_apply_eq_zero_of_card_ne h hST, zero_add, twoBody_apply']
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_)
  by_contra hc
  exact hST (quartic_card (right_ne_zero_of_mul hc))

/-! ### Matrix elements between determinants -/

/-- The determinant `Φ_S` occupying the spin orbitals in `S`. -/
noncomputable abbrev det (S : Finset (Fin M)) : Fock M := EuclideanSpace.single S 1

omit h V in
lemma inner_det_toFockCLM (A : FockOp M) (S T : Finset (Fin M)) :
    inner ℂ (det T) (toFockCLM A (det S)) = A T S := by
  change inner ℂ (det T) (WithLp.toLp 2 (A *ᵥ Pi.single S 1)) = _
  rw [det, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.toLp_apply,
    mulVec_single_apply]

/-- **Slater–Condon, diagonal**:
`⟨Φ_S, H Φ_S⟩ = Σ_{i∈S} h_ii + ½ Σ_{i,j∈S} (V_{ij,ij} - V_{ij,ji})` (direct minus exchange). -/
theorem slaterCondon_diag (S : Finset (Fin M)) :
    inner ℂ (det S) (toFockCLM (ham h V) (det S)) =
      ∑ i ∈ S, h i i + 2⁻¹ * ∑ i ∈ S, ∑ j ∈ S, (V (i, j) (i, j) - V (i, j) (j, i)) := by
  rw [inner_det_toFockCLM, ham_apply_diag]

/-- **Slater–Condon, single substitution** `i → a`: the matrix element is
`± (h_ai + ½ Σ_{j∈S} (V_{aj,ij} - V_{aj,ji} - V_{ja,ij} + V_{ja,ji}))`, with the CAR sign
`singleSign S i a = ⟨Φ_{S \ {i} ∪ {a}}, c_a† c_i Φ_S⟩`. -/
theorem slaterCondon_single {S : Finset (Fin M)} {i a : Fin M} (hi : i ∈ S) (ha : a ∉ S) :
    inner ℂ (det (insert a (S.erase i))) (toFockCLM (ham h V) (det S)) =
      singleSign S i a * (h a i + 2⁻¹ * ∑ j ∈ S,
        (V (a, j) (i, j) - V (a, j) (j, i) - V (j, a) (i, j) + V (j, a) (j, i))) := by
  rw [inner_det_toFockCLM, ham_apply_single h V hi ha]

/-- **Slater–Condon, double substitution** `i, j → a, b`: the matrix element is
`± ½ (V_{ab,ij} - V_{ab,ji} - V_{ba,ij} + V_{ba,ji})`, with the CAR sign
`doubleSign S i j a b = ⟨Φ_{S \ {i,j} ∪ {a,b}}, c_a† c_b† c_j c_i Φ_S⟩`. -/
theorem slaterCondon_double {S : Finset (Fin M)} {i j a b : Fin M} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    inner ℂ (det (insert a (insert b ((S.erase i).erase j)))) (toFockCLM (ham h V) (det S)) =
      doubleSign S i j a b *
        (2⁻¹ * (V (a, b) (i, j) - V (a, b) (j, i) - V (b, a) (i, j) + V (b, a) (j, i))) := by
  rw [inner_det_toFockCLM, ham_apply_double h V hi hj hij ha hb hab]

/-- **Slater–Condon, higher substitutions**: if `Φ_T` misses at least three orbitals of `S`, the
matrix element vanishes. -/
theorem slaterCondon_eq_zero {S T : Finset (Fin M)} (h3 : 3 ≤ (S \ T).card) :
    inner ℂ (det T) (toFockCLM (ham h V) (det S)) = 0 := by
  rw [inner_det_toFockCLM, ham_apply_eq_zero h V h3]

omit h V in
/-- The single-substitution sign is `±1`. -/
lemma singleSign_mul_self (S : Finset (Fin M)) (i a : Fin M) :
    singleSign S i a * singleSign S i a = 1 := by
  rw [singleSign]
  linear_combination (jwSign i (S.erase i) * jwSign i (S.erase i)) *
    jwSign_mul_self a (S.erase i) + jwSign_mul_self i (S.erase i)

end QM.ManyBody
