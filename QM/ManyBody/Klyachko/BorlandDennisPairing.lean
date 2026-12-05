/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.LinearAlgebra.Matrix.AlternatingFive
import QM.ManyBody.NaturalOrbitals

/-!
# Complementary pairs of Borland–Dennis occupations

Fix a natural orbital and split a three-fermion state according to whether it is occupied.
Contraction and complementary configurations encode the two parts by alternating matrices
on the other five modes. The vanishing off-diagonal density entries are the mixed Pfaffians.
A common kernel vector then carries the complementary occupation.

## Main results

* `borlandDennis_paired_support` gives single occupancy of every pair for simple spectra.
* `borlandDennis_pair_equalities` pairs the six sorted natural occupations, with multiplicity.
-/

namespace QM.ManyBody.Klyachko

open Matrix Matrix.AlternatingFive

-- Two-orbital outputs of a one-particle annihilator on the three-particle sector.
private def pairConfig : Fin 15 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
    {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]

-- Contract the state with orbital zero.
private noncomputable def occupiedCoeffs (Ψ : Fock 6) : Fin 10 → ℂ :=
  ![Ψ {0, 1, 2}, Ψ {0, 1, 3}, Ψ {0, 1, 4}, Ψ {0, 1, 5}, Ψ {0, 2, 3},
    Ψ {0, 2, 4}, Ψ {0, 2, 5}, Ψ {0, 3, 4}, Ψ {0, 3, 5}, Ψ {0, 4, 5}]

-- Dualize the part with orbital zero empty, conjugating the complementary triples.
private noncomputable def holeCoeffs (Ψ : Fock 6) : Fin 10 → ℂ :=
  ![star (Ψ {3, 4, 5}), -star (Ψ {2, 4, 5}), star (Ψ {2, 3, 5}), -star (Ψ {2, 3, 4}),
    star (Ψ {1, 4, 5}), -star (Ψ {1, 3, 5}), star (Ψ {1, 3, 4}), star (Ψ {1, 2, 5}),
    -star (Ψ {1, 2, 4}), star (Ψ {1, 2, 3})]

private lemma rdm1_three_entry {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) (i j : Fin 6) :
    rdm1 Ψ i j = ∑ t, star (annOp i Ψ (pairConfig t)) * annOp j Ψ (pairConfig t) := by
  change inner ℂ Ψ (creOp i (annOp j Ψ)) = _
  rw [inner_creOp, PiLp.inner_apply]
  have hi : Function.Injective pairConfig := by decide
  rw [← Finset.sum_image (f := fun s => star (annOp i Ψ s) * annOp j Ψ s) (g := pairConfig)
    (fun _ _ _ _ h => hi h)]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image pairConfig)) ?_).symm.trans ?_
  · intro s _ hs
    have hc : s.card ≠ 2 := by
      intro hc
      exact hs ((by decide : ∀ t : Finset (Fin 6), t.card = 2 →
        t ∈ Finset.univ.image pairConfig) s hc)
    have hzero : annOp j Ψ s = 0 := annOp_apply_eq_zero
      (fun t ht => isNState_apply_eq_zero hΨ ht) j (by omega)
    simp [hzero]
  · apply Finset.sum_congr rfl
    intro s _
    exact mul_comm _ _

private lemma ann_entry (Ψ : Fock 6) (i : Fin 6) (s : Finset (Fin 6)) :
    annOp i Ψ s = if i ∉ s then jwSign i s * Ψ (insert i s) else 0 :=
  ann_mulVec i _ s

private noncomputable def mass (v : Fin 10 → ℂ) := ∑ k, star (v k) * v k

private lemma first_occupation {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    rdm1 Ψ 0 0 = mass (occupiedCoeffs Ψ) := by
  rw [rdm1_three_entry hΨ]
  simp [mass, Fin.sum_univ_succ, pairConfig, ann_entry, occupiedCoeffs, jwSign, below]

-- Use ordered triples when comparing coefficients obtained by different contractions.
private def tripleAmplitude (Ψ : Fock 6) (i j k : Fin 6) := Ψ ({i, j, k} : Finset _)

private lemma amplitude_in_order (Ψ : Fock 6) (i j k : Fin 6) :
    Ψ.ofLp {i, j, k} = tripleAmplitude Ψ (min i (min j k)) (max (min i j) (min (max i j) k))
      (max i (max j k)) := by
  apply congrArg Ψ.ofLp
  exact (by decide : ∀ r s t : Fin 6, ({r, s, t} : Finset _) =
    {min r (min s t), max (min r s) (min (max r s) t), max r (max s t)}) i j k

private lemma mixed_pfaffian {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) (i : Fin 5) :
    let a := occupiedCoeffs Ψ
    let b := holeCoeffs Ψ
    pfaffianVector (a + b) i - pfaffianVector a i - pfaffianVector b i =
      star (rdm1 Ψ 0 i.succ) := by
  rw [rdm1_three_entry hΨ]
  fin_cases i <;>
    simp (config := { decide := true }) [pfaffianVector, Fin.sum_univ_succ, pairConfig, ann_entry,
      occupiedCoeffs, holeCoeffs,
      jwSign, below, Finset.filter_insert, Finset.filter_singleton,
      amplitude_in_order] <;> ring1!

set_option maxHeartbeats 3000000 in -- Expand fifteen configurations in each of 25 entries.
private lemma density_tail {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) (i j : Fin 5) :
    let a := ofCoeffs (occupiedCoeffs Ψ)
    let b := ofCoeffs (holeCoeffs Ψ)
    rdm1 Ψ i.succ j.succ = (mass (holeCoeffs Ψ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) +
      aᴴ * a - bᴴ * b) i j := by
  rw [rdm1_three_entry hΨ]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [mass, ofCoeffs, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, pairConfig, ann_entry,
      occupiedCoeffs, holeCoeffs, jwSign, below, Finset.filter_insert, Finset.filter_singleton,
      amplitude_in_order]
    <;> ring1!

private lemma trace_gram_ofCoeffs (a : Fin 10 → ℂ) :
    ((ofCoeffs a)ᴴ * ofCoeffs a).trace = 2 * mass a := by
  simp [trace, Matrix.mul_apply, ofCoeffs, mass, Fin.sum_univ_succ]
  ring

private lemma first_partner_kernel {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    ∃ x : Fin 5 → ℂ, x ≠ 0 ∧ ofCoeffs (occupiedCoeffs Ψ) *ᵥ x = 0 ∧
      ofCoeffs (holeCoeffs Ψ) *ᵥ x = 0 ∧
      ∀ j, x j ≠ 0 → n 0 + n j.succ = 1 := by
  let a := occupiedCoeffs Ψ
  let b := holeCoeffs Ψ
  have hc : pfaffianVector (a + b) = pfaffianVector a + pfaffianVector b := by
    funext j
    have h := mixed_pfaffian hΨ j
    rw [hd, diagonal_apply_ne _ (Fin.succ_ne_zero j).symm, star_zero] at h
    change pfaffianVector (a + b) j - pfaffianVector a j - pfaffianVector b j = 0 at h
    change pfaffianVector (a + b) j = pfaffianVector a j + pfaffianVector b j
    linear_combination h
  have h0 : ↑(n 0) = mass a := by simpa [hd, a] using first_occupation hΨ
  have ht : diagonal (fun j : Fin 5 => (n j.succ : ℂ)) =
      mass b • 1 + (ofCoeffs a)ᴴ * ofCoeffs a - (ofCoeffs b)ᴴ * ofCoeffs b := by
    ext i j
    have h := density_tail hΨ i j
    rw [hd] at h
    simpa [diagonal_apply, a, b] using h
  have htr := trace_rdm1 hΨ
  rw [hd, trace_diagonal, Fin.sum_univ_succ] at htr
  have h := congrArg Matrix.trace ht
  rw [trace_diagonal, trace_sub, trace_add, trace_smul, trace_one, trace_gram_ofCoeffs,
    trace_gram_ofCoeffs] at h
  simp only [Fintype.card_fin, smul_eq_mul] at h
  have hmass : mass b = 1 - (n 0 : ℂ) := by linear_combination (htr - h + 2 * h0) / 3
  obtain ⟨x, hx, hax, hbx⟩ := exists_common_kernel a b hc
  have hmul := congrArg (· *ᵥ x) ht
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hax, hbx,
    mulVec_zero, add_zero, sub_zero] at hmul
  refine ⟨x, hx, hax, hbx, fun j hj => ?_⟩
  have hj' := congrFun hmul j
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj'
  have he := mul_right_cancel₀ hj hj'
  have hsum : (n 0 : ℂ) + n j.succ = 1 := by rw [he, hmass]; ring
  exact_mod_cast hsum

private lemma first_occupation_partner {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    ∃ j : Fin 5, n 0 + n j.succ = 1 := by
  obtain ⟨x, hx, _, _, h⟩ := first_partner_kernel hΨ hd
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hx
  exact ⟨j, h j hj⟩

-- In a simple spectrum the common kernel vector is supported on the unique partner.
-- The two zero columns exclude determinants with both or neither of these orbitals.
private lemma first_last_number {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ))
    (hinj : Function.Injective n) (hp : n 0 + n 5 = 1) :
    (num 0 + num 5) *ᵥ Ψ.ofLp = Ψ.ofLp := by
  obtain ⟨x, hx, ha, hb, hs⟩ := first_partner_kernel hΨ hd
  have hoff (j : Fin 5) (hj : j ≠ 4) : x j = 0 := by
    by_contra hn
    have he := hs j hn
    have : j.succ = 5 := hinj (by linarith)
    exact hj (Fin.succ_injective _ this)
  have h4 : x 4 ≠ 0 := by
    intro hz
    exact hx (funext fun j => by by_cases h : j = 4 <;> simp [h, hz, hoff])
  have col {a : Fin 10 → ℂ} (h : ofCoeffs a *ᵥ x = 0) (i : Fin 5) :
      ofCoeffs a i 4 = 0 := by
    have he := congrFun h i
    rw [mulVec, dotProduct, Finset.sum_eq_single 4] at he
    · exact (mul_eq_zero.mp he).resolve_right h4
    · intro j _ hj
      rw [hoff j hj, mul_zero]
    · simp
  have zeros (a : Fin 10 → ℂ) (h : ofCoeffs a *ᵥ x = 0) :
      a 3 = 0 ∧ a 6 = 0 ∧ a 8 = 0 ∧ a 9 = 0 :=
    ⟨col h 0, col h 1, col h 2, col h 3⟩
  have ha' := zeros _ ha
  have hb' := zeros _ hb
  simp [occupiedCoeffs] at ha'
  simp [holeCoeffs] at hb'
  funext s
  rw [add_mulVec, Pi.add_apply, num_mulVec, num_mulVec]
  by_cases hc : s.card = 3
  · have cases' : ∀ t : Finset (Fin 6), t.card = 3 → (0 ∈ t ↔ 5 ∈ t) →
        t = {0, 1, 5} ∨ t = {0, 2, 5} ∨ t = {0, 3, 5} ∨ t = {0, 4, 5} ∨
        t = {1, 2, 3} ∨ t = {1, 2, 4} ∨ t = {1, 3, 4} ∨ t = {2, 3, 4} := by decide
    by_cases h : 0 ∈ s ↔ 5 ∈ s
    · rcases cases' s hc h with h | h | h | h | h | h | h | h <;> subst s <;>
        simp_all
    · by_cases hi : 0 ∈ s <;> by_cases hj : 5 ∈ s <;> simp_all
  · simp [isNState_apply_eq_zero hΨ hc]

private lemma permute_diagonal_density {Ψ : Fock 6} {n : Fin 6 → ℝ}
    (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (p : Equiv.Perm (Fin 6)) :
    let u := (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix p id
    u ∈ unitaryGroup _ ℂ ∧ rdm1 (modeRotOp u Ψ) = diagonal fun j => (n (p j) : ℂ) := by
  let u := (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix p id
  have hu : u ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change ((1 : Matrix (Fin 6) (Fin 6) ℂ) * star 1).submatrix p p = 1
    simp
  have hd' : rdm1 (modeRotOp u Ψ) = diagonal fun j => (n (p j) : ℂ) := by
    rw [rdm1_modeRotOp hu]
    change ((1 : Matrix (Fin 6) (Fin 6) ℂ).map star * rdm1 Ψ *
      (1 : Matrix _ _ ℂ)ᵀ).submatrix p p = _
    simp [hd, Function.comp_def]
  exact ⟨hu, hd'⟩

private lemma occupation_partner {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (i : Fin 6) :
    ∃ j ≠ i, n i + n j = 1 := by
  let p := Equiv.swap (0 : Fin 6) i
  obtain ⟨hu, hd'⟩ := permute_diagonal_density hd p
  obtain ⟨j, hj⟩ := first_occupation_partner (hΨ.modeRotOp hu) hd'
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  exact ⟨p j.succ, hp ▸ fun he => j.succ_ne_zero (p.injective he), hp ▸ hj⟩

-- Closure under complementation controls the extrema. The trace rules out a second
-- copy of one extreme without a matching copy at the opposite end.
private lemma occupation_outer_and_middle_le (n : Fin 6 → ℝ) (hn : Antitone n)
    (hs : ∑ i, n i = 3) (hp : ∀ i, ∃ j : Fin 6, n i + n j = 1) :
    n 0 + n 5 = 1 ∧ n 1 + n 4 ≤ 1 := by
  obtain ⟨j, hj⟩ := hp 0
  obtain ⟨k, hk⟩ := hp 5
  have he : n 0 + n 5 = 1 := by
    have hlo : n k ≤ n 0 := hn (Fin.zero_le k)
    have hhi : n 5 ≤ n j := hn (show j ≤ 5 by omega)
    linarith
  refine ⟨he, ?_⟩
  by_contra! h
  have h01 := hn (by decide : (0 : Fin 6) ≤ 1)
  have h12 := hn (by decide : (1 : Fin 6) ≤ 2)
  have h23 := hn (by decide : (2 : Fin 6) ≤ 3)
  have h34 := hn (by decide : (3 : Fin 6) ≤ 4)
  have h45 := hn (by decide : (4 : Fin 6) ≤ 5)
  simp [Fin.sum_univ_succ] at hs
  obtain ⟨p, hp1⟩ := hp 1
  have ht : n 1 = n 0 := by
    by_cases h5 : p = 5
    · subst p; linarith
    · have h4 : p ≤ 4 := by omega
      linarith [hn h4]
  have h2 : n 2 < n 0 := by linarith
  have h5 : n 5 < n 4 := by linarith
  obtain ⟨q, hq⟩ := hp 2
  obtain ⟨r, hr⟩ := hp 4
  have hlo : q ≤ 4 := by
    by_contra! hq'
    have : q = 5 := by omega
    subst q; linarith
  have hhi : 2 ≤ r := by
    by_contra! hr'
    have : r ≤ 1 := by omega
    linarith [hn this]
  have hin : n 2 + n 4 = 1 := by linarith [hn hlo, hn hhi]
  linarith

private lemma paired_of_closed_occupations (n : Fin 6 → ℝ) (hn : Antitone n)
    (hs : ∑ i, n i = 3) (hp : ∀ i, ∃ j : Fin 6, n i + n j = 1) :
    n 0 + n 5 = 1 ∧ n 1 + n 4 = 1 ∧ n 2 + n 3 = 1 := by
  obtain ⟨h0, h1⟩ := occupation_outer_and_middle_le n hn hs hp
  let v (i : Fin 6) := 1 - n i.rev
  have hv : Antitone v := fun i j hij => sub_le_sub_left (hn (Fin.rev_le_rev.mpr hij)) 1
  have hsum : ∑ i, v i = 3 := by
    simp [Fin.sum_univ_succ, v] at hs ⊢
    linarith
  have hpartner (i) : ∃ j, v i + v j = 1 := by
    obtain ⟨k, hk⟩ := hp i.rev
    refine ⟨k.rev, ?_⟩
    simp only [v, Fin.rev_rev]
    linarith
  have h := (occupation_outer_and_middle_le v hv hsum hpartner).2
  change (1 - n 4) + (1 - n 1) ≤ 1 at h
  simp [Fin.sum_univ_succ] at hs
  exact ⟨h0, by linarith, by linarith⟩

/-- In a basis with decreasing diagonal occupations, the three complementary pairs
each sum to one. -/
lemma borlandDennis_pair_equalities_of_diagonal {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 0 + n 5 = 1 ∧ n 1 + n 4 = 1 ∧ n 2 + n 3 = 1 := by
  have ht := trace_rdm1 hΨ
  rw [hd, trace_diagonal] at ht
  exact paired_of_closed_occupations n hn (by exact_mod_cast ht)
    (fun i => (occupation_partner hΨ hd i).imp fun _ h => h.2)

/-- For a normalized pure three-fermion state on six modes, sorting the natural occupations
with multiplicity pairs the largest with the smallest, the second with the fifth, and the
third with the fourth. Each pair sums to one. -/
theorem borlandDennis_pair_equalities {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    let n := (rdm1_isHermitian Ψ).eigenvalues₀
    n 0 + n 5 = 1 ∧ n 1 + n 4 = 1 ∧ n 2 + n 3 = 1 := by
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  exact borlandDennis_pair_equalities_of_diagonal (hΨ.modeRotOp hu) hd
    (fun _ _ hij => (rdm1_isHermitian Ψ).eigenvalues₀_antitone hij)

/-- For distinct occupations in decreasing order, each determinant with nonzero amplitude
contains exactly one orbital from each complementary pair. -/
theorem borlandDennis_paired_support {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : StrictAnti n)
    {s : Finset (Fin 6)} (hs : Ψ s ≠ 0) :
    (0 ∈ s ↔ 5 ∉ s) ∧ (1 ∈ s ↔ 4 ∉ s) ∧ (2 ∈ s ↔ 3 ∉ s) := by
  obtain ⟨h0, h1, h2⟩ := borlandDennis_pair_equalities_of_diagonal hΨ hd hn.antitone
  have pair (p : Equiv.Perm (Fin 6)) (hp : n (p 0) + n (p 5) = 1) :
      p 0 ∈ s ↔ p 5 ∉ s := by
    let u := (1 : Matrix (Fin 6) (Fin 6) ℂ).submatrix p id
    obtain ⟨hu, hd'⟩ := permute_diagonal_density hd p
    have he := first_last_number (hΨ.modeRotOp hu) hd' (hn.injective.comp p.injective) hp
    change (num 0 + num 5) *ᵥ (modeRot u *ᵥ Ψ.ofLp) = modeRot u *ᵥ Ψ.ofLp at he
    have transport (k : Fin 6) : num k * modeRot u = modeRot u * num (p k) := by
      have hc : u.col (p k) = Pi.single k 1 := by
        funext j
        change (1 : Matrix (Fin 6) (Fin 6) ℂ) (p j) (p k) = _
        rw [Matrix.one_apply, Pi.single_apply]
        simp [eq_comm]
      have hcre := creV_mul_modeRot hu (p k)
      have hann := annV_mul_modeRot hu (p k)
      rw [hc] at hcre hann
      have hsingle : creV (Pi.single k 1) = cre k := by simp [creV, Pi.single_apply, ite_smul]
      rw [hsingle] at hcre
      rw [annV, hsingle, ← ann] at hann
      rw [num, num, mul_assoc, hann, ← mul_assoc, hcre, mul_assoc]
    rw [mulVec_mulVec, add_mul, transport, transport, ← mul_add, ← mulVec_mulVec] at he
    have hh := congrArg (fun v => (modeRot u)ᴴ *ᵥ v) he
    have inv (v : Finset (Fin 6) → ℂ) : (modeRot u)ᴴ *ᵥ (modeRot u *ᵥ v) = v := by
      rw [mulVec_mulVec, modeRot_conjTranspose_mul hu, one_mulVec]
    simp only [inv] at hh
    have h := congrFun hh s
    rw [add_mulVec, Pi.add_apply, num_mulVec, num_mulVec] at h
    by_cases hi : p 0 ∈ s <;> by_cases hj : p 5 ∈ s <;> simp_all
  exact ⟨pair (Equiv.refl _) h0,
    pair ((Equiv.swap 0 1).trans (Equiv.swap 5 4)) (by simpa [Equiv.swap_apply_def] using h1),
    pair ((Equiv.swap 0 2).trans (Equiv.swap 5 3)) (by simpa [Equiv.swap_apply_def] using h2)⟩

end QM.ManyBody.Klyachko
