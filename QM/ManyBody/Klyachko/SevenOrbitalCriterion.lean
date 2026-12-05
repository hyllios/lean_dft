/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.SevenOrbitalFlags
import QM.ManyBody.Klyachko.SevenOrbitalTests
import QM.ManyBody.SeparatedConfigurations

/-!
# Klyachko's criterion for three fermions in seven orbitals

Ordered occupations with trace three satisfy Klyachko's four inequalities
`n₀+n₁+n₃+n₆ ≤ 2`, `n₀+n₁+n₄+n₅ ≤ 2`, `n₁+n₂+n₃+n₄ ≤ 2` and `n₀+n₂+n₃+n₅ ≤ 2` exactly
when they lie in a polytope with ten vertices. Each vertex is realized by a superposition of
separated determinants that carries a zero-sum integer orbital labelling. Such a state has a
permutation flag for every Schubert test. Five simplices cover the polytope, so convexity
extends the tests to all of it.

Every point of the polytope is realized by one superposition over the seven lines of a
Fano plane. Its weight on a line is half of the line's occupation sum minus one.

## Main results

* `pureFermionCriterion_three_seven` proves that the Schubert tests characterize the
  ordered one-body occupations of pure three-fermion states in seven orbitals.
* `exists_rdm1_of_klyachko_seven` realizes every point of the polytope by a Fano-plane state.
-/

namespace QM.ManyBody.Klyachko

/-- The ten vertices at filling $(3,7)$, in decreasing occupation order. -/
noncomputable def sevenOrbitalVertex : Fin 10 → Fin 7 → ℝ :=
  ![![1, 1, 1, 0, 0, 0, 0], ![1, 1/2, 1/2, 1/2, 1/2, 0, 0], ![1, 1/3, 1/3, 1/3, 1/3, 1/3, 1/3],
    ![3/4, 3/4, 1/2, 1/2, 1/4, 1/4, 0], ![5/7, 5/7, 3/7, 3/7, 3/7, 1/7, 1/7],
    ![2/3, 2/3, 1/3, 1/3, 1/3, 1/3, 1/3], ![3/5, 3/5, 3/5, 3/5, 1/5, 1/5, 1/5],
    ![1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 0], ![1/2, 1/2, 1/2, 1/2, 1/2, 1/4, 1/4],
    fun _ => 3/7]

private lemma tests_of_labelled_configs {m : ℕ} (C : Fin m → Finset (Fin 7))
    (size : ∀ k, (C k).card = 3) (sep : ∀ i j, i ≠ j → 2 ≤ ((C i) \ (C j)).card)
    (label : Fin 7 → ℤ) (inj : Function.Injective label) (zero : ∀ k, ∑ i ∈ C k, label i = 0)
    (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k) (total : ∑ k, p k = 1)
    (x : Fin 7 → ℝ) (ho : Antitone x)
    (occ : ∀ i, ∑ k, p k * (if i ∈ C k then 1 else 0) = x i) :
    SatisfiesKlyachko (by decide : 3 ≤ 7) x := by
  obtain ⟨ψ, hψ, hd, supp⟩ := exists_rdm1_of_separated_configs C size sep p hp total
  simp only [occ] at hd
  apply satisfiesKlyachko_of_exists_flag _ hψ hd ho
  intro _ _ o _ v w _ vw sw hv hw hc
  refine hasSchubertFlag_of_label_support (by decide) ψ label inj ?_ o v w vw sw hv hw hc
  intro s hn
  obtain ⟨k, hk⟩ : s.val ∈ Set.range C := Classical.byContradiction fun h => hn (supp _ h)
  simpa only [← hk] using zero k

private lemma antitone_vertex (k : Fin 10) : Antitone (sevenOrbitalVertex k) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases k <;> fin_cases i <;> norm_num [sevenOrbitalVertex]

/-- Every vertex passes every Schubert test. -/
lemma satisfiesKlyachko_sevenOrbitalVertex (k : Fin 10) :
    SatisfiesKlyachko (by decide : 3 ≤ 7) (sevenOrbitalVertex k) := by
  have ho := antitone_vertex k
  fin_cases k
  · let C : Fin 1 → Finset (Fin 7) := ![{0,1,2}]
    let label : Fin 7 → ℤ := ![1,2,-3,4,5,6,7]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j; decide) (fun _ => 1) (fun _ => zero_le_one)
      (by simp) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C]
  · let C : Fin 2 → Finset (Fin 7) := ![{0,1,2}, {0,3,4}]
    let label : Fin 7 → ℤ := ![0,1,-1,2,-2,5,6]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) (fun _ => 1/2) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, Fin.sum_univ_succ]
  · let C : Fin 3 → Finset (Fin 7) := ![{0,1,4}, {0,2,6}, {0,3,5}]
    let label : Fin 7 → ℤ := ![-2,9,6,-6,-7,8,-4]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) (fun _ => 1/3) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, Fin.sum_univ_succ]
  · let C : Fin 3 → Finset (Fin 7) := ![{0,1,2}, {0,3,4}, {1,3,5}]
    let label : Fin 7 → ℤ := ![7,-4,-3,0,-7,4,2]
    let p : Fin 3 → ℝ := ![1/2,1/4,1/4]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) p (by intro j; fin_cases j <;> norm_num [p])
      (by norm_num [p, Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, p, Fin.sum_univ_succ]
  · let C : Fin 4 → Finset (Fin 7) := ![{0,1,2}, {0,3,4}, {1,3,5}, {1,4,6}]
    let label : Fin 7 → ℤ := ![1,0,-1,2,-3,-2,3]
    let p : Fin 4 → ℝ := ![3/7,2/7,1/7,1/7]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) p (by intro j; fin_cases j <;> norm_num [p])
      (by norm_num [p, Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, p, Fin.sum_univ_succ]
  · let C : Fin 3 → Finset (Fin 7) := ![{0,1,6}, {0,2,5}, {1,3,4}]
    let label : Fin 7 → ℤ := ![4,5,-4,-7,2,0,-9]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) (fun _ => 1/3) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, Fin.sum_univ_succ]
  · let C : Fin 4 → Finset (Fin 7) := ![{0,1,2}, {0,3,4}, {1,3,5}, {2,3,6}]
    let label : Fin 7 → ℤ := ![3,-1,-2,0,-3,1,2]
    let p : Fin 4 → ℝ := ![2/5,1/5,1/5,1/5]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) p (by intro j; fin_cases j <;> norm_num [p])
      (by norm_num [p, Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, p, Fin.sum_univ_succ]
  · let C : Fin 2 → Finset (Fin 7) := ![{0,3,4}, {1,2,5}]
    let label : Fin 7 → ℤ := ![0,1,-8,3,-3,7,4]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) (fun _ => 1/2) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, Fin.sum_univ_succ]
  · let C : Fin 4 → Finset (Fin 7) := ![{0,1,3}, {0,2,6}, {1,2,4}, {3,4,5}]
    let label : Fin 7 → ℤ := ![-4,5,0,-1,-5,6,4]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) (fun _ => 1/4) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, Fin.sum_univ_succ]
  · let C : Fin 5 → Finset (Fin 7) := ![{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {2,4,6}]
    let label : Fin 7 → ℤ := ![0,-2,2,3,-3,-1,1]
    let p : Fin 5 → ℝ := ![1/7,1/7,1/7,2/7,2/7]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> decide) p (by intro j; fin_cases j <;> norm_num [p])
      (by norm_num [p, Fin.sum_univ_succ]) _ ho
    intro i; fin_cases i <;> norm_num [sevenOrbitalVertex, C, p, Fin.sum_univ_succ]

/-- The ordered, trace-three occupations satisfying Klyachko's four inequalities. -/
def KlyachkoSevenPolytope (n : Fin 7 → ℝ) : Prop :=
  Antitone n ∧ 0 ≤ n 6 ∧ n 0 ≤ 1 ∧ ∑ i, n i = 3 ∧
    n 0 + n 1 + n 3 + n 6 ≤ 2 ∧ n 0 + n 1 + n 4 + n 5 ≤ 2 ∧
    n 1 + n 2 + n 3 + n 4 ≤ 2 ∧ n 0 + n 2 + n 3 + n 5 ≤ 2

private lemma tests_of_simplex {n : Fin 7 → ℝ} (s : Fin 7 → Fin 10) (w : Fin 7 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) (he : ∀ i, ∑ j, w j * sevenOrbitalVertex (s j) i = n i) :
    SatisfiesKlyachko (by decide : 3 ≤ 7) n := by
  have e : ∑ j, w j • sevenOrbitalVertex (s j) = n := by
    funext i
    simpa [Finset.sum_apply] using he i
  exact e ▸ (convex_satisfiesKlyachko (by decide : 3 ≤ 7)).sum_mem (fun j _ => hw j) h1
    (fun j _ => satisfiesKlyachko_sevenOrbitalVertex (s j))

/-- The Klyachko polytope is the union of five simplices on its vertices, so every point
passes the Schubert tests. -/
theorem satisfiesKlyachko_of_polytope {n : Fin 7 → ℝ} (hn : KlyachkoSevenPolytope n) :
    SatisfiesKlyachko (by decide : 3 ≤ 7) n := by
  obtain ⟨ho, h6, h0, hs, I₁, I₂, I₃, I₄⟩ := hn
  have o₀ := ho (show (0 : Fin 7) ≤ 1 by decide)
  have o₁ := ho (show (1 : Fin 7) ≤ 2 by decide)
  have o₂ := ho (show (2 : Fin 7) ≤ 3 by decide)
  have o₃ := ho (show (3 : Fin 7) ≤ 4 by decide)
  have o₄ := ho (show (4 : Fin 7) ≤ 5 by decide)
  have o₅ := ho (show (5 : Fin 7) ≤ 6 by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hs
  norm_num at hs
  by_cases H₁ : 0 ≤ n 0 - n 1 - n 4 + n 5
  · by_cases H₂ : 0 ≤ n 0 + n 1 + n 3 + n 5 - 2
    · apply tests_of_simplex ![0, 1, 2, 5, 3, 6, 7]
        ![n 2 - n 3, 2 * n 4 - 2 * n 5, 3/2 * (n 0 - n 1 - n 4 + n 5),
          6 - 3 * (n 0 + n 2 + n 3 + n 5), 4 * (n 0 + n 1 + n 3 + n 5) - 8,
          5 - 5/2 * (n 0 + n 1 + n 4 + n 5), 2 * (n 2 + n 4 + n 5) - 2]
      · intro j; fin_cases j <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]; linarith
      · intro i; fin_cases i <;> simp [Fin.sum_univ_succ, sevenOrbitalVertex] <;> linarith
    · apply tests_of_simplex ![0, 1, 2, 5, 6, 7, 9]
        ![n 2 - n 3, 2 * n 4 - 2 * n 5, 3/2 * (n 0 - n 1 - n 4 + n 5), 3 * n 1 - 3 * n 2,
          5/2 * (n 3 - n 4), 2 * (n 0 + n 1 + n 2 + n 3 + n 4) + 4 * n 5 - 6,
          7 - 7/2 * (n 0 + n 1 + n 3 + n 5)]
      · intro j; fin_cases j <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]; linarith
      · intro i; fin_cases i <;> simp [Fin.sum_univ_succ, sevenOrbitalVertex] <;> linarith
  · by_cases H₃ : 0 ≤ n 0 - n 2 - n 4 + n 5
    · by_cases H₄ : 0 ≤ n 0 + n 1 + n 3 + n 5 - 2
      · apply tests_of_simplex ![0, 1, 4, 5, 3, 6, 7]
          ![n 2 - n 3, 2 * n 0 - 2 * n 1, 7/2 * (n 1 + n 4 - n 0 - n 5),
            6 - 3 * (n 1 + n 2 + n 3 + n 4), 4 * (n 0 + n 1 + n 3 + n 5) - 8,
            5 - 5/2 * (n 0 + n 1 + n 4 + n 5), 2 * (n 2 + n 4 + n 5) - 2]
        · intro j; fin_cases j <;> simp <;> linarith
        · simp [Fin.sum_univ_succ]; linarith
        · intro i; fin_cases i <;> simp [Fin.sum_univ_succ, sevenOrbitalVertex] <;> linarith
      · apply tests_of_simplex ![0, 1, 4, 5, 6, 7, 9]
          ![n 2 - n 3, 2 * n 0 - 2 * n 1, 7/2 * (n 1 + n 4 - n 0 - n 5),
            3 * (n 0 - n 2 - n 4 + n 5), 5/2 * (n 3 - n 4),
            2 * (n 0 + n 1 + n 2 + n 3 + n 4) + 4 * n 5 - 6, 7 - 7/2 * (n 0 + n 1 + n 3 + n 5)]
        · intro j; fin_cases j <;> simp <;> linarith
        · simp [Fin.sum_univ_succ]; linarith
        · intro i; fin_cases i <;> simp [Fin.sum_univ_succ, sevenOrbitalVertex] <;> linarith
    · apply tests_of_simplex ![0, 1, 4, 6, 7, 8, 9]
        ![n 2 - n 3, 2 * n 0 - 2 * n 1, 7/2 * (n 1 - n 2), 5/2 * (n 3 - n 4),
          2 * (n 0 + n 1 + n 2 + n 3 + n 4) + 4 * n 5 - 6, 4 * (n 2 + n 4 - n 0 - n 5),
          7 - 7/2 * (n 1 + n 2 + n 3 + n 4)]
      · intro j; fin_cases j <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]; linarith
      · intro i; fin_cases i <;> simp [Fin.sum_univ_succ, sevenOrbitalVertex] <;> linarith

/-- The seven lines of a Fano plane on the seven orbitals. -/
def fanoLine : Fin 7 → Finset (Fin 7) :=
  ![{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}]

/-- Every point of the Klyachko polytope is the spectrum of a superposition of the seven
Fano-line determinants. The weight of a line is half its occupation sum minus one. -/
theorem exists_rdm1_of_klyachko_seven {n : Fin 7 → ℝ} (hn : KlyachkoSevenPolytope n) :
    ∃ Ψ : Fock 7, IsNState 3 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ)) := by
  obtain ⟨ho, h6, h0, hs, I₁, I₂, I₃, I₄⟩ := hn
  have o₀ := ho (show (0 : Fin 7) ≤ 1 by decide)
  have o₁ := ho (show (1 : Fin 7) ≤ 2 by decide)
  have o₂ := ho (show (2 : Fin 7) ≤ 3 by decide)
  have o₃ := ho (show (3 : Fin 7) ≤ 4 by decide)
  have o₄ := ho (show (4 : Fin 7) ≤ 5 by decide)
  have o₅ := ho (show (5 : Fin 7) ≤ 6 by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hs
  norm_num at hs
  let p (k : Fin 7) : ℝ := ((∑ i ∈ fanoLine k, n i) - 1) / 2
  have hp (k) : 0 ≤ p k := by
    fin_cases k <;> simp [p, fanoLine] <;> linarith
  have total : ∑ k, p k = 1 := by
    simp [p, fanoLine, Fin.sum_univ_succ]; linarith
  obtain ⟨ψ, hψ, hd, _⟩ := exists_rdm1_of_separated_configs (N := 3) fanoLine (by decide) (by decide)
    p hp total
  refine ⟨ψ, hψ, hd.trans ?_⟩
  congr 1
  funext i
  congr 1
  fin_cases i <;> simp [p, fanoLine, Fin.sum_univ_succ] <;> linarith

/-- In seven orbitals the ordered trace-three spectra passing the general Schubert tests
are exactly those realized by normalized pure three-fermion states. -/
theorem pureFermionCriterion_three_seven (n : Fin 7 → ℝ) (hn : Antitone n)
    (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = 3) :
    (∃ Ψ : Fock 7, IsNState 3 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) ↔
      SatisfiesKlyachko (by decide : 3 ≤ 7) n := by
  constructor
  · rintro ⟨ψ, hψ, hd⟩
    obtain ⟨I₁, I₂, I₃, I₄⟩ := SevenOrbital.klyachko_seven_inequalities hψ hd hn
    exact satisfiesKlyachko_of_polytope ⟨hn, (hb 6).1, (hb 0).2, hs, I₁, I₂, I₃, I₄⟩
  · intro test
    obtain ⟨I₁, I₂, I₃, I₄⟩ := klyachko_seven_of_satisfiesKlyachko test
    exact exists_rdm1_of_klyachko_seven ⟨hn, (hb 6).1, (hb 0).2, hs, I₁, I₂, I₃, I₄⟩

end QM.ManyBody.Klyachko
