/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.BorlandDennis
import QM.ManyBody.Klyachko.SixOrbitalTests
import QM.ManyBody.Klyachko.ThreeParticleVertex

/-!
# Klyachko's criterion for three fermions in six orbitals

## Main results

* `pureFermionCriterion_three_six` proves that the Schubert tests characterize the
  ordered one-body occupations of pure three-fermion states in six orbitals.
* `sixOrbital_extremePoints` identifies the four vertices of the Schubert polytope.
-/

namespace QM.ManyBody.Klyachko

/-- The four vertices at filling $(3,6)$, in decreasing occupation order. -/
def sixOrbitalVertex (R : Type*) [DivisionRing R] : Fin 4 → Fin 6 → R :=
  ![![1,1,1,0,0,0], ![1,1/2,1/2,1/2,1/2,0],
    ![3/4,3/4,1/2,1/2,1/4,1/4], fun _ => 1/2]

private noncomputable abbrev spectra := sixOrbitalVertex ℝ

private lemma tests_of_labelled_configs {m : ℕ} (C : Fin m → Finset (Fin 6))
    (size : ∀ k, (C k).card = 3) (sep : ∀ i j, i ≠ j → 2 ≤ ((C i) \ (C j)).card)
    (label : Fin 6 → ℤ) (inj : Function.Injective label) (zero : ∀ k, ∑ i ∈ C k, label i = 0)
    (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k) (total : ∑ k, p k = 1)
    (x : Fin 6 → ℝ) (ho : Antitone x)
    (occ : ∀ i, ∑ k, p k * (if i ∈ C k then 1 else 0) = x i) :
    SatisfiesKlyachko (by decide : 3 ≤ 6) x := by
  obtain ⟨ψ, hψ, hd, supp⟩ := exists_rdm1_of_separated_configs C size sep p hp total
  simp only [occ] at hd
  apply satisfiesKlyachko_of_exists_flag _ hψ hd ho
  intro _ _ o _ v w _ vw sw hv hw hc
  refine hasSchubertFlag_of_label_support (by decide) ψ label inj ?_ o v w vw sw hv hw hc
  intro s hn
  obtain ⟨k, hk⟩ : s.val ∈ Set.range C := Classical.byContradiction fun h => hn (supp _ h)
  simpa only [← hk] using zero k

private lemma spectra_tests (k : Fin 4) : SatisfiesKlyachko (by decide : 3 ≤ 6) (spectra k) := by
  fin_cases k
  · have eq : spectra 0 = (fun i => if i.val < 3 then 1 else 0) := by
      funext i; fin_cases i <;> norm_num [spectra, sixOrbitalVertex]
    exact eq ▸ satisfiesKlyachko_slater _
  · have h := (threeParticle_half_vertex (by decide : 5 ≤ 6)).1.2.2.2
    have eq : spectra 1 = (fun i => if i.val = 0 then 1 else if i.val < 5 then 1/2 else 0) := by
      funext i; fin_cases i <;> norm_num [spectra, sixOrbitalVertex]
    exact eq ▸ h
  · let C : Fin 3 → Finset (Fin 6) := ![{0,1,2}, {0,3,4}, {1,3,5}]
    let label : Fin 6 → ℤ := ![1,2,-3,4,-5,-6]
    let p : Fin 3 → ℝ := ![1/2,1/4,1/4]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> norm_num [C, label]) p
      (by intro j; fin_cases j <;> norm_num [p]) (by norm_num [p, Fin.sum_univ_succ])
    · apply Fin.antitone_iff_succ_le.mpr
      intro i; fin_cases i <;> norm_num [spectra, sixOrbitalVertex]
    · intro i; fin_cases i <;> norm_num [spectra, sixOrbitalVertex, C, p, Fin.sum_univ_succ]
  · let C : Fin 2 → Finset (Fin 6) := ![{0,1,2}, {3,4,5}]
    let label : Fin 6 → ℤ := ![1,2,-3,4,5,-9]
    apply tests_of_labelled_configs C (by decide) (by decide) label (by decide)
      (by intro j; fin_cases j <;> norm_num [C, label]) (fun _ => 1/2)
      (by intro j; norm_num) (by norm_num [Fin.sum_univ_succ]) (fun _ => 1/2) antitone_const
    intro i; fin_cases i <;> norm_num [spectra, sixOrbitalVertex, C, Fin.sum_univ_succ]

private noncomputable def coordinates (n : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![1-2*n 3, 2*(n 4-n 5), 4*(n 3-n 4), 2*(n 4+n 5-n 3)]

private lemma decomposition {n : Fin 6 → ℝ} (hn : Antitone n)
    (h16 : n 0 + n 5 = 1) (h25 : n 1 + n 4 = 1) (h34 : n 2 + n 3 = 1)
    (hBD : n 3 ≤ n 4 + n 5) : (∀ j, 0 ≤ coordinates n j) ∧ (∑ j, coordinates n j = 1) ∧
      ∑ j, coordinates n j • spectra j = n := by
  let w := coordinates n
  have wpos (j) : 0 ≤ w j := by
    have h23 := hn (by decide : (2 : Fin 6) ≤ 3)
    have h45 := hn (by decide : (4 : Fin 6) ≤ 5)
    have h34' := hn (by decide : (3 : Fin 6) ≤ 4)
    fin_cases j <;> simp [w, coordinates] <;> linarith
  have total : ∑ j, w j = 1 := by simp [w, coordinates, Fin.sum_univ_succ]; ring
  have eq : (∑ j, w j • spectra j) = n := by
    funext i
    fin_cases i <;>
      norm_num [Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, spectra, sixOrbitalVertex,
        w, coordinates] <;> linarith
  exact ⟨wpos, total, eq⟩

private lemma tests_of_borlandDennis {n : Fin 6 → ℝ} (hn : Antitone n)
    (h16 : n 0 + n 5 = 1) (h25 : n 1 + n 4 = 1) (h34 : n 2 + n 3 = 1)
    (hBD : n 3 ≤ n 4 + n 5) : SatisfiesKlyachko (by decide : 3 ≤ 6) n := by
  obtain ⟨wpos, total, eq⟩ := decomposition hn h16 h25 h34 hBD
  exact eq ▸ (convex_satisfiesKlyachko (by decide : 3 ≤ 6)).sum_mem
    (fun j _ => wpos j) total (fun j _ => spectra_tests j)

/-- In six orbitals the ordered trace-three spectra passing the general Schubert
tests are exactly those realized by normalized pure three-fermion states. -/
theorem pureFermionCriterion_three_six (n : Fin 6 → ℝ) (hn : Antitone n)
    (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = 3) :
    (∃ Ψ : Fock 6, IsNState 3 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) ↔
      SatisfiesKlyachko (by decide : 3 ≤ 6) n := by
  constructor
  · rintro ⟨ψ, hψ, hd⟩
    obtain ⟨h16, h25, h34⟩ := borlandDennis_pair_equalities_of_diagonal hψ hd hn
    exact tests_of_borlandDennis hn h16 h25 h34 (borlandDennis_inequality_of_diagonal hψ hd hn)
  · intro test
    obtain ⟨⟨h16, h25, h34⟩, hBD⟩ := borlandDennis_of_satisfiesKlyachko hs test
    obtain ⟨ψ, hψ, hd, _⟩ := exists_rdm1_of_borlandDennis n hn (hb 5).1 (hb 0).2 h16 h25 h34 hBD
    exact ⟨ψ, hψ, hd⟩

private lemma vertex_mem (j : Fin 4) : spectra j ∈ occupationPolytope (by decide : 3 ≤ 6) := by
  refine ⟨Fin.antitone_iff_succ_le.mpr ?_, ?_, ?_, spectra_tests j⟩
  · intro i; fin_cases j <;> fin_cases i <;> norm_num [spectra, sixOrbitalVertex]
  · intro i; fin_cases j <;> fin_cases i <;> norm_num [spectra, sixOrbitalVertex, Set.Icc]
  · fin_cases j <;> norm_num [spectra, sixOrbitalVertex, Fin.sum_univ_succ]

private lemma coordinates_spec {n : Fin 6 → ℝ} (hn : n ∈ occupationPolytope (by decide : 3 ≤ 6)) :
    (∀ j, 0 ≤ coordinates n j) ∧ (∑ j, coordinates n j = 1) ∧
      ∑ j, coordinates n j • spectra j = n := by
  obtain ⟨⟨h16, h25, h34⟩, hBD⟩ := borlandDennis_of_satisfiesKlyachko hn.2.2.1 hn.2.2.2
  exact decomposition hn.1 h16 h25 h34 hBD

/-- The vertices of the full Schubert occupation polytope at filling $(3,6)$. -/
theorem sixOrbital_extremePoints :
    (occupationPolytope (by decide : 3 ≤ 6)).extremePoints ℝ = Set.range (sixOrbitalVertex ℝ) := by
  have hull : occupationPolytope (by decide : 3 ≤ 6) = convexHull ℝ (Set.range spectra) := by
    apply Set.Subset.antisymm
    · intro n hn
      obtain ⟨hp, ht, he⟩ := coordinates_spec hn
      exact he ▸ (convex_convexHull ℝ _).sum_mem (fun j _ => hp j) ht
        (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
    · apply convexHull_min (Set.range_subset_iff.mpr vertex_mem)
      rw [← (occupationPolytope_vertices (by decide : 3 ≤ 6)).2]
      exact convex_convexHull _ _
  apply Set.Subset.antisymm
  · rw [hull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨j, rfl⟩
    refine ⟨vertex_mem j, ?_⟩
    intro y hy z hz hseg
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    obtain ⟨yp, yt, ye⟩ := coordinates_spec hy
    obtain ⟨zp, _, _⟩ := coordinates_spec hz
    have mix (k) : a * coordinates y k + b * coordinates z k = coordinates (spectra j) k := by
      have h (i) := congrFun he i
      change ∀ i, a * y i + b * z i = spectra j i at h
      fin_cases k <;> norm_num [coordinates] <;> nlinarith only [hab,h 3,h 4,h 5]
    have off (k : Fin 4) (hk : k ≠ j) : coordinates y k = 0 := by
      have zero : coordinates (spectra j) k = 0 := by
        fin_cases j <;> fin_cases k <;>
          first | contradiction | norm_num [coordinates, spectra, sixOrbitalVertex]
      have h := mix k
      rw [zero] at h
      exact le_antisymm (le_of_not_gt fun H => (add_pos_of_pos_of_nonneg (mul_pos ha H)
        (mul_nonneg hb.le (zp k))).ne' h) (yp k)
    have one : coordinates y j = 1 := by
      rwa [Finset.sum_eq_single j (fun k _ hk => off k hk) (by simp)] at yt
    rw [← ye, Finset.sum_eq_single j (fun k _ hk => by rw [off k hk, zero_smul]) (by simp),
      one, one_smul]

/-- At filling $(3,6)$ the two remaining vertex weights suffice for a polynomial
at every admissible rational occupation vector. -/
theorem sixOrbital_weights_iff :
    (∀ q : Fin 6 → ℚ, (fun i => (q i : ℝ)) ∈ occupationPolytope (by decide : 3 ≤ 6) →
      IsPolynomialWeight 6 3 q) ↔
      IsPolynomialWeight 6 3 (sixOrbitalVertex ℚ 2) ∧
      IsPolynomialWeight 6 3 (sixOrbitalVertex ℚ 3) := by
  have cast (j : Fin 4) (i : Fin 6) : (sixOrbitalVertex ℚ j i : ℝ) = spectra j i := by
    fin_cases j <;> fin_cases i <;> norm_num [sixOrbitalVertex, spectra]
  constructor
  · intro H
    exact ⟨H _ (by simpa only [cast] using vertex_mem 2),
      H _ (by simpa only [cast] using vertex_mem 3)⟩
  · rintro ⟨h₂, h₃⟩ q hq
    apply isPolynomialWeight_of_vertices _ _ hq
    rw [sixOrbital_extremePoints]
    rintro _ ⟨j, rfl⟩
    refine ⟨sixOrbitalVertex ℚ j, ?_, cast j⟩
    fin_cases j
    · convert isPolynomialWeight_slater (by decide : 3 ≤ 6) using 1
      funext i; fin_cases i <;> norm_num [sixOrbitalVertex]
    · convert threeParticle_half_weight (by decide : 5 ≤ 6) using 1
      funext i; fin_cases i <;> norm_num [sixOrbitalVertex]
    · exact h₂
    · exact h₃

end QM.ManyBody.Klyachko
