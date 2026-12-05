/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DividedDifference
import Mathlib.Data.Fin.Rev
import QM.ManyBody.Klyachko.Flags
import QM.ManyBody.OccupationTail

/-!
# Altunbulak–Klyachko constraints for pure fermions

The coefficient uses the divided differences of Theorem 5 of *The Pauli principle revisited*.
Indices are zero-based. The many-body occupation at index zero is one for a pure state.

## Main results

* `SatisfiesKlyachko` tests the inequalities for all strict orderings of the subset sums.
* `satisfiesKlyachko_iff_rat_tests` reduces the tests to rational one-body weights.
* `test_le_second_weight_of_diagonal` proves the boundary-swap test for every N and d.
* `exists_rdm1_of_mem_closure` extends pure realizations to limits.
* `pureFermionCriterion_full` and `pureFermionCriterion_two_modes` are proved instances
  of the general proposition `PureFermionCriterion`.
-/

namespace QM.ManyBody.Klyachko

open MvPolynomial Equiv.Perm

/-- Coefficient from equation (44). The two words represent `v` and `w⁻¹ w₀`,
respectively. Equal permutation lengths make the result a constant polynomial. -/
noncomputable def schubertCoefficient {d N D : ℕ} (order : Fin D ≃ QM.ManyBody.Conf d N)
    (vWord : List (AdjacentPair d)) (schubertWord : List (AdjacentPair D)) : ℤ :=
  let top : MvPolynomial (Fin D) ℤ := ∏ k, X k ^ (D - 1 - k.val)
  let schubert := schubertWord.foldr adjacentDividedDifference top
  let substituted := bind₁ (fun k => ∑ i ∈ (order k).val, X i) schubert
  constantCoeff (vWord.foldr adjacentDividedDifference substituted)

/-- The inequalities selected by one test vector and its determinant-weight ordering. -/
def SatisfiesKlyachkoAt {d N : ℕ} (hNd : N ≤ d) (occ a : Fin d → ℝ) : Prop :=
  let D := d.choose N
  let first : Fin D := ⟨0, Nat.choose_pos hNd⟩
  StrictAnti a →
    ∀ order : Fin D ≃ QM.ManyBody.Conf d N,
    let b (k : Fin D) := ∑ i ∈ (order k).val, a i
    StrictAnti b →
    ∀ (v : Equiv.Perm (Fin d)) (w : Equiv.Perm (Fin D)),
    inversionCount v = inversionCount w →
    ∀ vWord schubertWord, IsReducedWord vWord v → IsReducedWord schubertWord (w⁻¹ * Fin.revPerm) →
    schubertCoefficient order vWord schubertWord ≠ 0 →
    ∑ i, a i * occ (v i) ≤ b (w.symm first)

/-- All generalized Pauli inequalities for normalized pure `N`-fermion states in `d` modes.
The order of the determinant weights can vary with the one-body test vector. -/
def SatisfiesKlyachko {d N : ℕ} (hNd : N ≤ d) (occ : Fin d → ℝ) : Prop :=
  ∀ a, SatisfiesKlyachkoAt hNd occ a

/-- The Schubert tests are closed under convex combinations of occupation vectors. -/
theorem convex_satisfiesKlyachko {d N : ℕ} (hNd : N ≤ d) :
    Convex ℝ {n : Fin d → ℝ | SatisfiesKlyachko hNd n} := by
  intro x hx y hy s t hs ht hst a ha o
  dsimp only
  intro ho v w hlen vw sw hv hw hc
  change SatisfiesKlyachko hNd x at hx
  change SatisfiesKlyachko hNd y at hy
  have h₁ := hx a ha o ho v w hlen vw sw hv hw hc
  have h₂ := hy a ha o ho v w hlen vw sw hv hw hc
  let B := ∑ i ∈ (o (w.symm ⟨0, Nat.choose_pos hNd⟩)).val, a i
  calc
    ∑ i, a i * ((s • x + t • y) (v i)) =
        s * (∑ i, a i * x (v i)) + t * (∑ i, a i * y (v i)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_left_comm]
    _ ≤ s * B + t * B :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hs) (mul_le_mul_of_nonneg_left h₂ ht)
    _ = B := by rw [← add_mul, hst, one_mul]

/-- The general representability proposition, including degenerate occupations (open). -/
def PureFermionCriterion : Prop :=
  ∀ (d N : ℕ) (_ : 0 < N) (hNd : N ≤ d) (occ : Fin d → ℝ),
    Antitone occ → (∀ i, occ i ∈ Set.Icc (0 : ℝ) 1) → ∑ i, occ i = N →
    ((∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (occ i : ℂ))) ↔
      SatisfiesKlyachko hNd occ)

private lemma isOpen_strictAnti {ι : Type*} [Preorder ι] [Finite ι] :
    IsOpen {a : ι → ℝ | StrictAnti a} := by
  classical
  let pairs := {p : ι × ι // p.1 < p.2}
  have he : {a : ι → ℝ | StrictAnti a} =
      ⋂ p : pairs, {a : ι → ℝ | a p.val.2 < a p.val.1} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h p => h p.property, fun h i j hij => h ⟨(i, j), hij⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply _) (continuous_apply _)

/-- It suffices to test rational one-body weights. Any strict violation lies in an
open chamber where the same determinant ordering and Schubert coefficient apply. -/
theorem satisfiesKlyachko_iff_rat_tests {d N : ℕ} (hNd : N ≤ d) (n : Fin d → ℝ) :
    SatisfiesKlyachko hNd n ↔ ∀ q : Fin d → ℚ, SatisfiesKlyachkoAt hNd n (fun i => (q i : ℝ)) := by
  refine ⟨fun h q => h _, ?_⟩
  intro h a ha order
  dsimp only
  intro hb v w hlen vWord schubertWord hv hw hc
  by_contra! hfail
  let weights (x : Fin d → ℝ) (k : Fin (d.choose N)) := ∑ i ∈ (order k).val, x i
  let cut := w.symm ⟨0, Nat.choose_pos hNd⟩
  let U := {x : Fin d → ℝ | StrictAnti x ∧ StrictAnti (weights x) ∧
    weights x cut < ∑ i, x i * n (v i)}
  have hopen : IsOpen U := by
    have hcont : Continuous weights := by unfold weights; fun_prop
    have hlin : Continuous (fun x : Fin d → ℝ => ∑ i, x i * n (v i)) := by fun_prop
    exact isOpen_strictAnti.inter ((isOpen_strictAnti.preimage hcont).inter
      (isOpen_lt ((continuous_apply cut).comp hcont) hlin))
  have hdense : DenseRange (fun (q : Fin d → ℚ) (i : Fin d) => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hopen ⟨a, ha, hb, hfail⟩
  exact hq.2.2.not_ge (h q hq.1 order hq.2.1 v w hlen vWord schubertWord hv hw hc)

/-- General necessity reduces to producing an orbital flag from each nonzero Schubert
coefficient. Only determinant orderings arising from rational tests are needed. -/
theorem satisfiesKlyachko_of_exists_flag {d N : ℕ} (hNd : N ≤ d) {Ψ : Fock d}
    (hΨ : IsNState N Ψ) {n : Fin d → ℝ} (hd : rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ))
    (hn : Antitone n)
    (hflag : ∀ (a : Fin d → ℚ), StrictAnti (fun i => (a i : ℝ)) →
      ∀ order : Fin (d.choose N) ≃ QM.ManyBody.Conf d N,
      StrictAnti (fun k => ∑ i ∈ (order k).val, (a i : ℝ)) →
      ∀ (v : Equiv.Perm (Fin d)) (w : Equiv.Perm (Fin (d.choose N))),
      inversionCount v = inversionCount w →
      ∀ vWord schubertWord, IsReducedWord vWord v → IsReducedWord schubertWord (w⁻¹ * Fin.revPerm) →
      schubertCoefficient order vWord schubertWord ≠ 0 →
      HasSchubertFlag Ψ order v (w.symm ⟨0, Nat.choose_pos hNd⟩)) :
    SatisfiesKlyachko hNd n := by
  apply (satisfiesKlyachko_iff_rat_tests hNd n).mpr
  intro a ha order
  dsimp only
  intro hb v w hlen vWord schubertWord hv hw hc
  exact test_le_of_rank_and_vanishing hΨ hd hn ha.antitone order hb.antitone v _
    (hflag a ha order hb v w hlen vWord schubertWord hv hw hc)

/-- For a test with N−1 leading orbitals followed by i and j, swapping the two boundary
occupations bounds the test by the configuration with j in place of i. For a strict
test spectrum this is the second-largest N-body weight. -/
theorem test_le_second_weight_of_diagonal {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ)
    {n : Fin d → ℝ} (hd : rdm1 Ψ = Matrix.diagonal fun k => (n k : ℂ))
    (S : Finset (Fin d)) (hN : S.card + 1 = N) {i j : Fin d}
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (hn : n j ≤ n i)
    (a : Fin d → ℝ) (hc : ∀ k ∈ S, a i ≤ a k) (hm : a j ≤ a i)
    (ht : ∀ k ∉ S, k ≠ i → a k ≤ a j) :
    ∑ k, a k * n (Equiv.swap i j k) ≤ ∑ k ∈ insert j S, a k := by
  let m (k) := n (Equiv.swap i j k)
  obtain ⟨hb, htr⟩ := occupations_of_diag (hd ▸ rdm1_posSemidef Ψ)
    (hd ▸ one_sub_rdm1_posSemidef hΨ.1) (hd ▸ trace_rdm1 hΨ)
  have he (k) (hk : k ∈ S) : m k = n k := by
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [m, Equiv.swap_apply_def, hki, hkj]
  have hsum : ∑ k, m k = N := (Equiv.sum_comp (Equiv.swap i j) n).trans htr
  have hcut : ∑ k ∈ insert i S, m k ≤ S.card := by
    have h := min_occupation_le_sum_holes hΨ hd S hN hi hj hij
    rw [min_eq_right hn, Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_insert hi, Finset.sum_congr rfl he]
    change n (Equiv.swap i j i) + _ ≤ _
    rw [Equiv.swap_apply_left]
    linarith
  let δ := a i - a j
  have hδ : 0 ≤ δ := sub_nonneg.mpr hm
  have hpoint (k : Fin d) : a k * m k ≤
      (if k ∈ S then a k - a i else 0) +
      δ * (if k ∈ insert i S then m k else 0) + a j * m k := by
    have hm₀ := (hb (Equiv.swap i j k)).1
    have hm₁ := (hb (Equiv.swap i j k)).2
    change 0 ≤ m k at hm₀
    change m k ≤ 1 at hm₁
    by_cases hk : k ∈ S
    · simp [hk, δ]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hc k hk)) (sub_nonneg.mpr hm₁)]
    · by_cases hki : k = i
      · subst k; simp [hi, δ]; ring_nf; rfl
      · simpa only [hk, hki, Finset.mem_insert, or_self, ite_false, mul_zero, add_zero, zero_add]
          using mul_le_mul_of_nonneg_right (ht k hk hki) hm₀
  calc
    ∑ k, a k * m k ≤ _ := Finset.sum_le_sum fun k _ => hpoint k
    _ = (∑ k ∈ S, (a k - a i)) + δ * (∑ k ∈ insert i S, m k) + a j * N := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter, hsum]
    _ ≤ (∑ k ∈ S, (a k - a i)) + δ * S.card + a j * N := by gcongr
    _ = ∑ k ∈ insert j S, a k := by
      rw [Finset.sum_insert hj, Finset.sum_sub_distrib, ← hN]
      simp [δ]
      ring

/-- The unit sphere of a fixed particle-number sector is compact. -/
theorem isCompact_isNState (d N : ℕ) : IsCompact {Ψ : Fock d | IsNState N Ψ} := by
  have hc : IsClosed {Ψ : Fock d | IsNState N Ψ} := by
    change IsClosed ({Ψ : Fock d | ‖Ψ‖ = 1} ∩ {Ψ : Fock d | numTotOp Ψ = (N : ℂ) • Ψ})
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq numTotOp.continuous (by fun_prop))
  exact (isCompact_sphere (0 : Fock d) 1).of_isClosed_subset hc
    (fun Ψ h => by simpa [Metric.mem_sphere] using h.1)

/-- For fixed finite particle and orbital counts the set of pure representable one-body
matrices is compact. In particular, limits of pure representable diagonal matrices
remain pure representable, including at a degenerate spectrum. -/
theorem isCompact_pure_rdm1 (d N : ℕ) :
    IsCompact (rdm1 '' {Ψ : Fock d | IsNState N Ψ}) := by
  apply (isCompact_isNState d N).image
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_id.inner ((creOp i).continuous.comp (annOp j).continuous)

/-- To prove sufficiency on a family of candidate spectra, it suffices to realize a
dense subset of that family. -/
theorem exists_rdm1_of_mem_closure {d N : ℕ} {S : Set (Fin d → ℝ)}
    (hS : ∀ n ∈ S, ∃ Ψ : Fock d, IsNState N Ψ ∧
      rdm1 Ψ = Matrix.diagonal (fun k => (n k : ℂ))) {n : Fin d → ℝ} (hn : n ∈ closure S) :
    ∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun k => (n k : ℂ)) := by
  let diag (n : Fin d → ℝ) := Matrix.diagonal (fun k => (n k : ℂ))
  have hc : Continuous diag := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases h : i = j
    · subst j
      simpa [diag, Function.comp_def] using Complex.continuous_ofReal.comp (continuous_apply i)
    · simpa [diag, Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous (fun _ : Fin d → ℝ => (0 : ℂ)))
  exact closure_minimal (t := diag ⁻¹' (rdm1 '' {Ψ : Fock d | IsNState N Ψ})) hS
    ((isCompact_pure_rdm1 d N).isClosed.preimage hc) hn

/-- At full filling every admissible spectrum is the all-ones vector. Its single
determinant realizes it, and every Schubert inequality holds with equality. -/
theorem pureFermionCriterion_full {d : ℕ} {occ : Fin d → ℝ} (hle : ∀ i, occ i ≤ 1)
    (htrace : ∑ i, occ i = d) :
    (∃ Ψ : Fock d, IsNState d Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (occ i : ℂ))) ↔
      SatisfiesKlyachko (le_refl d) occ := by
  have hs : ∑ i, (1 - occ i) = 0 := by simp [Finset.sum_sub_distrib, htrace]
  have ho (i : Fin d) : occ i = 1 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp hs i
      (Finset.mem_univ _)
    linarith
  constructor
  · intro _
    dsimp only [SatisfiesKlyachko, SatisfiesKlyachkoAt]
    intro a _ order _ v w _ _ _ _ _ _
    have hconf (k) : (order k).val = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using (order k).property)
    simp [ho, hconf]
  · intro _
    exact ⟨EuclideanSpace.single Finset.univ 1,
      by simpa using isNState_single (Finset.univ : Finset (Fin d)),
      by simpa [ho] using rdm1_single (Finset.univ : Finset (Fin d))⟩

/-- The nonidentity test for one fermion in two orbitals forces the smaller occupation to vanish. -/
theorem secondOccupation_eq_zero_of_two_modes (occ : Fin 2 → ℝ)
    (h : SatisfiesKlyachko (by decide : 1 ≤ 2) occ)
    (hpos : 0 ≤ occ 1) : occ 1 = 0 := by
  let order : Fin 2 ≃ QM.ManyBody.Conf 2 1 := Equiv.ofBijective
    (fun i => (⟨{i}, Finset.card_singleton i⟩ : QM.ManyBody.Conf 2 1))
    ⟨fun _ _ he => Finset.singleton_injective (congrArg Subtype.val he), by
      rintro ⟨s, hs⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨i, rfl⟩⟩
  have horder (k : Fin 2) : (order k).val = {k} := rfl
  let t : AdjacentPair 2 := ⟨(0, 1), rfl⟩
  let swap := Equiv.swap (0 : Fin 2) 1
  let a : Fin 2 → ℝ := ![1, 0]
  have ha : StrictAnti a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [a] at *
  have hb : StrictAnti (fun k : Fin 2 => ∑ i ∈ (order k).val, a i) := by
    simpa only [horder, Finset.sum_singleton] using ha
  have hc : schubertCoefficient order [t] [] = 1 := by
    have hdiff := adjacentDividedDifference_X_left (R := ℤ) t
    change adjacentDividedDifference t (X 0 : MvPolynomial (Fin 2) ℤ) = 1 at hdiff
    simp [schubertCoefficient, Fin.prod_univ_succ, horder, hdiff]
  have hv : IsReducedWord [t] swap := by
    unfold IsReducedWord
    dsimp only [t, swap]
    decide
  have hw : IsReducedWord [] (swap⁻¹ * Fin.revPerm) := by
    unfold IsReducedWord
    dsimp only [t, swap]
    decide
  have ht := h a ha order hb swap swap rfl [t] [] hv hw (hc.trans_ne one_ne_zero)
  change (∑ i, a i * occ (swap i)) ≤ ∑ i ∈ (order (swap.symm 0)).val, a i at ht
  have he : occ 1 ≤ 0 := by simpa [Fin.sum_univ_succ, a, swap, horder] using ht
  exact le_antisymm he hpos

/-- For one fermion in two orbitals the full system of Schubert tests is equivalent
to pure-state representability. -/
theorem pureFermionCriterion_two_modes (n : Fin 2 → ℝ) (hn : Antitone n)
    (hpos : 0 ≤ n 1) (htr : ∑ i, n i = 1) :
    (∃ Ψ : Fock 2, IsNState 1 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ))) ↔
      SatisfiesKlyachko (by decide : 1 ≤ 2) n := by
  have spectrum (hz : n 1 = 0) : ∀ i : Fin 2, n i = if i = 0 then 1 else 0 := by
    have := htr
    simp [Fin.sum_univ_succ, hz] at this
    intro i; fin_cases i <;> simp [this, hz]
  constructor
  · rintro ⟨Ψ, hΨ, hd⟩
    have h := min_occupation_le_sum_holes hΨ hd ∅ (by decide)
      (i := 0) (j := 1) (by simp) (by simp) (by decide)
    have hn01 := hn (by decide : (0 : Fin 2) ≤ 1)
    have hzero : n 1 = 0 := le_antisymm (by simpa [min_eq_right hn01] using h) hpos
    dsimp only [SatisfiesKlyachko, SatisfiesKlyachkoAt]
    intro a ha order hb v w hlen _ _ _ _ _
    change Fin 2 ≃ QM.ManyBody.Conf 2 1 at order
    change Equiv.Perm (Fin 2) at w
    have heq : ∀ u v : Equiv.Perm (Fin 2), inversionCount u = inversionCount v → u = v := by
      decide
    have hvw := heq v w hlen
    have horder : ∀ k : Fin 2, (order k).val = {k} := by
      have hsum (k : Fin 2) := Finset.card_eq_one.mp (order k).property
      obtain ⟨i, hi⟩ := hsum 0
      obtain ⟨j, hj⟩ := hsum 1
      have hlt := hb (show (0 : Fin 2) < 1 by decide)
      change (∑ k ∈ (order 1).val, a k) < ∑ k ∈ (order 0).val, a k at hlt
      simp only [hi, hj, Finset.sum_singleton] at hlt
      have hij := ha.lt_iff_gt.mp hlt
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
      intro k; fin_cases k <;> assumption
    change ∑ k, a k * n (v k) ≤ ∑ k ∈ (order (w.symm 0)).val, a k
    simp [spectrum hzero, hvw, horder, ← Equiv.eq_symm_apply, mul_ite]
  · intro h
    let s : Finset (Fin 2) := {0}
    refine ⟨EuclideanSpace.single s 1, by simpa [s] using isNState_single s, ?_⟩
    rw [rdm1_single]
    congr 1
    funext k
    by_cases hk : k = 0 <;> simp [s, spectrum (secondOccupation_eq_zero_of_two_modes n h hpos), hk]

end QM.ManyBody.Klyachko
