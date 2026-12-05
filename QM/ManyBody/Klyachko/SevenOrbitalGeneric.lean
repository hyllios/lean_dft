/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import QM.ManyBody.Klyachko.AlgebraicFlags
import QM.ManyBody.Klyachko.FlagLimits
import QM.ManyBody.Klyachko.SevenOrbitalBasis

/-!
# Generic flag witnesses in seven orbitals

A four-dimensional orbital subspace on which a three-fermion state has no amplitude
gives the Schubert flag for the test whose first four positions are the pivot columns of
its echelon basis. Here the echelon basis is written as polynomials in the thirty-five
determinant amplitudes. Where the pivots are nonzero this gives an invertible flag
witness. These states are dense, and flag incidence is a closed condition.

## Main results

* `hasSchubertFlag_of_polynomial_rows` gives a flag for every state from polynomial rows
  that vanish identically on the leading determinants and have generically nonzero pivots.
-/

namespace QM.ManyBody.Klyachko.SevenOrbital

open Matrix MvPolynomial

/-- The strict test weight that orders the seven-orbital determinants. -/
def chamberWeight : Fin 7 → ℝ := ![1064, 1032, 1016, 1008, 4, 2, 1]

lemma chamberWeight_antitone : Antitone chamberWeight := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases i <;> norm_num [chamberWeight]

lemma chamberWeight_strictAnti :
    StrictAnti fun k => ∑ i ∈ (tripleOrder k).val, chamberWeight i := by
  change StrictAnti (fun k => ∑ i ∈ triples k, chamberWeight i)
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro k
  fin_cases k <;> norm_num [triples, modes, chamberWeight]

/-- Rows supported weakly left of a permuted diagonal with nonzero pivots are invertible. -/
lemma isUnit_of_pivots {d : ℕ} (b : Matrix (Fin d) (Fin d) ℂ) (v : Equiv.Perm (Fin d))
    (support : ∀ i j, v i < j → b i j = 0) (pivot : ∀ i, b i (v i) ≠ 0) : IsUnit b := by
  let c : Matrix (Fin d) (Fin d) ℂ := b.submatrix v.symm id
  have hc : c.IsLowerTriangular := by
    intro i j hij
    exact support _ _ (by simpa [c] using hij)
  have hdet : c.det ≠ 0 := by
    rw [det_of_isLowerTriangular c hc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simpa [c] using pivot (v.symm i)
  have e : c.det = Equiv.Perm.sign v.symm * b.det := det_permute v.symm b
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  exact hdet (by rw [e, h, mul_zero])

/-- Amplitudes of the thirty-five three-particle determinants. -/
def amplitudes (ψ : Fock 7) : Fin 35 → ℂ := fun j => ψ (config j).val

/-- A state with prescribed amplitudes and the other amplitudes of `ψ`. -/
private noncomputable def shift (ψ : Fock 7) (y : Fin 35 → ℂ) : Fock 7 :=
  ψ + ∑ j, (y j - amplitudes ψ j) • EuclideanSpace.single (config j).val (1 : ℂ)

private lemma amplitudes_shift (ψ : Fock 7) (y : Fin 35 → ℂ) :
    amplitudes (shift ψ y) = y := by
  funext k
  have inj : Function.Injective fun j : Fin 35 => (config j).val := fun i j h =>
    tripleOrder.injective (Subtype.ext h)
  simp only [amplitudes, shift, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : (config k).val ≠ (config j).val := fun h => hj (inj h).symm
    simp [hne]
  · simp

private lemma continuous_shift (ψ : Fock 7) : Continuous (shift ψ) := by
  unfold shift
  fun_prop

private lemma shift_amplitudes (ψ : Fock 7) : shift ψ (amplitudes ψ) = ψ := by
  simp [shift]

/-- A nonzero complex polynomial does not vanish on any nonempty open set. -/
lemma dense_eval_ne_zero {P : MvPolynomial (Fin 35) ℂ} (hP : P ≠ 0) :
    Dense {y : Fin 35 → ℂ | eval y P ≠ 0} := by
  have hc : {y : Fin 35 → ℂ | eval y P ≠ 0} = {y | eval y P = 0}ᶜ := by ext; simp
  rw [hc, ← interior_eq_empty_iff_dense_compl]
  by_contra h
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  apply hP
  apply funext_set (fun j => Metric.ball (y j) ε)
    (fun j => infinite_of_mem_nhds (y j) (Metric.ball_mem_nhds _ hε))
  intro z hz
  have hzb : z ∈ Metric.ball y ε := by
    rw [ball_pi _ hε]
    exact fun j _ => hz j (Set.mem_univ j)
  have := interior_subset (hball hzb)
  simpa using this

/-- Polynomial echelon rows for the first four orbitals, completed by unit rows at the
remaining pivot columns, give a Schubert flag for every state of the seven-orbital
space. The rows must annihilate the four leading determinants identically and have
pivots that are not all identically zero. -/
theorem hasSchubertFlag_of_polynomial_rows (v : Equiv.Perm (Fin 7))
    (r : Fin 4 → Fin 7 → MvPolynomial (Fin 35) ℂ)
    (support : ∀ k j, v (Fin.castLE (by norm_num) k) < j → r k j = 0)
    (h012 : evaluate X (r 0) (r 1) (r 2) = 0) (h013 : evaluate X (r 0) (r 1) (r 3) = 0)
    (h023 : evaluate X (r 0) (r 2) (r 3) = 0) (h123 : evaluate X (r 1) (r 2) (r 3) = 0)
    (generic : ∃ y : Fin 35 → ℂ, ∀ k, eval y (r k (v (Fin.castLE (by norm_num) k))) ≠ 0)
    (ψ : Fock 7) : HasSchubertFlag ψ tripleOrder v 4 := by
  classical
  let P : MvPolynomial (Fin 35) ℂ := ∏ k, r k (v (Fin.castLE (by norm_num) k))
  have hP : P ≠ 0 := by
    obtain ⟨y, hy⟩ := generic
    intro h
    have e := congrArg (eval y) h
    simp only [P, map_prod, map_zero] at e
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => hy k) e
  -- Flags at generic states.
  have good (φ : Fock 7) (hφ : eval (amplitudes φ) P ≠ 0) :
      HasSchubertFlag φ tripleOrder v 4 := by
    let y := amplitudes φ
    let b : Matrix (Fin 7) (Fin 7) ℂ := fun k j =>
      if h : k.val < 4 then eval y (r ⟨k.val, h⟩ j) else if j = v k then 1 else 0
    have hpiv (k : Fin 4) : eval y (r k (v (Fin.castLE (by norm_num) k))) ≠ 0 := by
      intro h
      apply hφ
      simp only [P, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) h
    have hsupp (k j : Fin 7) (hkj : v k < j) : b k j = 0 := by
      by_cases hk : k.val < 4
      · simp only [b, hk, ↓reduceDIte]
        rw [support ⟨k.val, hk⟩ j (by simpa using hkj), map_zero]
      · simp [b, hk, hkj.ne']
    have hdiag (k : Fin 7) : b k (v k) ≠ 0 := by
      by_cases hk : k.val < 4
      · simpa [b, hk] using hpiv ⟨k.val, hk⟩
      · simp [b, hk]
    apply (hasSchubertFlag_iff_exists_isUnit φ tripleOrder v 4 chamberWeight_antitone
      chamberWeight_strictAnti).mpr
    refine ⟨b, isUnit_of_pivots b v hsupp hdiag, rank_block_of_row_support v b hsupp, ?_⟩
    intro k hk
    have row (i : Fin 4) : b (Fin.castLE (by norm_num) i) = (eval y) ∘ r i := by
      funext j
      simp [b, i.isLt]
    have hX : (eval y : MvPolynomial (Fin 35) ℂ →+* ℂ) ∘ X = y := by
      funext j; simp
    change (modeRotOp b φ) (config k).val = 0
    rw [rotated_coordinate]
    change evaluate y _ _ _ = 0
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      have : k.val < 4 := hk
      omega
    rcases hk' with rfl | rfl | rfl | rfl
    · have e := congrArg (eval y) h012
      rw [map_evaluate, hX, map_zero] at e
      simpa [modes, ← row] using e
    · have e := congrArg (eval y) h013
      rw [map_evaluate, hX, map_zero] at e
      simpa [modes, ← row] using e
    · have e := congrArg (eval y) h023
      rw [map_evaluate, hX, map_zero] at e
      simpa [modes, ← row] using e
    · have e := congrArg (eval y) h123
      rw [map_evaluate, hX, map_zero] at e
      simpa [modes, ← row] using e
  -- Density and closedness.
  have hclosed := isClosed_hasSchubertFlag tripleOrder v (4 : Fin 35)
  have hdense := dense_eval_ne_zero hP
  have hmem : shift ψ (amplitudes ψ) ∈ closure {φ : Fock 7 | HasSchubertFlag φ tripleOrder v 4} :=
    map_mem_closure (continuous_shift ψ) (hdense.closure_eq ▸ Set.mem_univ _)
      fun z hz => good _ (by rwa [amplitudes_shift])
  rw [shift_amplitudes, hclosed.closure_eq] at hmem
  exact hmem

/-- Indicator of the first four orbitals. -/
def wall : Fin 7 → ℝ := fun i => if i.val < 4 then 1 else 0

/-- A flag for a test of cut four bounds four permuted occupations by two. The four
determinants of the first four orbitals have zero amplitude in the rotated basis, so
these orbitals carry at most two particles. -/
theorem sum_le_two_of_flag {v : Equiv.Perm (Fin 7)} {ψ : Fock 7}
    (hflag : HasSchubertFlag ψ tripleOrder v 4) (hψ : IsNState 3 ψ) {n : Fin 7 → ℝ}
    (hd : rdm1 ψ = Matrix.diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n (v 0) + n (v 1) + n (v 2) + n (v 3) ≤ 2 := by
  have ha : Antitone wall := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [wall]
  have hb : Antitone fun k => ∑ i ∈ (tripleOrder k).val, wall i := by
    change Antitone (fun k => ∑ i ∈ triples k, wall i)
    apply Fin.antitone_iff_succ_le.mpr
    intro k
    fin_cases k <;> norm_num [triples, modes, wall] <;> decide
  have h := test_le_of_rank_and_vanishing hψ hd hn ha tripleOrder hb v 4 hflag
  change _ ≤ ∑ i ∈ triples 4, wall i at h
  norm_num [Fin.sum_univ_succ, wall, triples, modes] at h
  have c : (({0, 1, 4} : Finset (Fin 7)).filter fun i => i.val < 4).card = 2 := by decide
  rw [c] at h
  norm_num at h
  linarith

end QM.ManyBody.Klyachko.SevenOrbital
