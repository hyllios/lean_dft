/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.LinearAlgebra.Matrix.UnitarySubmatrix
import Mathlib.Algebra.Order.Rearrangement
import QM.ManyBody.Configurations
import QM.ManyBody.NaturalOrbitals

/-!
# Orbital flags and Klyachko inequalities

## Main results

* `test_le_of_rank_and_vanishing` proves a Klyachko inequality from the two flag conditions.
* `test_le_first_weight` proves the largest-weight bound for every one-body permutation.
-/

namespace QM.ManyBody.Klyachko

/-- The diagonal one-body test is the expectation of the configuration weights. -/
theorem sum_test_mul_rdm1 (Ψ : Fock d) (a : Fin d → ℝ) :
    ∑ i, a i * (rdm1 Ψ i i).re = ∑ s, (∑ i ∈ s, a i) * ‖Ψ s‖ ^ 2 := by
  simp_rw [rdm1_diag_re, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [mul_ite, ← Finset.sum_mul]

/-- A bound on the test weights of all occupied determinants bounds the one-body
expectation in the same basis. The cutoff may be any ordered many-body weight. -/
theorem sum_test_le_of_support {Ψ : Fock d} (hΨ : ‖Ψ‖ = 1) (a : Fin d → ℝ)
    {b : ℝ} (hb : ∀ s, Ψ s ≠ 0 → ∑ i ∈ s, a i ≤ b) :
    ∑ i, a i * (rdm1 Ψ i i).re ≤ b := by
  rw [sum_test_mul_rdm1]
  calc
    _ ≤ ∑ s, b * ‖Ψ s‖ ^ 2 := by
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : Ψ s = 0
      · simp [hs]
      · exact mul_le_mul_of_nonneg_right (hb s hs) (sq_nonneg _)
    _ = b := by rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hΨ]; simp

/-- If two vectors have the same total, dominance on every initial interval compares
their pairing with any decreasing real test, including negative test values. -/
lemma test_le_of_prefix {d : ℕ} {a x y : Fin d → ℝ} (ha : Antitone a)
    (htotal : ∑ i, x i = ∑ i, y i)
    (hp : ∀ j, ∑ i ∈ Finset.Iic j, x i ≤ ∑ i ∈ Finset.Iic j, y i) :
    ∑ i, a i * x i ≤ ∑ i, a i * y i := by
  cases d with
  | zero => simp
  | succ m =>
    let z (i : Fin (m + 1)) := y i - x i
    have hz (j) : 0 ≤ ∑ i ∈ Finset.Iic j, z i := by
      simpa only [z, Finset.sum_sub_distrib, sub_nonneg] using hp j
    have bound (j : Fin (m + 1)) :
        a j * (∑ i ∈ Finset.Iic j, z i) ≤ ∑ i ∈ Finset.Iic j, a i * z i := by
      induction j using Fin.induction with
      | zero => simp
      | succ k ih =>
        have hi : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
          ext t
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def,
            Fin.val_succ, Fin.val_castSucc]
          omega
        have hnot : k.succ ∉ Finset.Iic k.castSucc := by simp
        have hle : a k.succ * (∑ i ∈ Finset.Iic k.castSucc, z i) ≤ _ :=
          (mul_le_mul_of_nonneg_right (ha (Fin.castSucc_le_succ k)) (hz k.castSucc)).trans ih
        rw [hi, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add]
        exact add_le_add_right hle _
    have hall : Finset.Iic (Fin.last m) = Finset.univ := by ext; simp [Fin.le_last]
    have h := bound (Fin.last m)
    simpa only [hall, z, mul_sub, Finset.sum_sub_distrib, htotal, sub_self, mul_zero,
      sub_nonneg] using h

/-- If the one-body flag has the Schubert rank bounds for `v`, the initial traces in
the rotated basis dominate the corresponding permuted sums of natural occupations.
The complementary column block measures the part outside a leading eigenspace. -/
theorem prefix_le_of_flag_rank {d : ℕ} {Ψ : Fock d} {n : Fin d → ℝ}
    (hd : rdm1 Ψ = Matrix.diagonal fun k => (n k : ℂ)) (hn : Antitone n)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (v : Equiv.Perm (Fin d)) (s : Finset (Fin d))
    (hrank : ∀ l : Fin d, (u.submatrix ((↑) : s → Fin d)
      ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤ (s.filter fun k => l < v k).card) :
    ∑ k ∈ s, n (v k) ≤ ∑ k ∈ s, (rdm1 (modeRotOp u Ψ) k k).re := by
  let x (q : Fin d) : ℝ := ∑ k ∈ s, if q = v k then 1 else 0
  let y (q : Fin d) := ∑ k ∈ s, ‖u k q‖ ^ 2
  have hx : ∑ q, x q = s.card := by unfold x; rw [Finset.sum_comm]; simp
  have row (k : Fin d) : ∑ q, ‖u k q‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hu) k) k
    change (∑ q, u k q * star (u k q)) = (1 : Matrix (Fin d) (Fin d) ℂ) k k at h
    simpa [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      using congrArg Complex.re h
  have hy : ∑ q, y q = s.card := by unfold y; rw [Finset.sum_comm]; simp [row]
  have hp (l : Fin d) : ∑ q ∈ Finset.Iic l, x q ≤ ∑ q ∈ Finset.Iic l, y q := by
    let t := Finset.Iic l
    have htx : ∑ q ∈ tᶜ, x q = ((s.filter fun k => l < v k).card : ℝ) := by
      unfold x
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', t, Finset.mem_compl, Finset.mem_Iic, not_le, Finset.sum_boole]
    have hty : ∑ q ∈ tᶜ, y q ≤ ((s.filter fun k => l < v k).card : ℝ) := by
      unfold y
      rw [Finset.sum_comm]
      exact (Matrix.sum_sq_norm_submatrix_le_rank hu s tᶜ).trans (by exact_mod_cast hrank l)
    have h1 := Finset.sum_add_sum_compl t x
    have h2 := Finset.sum_add_sum_compl t y
    rw [hx] at h1
    rw [hy] at h2
    change (∑ q ∈ t, x q) ≤ ∑ q ∈ t, y q
    linarith
  have h := test_le_of_prefix hn (hx.trans hy.symm) hp
  have ex : ∑ q, n q * x q = ∑ k ∈ s, n (v k) := by
    simp only [x, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite]
  have ey : ∑ q, n q * y q = ∑ k ∈ s, (rdm1 (modeRotOp u Ψ) k k).re := by
    simp only [y, Finset.mul_sum]
    rw [Finset.sum_comm, rdm1_modeRotOp hu, hd]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Matrix.mul_diagonal, Complex.mul_re, Complex.mul_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  rwa [ex, ey] at h

/-- Sufficient flag conditions for an individual Klyachko test. In the chosen basis the
initial one-body traces must dominate the specified permutation of occupations, and
all determinants strictly preceding the many-body cutoff must have zero amplitude. -/
theorem test_le_of_flag {d N D : ℕ} {Φ : Fock d} (hΦ : IsNState N Φ)
    {a n : Fin d → ℝ} (ha : Antitone a) (hn : ∑ i, n i = N)
    (order : Fin D ≃ QM.ManyBody.Conf d N) (hb : Antitone (fun k => ∑ i ∈ (order k).val, a i))
    (v : Equiv.Perm (Fin d)) (cut : Fin D)
    (hflag : ∀ j, ∑ i ∈ Finset.Iic j, n (v i) ≤ ∑ i ∈ Finset.Iic j, (rdm1 Φ i i).re)
    (hvanish : ∀ k < cut, Φ (order k).val = 0) :
    ∑ i, a i * n (v i) ≤ ∑ i ∈ (order cut).val, a i := by
  apply (test_le_of_prefix ha _ hflag).trans
  · apply sum_test_le_of_support hΦ.1
    intro s hs
    have hcard : s.card = N := by_contra fun h => hs (isNState_apply_eq_zero hΦ h)
    let k := order.symm (⟨s, hcard⟩ : QM.ManyBody.Conf d N)
    have he : (order k).val = s := by simp [k]
    have hk : cut ≤ k := le_of_not_gt fun h => hs (he ▸ hvanish k h)
    simpa only [he] using hb hk
  · have htr := congrArg Complex.re (trace_rdm1 hΦ)
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum, v.sum_comp, hn] using htr.symm

/-- A common orbital basis meeting the prefix rank conditions and the many-body
support cutoff. Both conditions refer to the same unitary. -/
def HasSchubertFlag {d N D : ℕ} (Ψ : Fock d) (order : Fin D ≃ QM.ManyBody.Conf d N)
    (v : Equiv.Perm (Fin d)) (cut : Fin D) : Prop :=
  ∃ u ∈ Matrix.unitaryGroup (Fin d) ℂ,
    (∀ j l : Fin d, (u.submatrix ((↑) : ↥(Finset.Iic j) → Fin d)
      ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤ ((Finset.Iic j).filter fun k => l < v k).card) ∧
    ∀ k < cut, (modeRotOp u Ψ) (order k).val = 0

/-- For an arbitrary pair of permutations the analytic inequality follows from the
Schubert incidence conditions on a single orbital flag. Its initial subspaces obey
the one-body rank bounds, while its induced determinant basis annihilates all weights
above the many-body cutoff. -/
theorem test_le_of_rank_and_vanishing {d N D : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ)
    {n a : Fin d → ℝ} (hd : rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ))
    (hn : Antitone n) (ha : Antitone a) (order : Fin D ≃ QM.ManyBody.Conf d N)
    (hb : Antitone (fun k => ∑ i ∈ (order k).val, a i)) (v : Equiv.Perm (Fin d)) (cut : Fin D)
    (hflag : HasSchubertFlag Ψ order v cut) :
    ∑ i, a i * n (v i) ≤ ∑ i ∈ (order cut).val, a i := by
  obtain ⟨u, hu, hrank, hvanish⟩ := hflag
  have ht := trace_rdm1 hΨ
  rw [hd, Matrix.trace_diagonal] at ht
  apply test_le_of_flag (hΨ.modeRotOp hu) ha (by exact_mod_cast ht) order hb v cut _ hvanish
  exact fun j => prefix_le_of_flag_rank hd hn hu v _ (hrank j)

/-- Every Klyachko test whose many-body permutation fixes the first position is necessary,
for arbitrary particle number, dimension and one-body permutation. -/
theorem test_le_first_weight {d N : ℕ} (hNd : N ≤ d) {Ψ : Fock d} (hΨ : IsNState N Ψ)
    {a : Fin d → ℝ} (ha : Antitone a) (order : Fin (d.choose N) ≃ QM.ManyBody.Conf d N)
    (hb : Antitone (fun k => ∑ i ∈ (order k).val, a i)) (v : Equiv.Perm (Fin d)) :
    let n (i : Fin d) := (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)
    ∑ i, a i * n (v i) ≤ ∑ i ∈ (order ⟨0, Nat.choose_pos hNd⟩).val, a i := by
  let first : Fin (d.choose N) := ⟨0, Nat.choose_pos hNd⟩
  let b := ∑ i ∈ (order first).val, a i
  let n (i : Fin d) := (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  let Φ := modeRotOp u Ψ
  have hΦ : IsNState N Φ := hΨ.modeRotOp hu
  have hdiag (i : Fin d) : (rdm1 Φ i i).re = n i := by simp [Φ, hd, n]
  have hw (s : Finset (Fin d)) (hs : Φ s ≠ 0) : ∑ i ∈ s, a i ≤ b := by
    have hc : s.card = N := by_contra fun hn => hs (isNState_apply_eq_zero hΦ hn)
    let k := order.symm (⟨s, hc⟩ : QM.ManyBody.Conf d N)
    simpa [k, b] using hb (show first ≤ k from Nat.zero_le _)
  have hn : Antitone n := fun _ _ hij => (rdm1_isHermitian Ψ).eigenvalues₀_antitone hij
  calc
    ∑ i, a i * n (v i) ≤ ∑ i, a i * n i := (ha.monovary hn).sum_smul_comp_perm_le_sum_smul
    _ ≤ b := by simpa only [hdiag] using sum_test_le_of_support hΦ.1 a hw

end QM.ManyBody.Klyachko
