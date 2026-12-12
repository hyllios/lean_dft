/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.MinMaxShift
import ForMathlib.Analysis.InnerProductSpace.MinMax
import QM.Schrodinger.HVZ.Ess

/-!
# Successive eigenvalues below a Weyl threshold

## Main results

* `LinearPMap.exists_variationalStep` removes one normalized eigenvector at a time until
  it reaches the required dimension or the ionization threshold.
-/

open Filter Topology
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {A : H →ₗ.[ℂ] H}

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- A Rayleigh lower bound on unit vectors extends homogeneously to the domain. -/
theorem mul_norm_sq_le_of_unit {e : ℝ} (hunit : ∀ u : A.domain, ‖(u : H)‖ = 1 →
    e ≤ (inner ℂ (u : H) (A u)).re) (x : A.domain) :
    e * ‖(x : H)‖^2 ≤ (inner ℂ (x : H) (A x)).re := by
  by_cases hx : (x : H) = 0
  · have hzero : x = 0 := Subtype.ext hx
    simp [hzero]
  let r := ‖(x : H)‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hx
  let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = r⁻¹ := by simp [c, r]
  have hn : ‖((c • x : A.domain) : H)‖ = 1 := by
    rw [Submodule.coe_smul, norm_smul, hc, inv_mul_cancel₀ hr]
  have he := hunit (c • x) hn
  rw [LinearPMap.map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq, hc] at he
  calc _ ≤ _ := mul_le_mul_of_nonneg_right he (sq_nonneg r)
       _ = _ := by field_simp

private theorem eigen_below (hA : IsSelfAdjoint A) {s b : ℝ}
    (hs : essSpectrum hA ⊆ Set.Ici s)
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re)
    (h : ∃ u : A.domain, ‖(u : H)‖ = 1 ∧ (inner ℂ (u : H) (A u)).re < s) :
    ∃ (e : ℝ) (w : A.domain), e < s ∧ ‖(w : H)‖ = 1 ∧ A w = (e : ℂ) • (w : H) ∧
      ∀ u : A.domain, ‖(u : H)‖ = 1 → e ≤ (inner ℂ (u : H) (A u)).re := by
  let V := A.trialValues ⊤
  let e := sInf V
  have hbdd : BddBelow V := ⟨b, fun _ ⟨u, _, hn, he⟩ ↦ he ▸ hb u hn⟩
  have hunit (u : A.domain) (hu : ‖(u : H)‖ = 1) :
      e ≤ (inner ℂ (u : H) (A u)).re := csInf_le hbdd ⟨u, trivial, hu, rfl⟩
  obtain ⟨u, hu, hus⟩ := h
  have hne : V.Nonempty := ⟨_, u, trivial, hu, rfl⟩
  have hes := (hunit u hu).trans_lt hus
  have hl (x : A.domain) : e * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (A x)).re := by
    exact mul_norm_sq_le_of_unit hunit x
  have hi (ε : ℝ) (hε : 0 < ε) : ∃ v : A.domain, ‖(v : H)‖ = 1 ∧
      (inner ℂ (v : H) (A v)).re < e + ε := by
    obtain ⟨_, ⟨v, _, hn, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right e hε)
    exact ⟨v, hn, hlt⟩
  obtain ⟨w, hw, hwe⟩ := QM.Schrodinger.HVZ.exists_eigenvector_of_bottom_notMem_essSpectrum hA
    hl hi (fun hh ↦ hes.not_ge (hs hh))
  exact ⟨e, w, hes, hw, hwe, hunit⟩

/-- The selected eigenvectors lie below the threshold and at or below the next level. On their
orthogonal complement the form is bounded below by the next level. A level strictly below
the threshold comes with a further orthogonal eigenvector. -/
structure VariationalStep (A : H →ₗ.[ℂ] H) (k : ℕ) (s : ℝ) where
  count : ℕ
  count_le : count ≤ k
  level : ℝ
  level_le : level ≤ s
  v : Fin count → A.domain
  ortho : Orthonormal ℂ (fun i ↦ (v i : H))
  energy : Fin count → ℝ
  below : ∀ i, energy i < s
  ordered : ∀ i, energy i ≤ level
  eigen : ∀ i, A (v i) = (energy i : ℂ) • (v i : H)
  lower : ∀ x : A.domain, ‖(x : H)‖ = 1 → (∀ i, inner ℂ (v i : H) (x : H) = 0) →
    level ≤ (inner ℂ (x : H) (A x)).re
  next : level < s → count = k ∧ ∃ x : A.domain, ‖(x : H)‖ = 1 ∧
    (∀ i, inner ℂ (v i : H) (x : H) = 0) ∧ A x = (level : ℂ) • (x : H)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem eigen_form {x : A.domain} {e : ℝ} (hn : ‖(x : H)‖ = 1)
    (he : A x = (e : ℂ) • (x : H)) : (inner ℂ (x : H) (A x)).re = e := by
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

/-- Successive rank-one shifts give an ordered family counting multiplicities below the
essential spectrum, including a lower bound on its orthogonal complement. -/
theorem exists_variationalStep (k : ℕ) {A : H →ₗ.[ℂ] H} {s b : ℝ} (hA : IsSelfAdjoint A)
    (hs : essSpectrum hA ⊆ Set.Ici s)
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re) :
    Nonempty (VariationalStep A k s) := by
  by_cases h : ∃ u : A.domain, ‖(u : H)‖ = 1 ∧ (inner ℂ (u : H) (A u)).re < s
  · obtain ⟨e, w, hes, hn, he, hlow⟩ := eigen_below hA hs hb h
    cases k with
    | zero =>
      exact ⟨⟨0, le_rfl, e, hes.le, Fin.elim0, Orthonormal.of_isEmpty _, Fin.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun x hx _ ↦ hlow x hx,
        fun _ ↦ ⟨rfl, w, hn, fun i ↦ i.elim0, he⟩⟩⟩
    | succ k =>
      let B := A.shiftOne (w : H) (s - e)
      have hB := A.isSelfAdjoint_shiftOne (w : H) (s - e) hA
      have hBs : essSpectrum hB ⊆ Set.Ici s := by rwa [A.essSpectrum_shiftOne _ _ hA]
      have hBw : B w = (s : ℂ) • (w : H) := by
        rw [show B w = A w + ((s - e : ℝ) : ℂ) • inner ℂ (w : H) (w : H) • (w : H) from rfl,
          he, show inner ℂ (w : H) (w : H) = 1 by simp [inner_self_eq_norm_sq_to_K, hn],
          one_smul, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
      have hBlow (x : B.domain) (hx : ‖(x : H)‖ = 1) :
          e ≤ (inner ℂ (x : H) (B x)).re := by
        apply (hlow x hx).trans
        change _ ≤ (inner ℂ (x : H) (A x + ((s-e : ℝ) : ℂ) • inner ℂ (w : H) (x : H) • (w : H))).re
        rw [inner_add_right, Complex.add_re, le_add_iff_nonneg_right, inner_smul_right,
          inner_smul_right, ← inner_conj_symm (x : H) (w : H), Complex.mul_conj,
          Complex.re_ofReal_mul, Complex.ofReal_re]
        exact mul_nonneg (sub_nonneg.mpr hes.le) (Complex.normSq_nonneg _)
      obtain ⟨d⟩ := exists_variationalStep k (A := B) hB hBs hBlow
      have orth {x : B.domain} {a : ℝ} (ha : a < s) (hax : B x = (a : ℂ) • (x : H)) :
          inner ℂ (w : H) (x : H) = 0 := by
        have hsym := LinearPMap.IsSelfAdjoint.isSymmetric hB (show B.domain from w) x
        rw [hBw, hax, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
        exact (mul_eq_mul_right_iff.mp hsym).resolve_left (by exact_mod_cast ha.ne')
      have orig {x : B.domain} (hx : inner ℂ (w : H) (x : H) = 0) : B x = A x := by
        change A x + ((s - e : ℝ) : ℂ) • inner ℂ (w : H) (x : H) • (w : H) = _
        rw [hx, zero_smul, smul_zero, add_zero]
      have hwv (i : Fin d.count) := orth (d.below i) (d.eigen i)
      have hlevel : e ≤ d.level := by
        by_cases hlt : d.level < s
        · obtain ⟨_, x, hxn, _, hxe⟩ := d.next hlt
          exact (hBlow x hxn).trans_eq (eigen_form hxn hxe)
        · exact hes.le.trans (le_of_not_gt hlt)
      let v : Fin (d.count+1) → A.domain := Matrix.vecCons w d.v
      refine ⟨⟨d.count+1, Nat.succ_le_succ d.count_le, d.level, d.level_le, v, ?_,
        Matrix.vecCons e d.energy, Fin.forall_fin_succ.mpr ⟨hes, d.below⟩,
        Fin.forall_fin_succ.mpr ⟨hlevel, d.ordered⟩, Fin.forall_fin_succ.mpr ⟨he, ?_⟩, ?_, ?_⟩⟩
      · convert (orthonormal_vecCons_iff.mpr ⟨hn, hwv, d.ortho⟩) using 1
        funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      · intro i
        exact (orig (hwv i)).symm.trans (d.eigen i)
      · intro x hx ho
        exact (d.lower x hx fun i ↦ ho i.succ).trans_eq
          (congrArg (fun y ↦ (inner ℂ (x : H) y).re) (orig (ho 0)))
      · intro hlt
        obtain ⟨hd, x, hx, hxo, hxe⟩ := d.next hlt
        have hxw := orth hlt hxe
        exact ⟨congrArg Nat.succ hd, x, hx, Fin.forall_fin_succ.mpr ⟨hxw, hxo⟩,
          (orig hxw).symm.trans hxe⟩
  · push Not at h
    exact ⟨⟨0, Nat.zero_le _, s, le_rfl, Fin.elim0, Orthonormal.of_isEmpty _, Fin.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun x hx _ ↦ h x hx,
      fun hlt ↦ (lt_irrefl _ hlt).elim⟩⟩
termination_by k

end LinearPMap
