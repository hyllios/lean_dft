/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Marshall

/-!
# Lieb–Mattis ordering for bipartite spin systems

## Main results

* Strict ordering down to the sublattice imbalance.
* The ground spin and the magnetizations forming its multiplet.
-/

namespace QM.ManyBody.LiebMattis
open Finset Matrix Equiv Marshall QM.Finite
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

noncomputable section

/-- Positive exchange across a connected bipartition. -/
structure Model (V : Type*) [DecidableEq V] where
  G : SimpleGraph V
  A : Finset V
  J : V → V → ℝ
  connected : G.Connected
  bip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)
  pos : ∀ x y, G.Adj x y → 0 < J x y

namespace Model
variable (m : Model V)

abbrev H (r : ℕ) := heisenberg m.G m.A m.J r
def E (r : ℕ) := groundEnergy (complexMatrix (m.H r))
def small := min m.A.card m.Aᶜ.card
def large := max m.A.card m.Aᶜ.card

theorem ground (hr : r ≤ Fintype.card V) :
    (∃ u : SpinSector V r → ℝ, u ⬝ᵥ u = 1 ∧ m.H r *ᵥ u = m.E r • u ∧
      ∀ s, 0 < marshallSign m.A s * u s) ∧
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix (m.H r)).mulVecLin
      (m.E r : ℂ)) = 1 :=
  marshall_spin_half m.G m.connected m.A m.bip m.J m.pos r hr

theorem proportional (hr : r ≤ Fintype.card V) {u v : SpinSector V r → ℝ}
    (hu : u ≠ 0) (he : m.H r *ᵥ u = m.E r • u) (hv : m.H r *ᵥ v = m.E r • v) :
    ∃ c : ℝ, c • u = v := by
  let L := Module.End.eigenspace (complexMatrix (m.H r)).mulVecLin (m.E r : ℂ)
  let a : L := ⟨fun i => (u i : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen he)⟩
  let b : L := ⟨fun i => (v i : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen hv)⟩
  have ha : a ≠ 0 := by
    intro h
    apply hu
    funext i
    exact_mod_cast (show (u i : ℂ) = 0 from congrFun (congrArg Subtype.val h) i)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' a ha).mp (m.ground hr).2 b
  refine ⟨c.re, ?_⟩
  funext i
  have hi : c * (u i : ℂ) = v i := congrFun (congrArg Subtype.val hc) i
  simpa using congrArg Complex.re hi

theorem bound (hr : r ≤ Fintype.card V) {u : SpinSector V r → ℝ} {e : ℝ}
    (hu : u ≠ 0) (he : m.H r *ᵥ u = e • u) : m.E r ≤ e := by
  have := spinSector_nonempty hr
  have h := (real_ground_data (heisenberg_isSymm (r := r) m.G m.A m.J)).1 u
  rw [qf, he, dotProduct_smul, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h (lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (u i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hu)))

/-- Total spin lowering in the down-set basis. -/
def lower (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    Matrix (SpinSector V (r+1)) (SpinSector V r) ℝ :=
  fun s t => if t.val ⊆ s.val then 1 else 0

private lemma bond_lower (x y : V) :
    (spinHalfBond (r := r+1) x y * lower V r : Matrix (SpinSector V (r+1)) (SpinSector V r) ℝ) =
      lower V r * spinHalfBond (r := r) x y := by
  ext s t
  have he (u : SpinSector V r) : t = swap x y • u ↔ u = swap x y • t := by
    constructor <;> rintro rfl <;> rw [← mul_smul, swap_mul_self, one_smul]
  have hs : t.val ⊆ (swap x y • s).val ↔ (swap x y • t).val ⊆ s.val := by
    simp only [Set.powersetCard.coe_smul]
    rw [← smul_finset_subset_smul_finset_iff (a := swap x y), ← mul_smul,
      swap_mul_self, one_smul]
  simp only [Set.powersetCard.coe_smul] at hs
  simp [Matrix.mul_apply, spinHalfBond, mul_sub, sum_sub_distrib,
    ite_mul, mul_ite, he, lower, hs, mul_comm]

theorem intertwine : m.H (r+1) * lower V r = lower V r * m.H r := by
  have expand (k) : m.H k = ∑ p ∈ spinBonds m.G m.A,
      m.J p.1 p.2 • (spinHalfBond (r := k) p.1 p.2) := by
    ext s t
    simp [H, heisenberg, Matrix.sum_apply]
  rw [expand, expand, Matrix.sum_mul, Matrix.mul_sum]
  exact sum_congr rfl fun p _ => by rw [Matrix.smul_mul, Matrix.mul_smul, bond_lower]

theorem descend {u : SpinSector V r → ℝ} {e : ℝ} (he : m.H r *ᵥ u = e • u) :
    m.H (r+1) *ᵥ (lower V r *ᵥ u) = e • (lower V r *ᵥ u) := by
  rw [mulVec_mulVec, m.intertwine, ← mulVec_mulVec, he, mulVec_smul]

theorem ascend {u : SpinSector V (r+1) → ℝ} {e : ℝ} (he : m.H (r+1) *ᵥ u = e • u) :
    m.H r *ᵥ ((lower V r)ᵀ *ᵥ u) = e • ((lower V r)ᵀ *ᵥ u) := by
  have h := congrArg Matrix.transpose (m.intertwine (r := r))
  rw [transpose_mul, transpose_mul, (heisenberg_isSymm _ _ _).eq,
    (heisenberg_isSymm _ _ _).eq] at h
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, he, mulVec_smul]

omit [Fintype V] in
private lemma sign_subset (A : Finset V) {s : SpinSector V r}
    (hs : s.val ⊆ A) : marshallSign A s = (-1 : ℝ)^r := by
  rw [marshallSign, inter_eq_left.mpr hs, show s.val.card = r from s.property]

private lemma sign_disjoint (A : Finset V) {s : SpinSector V r}
    (hs : s.val ⊆ Aᶜ) : marshallSign A s = 1 := by
  have h : s.val ∩ A = ∅ := by
    ext x
    simp only [mem_inter, notMem_empty, iff_false]
    exact fun hx => mem_compl.mp (hs hx.1) hx.2
  simp [marshallSign, h]

private lemma test_down {u : SpinSector V r → ℝ}
    (hu : ∀ s, 0 < marshallSign m.A s * u s) (t : SpinSector V (r+1))
    (c : ℝ) (hc : ∀ s : SpinSector V r, s.val ⊆ t.val → marshallSign m.A s = c) :
    0 < c * (lower V r *ᵥ u) t := by
  rw [mulVec, dotProduct, Finset.mul_sum]
  apply sum_pos'
  · intro s _
    by_cases h : s.val ⊆ t.val
    · simpa [lower, h, hc s h] using (hu s).le
    · simp [lower, h]
  · obtain ⟨a,ha,ha'⟩ := exists_subset_card_eq (show r ≤ t.val.card by
      rw [show t.val.card = r+1 from t.property]; omega)
    let s : SpinSector V r := ⟨a,ha'⟩
    refine ⟨s, mem_univ _, ?_⟩
    have h : s.val ⊆ t.val := ha
    simpa [lower, h, hc s h] using hu s

private lemma down_left {u : SpinSector V r → ℝ}
    (hu : ∀ s, 0 < marshallSign m.A s * u s) (h : r < m.A.card) :
    ∃ t, marshallSign m.A t * (lower V r *ᵥ u) t < 0 := by
  obtain ⟨a,ha,ha'⟩ := exists_subset_card_eq (show r+1 ≤ m.A.card from h)
  let t : SpinSector V (r+1) := ⟨a,ha'⟩
  refine ⟨t, ?_⟩
  rw [sign_subset _ (s := t) ha, pow_succ, mul_neg_one, neg_mul, neg_lt_zero]
  exact m.test_down hu t _ fun _ hs => sign_subset _ (hs.trans ha)

private lemma down_right {u : SpinSector V r → ℝ}
    (hu : ∀ s, 0 < marshallSign m.A s * u s) (h : r < m.Aᶜ.card) :
    ∃ t, 0 < marshallSign m.A t * (lower V r *ᵥ u) t := by
  obtain ⟨a,ha,ha'⟩ := exists_subset_card_eq (show r+1 ≤ m.Aᶜ.card from h)
  let t : SpinSector V (r+1) := ⟨a,ha'⟩
  refine ⟨t, ?_⟩
  rw [sign_disjoint _ (s := t) ha]
  exact m.test_down hu t _ fun _ hs => sign_disjoint _ (hs.trans ha)

theorem sizes : m.small + m.large = Fintype.card V := by
  unfold small large
  rw [card_compl]
  have := card_le_univ m.A
  omega

theorem step (h : r < m.large) :
    m.E (r+1) ≤ m.E r ∧ (r < m.small → m.E (r+1) < m.E r) := by
  have hr : r+1 ≤ Fintype.card V := by have := m.sizes; omega
  obtain ⟨u,_,he,hu⟩ := (m.ground (show r ≤ Fintype.card V by omega)).1
  have hn : lower V r *ᵥ u ≠ 0 := by
    intro hz
    rcases lt_max_iff.mp h with ha|hb
    · obtain ⟨t,ht⟩ := m.down_left hu ha
      simp [hz] at ht
    · obtain ⟨t,ht⟩ := m.down_right hu hb
      simp [hz] at ht
  have le := m.bound hr hn (m.descend he)
  refine ⟨le, fun hs => lt_of_le_of_ne le fun eq => ?_⟩
  obtain ⟨v,hv,hev,hsign⟩ := (m.ground hr).1
  obtain ⟨c,hc⟩ := m.proportional hr (show v ≠ 0 by intro hz; simp [hz] at hv)
    hev (show m.H (r+1) *ᵥ (lower V r *ᵥ u) = m.E (r+1) • (lower V r *ᵥ u) by
      rw [eq, m.descend he])
  obtain ⟨t,ht⟩ := m.down_left hu (lt_min_iff.mp hs).1
  obtain ⟨s,hs'⟩ := m.down_right hu (lt_min_iff.mp hs).2
  rw [← hc, Pi.smul_apply, smul_eq_mul, mul_left_comm] at ht hs'
  exact (not_lt.mpr (mul_nonneg (nonneg_of_mul_nonneg_left hs'.le (hsign s)) (hsign t).le)) ht

private lemma test_up {u : SpinSector V (r+1) → ℝ} (hr : r < Fintype.card V)
    (hu : ∀ s, 0 < marshallSign m.A s * u s) (t : SpinSector V r)
    (c : ℝ) (hc : ∀ s : SpinSector V (r+1), t.val ⊆ s.val → marshallSign m.A s = c) :
    0 < c * ((lower V r)ᵀ *ᵥ u) t := by
  rw [mulVec, dotProduct, Finset.mul_sum]
  apply sum_pos'
  · intro s _
    by_cases h : t.val ⊆ s.val
    · simpa [lower, h, hc s h] using (hu s).le
    · simp [lower, h]
  · obtain ⟨a,ha,_,ha'⟩ := exists_subsuperset_card_eq (subset_univ t.val)
      (show t.val.card ≤ r+1 by rw [show t.val.card = r from t.property]; omega)
      (by simpa using hr)
    let s : SpinSector V (r+1) := ⟨a,ha'⟩
    refine ⟨s, mem_univ _, ?_⟩
    have h : t.val ⊆ s.val := ha
    simpa [lower, h, hc s h] using hu s

private lemma sign_full (A : Finset V) {t : SpinSector V r}
    (ht : Aᶜ ⊆ t.val) : marshallSign A t = (-1 : ℝ)^(r - Aᶜ.card) := by
  have hd : t.val \ A = Aᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl]
    exact ⟨And.right, fun hx => ⟨ht (mem_compl.mpr hx),hx⟩⟩
  have := card_inter_add_card_sdiff t.val A
  rw [hd, show t.val.card = r from t.property] at this
  rw [marshallSign, show (t.val ∩ A).card = r - Aᶜ.card by omega]

private lemma up_left {u : SpinSector V (r+1) → ℝ} (hr : r < Fintype.card V)
    (hu : ∀ s, 0 < marshallSign m.A s * u s) (h : m.A.card ≤ r) :
    ∃ t, 0 < marshallSign m.A t * ((lower V r)ᵀ *ᵥ u) t := by
  obtain ⟨a,ha,_,ha'⟩ := exists_subsuperset_card_eq (subset_univ m.A) h (by simpa using hr.le)
  let t : SpinSector V r := ⟨a,ha'⟩
  refine ⟨t, m.test_up hr hu t _ fun s hs => ?_⟩
  rw [marshallSign, marshallSign, inter_eq_right.mpr (ha.trans hs),
    inter_eq_right.mpr (show m.A ⊆ t.val from ha)]

private lemma up_right {u : SpinSector V (r+1) → ℝ} (hr : r < Fintype.card V)
    (hu : ∀ s, 0 < marshallSign m.A s * u s) (h : m.Aᶜ.card ≤ r) :
    ∃ t, marshallSign m.A t * ((lower V r)ᵀ *ᵥ u) t < 0 := by
  obtain ⟨a,ha,_,ha'⟩ := exists_subsuperset_card_eq (subset_univ m.Aᶜ) h (by simpa using hr.le)
  let t : SpinSector V r := ⟨a,ha'⟩
  have ht := m.test_up hr hu t ((-1 : ℝ)^(r+1-m.Aᶜ.card))
    fun s hs => sign_full _ (t := s) (ha.trans hs)
  rw [show r+1-m.Aᶜ.card = r-m.Aᶜ.card+1 by omega, pow_succ, mul_neg_one,
    neg_mul, neg_pos] at ht
  exact ⟨t, by rw [sign_full _ (t := t) ha]; exact ht⟩

theorem up_nonzero (hr : r < Fintype.card V) (h : m.small ≤ r)
    {u : SpinSector V (r+1) → ℝ} (hu : ∀ s, 0 < marshallSign m.A s * u s) :
    (lower V r)ᵀ *ᵥ u ≠ 0 := by
  intro hz
  rcases min_le_iff.mp h with ha|hb
  · obtain ⟨t,ht⟩ := m.up_left hr hu ha
    simp [hz] at ht
  · obtain ⟨t,ht⟩ := m.up_right hr hu hb
    simp [hz] at ht

theorem reverse_step (hr : r < Fintype.card V) (h : m.small ≤ r) :
    m.E r ≤ m.E (r+1) ∧ (m.large ≤ r → m.E r < m.E (r+1)) := by
  obtain ⟨u,_,he,hu⟩ := (m.ground (show r+1 ≤ Fintype.card V from hr)).1
  have le := m.bound hr.le (m.up_nonzero hr h hu) (m.ascend he)
  refine ⟨le, fun hs => lt_of_le_of_ne le fun eq => ?_⟩
  obtain ⟨v,hv,hev,hsign⟩ := (m.ground hr.le).1
  obtain ⟨c,hc⟩ := m.proportional hr.le (show v ≠ 0 by intro hz; simp [hz] at hv)
    hev (show m.H r *ᵥ ((lower V r)ᵀ *ᵥ u) = m.E r • ((lower V r)ᵀ *ᵥ u) by
      rw [eq, m.ascend he])
  obtain ⟨t,ht⟩ := m.up_right hr hu (max_le_iff.mp hs).2
  obtain ⟨s,hs'⟩ := m.up_left hr hu (max_le_iff.mp hs).1
  rw [← hc, Pi.smul_apply, smul_eq_mul, mul_left_comm] at ht hs'
  exact (not_lt.mpr (mul_nonneg (nonneg_of_mul_nonneg_left hs'.le (hsign s)) (hsign t).le)) ht

theorem ordered : m.small ≤ m.large := min_le_max

/-- Smaller down-spin count means larger total spin on the highest-weight branch. -/
theorem strict {k : ℕ} (h : r < k) (hk : k ≤ m.small) : m.E k < m.E r := by
  induction k, h using Nat.le_induction with
  | base => exact (m.step (lt_of_lt_of_le hk m.ordered)).2 hk
  | succ k _ ih =>
    exact ((m.step (lt_of_lt_of_le hk m.ordered)).2 hk).trans (ih (Nat.le_of_succ_le hk))

/-- The absolute ground energy occurs in exactly the magnetizations between the
two fully polarized sublattice configurations. -/
theorem plateau (hr : r ≤ Fintype.card V) :
    m.E m.small ≤ m.E r ∧ (m.E r = m.E m.small ↔ m.small ≤ r ∧ r ≤ m.large) := by
  rcases lt_or_ge r m.small with h|h
  · have hh := m.strict h le_rfl
    exact ⟨hh.le, iff_of_false hh.ne' fun p => h.not_ge p.1⟩
  induction r, h using Nat.le_induction with
  | base => exact ⟨le_rfl, iff_of_true rfl ⟨le_rfl,m.ordered⟩⟩
  | succ r h ih =>
    obtain ⟨le,eq⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨le',lt⟩ := m.reverse_step hr h
    refine ⟨le.trans le', ?_⟩
    rcases lt_or_ge r m.large with a|a
    · exact iff_of_true ((le'.antisymm (m.step a).1).symm.trans (eq.mpr ⟨h,a.le⟩))
        ⟨by omega,a⟩
    · exact iff_of_false (le.trans_lt (lt a)).ne' (fun p => by omega)

/-- Highest weight in magnetization M/2 − r, i.e. annihilation by total raising.
The all-up sector has no outgoing raising operator. -/
def Highest : (r : ℕ) → (SpinSector V r → ℝ) → Prop
  | 0, _ => True
  | k+1, u => (lower V k)ᵀ *ᵥ u = 0

/-- Exact location of the highest weight, including for unbalanced graphs. -/
theorem highest_iff (hr : r ≤ Fintype.card V) {u : SpinSector V r → ℝ}
    (hu : u ≠ 0) (he : m.H r *ᵥ u = m.E r • u) :
    Highest r u ↔ r ≤ m.small := by
  cases r with
  | zero => simp [Highest]
  | succ k =>
    change (lower V k)ᵀ *ᵥ u = 0 ↔ _
    constructor
    · intro hz
      by_contra! h
      obtain ⟨v,_,hev,hv⟩ := (m.ground hr).1
      obtain ⟨c,hc⟩ := m.proportional hr hu he hev
      apply m.up_nonzero hr (by omega) hv
      rw [← hc, mulVec_smul, hz, smul_zero]
    · intro h
      by_contra hn
      exact (m.strict (Nat.lt_succ_self k) h).not_ge
        (m.bound (Nat.le_of_succ_le hr) hn (m.ascend he))


end Model
end
end QM.ManyBody.LiebMattis
