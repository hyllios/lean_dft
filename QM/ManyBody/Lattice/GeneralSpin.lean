/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.LiebMattis

/-!
# General-spin Marshall and Lieb–Mattis theorems

We use the symmetric tensor realization of spin n/2. Each site has n slots and each
edge contributes the sum of all slot exchanges (the dot product of the site spins).
Physical vectors are invariant under permutations of slots at each site.

## Main results

* `marshall` gives a physical ground vector with strict signs and sector simplicity.
* `lieb_mattis` orders the lowest levels at fixed spin by highest weights.
-/

namespace QM.ManyBody.LiebMattis.Model
open Finset Matrix Equiv Marshall QM.Finite
open scoped Pointwise
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (m : Model V)
variable {n r : ℕ}

abbrev Slots (V : Type*) (n : ℕ) := V × Fin n

/-- The physical spin-n/2 sector inside the tensor product of spin-half slots. -/
def Physical {K : Type*} (u : SpinSector (Slots V n) r → K) : Prop :=
  ∀ σ : Perm (Slots V n), (∀ x, (σ x).1 = x.1) → ∀ t, u (σ • t) = u t

/-- Number of down slots at a site, equal to s minus its magnetic quantum number. -/
def down (t : SpinSector (Slots V n) r) (x : V) :=
  (t.val.filter (fun y => y.1 = x)).card

variable [Nontrivial V] [NeZero n]

omit [Fintype V] in
private lemma slots_connected :
    (SimpleGraph.comap (Prod.fst : Slots V n → V) m.G).Connected := by
  let G := SimpleGraph.comap (Prod.fst : Slots V n → V) m.G
  have lift {x y : V} (p : m.G.Walk x y) (i j : Fin n) : G.Reachable (x,i) (y,j) := by
    induction p with
    | @nil x =>
      obtain ⟨z,hz⟩ := m.connected.preconnected.exists_adj_of_nontrivial x
      exact (show G.Adj (x,i) (z,i) from hz).reachable.trans
        (show G.Adj (z,i) (x,j) from hz.symm).reachable
    | @cons a b _ h _ ih => exact (show G.Adj (a,i) (b,i) from h).reachable.trans ih
  exact ⟨fun x y => lift (m.connected.preconnected x.1 y.1).some x.2 y.2⟩

/-- Expand Sₓ · Sᵧ as the sum over all slot pairs, once per undirected edge. -/
def expand (n : ℕ) [NeZero n] : Model (Slots V n) where
  G := SimpleGraph.comap Prod.fst m.G
  A := m.A ×ˢ univ
  J x y := m.J x.1 y.1
  connected := m.slots_connected
  bip x y h := by simpa using m.bip x.1 y.1 h
  pos x y h := m.pos _ _ h

omit [Fintype V] in
theorem signs (t : SpinSector (Slots V n) r) :
    marshallSign (m.expand n).A t = (-1 : ℝ) ^ (∑ x ∈ m.A, down t x) := by
  unfold down marshallSign
  rw [sum_card_fiberwise_eq_card_filter t.val m.A Prod.fst]
  have h : t.val ∩ (m.expand n).A = t.val.filter (fun p => p.1 ∈ m.A) := by
    ext p
    simp [expand]
  rw [h]

private lemma invariant (σ : Perm (Slots V n)) (hσ : ∀ x, (σ x).1 = x.1)
    (s t : SpinSector (Slots V n) r) :
    (m.expand n).H r (σ • s) (σ • t) = (m.expand n).H r s t := by
  classical
  symm
  unfold H heisenberg
  apply sum_equiv (σ.prodCongr σ)
  · intro p
    simp [spinBonds, expand, SimpleGraph.comap_adj, hσ]
  · intro p _
    have key : σ * swap p.1 p.2 = swap (σ p.1) (σ p.2) * σ := by
      exact mul_swap_eq_swap_mul _ _ _
    have iff' : σ • t = swap (σ p.1) (σ p.2) • (σ • s) ↔ t = swap p.1 p.2 • s := by
      rw [← mul_smul, ← key, mul_smul]
      exact (MulAction.toPerm σ).injective.eq_iff
    have st : σ • s = σ • t ↔ s = t := (MulAction.toPerm σ).injective.eq_iff
    rcases p with ⟨x,y⟩
    simp [expand, hσ, spinHalfBond, iff', st] at *

theorem action (σ : Perm (Slots V n)) (hσ : ∀ x, (σ x).1 = x.1)
    (u : SpinSector (Slots V n) r → ℝ) (s : SpinSector (Slots V n) r) :
    ((m.expand n).H r *ᵥ u) (σ • s) =
      ((m.expand n).H r *ᵥ (fun t => u (σ • t))) s := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp (MulAction.toPerm σ)]
  exact sum_congr rfl fun t _ => congrArg (· * u (σ • t)) (m.invariant σ hσ s t)

theorem preserves {u : SpinSector (Slots V n) r → ℝ} (hu : Physical u) :
    Physical ((m.expand n).H r *ᵥ u) := by
  intro σ hσ t
  rw [m.action σ hσ, funext (hu σ hσ)]
omit [Fintype V] in
private lemma sign_invariant (σ : Perm (Slots V n)) (hσ : ∀ x, (σ x).1 = x.1)
    (t : SpinSector (Slots V n) r) :
    marshallSign (m.expand n).A (σ • t) = marshallSign (m.expand n).A t := by
  have ha : σ • (m.expand n).A = (m.expand n).A := by
    ext x
    obtain ⟨y,rfl⟩ := σ.surjective x
    rw [mem_smul_finset]
    simp [Perm.smul_def, expand, hσ]
  rw [marshallSign, marshallSign, Set.powersetCard.coe_smul,
    ← ha, ← smul_finset_inter, card_smul_finset, ha]

private theorem physical_ground (hr : r ≤ Fintype.card (Slots V n))
    {u : SpinSector (Slots V n) r → ℝ} (hn : u ⬝ᵥ u = 1)
    (he : (m.expand n).H r *ᵥ u = (m.expand n).E r • u)
    (hu : ∀ s, 0 < marshallSign (m.expand n).A s * u s) : Physical u := by
  intro σ hσ
  have hnz : u ≠ 0 := by intro hz; simp [hz] at hn
  obtain ⟨c,hc⟩ := (m.expand n).proportional hr hnz he
    (v := fun t => u (σ • t)) (by
      funext t
      rw [← m.action σ hσ, he]
      rfl)
  let f := fun t => marshallSign (m.expand n).A t * u t
  have := spinSector_nonempty hr
  have hp : 0 < ∑ t, f t := sum_pos (fun t _ => hu t) univ_nonempty
  have eq : c * (∑ t, f t) = 1 * (∑ t, f t) := by
    rw [one_mul, Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm σ) f)
    apply sum_congr rfl
    intro t _
    change c * (_ * u t) = marshallSign (m.expand n).A (σ • t) * u (σ • t)
    rw [m.sign_invariant σ hσ, mul_left_comm, show c * u t = u (σ • t) from congrFun hc t]
  rw [mul_right_cancel₀ hp.ne' eq, one_smul] at hc
  exact fun t => congrFun hc.symm t
/-- Marshall sign and uniqueness for spin n/2. Simplicity even holds in the ambient
slot space, so in particular on the physical subspace containing this eigenvector. -/
theorem marshall (hr : r ≤ Fintype.card V * n) :
    let M := m.expand n
    (∃ u : SpinSector (Slots V n) r → ℝ, Physical u ∧ u ⬝ᵥ u = 1 ∧
      M.H r *ᵥ u = M.E r • u ∧
      ∀ t, 0 < (-1 : ℝ) ^ (∑ x ∈ m.A, down t x) * u t) ∧
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix (M.H r)).mulVecLin
      (M.E r : ℂ)) = 1 := by
  have h : r ≤ Fintype.card (Slots V n) := by simpa [Slots] using hr
  obtain ⟨⟨u,hn,he,hu⟩,hd⟩ := (m.expand n).ground h
  exact ⟨⟨u,m.physical_ground h hn he hu,hn,he,fun t => by rw [← m.signs]; exact hu t⟩,hd⟩

theorem small_expand : (m.expand n).small = m.small * n := by
  simp only [small, expand, card_product, card_univ, Fintype.card_fin, card_compl, Slots,
    Fintype.card_prod]
  rw [← Nat.sub_mul, (show Monotone (fun k : ℕ => k * n) from
    fun _ _ h => Nat.mul_le_mul_right n h).map_min]

theorem large_expand : (m.expand n).large = m.large * n := by
  simp only [large, expand, card_product, card_univ, Fintype.card_fin, card_compl, Slots,
    Fintype.card_prod]
  rw [← Nat.sub_mul, (show Monotone (fun k : ℕ => k * n) from
    fun _ _ h => Nat.mul_le_mul_right n h).map_max]

/-- Magnetization of r down slots among N slots. -/
def weight (N r : ℕ) : ℝ := (N : ℝ) / 2 - r

/-- S⁻S⁺, with zero action at the top. -/
def ladder : (r : ℕ) → (SpinSector V r → ℝ) → (SpinSector V r → ℝ)
  | 0, _ => 0
  | k+1, u => lower V k *ᵥ ((lower V k)ᵀ *ᵥ u)

/-- Total spin squared, S⁻S⁺ + Sᶻ(Sᶻ + 1). -/
def casimir (u : SpinSector V r → ℝ) :=
  let z := weight (Fintype.card V) r
  ladder r u + (z * (z+1)) • u

omit [Nontrivial V] in
theorem casimir_iff (u : SpinSector V r → ℝ) :
    let z := weight (Fintype.card V) r
    casimir u = (z * (z+1)) • u ↔ Highest r u := by
  simp only [casimir, add_eq_right]
  cases r with
  | zero => simp [ladder, Highest]
  | succ k =>
    simp only [ladder, Highest]
    refine ⟨fun h => dotProduct_self_eq_zero.mp ?_, fun h => by rw [h, mulVec_zero]⟩
    have eq := congrArg (fun v => u ⬝ᵥ v) h
    simpa only [dotProduct_mulVec, dotProduct_zero, mulVec_transpose] using eq

/-- Spectrum at spin z = N/2 − r in its top magnetic component. -/
def levels (m : Model V) (n r : ℕ) [NeZero n] : Set ℝ :=
  {e | ∃ u : SpinSector (Slots V n) r → ℝ, Physical u ∧ u ≠ 0 ∧
    (m.expand n).H r *ᵥ u = e • u ∧
    let z := weight (Fintype.card (Slots V n)) r
    casimir u = (z * (z+1)) • u}

theorem lowest (hr : r ≤ m.small * n) :
    IsLeast (m.levels n r) ((m.expand n).E r) := by
  let M := m.expand n
  rw [← m.small_expand] at hr
  have hb : r ≤ Fintype.card (Slots V n) := by have := M.sizes; change r ≤ M.small at hr; omega
  obtain ⟨u,hp,hn,he,_⟩ := (m.marshall (n := n) (by simpa [Slots] using hb :
    r ≤ Fintype.card V * n)).1
  have hu : u ≠ 0 := by intro hz; simp [hz] at hn
  refine ⟨⟨u,hp,hu,he,(casimir_iff u).mpr ((M.highest_iff hb hu he).mpr hr)⟩, ?_⟩
  rintro e ⟨v,_,hv,hve,_⟩
  exact M.bound hb hv hve

/-- Strict Lieb–Mattis ordering for every spin at or above the imbalance.
The two least energies are attained by physical total-spin eigenvectors. -/
theorem lieb_mattis {k : ℕ} (h : r < k) (hk : k ≤ m.small * n) :
    IsLeast (m.levels n k) ((m.expand n).E k) ∧
    IsLeast (m.levels n r) ((m.expand n).E r) ∧
    (m.expand n).E k < (m.expand n).E r := by
  exact ⟨m.lowest hk, m.lowest (h.le.trans hk),
    (m.expand n).strict h (by rw [m.small_expand]; exact hk)⟩

omit [Nontrivial V] in
/-- The imbalance spin is n/2 times the difference in sublattice sizes. -/
theorem imbalance (n : ℕ) :
    weight (Fintype.card (Slots V n)) (m.small * n) =
      (n : ℝ) / 2 * (↑m.large - ↑m.small) := by
  simp only [weight, Slots, Fintype.card_prod, Fintype.card_fin, ← m.sizes]
  push_cast
  ring
/-- Exact ground multiplet. Its only highest weight is at the imbalance spin. -/
theorem ground_spin (hr : r ≤ Fintype.card V * n) :
    let M := m.expand n
    let e := M.E (m.small * n)
    e ≤ M.E r ∧
    (M.E r = e ↔ m.small * n ≤ r ∧ r ≤ m.large * n) ∧
    (e ∈ m.levels n r ↔ r = m.small * n) := by
  let M := m.expand n
  have hb : r ≤ Fintype.card (Slots V n) := by simpa [Slots] using hr
  obtain ⟨le,eq⟩ := M.plateau hb
  unfold M at le eq
  rw [m.small_expand] at le
  rw [m.small_expand, m.large_expand] at eq
  refine ⟨le,eq,?_,?_⟩
  · rintro ⟨u,_,hu,he,hc⟩
    have e := (M.bound hb hu he).antisymm le
    rw [← e] at he
    have ht := (M.highest_iff hb hu he).mp ((casimir_iff u).mp hc)
    exact (ht.trans_eq m.small_expand).antisymm (eq.mp e).1
  · rintro rfl
    exact (m.lowest (n := n) le_rfl).1

end
end QM.ManyBody.LiebMattis.Model
