/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Wavefunction.SlaterCondon
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The exponential ansatz

Fix a reference determinant `Φ_S`. The cluster space `𝔗` (`clusterSpace S`) is the span of the
excitation strings `c_{a₁}† ⋯ c_{a_k}† c_{i_k} ⋯ c_{i₁}` (`k ≥ 1`, every `a` virtual, every `i`
occupied). Each string is a product of commuting single excitations `c_a† c_i` (`excString_eq`).

1. `𝔗` is a commutative algebra of nilpotent operators, `T ^ (|S| + 1) = 0`, so `e^T` is the finite
   sum `IsNilpotent.exp`. Nilpotency comes from the filtration `filt S k` of number-conserving
   operators that remove at least `k` electrons from the reference orbitals.
2. **Čížek's exponential ansatz.** `T ↦ e^T Φ_S` is a bijection from `𝔗` onto the intermediately
   normalized `|S|`-electron states (`⟨Φ_S, Ψ⟩ = 1`). Surjectivity solves `e^T = 1 + C` order by
   order in the filtration (no logarithm is needed). Injectivity uses that `𝔗` commutes with the
   virtual creators and occupied annihilators, which reach every determinant from `Φ_S`.
3. **Untruncated coupled cluster is full CI.** `e^T Φ_S` is an eigenvector of a number-conserving
   `H` with eigenvalue `E` exactly when `⟨Φ_S, e^{-T} H e^T Φ_S⟩ = E` and
   `⟨Φ_U, e^{-T} H e^T Φ_S⟩ = 0` for every other `|S|`-electron determinant `Φ_U`.

## Main definitions

* `excString a i`, `IsExcitation S`, `clusterSpace S`: excitation operators and the cluster space.
* `filt S k`: the filtration by the number of holes.
* `intermediateStates S`: the intermediately normalized `|S|`-electron states.

## Main results

* `clusterSpace_commute`, `pow_card_succ_eq_zero`: cluster operators commute and are nilpotent.
* `exp_bijOn`: the exponential ansatz is a bijection.
* `exp_eigen_iff`: the coupled-cluster equations are equivalent to the eigenvalue problem.
-/

namespace QM.ManyBody

open Matrix Finset

variable {M : ℕ}

/-! ### Excitation strings -/

/-- The excitation string `c_{a 0}† ⋯ c_{a (k-1)}† c_{i (k-1)} ⋯ c_{i 0}`. -/
noncomputable def excString {k : ℕ} (a i : Fin k → Fin M) : FockOp M :=
  (List.ofFn fun m => cre (a m)).prod * ((List.ofFn fun m => ann (i m)).reverse).prod

lemma ann_commute_hop {j a i : Fin M} (hja : j ≠ a) : Commute (ann j) (cre a * ann i) := by
  change ann j * (cre a * ann i) = cre a * ann i * ann j
  rw [← mul_assoc, ann_mul_cre_eq, ite_eq_right hja, zero_sub, neg_mul, mul_assoc,
    ann_mul_ann_eq j i]
  noncomm_ring

/-- **An excitation string is a product of single excitations**:
`c_{a₀}† ⋯ c_{a_{k-1}}† c_{i_{k-1}} ⋯ c_{i₀} = (c_{a₀}† c_{i₀}) ⋯ (c_{a_{k-1}}† c_{i_{k-1}})`
when no created orbital is annihilated. -/
theorem excString_eq {k : ℕ} {a i : Fin k → Fin M} (h : ∀ m m', i m ≠ a m') :
    excString a i = (List.ofFn fun m => cre (a m) * ann (i m)).prod := by
  induction k with
  | zero => simp [excString]
  | succ k ih =>
    have ih' := ih (a := fun m => a m.succ) (i := fun m => i m.succ) (fun m m' => h _ _)
    rw [excString] at ih' ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    have hc : Commute (ann (i 0))
        (List.ofFn fun m : Fin k => cre (a m.succ) * ann (i m.succ)).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
        exact ann_commute_hop (h 0 m.succ)
    rw [← ih'] at hc
    calc cre (a 0) * (List.ofFn fun m : Fin k => cre (a m.succ)).prod *
          (((List.ofFn fun m : Fin k => ann (i m.succ)).reverse).prod * ann (i 0))
        = cre (a 0) * ((List.ofFn fun m : Fin k => cre (a m.succ)).prod *
          ((List.ofFn fun m : Fin k => ann (i m.succ)).reverse).prod * ann (i 0)) := by
          simp only [mul_assoc]
      _ = cre (a 0) * (ann (i 0) * ((List.ofFn fun m : Fin k => cre (a m.succ)).prod *
          ((List.ofFn fun m : Fin k => ann (i m.succ)).reverse).prod)) := by rw [hc.eq]
      _ = _ := by rw [ih']; simp only [List.prod_cons, mul_assoc]


/-! ### The cluster space -/

/-- `X` is an excitation operator of the reference `S`: a string
`c_{a₁}† ⋯ c_{a_k}† c_{i_k} ⋯ c_{i₁}` with `k ≥ 1`, every `a` virtual (`∉ S`) and every `i`
occupied (`∈ S`). -/
def IsExcitation (S : Finset (Fin M)) (X : FockOp M) : Prop :=
  ∃ k, 0 < k ∧ ∃ a i : Fin k → Fin M, (∀ m, a m ∉ S) ∧ (∀ m, i m ∈ S) ∧ X = excString a i

/-- The cluster space `𝔗`, the span of the excitation operators of `S`. -/
noncomputable def clusterSpace (S : Finset (Fin M)) : Submodule ℂ (FockOp M) :=
  Submodule.span ℂ {X | IsExcitation S X}

variable {S : Finset (Fin M)}

lemma IsExcitation.eq_prod {X : FockOp M} (h : IsExcitation S X) :
    ∃ k, 0 < k ∧ ∃ a i : Fin k → Fin M, (∀ m, a m ∉ S) ∧ (∀ m, i m ∈ S) ∧
      X = (List.ofFn fun m => cre (a m) * ann (i m)).prod := by
  obtain ⟨k, hk, a, i, ha, hi, rfl⟩ := h
  exact ⟨k, hk, a, i, ha, hi, excString_eq fun m m' h => ha m' (by rw [← h]; exact hi m)⟩

lemma isExcitation_prod {k : ℕ} (hk : 0 < k) {a i : Fin k → Fin M} (ha : ∀ m, a m ∉ S)
    (hi : ∀ m, i m ∈ S) : IsExcitation S (List.ofFn fun m => cre (a m) * ann (i m)).prod :=
  ⟨k, hk, a, i, ha, hi, (excString_eq fun m m' h => ha m' (by rw [← h]; exact hi m)).symm⟩

lemma isExcitation_hop {a i : Fin M} (ha : a ∉ S) (hi : i ∈ S) :
    IsExcitation S (cre a * ann i) := by
  have := isExcitation_prod (S := S) (k := 1) one_pos (a := fun _ => a) (i := fun _ => i)
    (fun _ => ha) (fun _ => hi)
  simpa using this

lemma hop_mem_clusterSpace {a i : Fin M} (ha : a ∉ S) (hi : i ∈ S) :
    cre a * ann i ∈ clusterSpace S :=
  Submodule.subset_span (isExcitation_hop ha hi)

/-- Single excitations commute. -/
lemma hop_commute {a b i j : Fin M} (ha : a ∉ S) (hb : b ∉ S) (hi : i ∈ S) (hj : j ∈ S) :
    Commute (cre a * ann i) (cre b * ann j) := by
  have hib : i ≠ b := fun h => hb (h ▸ hi)
  have hja : j ≠ a := fun h => ha (h ▸ hj)
  change cre a * ann i * (cre b * ann j) = cre b * ann j * (cre a * ann i)
  calc cre a * ann i * (cre b * ann j) = cre a * (ann i * (cre b * ann j)) := mul_assoc _ _ _
    _ = cre a * (cre b * ann j * ann i) := by rw [(ann_commute_hop hib).eq]
    _ = (cre a * cre b) * (ann j * ann i) := by noncomm_ring
    _ = (-(cre b * cre a)) * (-(ann i * ann j)) := by
        rw [cre_mul_cre_eq a b, ann_mul_ann_eq j i]
    _ = cre b * (cre a * ann i * ann j) := by noncomm_ring
    _ = cre b * (ann j * (cre a * ann i)) := by rw [(ann_commute_hop hja).eq]
    _ = cre b * ann j * (cre a * ann i) := (mul_assoc _ _ _).symm

lemma IsExcitation.commute {X Y : FockOp M} (hX : IsExcitation S X) (hY : IsExcitation S Y) :
    Commute X Y := by
  obtain ⟨k, -, a, i, ha, hi, rfl⟩ := hX.eq_prod
  obtain ⟨l, -, b, j, hb, hj, rfl⟩ := hY.eq_prod
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hy
  exact hop_commute (ha m) (hb n) (hi m) (hj n)

/-- **Cluster operators commute.** -/
theorem clusterSpace_commute {X Y : FockOp M} (hX : X ∈ clusterSpace S)
    (hY : Y ∈ clusterSpace S) : Commute X Y := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    induction hY using Submodule.span_induction with
    | mem y hy => exact hx.commute hy
    | zero => exact Commute.zero_right _
    | add y z _ _ h1 h2 => exact h1.add_right h2
    | smul c y _ h => exact h.smul_right c
  | zero => exact Commute.zero_left _
  | add x z _ _ h1 h2 => exact h1.add_left h2
  | smul c x _ h => exact h.smul_left c

lemma IsExcitation.mul {X Y : FockOp M} (hX : IsExcitation S X) (hY : IsExcitation S Y) :
    IsExcitation S (X * Y) := by
  obtain ⟨k, hk, a, i, ha, hi, rfl⟩ := hX.eq_prod
  obtain ⟨l, -, b, j, hb, hj, rfl⟩ := hY.eq_prod
  have h := isExcitation_prod (S := S) (Nat.add_pos_left hk l) (a := Fin.append a b)
    (i := Fin.append i j) (fun m => Fin.addCases (fun m => by simpa using ha m)
      (fun m => by simpa using hb m) m)
    (fun m => Fin.addCases (fun m => by simpa using hi m) (fun m => by simpa using hj m) m)
  convert h using 1
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 1
  congr 1
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m <;> simp

/-- The cluster space is closed under multiplication. -/
theorem mul_mem_clusterSpace {X Y : FockOp M} (hX : X ∈ clusterSpace S)
    (hY : Y ∈ clusterSpace S) : X * Y ∈ clusterSpace S := by
  have h := Submodule.mul_mem_mul hX hY
  rw [clusterSpace, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Submodule.subset_span (IsExcitation.mul hx hy)

lemma pow_mem_clusterSpace {X : FockOp M} (hX : X ∈ clusterSpace S) {n : ℕ} (hn : 0 < n) :
    X ^ n ∈ clusterSpace S := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using hX
    · rw [pow_succ]; exact mul_mem_clusterSpace (ih hn') hX

/-! ### Filtration by the number of holes -/

/-- The operators that conserve the particle number and remove at least `k` electrons from the
reference orbitals `S`. -/
def filt (S : Finset (Fin M)) (k : ℕ) : Submodule ℂ (FockOp M) where
  carrier := {X | ∀ T R, X T R ≠ 0 → T.card = R.card ∧ (T ∩ S).card + k ≤ (R ∩ S).card}
  add_mem' {X Y} hX hY T R h := by
    by_cases hx : X T R = 0
    · exact hY T R (by rwa [Matrix.add_apply, hx, zero_add] at h)
    · exact hX T R hx
  zero_mem' _ _ h := absurd rfl h
  smul_mem' c X hX T R h := hX T R (right_ne_zero_of_mul h)

lemma mem_filt {k : ℕ} {X : FockOp M} :
    X ∈ filt S k ↔ ∀ T R, X T R ≠ 0 → T.card = R.card ∧ (T ∩ S).card + k ≤ (R ∩ S).card :=
  Iff.rfl

lemma one_mem_filt : (1 : FockOp M) ∈ filt S 0 := by
  intro T R h
  have : T = R := by by_contra hc; exact h (Matrix.one_apply_ne hc)
  subst this
  simp

lemma filt_anti {k l : ℕ} (h : k ≤ l) : filt S l ≤ filt S k := fun X hX T R hT => by
  obtain ⟨h1, h2⟩ := hX T R hT
  exact ⟨h1, by omega⟩

lemma mul_mem_filt {k l : ℕ} {X Y : FockOp M} (hX : X ∈ filt S k) (hY : Y ∈ filt S l) :
    X * Y ∈ filt S (k + l) := by
  intro T R h
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := hX T U (left_ne_zero_of_mul hU)
  obtain ⟨h3, h4⟩ := hY U R (right_ne_zero_of_mul hU)
  exact ⟨h1.trans h3, by omega⟩

lemma eq_zero_of_mem_filt {k : ℕ} (hk : S.card < k) {X : FockOp M} (hX : X ∈ filt S k) :
    X = 0 := by
  ext T R
  by_contra h
  have h1 := (hX T R h).2
  have h2 := card_le_card (inter_subset_right (s₁ := R) (s₂ := S))
  rw [Matrix.zero_apply] at h
  omega

lemma hop_mem_filt {a i : Fin M} (ha : a ∉ S) (hi : i ∈ S) : cre a * ann i ∈ filt S 1 := by
  intro T R h
  obtain ⟨hiR, hp, hT⟩ := hop_support h
  have hai : a ≠ i := fun h => ha (h ▸ hi)
  have haR : a ∉ R := by tauto
  have hT' : T = insert a (R.erase i) := Finset.ext fun x => by
    rw [hT x, mem_insert, mem_erase]; tauto
  have h1 : T ∩ S = (R ∩ S).erase i := Finset.ext fun x => by
    rw [hT', mem_inter, mem_insert, mem_erase, mem_erase, mem_inter]
    constructor
    · rintro ⟨rfl | ⟨hx, hxR⟩, hxS⟩
      · exact absurd hxS ha
      · exact ⟨hx, hxR, hxS⟩
    · rintro ⟨hx, hxR, hxS⟩
      exact ⟨Or.inr ⟨hx, hxR⟩, hxS⟩
  have hiRS : i ∈ R ∩ S := mem_inter.2 ⟨hiR, hi⟩
  refine ⟨?_, ?_⟩
  · rw [hT', card_insert_of_notMem (fun h => haR (mem_of_mem_erase h)), card_erase_of_mem hiR]
    have := card_pos.2 ⟨i, hiR⟩
    omega
  · rw [h1, card_erase_of_mem hiRS]
    have := card_pos.2 ⟨i, hiRS⟩
    omega

lemma prod_mem_filt {k : ℕ} {f : Fin k → FockOp M} (hf : ∀ m, f m ∈ filt S 1) :
    (List.ofFn f).prod ∈ filt S k := by
  induction k with
  | zero => simpa using one_mem_filt
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have := mul_mem_filt (hf 0) (ih fun m => hf m.succ)
    rwa [add_comm] at this

lemma clusterSpace_le_filt : clusterSpace S ≤ filt S 1 := by
  refine Submodule.span_le.2 fun X hX => ?_
  obtain ⟨k, hk, a, i, ha, hi, rfl⟩ := hX.eq_prod
  exact filt_anti hk (prod_mem_filt fun m => hop_mem_filt (ha m) (hi m))

lemma pow_mem_filt {k : ℕ} {X : FockOp M} (hX : X ∈ filt S k) (n : ℕ) :
    X ^ n ∈ filt S (n * k) := by
  induction n with
  | zero => simpa using one_mem_filt
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_filt ih hX

/-- **Cluster operators are nilpotent**: `T ^ (|S| + 1) = 0`. -/
theorem pow_card_succ_eq_zero {T : FockOp M} (hT : T ∈ clusterSpace S) :
    T ^ (S.card + 1) = 0 :=
  eq_zero_of_mem_filt (k := (S.card + 1) * 1) (by omega)
    (pow_mem_filt (clusterSpace_le_filt hT) _)

lemma isNilpotent_of_mem {T : FockOp M} (hT : T ∈ clusterSpace S) : IsNilpotent T :=
  ⟨_, pow_card_succ_eq_zero hT⟩


/-! ### The exponential of a cluster operator -/

open IsNilpotent

lemma qsmul_mem_submodule (p : Submodule ℂ (FockOp M)) (q : ℚ) {X : FockOp M} (hX : X ∈ p) :
    q • X ∈ p :=
  Submodule.smul_of_tower_mem p q hX

lemma pow_card_add_two_eq_zero {T : FockOp M} (hT : T ∈ clusterSpace S) :
    T ^ (S.card + 2) = 0 := by
  rw [_root_.pow_succ, pow_card_succ_eq_zero hT, zero_mul]

/-- `e^R - 1 - R = Σ_{n < |S|} R^{n+2} / (n+2)!`. -/
lemma exp_sub_one_sub {R : FockOp M} (hR : R ∈ clusterSpace S) :
    exp R - 1 - R = ∑ n ∈ range S.card, ((n + 2).factorial : ℚ)⁻¹ • R ^ (n + 2) := by
  rw [exp_eq_sum (pow_card_add_two_eq_zero hR), Finset.sum_range_succ', Finset.sum_range_succ']
  simp

lemma exp_sub_one_sub_mem_clusterSpace {R : FockOp M} (hR : R ∈ clusterSpace S) :
    exp R - 1 - R ∈ clusterSpace S := by
  rw [exp_sub_one_sub hR]
  exact Submodule.sum_mem _ fun n _ =>
    qsmul_mem_submodule _ _ (pow_mem_clusterSpace hR (by omega))

lemma exp_sub_one_sub_mem_filt {R : FockOp M} (hR : R ∈ clusterSpace S) {m : ℕ}
    (hRm : R ∈ filt S m) : exp R - 1 - R ∈ filt S (2 * m) := by
  rw [exp_sub_one_sub hR]
  refine Submodule.sum_mem _ fun n _ => qsmul_mem_submodule _ _ ?_
  exact filt_anti (by nlinarith) (pow_mem_filt hRm (n + 2))

lemma exp_sub_one_mem_clusterSpace {T : FockOp M} (hT : T ∈ clusterSpace S) :
    exp T - 1 ∈ clusterSpace S := by
  have := add_mem (exp_sub_one_sub_mem_clusterSpace hT) hT
  rwa [sub_add_cancel] at this

lemma exp_sub_one_mem_filt {T : FockOp M} (hT : T ∈ clusterSpace S) :
    exp T - 1 ∈ filt S 1 :=
  clusterSpace_le_filt (exp_sub_one_mem_clusterSpace hT)

lemma exp_mem_filt {T : FockOp M} (hT : T ∈ clusterSpace S) : exp T ∈ filt S 0 := by
  have := add_mem (filt_anti (Nat.zero_le 1) (exp_sub_one_mem_filt hT)) one_mem_filt
  rwa [sub_add_cancel] at this

/-- Every `1 + C` with `C ∈ 𝔗` is an exponential `e^T`, `T ∈ 𝔗`. -/
theorem exists_exp_eq_one_add {C : FockOp M} (hC : C ∈ clusterSpace S) :
    ∃ T ∈ clusterSpace S, exp T = 1 + C := by
  have key : ∀ m : ℕ, ∃ T ∈ clusterSpace S, 1 + C - exp T ∈ filt S (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, zero_mem _, by simpa using clusterSpace_le_filt hC⟩
    | succ m ih =>
      obtain ⟨T, hT, hR⟩ := ih
      generalize hRdef : 1 + C - exp T = R at hR
      have hRT : R ∈ clusterSpace S := by
        rw [← hRdef, show 1 + C - exp T = C - (exp T - 1) by abel]
        exact sub_mem hC (exp_sub_one_mem_clusterSpace hT)
      refine ⟨T + R, add_mem hT hRT, ?_⟩
      rw [exp_add_of_commute (clusterSpace_commute hT hRT) (isNilpotent_of_mem hT)
        (isNilpotent_of_mem hRT), show 1 + C = R + exp T by rw [← hRdef]; abel,
        show R + exp T - exp T * exp R = -((exp T - 1) * R) - exp T * (exp R - 1 - R) by
          noncomm_ring]
      refine sub_mem (neg_mem ?_) ?_
      · exact filt_anti (by omega) (mul_mem_filt (exp_sub_one_mem_filt hT) hR)
      · exact filt_anti (by omega)
          (mul_mem_filt (exp_mem_filt hT) (exp_sub_one_sub_mem_filt hRT hR))
  obtain ⟨T, hT, h⟩ := key S.card
  exact ⟨T, hT, (sub_eq_zero.1 (eq_zero_of_mem_filt (by omega) h)).symm⟩

/-- `e^D = 1` forces `D = 0` on the cluster space. -/
theorem eq_zero_of_exp_eq_one {D : FockOp M} (hD : D ∈ clusterSpace S) (h : exp D = 1) :
    D = 0 := by
  have key : ∀ m : ℕ, D ∈ filt S (m + 1) := by
    intro m
    induction m with
    | zero => exact clusterSpace_le_filt hD
    | succ m ih =>
      have := neg_mem (exp_sub_one_sub_mem_filt hD ih)
      rw [h, sub_self, zero_sub, neg_neg] at this
      exact filt_anti (by omega) this
  exact eq_zero_of_mem_filt (by omega) (key S.card)


/-! ### Reaching determinants from the reference -/

lemma card_sdiff_eq_of_card_eq {U : Finset (Fin M)} (h : U.card = S.card) :
    (U \ S).card = (S \ U).card := by
  have h1 := card_sdiff_add_card_inter U S
  have h2 := card_sdiff_add_card_inter S U
  rw [inter_comm] at h2
  omega

/-- Every determinant with `|S|` electrons other than `Φ_S` is a nonzero multiple of `X Φ_S` for
some `X ∈ 𝔗`. -/
theorem exists_mem_clusterSpace_mulVec (n : ℕ) :
    ∀ U : Finset (Fin M), U.card = S.card → (U \ S).card = n + 1 →
      ∃ X ∈ clusterSpace S, ∃ c : ℂ, c ≠ 0 ∧ X *ᵥ Pi.single S 1 = c • Pi.single U 1 := by
  induction n with
  | zero | succ n ih =>
    intro U hU hn
    obtain ⟨a, haU⟩ := card_pos.1 (by omega : 0 < (U \ S).card)
    obtain ⟨i, hiS⟩ := card_pos.1
      (by rw [← card_sdiff_eq_of_card_eq hU]; omega : 0 < (S \ U).card)
    rw [mem_sdiff] at haU hiS
    have hiU' : i ∉ U.erase a := fun h => hiS.2 (mem_of_mem_erase h)
    set U' := insert i (U.erase a) with hU'
    have hU'card : U'.card = S.card := by
      rw [hU', card_insert_of_notMem hiU', card_erase_of_mem haU.1]
      have := card_pos.2 ⟨a, haU.1⟩
      omega
    have hU'S : U' \ S = (U \ S).erase a := Finset.ext fun x => by
      simp only [hU', mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hx, hxU⟩, hxS⟩
        · exact absurd hiS.1 hxS
        · exact ⟨hx, hxU, hxS⟩
      · rintro ⟨hx, hxU, hxS⟩
        exact ⟨Or.inr ⟨hx, hxU⟩, hxS⟩
    have hcard : (U' \ S).card = (U \ S).card - 1 := by
      rw [hU'S, card_erase_of_mem (mem_sdiff.2 haU)]
    have hstep : (cre a * ann i) *ᵥ Pi.single U' 1 =
        (jwSign a (U.erase a) * jwSign i (U.erase a)) • Pi.single U 1 := by
      rw [hop_mulVec_single, hU', erase_insert hiU', insert_erase haU.1,
        ite_eq_left ⟨mem_insert_self _ _, notMem_erase a U⟩]
    have hc : jwSign a (U.erase a) * jwSign i (U.erase a) ≠ 0 :=
      mul_ne_zero (jwSign_ne_zero _ _) (jwSign_ne_zero _ _)
    have hE := hop_mem_clusterSpace (S := S) haU.2 hiS.1
    first
    | (have hUS : U' = S := eq_of_subset_of_card_le
          (fun x hx => by
            by_contra hxS
            have : (U' \ S).card ≠ 0 := card_ne_zero.2 ⟨x, mem_sdiff.2 ⟨hx, hxS⟩⟩
            omega)
          hU'card.ge
       refine ⟨_, hE, _, hc, ?_⟩
       rw [← hUS, hstep])
    | (obtain ⟨X, hX, c, hc0, hXc⟩ := ih U' hU'card (by omega)
       refine ⟨_, mul_mem_clusterSpace hE hX, _, mul_ne_zero hc0 hc, ?_⟩
       rw [← Matrix.mulVec_mulVec, hXc, Matrix.mulVec_smul, hstep, smul_smul])

lemma clusterSpace_commute_of {Y : FockOp M}
    (hY : ∀ a i, a ∉ S → i ∈ S → Commute (cre a * ann i) Y) {X : FockOp M}
    (hX : X ∈ clusterSpace S) : Commute X Y := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, -, a, i, ha, hi, rfl⟩ := hx.eq_prod
    exact Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hx
      exact hY _ _ (ha m) (hi m)
  | zero => exact Commute.zero_left _
  | add x z _ _ h1 h2 => exact h1.add_left h2
  | smul c x _ h => exact h.smul_left c

lemma hop_commute_cre {a b j : Fin M} (hja : j ≠ a) : Commute (cre b * ann j) (cre a) := by
  change cre b * ann j * cre a = cre a * (cre b * ann j)
  rw [mul_assoc, ann_mul_cre_eq, ite_eq_right hja, zero_sub, mul_neg, ← mul_assoc,
    cre_mul_cre_eq b a]
  noncomm_ring

/-- Every determinant is reached from `Φ_S` by an operator commuting with `𝔗`. -/
theorem exists_commute_mulVec (n : ℕ) :
    ∀ R : Finset (Fin M), (R \ S).card + (S \ R).card = n →
      ∃ Y : FockOp M, (∀ X ∈ clusterSpace S, Commute X Y) ∧
        ∃ c : ℂ, c ≠ 0 ∧ Y *ᵥ Pi.single S 1 = c • Pi.single R 1 := by
  induction n with
  | zero =>
    intro R hR
    have h1 : R \ S = ∅ := card_eq_zero.1 (by omega)
    have h2 : S \ R = ∅ := card_eq_zero.1 (by omega)
    have hRS : R = S := Subset.antisymm (sdiff_eq_empty_iff_subset.1 h1)
      (sdiff_eq_empty_iff_subset.1 h2)
    exact ⟨1, fun X _ => Commute.one_right X, 1, one_ne_zero,
      by rw [hRS, Matrix.one_mulVec, one_smul]⟩
  | succ n ih =>
    intro R hR
    by_cases hRS : (R \ S).Nonempty
    · obtain ⟨a, ha⟩ := hRS
      rw [mem_sdiff] at ha
      have h1 : (R.erase a \ S).card = (R \ S).card - 1 := by
        rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 ha)]
      have h2 : S \ R.erase a = S \ R := Finset.ext fun x => by
        simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨hx, hxR⟩; exact ⟨hx, fun h => hxR ⟨fun e => ha.2 (e ▸ hx), h⟩⟩
        · rintro ⟨hx, hxR⟩; exact ⟨hx, fun h => hxR h.2⟩
      have hpos := card_pos.2 ⟨a, mem_sdiff.2 ha⟩
      obtain ⟨Y, hY, c, hc, hYc⟩ := ih (R.erase a) (by rw [h1, h2]; omega)
      refine ⟨cre a * Y, fun X hX => (clusterSpace_commute_of (fun b j _ hj =>
        hop_commute_cre fun e => ha.2 (by rw [← e]; exact hj)) hX).mul_right (hY X hX), _,
        mul_ne_zero hc (jwSign_ne_zero a (R.erase a)), ?_⟩
      rw [← Matrix.mulVec_mulVec, hYc, Matrix.mulVec_smul, cre_mulVec_single,
        ite_eq_left (notMem_erase a R), insert_erase ha.1, smul_smul]
    · have h0 : R \ S = ∅ := not_nonempty_iff_eq_empty.1 hRS
      rw [h0, card_empty, zero_add] at hR
      obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (S \ R).card)
      rw [mem_sdiff] at hi
      have h1 : insert i R \ S = ∅ := by
        rw [insert_sdiff_of_mem _ hi.1, h0]
      have h2 : (S \ insert i R).card = (S \ R).card - 1 := by
        rw [sdiff_insert, card_erase_of_mem (mem_sdiff.2 hi)]
      obtain ⟨Y, hY, c, hc, hYc⟩ := ih (insert i R) (by rw [h1, h2, card_empty]; omega)
      refine ⟨ann i * Y, fun X hX => (clusterSpace_commute_of (fun b j hb _ =>
        (ann_commute_hop fun e => hb (e ▸ hi.1)).symm) hX).mul_right (hY X hX), _,
        mul_ne_zero hc (jwSign_ne_zero i R), ?_⟩
      rw [← Matrix.mulVec_mulVec, hYc, Matrix.mulVec_smul, ann_mulVec_single,
        ite_eq_left (mem_insert_self i R), erase_insert hi.2, smul_smul]

/-- **A cluster operator is determined by its action on the reference.** -/
theorem eq_zero_of_mulVec_eq_zero {X : FockOp M} (hX : X ∈ clusterSpace S)
    (h : X *ᵥ Pi.single S 1 = 0) : X = 0 := by
  ext T R
  obtain ⟨Y, hY, c, hc, hYc⟩ := exists_commute_mulVec (S := S) _ R rfl
  have : X *ᵥ (Y *ᵥ Pi.single S 1) = 0 := by
    rw [Matrix.mulVec_mulVec, (hY X hX).eq, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [hYc, Matrix.mulVec_smul, smul_eq_zero_iff_right hc] at this
  rw [← mulVec_single_apply X, this, Pi.zero_apply, Matrix.zero_apply]


/-! ### The exponential ansatz -/

lemma toFockCLM_det_apply (A : FockOp M) (S U : Finset (Fin M)) :
    (toFockCLM A (det S)) U = A U S := by
  change (WithLp.toLp 2 (A *ᵥ Pi.single S 1)) U = _
  rw [PiLp.toLp_apply, mulVec_single_apply]

lemma inner_det_left (S : Finset (Fin M)) (Ψ : Fock M) : inner ℂ (det S) Ψ = Ψ S := by
  rw [det, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The intermediately normalized states with `|S|` electrons:
`Ψ` in the `|S|`-particle sector with `⟨Φ_S, Ψ⟩ = 1`. -/
def intermediateStates (S : Finset (Fin M)) : Set (Fock M) :=
  {Ψ | (∀ U : Finset (Fin M), U.card ≠ S.card → Ψ U = 0) ∧ inner ℂ (det S) Ψ = 1}

/-- **The exponential ansatz** (Čížek): `T ↦ e^T Φ_S` is a bijection from the cluster space `𝔗`
onto the intermediately normalized `|S|`-electron states. -/
theorem exp_bijOn :
    Set.BijOn (fun T => toFockCLM (exp T) (det S)) (clusterSpace S) (intermediateStates S) := by
  refine ⟨fun T hT => ⟨fun U hU => ?_, ?_⟩, fun T₁ h₁ T₂ h₂ h => ?_, fun Ψ hΨ => ?_⟩
  · rw [toFockCLM_det_apply]
    by_contra hc
    exact hU ((exp_mem_filt hT) U S hc).1
  · rw [inner_det_left, toFockCLM_det_apply]
    have h0 : (exp T - 1) S S = 0 := by
      by_contra hc
      have := ((exp_sub_one_mem_filt hT) S S hc).2
      omega
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h0
    exact h0
  · simp only at h
    have hcol : exp T₁ *ᵥ Pi.single S 1 = exp T₂ *ᵥ Pi.single S 1 := funext fun U => by
      rw [mulVec_single_apply, mulVec_single_apply, ← toFockCLM_det_apply (exp T₁), h,
        toFockCLM_det_apply]
    have hD : T₁ - T₂ ∈ clusterSpace S := sub_mem h₁ h₂
    have hsplit : exp T₁ = exp T₂ * exp (T₁ - T₂) := by
      rw [← exp_add_of_commute (clusterSpace_commute h₂ hD) (isNilpotent_of_mem h₂)
        (isNilpotent_of_mem hD), add_sub_cancel]
    have hzero : (exp (T₁ - T₂) - 1) *ᵥ Pi.single S 1 = 0 := by
      have e : exp (-T₂) * exp T₁ = exp (T₁ - T₂) := by
        rw [hsplit, ← mul_assoc, exp_neg_mul_exp_self (isNilpotent_of_mem h₂), one_mul]
      rw [← e, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_mulVec,
        exp_neg_mul_exp_self (isNilpotent_of_mem h₂), sub_self]
    have := eq_zero_of_mulVec_eq_zero (exp_sub_one_mem_clusterSpace hD) hzero
    rw [sub_eq_zero] at this
    exact sub_eq_zero.1 (eq_zero_of_exp_eq_one hD this)
  · classical
    obtain ⟨hN, h1⟩ := hΨ
    rw [inner_det_left] at h1
    set P := univ.filter fun U : Finset (Fin M) => U.card = S.card ∧ U ≠ S
    have hreach : ∀ U ∈ P, ∃ X ∈ clusterSpace S, ∃ c : ℂ, c ≠ 0 ∧
        X *ᵥ Pi.single S 1 = c • Pi.single U 1 := by
      intro U hU
      rw [mem_filter] at hU
      have hpos : 0 < (U \ S).card := by
        by_contra h0
        have hsub : U ⊆ S := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))
        exact hU.2.2 (eq_of_subset_of_card_le hsub hU.2.1.ge)
      exact exists_mem_clusterSpace_mulVec ((U \ S).card - 1) U hU.2.1 (by omega)
    choose! X hX c hc hXc using hreach
    set C := ∑ U ∈ P, (Ψ U / c U) • X U
    have hC : C ∈ clusterSpace S :=
      Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ (hX U hU)
    obtain ⟨T, hT, hexp⟩ := exists_exp_eq_one_add hC
    refine ⟨T, hT, PiLp.ext fun W => ?_⟩
    simp only
    rw [toFockCLM_det_apply, hexp, Matrix.add_apply, ← mulVec_single_apply C, Matrix.sum_mulVec]
    have hterm : ∀ U ∈ P, (((Ψ U / c U) • X U) *ᵥ Pi.single S 1) W =
        if W = U then Ψ U else 0 := by
      intro U hU
      rw [Matrix.smul_mulVec, hXc U hU, smul_smul, div_mul_cancel₀ _ (hc U hU), Pi.smul_apply,
        smul_eq_mul, single_apply_one]
      split_ifs <;> simp
    rw [Finset.sum_apply, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    by_cases hWS : W = S
    · subst hWS
      have : W ∉ P := by simp [P]
      rw [Matrix.one_apply_eq, ite_eq_right this, add_zero, h1]
    · rw [Matrix.one_apply_ne hWS, zero_add]
      by_cases hW : W.card = S.card
      · rw [ite_eq_left (by simp [P, hW, hWS])]
      · rw [ite_eq_right (by simp [P, hW]), hN W hW]


/-! ### Coupled cluster equations -/

/-- `X` conserves the particle number. -/
def Conserving (X : FockOp M) : Prop := ∀ T R : Finset (Fin M), X T R ≠ 0 → T.card = R.card

lemma Conserving.mul {X Y : FockOp M} (hX : Conserving X) (hY : Conserving Y) :
    Conserving (X * Y) := by
  intro T R h
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hX T U (left_ne_zero_of_mul hU)).trans (hY U R (right_ne_zero_of_mul hU))

lemma conserving_of_mem_filt {k : ℕ} {X : FockOp M} (hX : X ∈ filt S k) : Conserving X :=
  fun T R h => (hX T R h).1

lemma conserving_ham (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : Conserving (ham h V) := by
  intro T R hTR
  by_contra hc
  exact hTR (ham_apply_eq_zero_of_card_ne h V hc)

lemma toFockCLM_mul_det (A B : FockOp M) (S : Finset (Fin M)) :
    toFockCLM A (toFockCLM B (det S)) = toFockCLM (A * B) (det S) := by
  rw [map_mul]; rfl

/-- **Coupled cluster equations** (untruncated coupled cluster is full CI): for a
number-conserving `H` and `T ∈ 𝔗`, `Ψ = e^T Φ_S` satisfies `H Ψ = E Ψ` exactly when the similarity
transformed Hamiltonian `H̄ = e^{-T} H e^T` satisfies `⟨Φ_S, H̄ Φ_S⟩ = E` (energy equation) and
`⟨Φ_U, H̄ Φ_S⟩ = 0` for every other determinant `Φ_U` with `|S|` electrons (amplitude
equations). -/
theorem exp_eigen_iff {H : FockOp M} (hH : Conserving H) {T : FockOp M}
    (hT : T ∈ clusterSpace S) (E : ℂ) :
    toFockCLM H (toFockCLM (exp T) (det S)) = E • toFockCLM (exp T) (det S) ↔
      inner ℂ (det S) (toFockCLM (exp (-T) * H * exp T) (det S)) = E ∧
        ∀ U : Finset (Fin M), U.card = S.card → U ≠ S →
          inner ℂ (det U) (toFockCLM (exp (-T) * H * exp T) (det S)) = 0 := by
  have hnT := isNilpotent_of_mem hT
  set A := exp (-T) * H * exp T with hA
  have hAc : Conserving A :=
    ((conserving_of_mem_filt (exp_mem_filt (neg_mem hT))).mul hH).mul
      (conserving_of_mem_filt (exp_mem_filt hT))
  rw [inner_det_toFockCLM, toFockCLM_mul_det]
  simp only [inner_det_toFockCLM]
  -- reduce to columns
  have hcolH : toFockCLM (H * exp T) (det S) = E • toFockCLM (exp T) (det S) ↔
      (H * exp T) *ᵥ Pi.single S 1 = E • (exp T *ᵥ Pi.single S 1) := by
    constructor
    · intro h
      funext U
      have := congrArg (fun Ψ : Fock M => Ψ U) h
      simp only [PiLp.smul_apply, toFockCLM_det_apply] at this
      rw [Pi.smul_apply, mulVec_single_apply, mulVec_single_apply, this]
    · intro h
      refine PiLp.ext fun U => ?_
      have := congrFun h U
      rw [Pi.smul_apply, mulVec_single_apply, mulVec_single_apply] at this
      rw [PiLp.smul_apply, toFockCLM_det_apply, toFockCLM_det_apply, this]
  rw [hcolH]
  have hcolA : (H * exp T) *ᵥ Pi.single S 1 = E • (exp T *ᵥ Pi.single S 1) ↔
      A *ᵥ Pi.single S 1 = E • Pi.single S 1 := by
    constructor
    · intro h
      rw [hA, mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        exp_neg_mul_exp_self hnT, Matrix.one_mulVec]
    · intro h
      have e : H * exp T = exp T * A := by
        rw [hA, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg_self hnT, one_mul]
      rw [e, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  rw [hcolA]
  constructor
  · intro h
    refine ⟨?_, fun U _ hU => ?_⟩
    · have := congrFun h S
      rwa [mulVec_single_apply, Pi.smul_apply, single_apply_one, ite_eq_left rfl,
        smul_eq_mul, mul_one] at this
    · have := congrFun h U
      rwa [mulVec_single_apply, Pi.smul_apply, single_apply_one, ite_eq_right hU,
        smul_zero] at this
  · rintro ⟨h1, h2⟩
    funext U
    rw [mulVec_single_apply, Pi.smul_apply, single_apply_one, smul_eq_mul]
    by_cases hUS : U = S
    · subst hUS; rw [ite_eq_left rfl, mul_one, h1]
    · rw [ite_eq_right hUS, mul_zero]
      by_cases hc : U.card = S.card
      · exact h2 U hc hUS
      · by_contra h0
        exact hc (hAc U S h0)

end QM.ManyBody
