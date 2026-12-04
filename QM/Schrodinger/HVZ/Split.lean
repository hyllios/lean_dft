/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.DensityMarginal

/-!
# Removing one electron: `ℝ^{3(n+1)} ≅ ℝ³ × ℝ^{3n}`

Infrastructure for stages H3 and F2 of `docs/proposals/hvz-ground-state-2026-12.md`. Electron `i` of
`n + 1` electrons is split off. The other electrons are relabelled by `Fin.succAbove i`, so a
configuration is `(r, z)` with `r ∈ ℝ³` the position of electron `i` and `z ∈ ℝ^{3n}` an
`n`-electron configuration (`splitPos`). This is a linear isometry (`splitEquiv`), hence volume
preserving, and the
molecular potential splits as the `n`-electron potential plus the interactions of electron `i`
(`molecularPotential_splitPos`).

## Main results

* `sum_posAdj_pos`: `x = Σ_j e_j(x_j)`.
* `splitPos`, `splitEquiv`, `measurePreserving_splitPos`.
* `molecularPotential_splitPos`.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology

namespace QM.Schrodinger.HVZ

variable {N : ℕ}

/-! ### Positions and their adjoints -/

lemma pos_posAdj (i j : Fin N) (r : R3) : pos j (posAdj i r) = if j = i then r else 0 := by
  ext β
  change coord j β (posAdj i r) = _
  rw [coord_posAdj]
  split_ifs <;> simp

lemma pos_add (j : Fin N) (x y : Space (N * 3)) : pos j (x + y) = pos j x + pos j y :=
  (posCLM j).map_add x y

lemma pos_sum {ι : Type*} (s : Finset ι) (j : Fin N) (f : ι → Space (N * 3)) :
    pos j (∑ a ∈ s, f a) = ∑ a ∈ s, pos j (f a) :=
  map_sum (posCLM j) f s

/-- **A configuration is the sum of its electron positions**, `x = Σ_j e_j(x_j)`. -/
lemma sum_posAdj_pos (x : Space (N * 3)) : ∑ j, posAdj j (pos j x) = x := by
  conv_rhs => rw [← Space.basis.sum_repr' x]
  rw [← (finProdFinEquiv : Fin N × Fin 3 ≃ Fin (N * 3)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [posAdj]
  refine Finset.sum_congr rfl fun α _ => ?_
  rfl

lemma pos_injective {x y : Space (N * 3)} (h : ∀ j, pos j x = pos j y) : x = y := by
  rw [← sum_posAdj_pos x, ← sum_posAdj_pos y]
  simp only [h]

lemma norm_sq_eq_sum_pos (x : Space (N * 3)) : ‖x‖ ^ 2 = ∑ j, ‖pos j x‖ ^ 2 := by
  conv_lhs => rw [← sum_posAdj_pos x]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_posAdj, ite_eq_left rfl, real_inner_self_eq_norm_sq]
  · intro l _ hl
    rw [inner_posAdj, ite_eq_right (Ne.symm hl)]
  · simp

/-! ### The split -/

variable {n : ℕ}

/-- The `n + 1`-electron configuration with electron `i` at `r` and the others, relabelled by
`Fin.succAbove i`, at `z`. -/
noncomputable def splitPos (i : Fin (n + 1)) (r : R3) (z : Space (n * 3)) : Space ((n + 1) * 3) :=
  posAdj i r + ∑ j, posAdj (i.succAbove j) (pos j z)

/-- The `n`-electron configuration of the electrons other than `i`. -/
noncomputable def restPos (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) : Space (n * 3) :=
  ∑ j, posAdj j (pos (i.succAbove j) x)

@[simp] lemma pos_splitPos_self (i : Fin (n + 1)) (r : R3) (z : Space (n * 3)) :
    pos i (splitPos i r z) = r := by
  rw [splitPos, pos_add, pos_sum, pos_posAdj, ite_eq_left rfl]
  simp [pos_posAdj]

@[simp] lemma pos_splitPos_succAbove (i : Fin (n + 1)) (r : R3) (z : Space (n * 3)) (k : Fin n) :
    pos (i.succAbove k) (splitPos i r z) = pos k z := by
  rw [splitPos, pos_add, pos_sum, pos_posAdj, ite_eq_right (Fin.succAbove_ne i k), zero_add,
    Finset.sum_eq_single k]
  · rw [pos_posAdj, ite_eq_left rfl]
  · intro j _ hj
    rw [pos_posAdj, ite_eq_right fun h => hj (Fin.succAbove_right_injective h).symm]
  · simp

@[simp] lemma pos_restPos (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) (k : Fin n) :
    pos k (restPos i x) = pos (i.succAbove k) x := by
  rw [restPos, pos_sum, Finset.sum_eq_single k]
  · rw [pos_posAdj, ite_eq_left rfl]
  · intro j _ hj
    rw [pos_posAdj, ite_eq_right (Ne.symm hj)]
  · simp

lemma restPos_splitPos (i : Fin (n + 1)) (r : R3) (z : Space (n * 3)) :
    restPos i (splitPos i r z) = z :=
  pos_injective fun k => by simp

lemma splitPos_pos_restPos (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) :
    splitPos i (pos i x) (restPos i x) = x := by
  refine pos_injective fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp

lemma splitPos_add (i : Fin (n + 1)) (r r' : R3) (z z' : Space (n * 3)) :
    splitPos i (r + r') (z + z') = splitPos i r z + splitPos i r' z' :=
  pos_injective fun j => by
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [pos_add]
    · simp [pos_add]

lemma splitPos_smul (i : Fin (n + 1)) (c : ℝ) (r : R3) (z : Space (n * 3)) :
    splitPos i (c • r) (c • z) = c • splitPos i r z :=
  pos_injective fun j => by
    have hs : ∀ (l : Fin (n + 1)) (x : Space ((n + 1) * 3)), pos l (c • x) = c • pos l x :=
      fun l x => (posCLM l).map_smul c x
    have hs' : ∀ (l : Fin n) (x : Space (n * 3)), pos l (c • x) = c • pos l x :=
      fun l x => (posCLM l).map_smul c x
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp [hs]
    · simp [hs, hs']

lemma norm_splitPos_sq (i : Fin (n + 1)) (r : R3) (z : Space (n * 3)) :
    ‖splitPos i r z‖ ^ 2 = ‖r‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_sq_eq_sum_pos, Fin.sum_univ_succAbove _ i, norm_sq_eq_sum_pos z]
  simp

/-- **Splitting off electron `i`** as a linear isometry `ℝ³ × ℝ^{3n} ≃ ℝ^{3(n+1)}`. -/
noncomputable def splitEquiv (i : Fin (n + 1)) :
    WithLp 2 (R3 × Space (n * 3)) ≃ₗᵢ[ℝ] Space ((n + 1) * 3) where
  toFun p := splitPos i (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun x := WithLp.toLp 2 (pos i x, restPos i x)
  map_add' p q := by simpa using splitPos_add i _ _ _ _
  map_smul' c p := by simpa using splitPos_smul i c _ _
  left_inv p := by simp only [pos_splitPos_self, restPos_splitPos]
  right_inv x := by simp [splitPos_pos_restPos]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact norm_splitPos_sq i _ _

/-- **`(r, z) ↦ splitPos i r z` preserves volume.** -/
theorem measurePreserving_splitPos (i : Fin (n + 1)) :
    MeasurePreserving (fun p : R3 × Space (n * 3) => splitPos i p.1 p.2) :=
  (splitEquiv i).measurePreserving.comp (WithLp.volume_preserving_toLp R3 (Space (n * 3)))

lemma measurableEmbedding_splitPos (i : Fin (n + 1)) :
    MeasurableEmbedding (fun p : R3 × Space (n * 3) => splitPos i p.1 p.2) :=
  (splitEquiv i).toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (R3 × Space (n * 3))).measurableEmbedding

/-- **Fubini in the split coordinates**: `∫ f = ∫_r ∫_z f(r, z)`. -/
theorem integral_comp_splitPos (i : Fin (n + 1)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Space ((n + 1) * 3) → E} (hf : Integrable f) :
    ∫ x, f x = ∫ r : R3, ∫ z : Space (n * 3), f (splitPos i r z) := by
  rw [← (measurePreserving_splitPos i).integral_comp (measurableEmbedding_splitPos i)]
  exact integral_prod _ (((measurePreserving_splitPos i).integrable_comp_emb
    (measurableEmbedding_splitPos i)).mpr hf)

/-! ### The molecular potential splits -/

/-- An ordered-pair sum over `ElecPair N` as a double sum with `l < m`. -/
lemma sum_elecPair_eq {N : ℕ} (g : Fin N → Fin N → ℝ) :
    ∑ p : ElecPair N, g p.1.1 p.1.2 = ∑ l, ∑ m, if l < m then g l m else 0 := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2)
    (fun p => by simp) (fun p => g p.1 p.2)).symm

/-- For symmetric `g`, the pair sum over `n + 1` electrons is the pair sum over the electrons other
than `i` plus the pairs containing `i`. -/
lemma sum_elecPair_succAbove (i : Fin (n + 1)) (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hg : ∀ l m, g l m = g m l) :
    ∑ p : ElecPair (n + 1), g p.1.1 p.1.2 =
      ∑ p : ElecPair n, g (i.succAbove p.1.1) (i.succAbove p.1.2) + ∑ j, g i (i.succAbove j) := by
  rw [sum_elecPair_eq, sum_elecPair_eq (fun l m => g (i.succAbove l) (i.succAbove m))]
  -- write each `l < m` sum as half the `l ≠ m` sum
  have half : ∀ {M : ℕ} (h : Fin M → Fin M → ℝ), (∀ l m, h l m = h m l) →
      ∑ l, ∑ m, (if l < m then h l m else 0) =
        (1 / 2) * ∑ l, ∑ m, (if l = m then 0 else h l m) := by
    intro M h hh
    have hsplit : ∀ l m : Fin M, (if l = m then 0 else h l m) =
        (if l < m then h l m else 0) + (if m < l then h m l else 0) := by
      intro l m
      rcases lt_trichotomy l m with hlm | rfl | hlm
      · simp [hlm, hlm.ne, not_lt.mpr hlm.le]
      · simp
      · simp [hlm, hlm.ne', not_lt.mpr hlm.le, hh l m]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun l m => if m < l then h m l else 0)]
    ring
  rw [half g hg, half (fun l m => g (i.succAbove l) (i.succAbove m)) (fun l m => hg _ _)]
  rw [Fin.sum_univ_succAbove _ i]
  simp_rw [Fin.sum_univ_succAbove _ i]
  simp only [(Fin.succAbove_ne i _).symm, Fin.succAbove_ne, ite_false,
    Fin.succAbove_right_inj, ite_true]
  simp_rw [hg (Fin.succAbove i _) i]
  rw [Finset.sum_add_distrib]
  ring

/-- **The molecular potential splits** when electron `i` is removed:
`V_{n+1}(r, z) = V_n(z) + Σ_k c_k/|r - R_k| + Σ_j 1/|r - z_j|` (nuclear couplings `-Z_k`, unit
electron couplings). -/
theorem molecularPotential_splitPos {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ) (i : Fin (n + 1))
    (r : R3) (z : Space (n * 3)) :
    molecularPotential R (fun (_ : Fin (n + 1)) k => -Z k) (fun _ _ => (1 : ℝ)) (splitPos i r z) =
      molecularPotential R (fun (_ : Fin n) k => -Z k) (fun _ _ => (1 : ℝ)) z +
        (∑ k, -Z k / ‖r - R k‖) + ∑ j, 1 / ‖r - pos j z‖ := by
  unfold molecularPotential
  rw [Fin.sum_univ_succAbove _ i]
  have hpair := sum_elecPair_succAbove i
    (fun l m => 1 / ‖pos l (splitPos i r z) - pos m (splitPos i r z)‖)
    (fun l m => by rw [norm_sub_rev])
  rw [hpair]
  simp only [pos_splitPos_self, pos_splitPos_succAbove]
  ring

end QM.Schrodinger.HVZ
