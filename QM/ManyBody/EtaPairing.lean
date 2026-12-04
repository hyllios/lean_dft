/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.RDM2
import QM.ManyBody.Spin

/-!
# Off-diagonal long-range order in the η-pair state

There is one ordered pair (up, down) per site. The on-site matrix is the corresponding
principal submatrix of the unnormalized two-particle density matrix. In the full matrix
the antisymmetric mode has both pair orientations and twice the on-site eigenvalue.

## Main results

* `etaPairState_isNState` places the normalized state with m pairs in the 2m-particle sector.
* `etaPairDensity_mulVec` gives the occupation of the normalized staggered mode.
* `rdm2_etaPairState_mulVec` identifies the exact eigenvector of the full two-particle matrix.
* `tendsto_rdm2_etaPair_eigenvalue_per_site` gives its macroscopic limit at fixed filling.
-/

namespace QM.ManyBody

open Matrix Finset Filter
open scoped Topology

variable {L : ℕ}

private def stagger (i : Fin L) : ℂ := (-1) ^ i.val

private lemma stagger_sq (i : Fin L) : stagger i * stagger i = 1 := by
  simp [stagger, ← mul_pow]

private lemma star_stagger (i : Fin L) : star (stagger i) = stagger i := by simp [stagger]

private noncomputable def scale (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

private lemma scale_sq (n : ℕ) : star (scale n) * scale n = (n : ℂ)⁻¹ := by
  have hs : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = n := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  simp only [scale, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← pow_two, inv_pow, hs]

private def phase (u : Finset (Fin L)) : ℂ := ∏ i ∈ u, stagger i

private lemma phase_sq (u : Finset (Fin L)) : star (phase u) * phase u = 1 := by
  simp [phase, star_prod, star_stagger, ← Finset.prod_mul_distrib, stagger_sq]

/-- The normalized staggered superposition of configurations with m doubly occupied sites
(for m ≤ L). Spin modes use the all-up-then-all-down ordering of `spinConf`. -/
noncomputable def etaPairState (L m : ℕ) : Fock (L + L) :=
  WithLp.toLp 2 fun w => if upPart w = dnPart w ∧ (upPart w).card = m then
    phase (upPart w) * scale (L.choose m) else 0

private lemma eta_apply (m : ℕ) (u v : Finset (Fin L)) :
    etaPairState L m (spinConf u v) =
      if u = v ∧ u.card = m then phase u * scale (L.choose m) else 0 := by
  simp [etaPairState]

private lemma inner_spin (f g : Fock (L + L)) :
    inner ℂ f g = ∑ u, ∑ v, star (f (spinConf u v)) * g (spinConf u v) := by
  let e : (Finset (Fin L) × Finset (Fin L)) ≃ Finset (Fin (L + L)) :=
    ⟨fun p => spinConf p.1 p.2, fun w => (upPart w, dnPart w), by intro p; simp, spinConf_parts⟩
  rw [PiLp.inner_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp [RCLike.inner_apply, e, mul_comm]

private lemma norm_one_of_inner {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι}
    (h : inner ℂ v v = 1) : ‖v‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have he : ‖v‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  nlinarith [norm_nonneg v]

/-- Normalization and sharp particle number for every filling, including the vacuum. -/
theorem etaPairState_isNState {m : ℕ} (hm : m ≤ L) : IsNState (2 * m) (etaPairState L m) := by
  constructor
  · apply norm_one_of_inner
    rw [inner_spin]
    have hrow (u : Finset (Fin L)) : (∑ v, star (etaPairState L m (spinConf u v)) *
        etaPairState L m (spinConf u v)) = if u.card = m then (L.choose m : ℂ)⁻¹ else 0 := by
      rw [Finset.sum_eq_single u]
      · by_cases h : u.card = m
        · simp only [eta_apply, h, and_self, ite_true, star_mul']
          calc _ = (star (phase u) * phase u) * (star (scale _) * scale _) := by ring
               _ = _ := by rw [phase_sq, scale_sq, one_mul]
        · simp [eta_apply, h]
      · intro v _ hv; simp [eta_apply, Ne.symm hv]
      · simp
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    have hf : univ.filter (fun u : Finset (Fin L) => u.card = m) = univ.powersetCard m := by
      ext u; simp
    simp [hf, card_powersetCard, Nat.choose_pos hm |>.ne']
  · apply WithLp.ofLp_injective
    apply funext_spin
    intro u v
    change (numTot *ᵥ (etaPairState L m).ofLp) (spinConf u v) =
      ((2 * m : ℕ) : ℂ) * etaPairState L m (spinConf u v)
    rw [numTot_mulVec, eta_apply]
    split_ifs with h
    · obtain ⟨huv, h⟩ := h
      subst v
      have hd : Disjoint (u.map upEmb) (u.map dnEmb) := by
        rw [disjoint_left]
        rintro _ ha hb
        obtain ⟨i, -, rfl⟩ := mem_map.mp ha
        obtain ⟨j, -, he⟩ := mem_map.mp hb
        exact upM_ne_dnM i j he.symm
      rw [spinConf, card_union_of_disjoint hd, card_map, card_map, h, two_mul]
    · simp

/-- The anomalous expectation vanishes even when the pair mode has macroscopic occupation. -/
theorem etaPairState_anomalous_eq_zero {m : ℕ} (hm : m ≤ L) (i j : Fin (L + L)) :
    inner ℂ (etaPairState L m) (annOp i (annOp j (etaPairState L m))) = 0 := by
  let Ψ := etaPairState L m
  have he := (etaPairState_isNState hm).2
  have h := numTotOp_isSelfAdjoint.isSymmetric Ψ (annOp i (annOp j Ψ))
  change inner ℂ (numTotOp Ψ) (annOp i (annOp j Ψ)) =
    inner ℂ Ψ (numTotOp (annOp i (annOp j Ψ))) at h
  change numTotOp Ψ = ((2 * m : ℕ) : ℂ) • Ψ at he
  rw [he, numTotOp_annOp, numTotOp_annOp, he, map_sub, map_smul, map_smul,
    inner_smul_left, inner_sub_right, inner_sub_right, inner_smul_right] at h
  simp only [map_natCast] at h
  change inner ℂ Ψ (annOp i (annOp j Ψ)) = 0
  linear_combination h / 2

private noncomputable def pairAnn (i : Fin L) (v : Fock (L + L)) := annOp (dnM i) (annOp (upM i) v)

private noncomputable def remainder (m : ℕ) (u : Finset (Fin L)) : ℂ :=
  (-1) ^ u.card * phase u * scale (L.choose m)

private lemma remainder_sq (m : ℕ) (u : Finset (Fin L)) :
    star (remainder m u) * remainder m u = (L.choose m : ℂ)⁻¹ := by
  have hp : star ((-1 : ℂ) ^ u.card) * (-1) ^ u.card = 1 := by simp [← mul_pow]
  unfold remainder
  simp only [star_mul']
  calc _ = (star ((-1 : ℂ) ^ u.card) * (-1) ^ u.card) * (star (phase u) * phase u) *
    (star (scale _) * scale _) := by ring
       _ = _ := by rw [hp, phase_sq, scale_sq, one_mul, one_mul]

private lemma ann_pair_apply (m : ℕ) (i : Fin L) (u v : Finset (Fin L)) :
    pairAnn i (etaPairState L m) (spinConf u v) =
      if u = v ∧ u.card + 1 = m ∧ i ∉ u then stagger i * remainder m u else 0 := by
  change (ann (dnM i) *ᵥ (ann (upM i) *ᵥ (etaPairState L m).ofLp)) (spinConf u v) = _
  rw [ann_mulVec]
  by_cases hv : i ∈ v
  · by_cases huv : u = v
    · subst v; simp [hv]
    · simp [hv, huv]
  · simp only [dnM_mem_spinConf, hv, not_false_eq_true, ite_true, insert_dnM_spinConf,
      jwSign_dnM, ann_mulVec, upM_mem_spinConf, insert_upM_spinConf]
    by_cases hu : i ∈ u
    · simp [hu]
    · have heq : insert i u = insert i v ↔ u = v := by
        constructor
        · intro h; simpa [hu, hv] using congrArg (fun s : Finset (Fin L) => s.erase i) h
        · rintro rfl; rfl
      simp only [hu, not_false_eq_true, ite_true, jwSign_upM, eta_apply, heq,
        card_insert_of_notMem hu, and_true]
      by_cases huv : u = v
      · subst v
        by_cases hc : u.card + 1 = m
        · simp only [hc, and_self, ite_true, phase, prod_insert hu, remainder]
          linear_combination
            ((-1 : ℂ) ^ u.card * stagger i * (∏ j ∈ u, stagger j) * scale (L.choose m)) *
              jwSign_mul_self i u
        · simp [hc]
      · simp [huv]

/-- One oriented up–down pair per site in the unnormalized two-particle RDM. -/
noncomputable def onSitePairDensity (Ψ : Fock (L + L)) : Matrix (Fin L) (Fin L) ℂ :=
  (rdm2 Ψ).submatrix (fun i => (upM i, dnM i)) (fun i => (upM i, dnM i))

private lemma density_entry (m : ℕ) (i j : Fin L) :
    onSitePairDensity (etaPairState L m) i j =
      ∑ u : Finset (Fin L), if u.card + 1 = m ∧ i ∉ u ∧ j ∉ u
        then stagger i * stagger j * (L.choose m : ℂ)⁻¹ else 0 := by
  change rdm2 (etaPairState L m) (upM i, dnM i) (upM j, dnM j) = _
  rw [rdm2_eq_inner]
  change inner ℂ (pairAnn i (etaPairState L m)) (pairAnn j (etaPairState L m)) = _
  rw [inner_spin]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u]
  · by_cases hi : u.card + 1 = m ∧ i ∉ u
    · by_cases hj : j ∉ u
      · simp only [ann_pair_apply, hi.1, hi.2, hj, not_false_eq_true, and_self, ite_true,
          star_mul', star_stagger]
        calc _ = stagger i * stagger j * (star (remainder m u) * remainder m u) := by ring
             _ = _ := by rw [remainder_sq]
      · simp [ann_pair_apply, hj]
    · have hnot : ¬(u.card + 1 = m ∧ i ∉ u ∧ j ∉ u) := fun h => hi ⟨h.1, h.2.1⟩
      simp [ann_pair_apply, hi, hnot]
  · intro v _ hv; simp [ann_pair_apply, Ne.symm hv]
  · simp

private lemma staggered_row (m : ℕ) (i : Fin L) :
    (onSitePairDensity (etaPairState L m) *ᵥ stagger) i =
      ∑ u : Finset (Fin L), if u.card + 1 = m ∧ i ∉ u then
        ((L - u.card : ℕ) : ℂ) * (stagger i * (L.choose m : ℂ)⁻¹) else 0 := by
  simp only [mulVec, dotProduct, density_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u.card + 1 = m ∧ i ∉ u
  · rw [ite_eq_left h]
    simp only [h.1, h.2, true_and, ite_mul, zero_mul]
    have hc (j : Fin L) : stagger i * stagger j * (L.choose m : ℂ)⁻¹ * stagger j =
        stagger i * (L.choose m : ℂ)⁻¹ := by
      linear_combination (stagger i * (L.choose m : ℂ)⁻¹) * stagger_sq j
    simp_rw [hc]
    rw [← Finset.sum_filter]
    have hf : univ.filter (fun j => j ∉ u) = uᶜ := by ext; simp
    simp [hf, card_compl]
  · have hn (j : Fin L) : ¬(u.card + 1 = m ∧ i ∉ u ∧ j ∉ u) := fun he => h ⟨he.1, he.2.1⟩
    simp [hn, h]

/-- Occupation of the staggered pair mode for m pairs on L sites. -/
noncomputable def etaPairOccupation (L m : ℕ) : ℝ := m * ((L : ℝ) - m + 1) / L

/-- Site amplitudes of the normalized staggered pair mode (for L > 0). -/
noncomputable def etaPairMode (L : ℕ) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 (fun i => scale L * stagger i)

theorem norm_etaPairMode (hL : 0 < L) : ‖etaPairMode L‖ = 1 := by
  apply norm_one_of_inner
  rw [PiLp.inner_apply]
  have h (i : Fin L) : inner ℂ (etaPairMode L i) (etaPairMode L i) = (L : ℂ)⁻¹ := by
    rw [RCLike.inner_apply]
    change scale L * stagger i * star (scale L * stagger i) = _
    rw [star_mul', star_stagger]
    calc _ = (star (scale L) * scale L) * (stagger i * stagger i) := by ring
         _ = _ := by rw [stagger_sq, scale_sq, mul_one]
  simp_rw [h]
  simp [hL.ne']

private lemma row_occupation {m : ℕ} (hm : m ≤ L) (i : Fin L) :
    (onSitePairDensity (etaPairState L m) *ᵥ stagger) i =
      (etaPairOccupation L m : ℂ) * stagger i := by
  rw [staggered_row]
  cases m with
  | zero => simp [etaPairOccupation]
  | succ k =>
    have hk : k ≤ L := by omega
    have hL : 0 < L := by omega
    have hf : univ.filter (fun u : Finset (Fin L) => u.card + 1 = k + 1 ∧ i ∉ u) =
        (univ.erase i).powersetCard k := by
      ext u
      simp [Finset.subset_erase, and_comm]
    rw [← Finset.sum_filter]
    calc
      _ = ∑ _u ∈ (univ.erase i).powersetCard k,
          ((L - k : ℕ) : ℂ) * (stagger i * (L.choose (k + 1) : ℂ)⁻¹) := by
            refine sum_congr hf fun u hu => ?_
            rw [(mem_powersetCard.mp hu).2]
      _ = _ := by
        have hchoose : (L : ℂ) * ((L - 1).choose k : ℂ) =
            (L.choose (k + 1) : ℂ) * (k + 1 : ℕ) := by
          exact_mod_cast (show L * (L - 1).choose k = L.choose (k + 1) * (k + 1) by
            simpa [Nat.sub_add_cancel hL] using Nat.add_one_mul_choose_eq (L - 1) k)
        have hden : (L.choose (k + 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
        have hsize : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
        simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_erase_of_mem (mem_univ i),
          card_univ, Fintype.card_fin, etaPairOccupation, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one,
          Nat.cast_sub hk, Nat.cast_succ] at *
        field_simp [hden, hsize]
        linear_combination (stagger i * ((L : ℂ) - k)) * hchoose

/-- The oriented on-site pair density matrix has the normalized staggered mode as an
eigenvector of occupation m (L - m + 1) / L. -/
theorem etaPairDensity_mulVec {m : ℕ} (hm : m ≤ L) :
    onSitePairDensity (etaPairState L m) *ᵥ (etaPairMode L).ofLp =
      (etaPairOccupation L m : ℂ) • (etaPairMode L).ofLp := by
  change _ *ᵥ (scale L • stagger) = _
  rw [Matrix.mulVec_smul]
  funext i
  simp [row_occupation hm, etaPairMode, mul_left_comm]

/-- At filling m/L → ν the occupation per site converges to ν(1 - ν), positive
at every interior filling. -/
theorem tendsto_etaPairOccupation_per_site (pairs : ℕ → ℕ) {ν : ℝ}
    (hν : Tendsto (fun L : ℕ => (pairs L : ℝ) / L) atTop (𝓝 ν)) :
    Tendsto (fun L : ℕ => etaPairOccupation L (pairs L) / L) atTop (𝓝 (ν * (1 - ν))) := by
  have h := hν.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hν).add
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  change (pairs L : ℝ) / L * (1 - (pairs L : ℝ) / L + (L : ℝ)⁻¹) = _
  unfold etaPairOccupation
  field_simp

/-! ### The staggered mode in the full ordered-pair matrix -/

/-- The normalized antisymmetric staggered mode on all ordered pairs of spin orbitals.
The two orientations of each on-site pair have opposite amplitudes. -/
noncomputable def etaTwoBodyMode (L : ℕ) :
    EuclideanSpace ℂ (Fin (L + L) × Fin (L + L)) :=
  WithLp.toLp 2 <| ∑ i : Fin L,
    (Pi.single (upM i, dnM i) (scale 2 * etaPairMode L i) -
      Pi.single (dnM i, upM i) (scale 2 * etaPairMode L i))

private lemma twoBodyMode_forward (i : Fin L) :
    etaTwoBodyMode L (upM i, dnM i) = scale 2 * etaPairMode L i := by
  simp [etaTwoBodyMode, Finset.sum_apply, Pi.single_apply, Prod.ext_iff, upM_ne_dnM,
    (upM_ne_dnM _ _).symm, upM_injective.eq_iff, dnM_injective.eq_iff]

private lemma twoBodyMode_reverse (i : Fin L) :
    etaTwoBodyMode L (dnM i, upM i) = -(scale 2 * etaPairMode L i) := by
  simp [etaTwoBodyMode, Finset.sum_apply, Pi.single_apply, Prod.ext_iff, upM_ne_dnM,
    (upM_ne_dnM _ _).symm, upM_injective.eq_iff, dnM_injective.eq_iff]

private lemma dot_twoBodyMode (r : Fin (L + L) × Fin (L + L) → ℂ) :
    r ⬝ᵥ (etaTwoBodyMode L).ofLp =
      ∑ i, (r (upM i, dnM i) - r (dnM i, upM i)) * (scale 2 * etaPairMode L i) := by
  simp only [etaTwoBodyMode, WithLp.ofLp_toLp, dotProduct_sum, dotProduct_sub, dotProduct_single,
    sub_mul]

theorem norm_etaTwoBodyMode (hL : 0 < L) : ‖etaTwoBodyMode L‖ = 1 := by
  apply norm_one_of_inner
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dot_twoBodyMode]
  have hs := scale_sq 2
  have hn := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (norm_etaPairMode hL)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct] at hn
  rw [← hn]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, twoBodyMode_forward, twoBodyMode_reverse, star_neg, star_mul']
  push_cast at hs
  linear_combination (2 * star (etaPairMode L i) * etaPairMode L i) * hs

private lemma ann_up_apply (i : Fin L) (Ψ : Fock (L + L)) (u v : Finset (Fin L)) :
    annOp (upM i) Ψ (spinConf u v) =
      if i ∉ u then jwSign i u * Ψ (spinConf (insert i u) v) else 0 := by
  change (ann _ *ᵥ Ψ.ofLp) _ = _
  simp only [ann_mulVec, upM_mem_spinConf, insert_upM_spinConf, jwSign_upM]

private lemma ann_down_apply (i : Fin L) (Ψ : Fock (L + L)) (u v : Finset (Fin L)) :
    annOp (dnM i) Ψ (spinConf u v) =
      if i ∉ v then jwSign (dnM i) (spinConf u v) * Ψ (spinConf u (insert i v)) else 0 := by
  change (ann _ *ᵥ Ψ.ofLp) _ = _
  simp only [ann_mulVec, dnM_mem_spinConf, insert_dnM_spinConf]

-- Annihilating any pair other than the two spins at one site cannot leave a paired configuration.
private lemma offPair_ann (m : ℕ) (a b : Fin (L + L))
    (hf : ∀ i, (a, b) ≠ (upM i, dnM i)) (hr : ∀ i, (a, b) ≠ (dnM i, upM i))
    (u : Finset (Fin L)) : annOp b (annOp a (etaPairState L m)) (spinConf u u) = 0 := by
  rcases upM_or_dnM a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases upM_or_dnM b with ⟨j, rfl⟩ | ⟨j, rfl⟩
  all_goals simp only [ann_up_apply, ann_down_apply, eta_apply]
  all_goals split_ifs <;> first
    | (solve | simp)
    | (exfalso; grind [Finset.mem_insert_self])

private lemma rdm2_offPair (m : ℕ) (p : Fin (L + L) × Fin (L + L))
    (hf : ∀ i, p ≠ (upM i, dnM i)) (hr : ∀ i, p ≠ (dnM i, upM i)) (j : Fin L) :
    rdm2 (etaPairState L m) p (upM j, dnM j) = 0 := by
  rw [rdm2_eq_inner]
  change inner ℂ _ (pairAnn j (etaPairState L m)) = 0
  rw [inner_spin]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  by_cases huv : u = v
  · subst v; rw [offPair_ann m p.1 p.2 hf hr u, star_zero, zero_mul]
  · simp [ann_pair_apply, huv]

/-- The full 2-RDM, indexed by ordered pairs and of trace N(N-1), has the normalized
antisymmetric staggered mode as an eigenvector with twice the oriented pair occupation. -/
theorem rdm2_etaPairState_mulVec {m : ℕ} (hm : m ≤ L) :
    rdm2 (etaPairState L m) *ᵥ (etaTwoBodyMode L).ofLp =
      (2 * (etaPairOccupation L m : ℂ)) • (etaTwoBodyMode L).ofLp := by
  let Ψ := etaPairState L m
  have hrow (i : Fin L) : (∑ j, rdm2 Ψ (upM i, dnM i) (upM j, dnM j) * etaPairMode L j) =
      (etaPairOccupation L m : ℂ) * etaPairMode L i :=
    congrFun (etaPairDensity_mulVec hm) i
  funext p
  change rdm2 Ψ p ⬝ᵥ (etaTwoBodyMode L).ofLp = _ * etaTwoBodyMode L p
  rw [dot_twoBodyMode]
  have hsum : (∑ i, (rdm2 Ψ p (upM i, dnM i) - rdm2 Ψ p (dnM i, upM i)) *
      (scale 2 * etaPairMode L i)) =
      (2 * scale 2) * ∑ i, rdm2 Ψ p (upM i, dnM i) * etaPairMode L i := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [rdm2_swap_right Ψ p (upM i) (dnM i)]
    ring
  rw [hsum]
  by_cases hf : ∃ i, p = (upM i, dnM i)
  · obtain ⟨i, rfl⟩ := hf; rw [hrow, twoBodyMode_forward]; ring
  by_cases hr : ∃ i, p = (dnM i, upM i)
  · obtain ⟨i, rfl⟩ := hr
    simp_rw [rdm2_swap_left Ψ (upM i) (dnM i), neg_mul, Finset.sum_neg_distrib]
    rw [hrow, twoBodyMode_reverse]; ring
  push Not at hf hr
  have hz : etaTwoBodyMode L p = 0 := by
    simp [etaTwoBodyMode, Finset.sum_apply, hf, hr]
  simp [Ψ, rdm2_offPair m p hf hr, hz]

/-- Per site, the full ordered-pair eigenvalue tends to 2ν(1-ν) at filling ν. -/
theorem tendsto_rdm2_etaPair_eigenvalue_per_site (pairs : ℕ → ℕ) {ν : ℝ}
    (hν : Tendsto (fun L : ℕ => (pairs L : ℝ) / L) atTop (𝓝 ν)) :
    Tendsto (fun L : ℕ => 2 * etaPairOccupation L (pairs L) / L) atTop
      (𝓝 (2 * (ν * (1 - ν)))) := by
  simpa only [mul_div_assoc] using (tendsto_etaPairOccupation_per_site pairs hν).const_mul 2

end QM.ManyBody
