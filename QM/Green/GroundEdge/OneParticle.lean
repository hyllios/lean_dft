/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GroundEdge.PairThreshold
import QM.Green.GroundEdge.ResidueRange
import QM.Green.TwoMode.Spectrum

/-!
# Inversion of the full one-particle ground ensemble without a gap

## Main results

* `IsVRepGreenEqBy.unique_one` recovers the one-body Hamiltonian from the lowest residue.
-/

namespace QM.Green
open Matrix Complex QM.ManyBody
open scoped ComplexOrder

variable {M n : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}
  {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}

private lemma vacuum_energy (hH : (ham h V).IsHermitian)
    (b : {s : Finset (Fin M) // s.card + 1 = 1}) : sectorEnergy hH _ b = 0 := by
  rw [sectorEnergy_of_card_eq_one hH (by rw [card_sector_pred (le_refl 1)]; simp)]
  have he : b.val = ∅ := Finset.card_eq_zero.mp (by have := b.property; omega)
  rw [he]
  have hv : ham h V *ᵥ vac = 0 := by
    simp [ham, add_mulVec, oneBody_mulVec_vac, twoBody, sum_mulVec, smul_mulVec,
      ← mulVec_mulVec, ann_mulVec_vac]
  have hv0 := congrFun hv ∅
  simpa [vac, mulVec_single_one] using congrArg Complex.re hv0

private def columns (Ψ : Fin n → Fock M) : Matrix (Fin M) (Fin n) ℂ :=
  fun i k => orbital (Ψ k) i

private lemma isometry_columns {Ψ : Fin n → Fock M} (hN : ∀ k, IsNState 1 (Ψ k))
    (horth : Orthonormal ℂ Ψ) : (columns Ψ)ᴴ * columns Ψ = 1 := by
  ext i j
  change (∑ k, star (orbital (Ψ i) k) * orbital (Ψ j) k) = _
  rw [← inner_orbital (hN i), orthonormal_iff_ite.mp horth, Matrix.one_apply]

private lemma density_columns {Ψ : Fin n → Fock M} (hN : ∀ k, IsNState 1 (Ψ k)) :
    (rdm1Ens (fun _ => (n : ℝ)⁻¹) Ψ)ᵀ = (n : ℂ)⁻¹ • (columns Ψ * (columns Ψ)ᴴ) := by
  rw [← sum_outer, Finset.smul_sum]
  simp only [rdm1Ens, transpose_sum, transpose_smul, orbital_rdm (hN _), Complex.ofReal_inv,
    Complex.ofReal_natCast]
  rfl

private noncomputable abbrev poles (hH : (ham h V).IsHermitian) (e : ℝ) :=
  ensPole hH 1 (fun _ : Fin n => e)

private noncomputable abbrev weights (hH : (ham h V).IsHermitian) (Ψ : Fin n → Fock M) :=
  ensWeight hH 1 (fun _ => (n : ℝ)⁻¹) Ψ

private lemma restricted_weight (F e : ℝ) (c : ℂ) (v : Fin M → ℂ) :
    (if F - e = e then (1 : ℂ) else 0) • c • vecMulVec (star v) v =
      c • vecMulVec (fun i => if F = 2 * e then star (v i) else 0)
        (star (fun i => if F = 2 * e then star (v i) else 0)) := by
  by_cases ha : F = 2 * e
  · have hh : F - e = e := by linarith
    rw [ite_eq_left hh, one_smul]
    simp only [ite_eq_left ha, show (fun i => star (v i)) = star v from rfl, star_star]
  · have hh : F - e ≠ e := by intro hf; apply ha; linarith
    ext i j; simp [ha, hh, vecMulVec_apply]

private lemma edge_info (hH : (ham h V).IsHermitian) (hV : PositiveOnPairs V)
    {Ψ : Fin n → Fock M} {e : ℝ} (hn : 0 < n)
    (hgs : ∀ k, IsNGround (ham h V) 1 (Ψ k) e)
    (hall : ∀ ψ, IsNGround (ham h V) 1 ψ e → ψ ∈ Submodule.span ℂ (Set.range Ψ)) :
    (∀ p, e ≤ poles (n := n) hH e p) ∧
    LinearMap.range (res (poles hH e) (weights hH Ψ) e).mulVecLin =
      LinearMap.range (columns Ψ).mulVecLin := by
  let P := fun s : Finset (Fin M) => s.card = 1 + 1
  let F := sectorEnergy hH P
  let φ := sectorBasis hH P
  have hc := isNumConserving_ham h V
  have hpair (a : {s // P s}) : 2 * e ≤ F a ∧ (F a = 2 * e →
      ∀ i, annOp i (φ a) ∈ Submodule.span ℂ (Set.range Ψ)) :=
    pair_threshold hH hV (hgs ⟨0, hn⟩).2.2 hall
      (isNState_of_support (norm_sectorBasis hH a) (fun s hs => sectorBasis_apply_eq_zero hH a hs))
      (toFockCLM_sectorBasis hH (blk_card hc 2) a)
  refine ⟨?_, ?_⟩
  · rintro ⟨k, a | b⟩
    · change e ≤ F a - e
      linarith [(hpair a).1]
    · change e ≤ e - _
      rw [vacuum_energy, sub_zero]
  let A : Matrix (Fin M) (Fin n × {s // P s}) ℂ := fun i p =>
    if F p.2 = 2 * e then star (partVec hH 1 (Ψ p.1) p.2 i) else 0
  have hA (p) : A.col p ∈ LinearMap.range (columns Ψ).mulVecLin := by
    by_cases hp : F p.2 = 2 * e
    · have hgcol : A.col p = fun i => star (partVec hH 1 (Ψ p.1) p.2 i) := by
        funext i
        exact ite_eq_left hp
      rw [hgcol, Matrix.range_mulVecLin]
      have hmem := addition_mem_orbitalSpan (hgs p.1).1 ((hpair p.2).2 hp)
      rw [Submodule.map_span, ← Set.range_comp] at hmem
      rw [show (columns Ψ).col = (fun k => orbital (Ψ k)) from rfl]
      simpa only [partVec, φ, P, Function.comp_def] using hmem
    · have hz : A.col p = 0 := by funext i; exact ite_eq_right hp
      rw [hz]; exact Submodule.zero_mem _
  have hscale : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  apply Eq.trans _ (edgeRange (columns Ψ) A hA hscale)
  apply congrArg (fun B : Matrix (Fin M) (Fin M) ℂ => LinearMap.range B.mulVecLin)
  rw [smul_add, ← density_columns (fun k => (hgs k).1), ← sum_outer, res,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.smul_sum]
  simp only [Fintype.sum_sum_type, poles, ensPole, weights, ensWeight, vacuum_energy, sub_zero,
    ite_true, one_smul, ← Finset.smul_sum, sum_hole_weight (hgs _).1, Finset.sum_add_distrib,
    rdm1Ens, transpose_sum, transpose_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [add_comm]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact restricted_weight (F a) e (n : ℂ)⁻¹ (partVec hH 1 (Ψ k) a)

private lemma range_ne_bot {U : Matrix (Fin M) (Fin n) ℂ} (hn : 0 < n) (hu : Uᴴ * U = 1) :
    LinearMap.range U.mulVecLin ≠ ⊥ := by
  intro heq
  have hz := LinearMap.range_eq_bot.mp heq
  have hU : U = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simpa only [mulVecLin_apply, LinearMap.zero_apply, zero_mulVec] using
      LinearMap.congr_fun hz (Pi.single j 1)
  rw [hU, Matrix.mul_zero] at hu
  have hh := congrFun (congrFun hu (⟨0, hn⟩ : Fin n)) ⟨0, hn⟩
  simp at hh

private lemma res_before {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    {W : ι → Matrix (Fin M) (Fin M) ℂ} {e x : ℝ} (h : ∀ i, e ≤ ω i) (hx : x < e) :
    res ω W x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [ite_eq_right ((hx.trans_le (h i)).ne'), zero_smul]

/-- At fixed interaction positive on the antisymmetric pair sector, the Green function
of the full equal-weight one-particle ground ensemble uniquely determines the one-body
Hamiltonian, even at a coincident addition and removal pole. -/
theorem IsVRepGreenEqBy.unique_one {h' : Matrix (Fin M) (Fin M) ℂ}
    {G : ℂ → Matrix (Fin M) (Fin M) ℂ} (hV : (twoBody V).IsHermitian)
    (hpos : PositiveOnPairs V) (H : IsVRepGreenEqBy V 1 h G)
    (H' : IsVRepGreenEqBy V 1 h' G) : h = h' := by
  obtain ⟨hh, n, ψ, e, hn, ho, hg, ha, hG⟩ := H
  obtain ⟨hh', m, φ, f, hm, ho', hg', ha', hG'⟩ := H'
  have H : (ham h V).IsHermitian := (oneBody_isHermitian hh).add hV
  have H' : (ham h' V).IsHermitian := (oneBody_isHermitian hh').add hV
  have hnψ k := (hg k).1
  have hnφ k := (hg' k).1
  have hψ k := (hg k).2.1
  have hφ k := (hg' k).2.1
  have hsame z hz := (hG z hz).symm.trans (hG' z hz)
  have heq (x : ℝ) : res (poles H e) (weights H ψ) x = res (poles H' f) (weights H' φ) x :=
    residue_eq_of_lehmann (fun z hz => by
      unfold poles weights
      rw [← greenEns_eq_ensSector (hH := H) (isNumConserving_ham h V) hnψ hψ hz,
        ← greenEns_eq_ensSector (hH := H') (isNumConserving_ham h' V) hnφ hφ hz]
      exact hsame z hz) x
  obtain ⟨hl, hr⟩ := edge_info H hpos hn hg ha
  obtain ⟨hl', hr'⟩ := edge_info H' hpos hm hg' ha'
  have hu := isometry_columns hnψ ho
  have hv := isometry_columns hnφ ho'
  have hef : e = f := by
    rcases lt_trichotomy e f with hlt | he | hgt
    · exfalso; apply range_ne_bot hn hu
      rw [← hr, heq, res_before hl' hlt]; simp
    · exact he
    · exfalso; apply range_ne_bot hm hv
      rw [← hr', ← heq, res_before hl hgt]; simp
  subst f
  have hrange := hr.symm.trans ((congrArg (fun A : Matrix (Fin M) (Fin M) ℂ =>
    LinearMap.range A.mulVecLin) (heq e)).trans hr')
  apply eq_of_greenEns_eq H H' (by simp [hn.ne']) hψ (fun k => (hnψ k).1)
    (by simp [hm.ne']) hφ (fun k => (hnφ k).1) hsame
  apply Matrix.transpose_injective
  rw [density_columns hnψ, density_columns hnφ]
  exact uniform_projector_unique _ _ hu hv hrange

end QM.Green
