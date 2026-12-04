/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.KohnSham.Dirichlet.Meagre

/-!
# Densities with a `C¹` profile are meagre

A sharpening of `Line/GroundState/KohnSham/Dirichlet/Meagre`: in the space `SN n` of `N`-representable densities, the densities
whose profile is `C¹` on `[0, 1]` (vanishing at the walls) already form a meagre set. A `C¹` profile
has `|K(t + h) - 2K(t) + K(t - h)| ≤ h` for all small `h` (uniform continuity of `K'`), a closed
condition `Bset k` for `h ≤ 1/(k+1)`. Its interior is empty since
`h = o(√h)` (`exists_not_D2Set`, `Line/GroundState/KohnSham/Dirichlet/Baire`).

* `Bset`, `isClosed_Bset`, `exists_not_Bset`, `isNowhereDense_BsetS`.
* `C1Dens`; **`meagre_C1Dens`**.
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set Box SturmLiouville Real Filter Topology

/-! ### The closed sets `Bset k` -/

/-- Second differences of `ρ_f` at most `h` for `h ≤ 1/(k+1)`. -/
noncomputable abbrev Bset (k : ℕ) : Set L2I := D2Set (fun h => h) (1 / ((k : ℝ) + 1))

lemma isClosed_Bset (k : ℕ) : IsClosed (Bset k) := isClosed_D2Set _ _

/-- Second differences of `ρ_f` at most `L h` for `h ≤ 1/(k+1)`. -/
noncomputable abbrev BsetL (L : ℝ) (k : ℕ) : Set L2I := D2Set (fun h => L * h) (1 / ((k : ℝ) + 1))

lemma Bset_eq (k : ℕ) : Bset k = BsetL 1 k := by
  unfold Bset BsetL
  congr 1
  funext h
  rw [one_mul]

lemma isClosed_BsetL (L : ℝ) (k : ℕ) : IsClosed (BsetL L k) := isClosed_D2Set _ _

/-! ### Empty interior -/

variable {n : ℕ}

/-- **`BsetL L k` has empty interior in `SN n`.** -/
theorem exists_not_BsetL {L : ℝ} (_hL : 0 ≤ L) (k : ℕ) {x : L2I} (hx : x ∈ SN n)
    (hxB : x ∈ BsetL L k) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ SN n, ‖y - x‖ < ε ∧ y ∉ BsetL L k :=
  exists_not_D2Set (by positivity)
    (by simpa using tendsto_mul_rpow_div_sqrt (L := L) (p := 1) (by norm_num)) hx hxB hε

/-- **`Bset k` has empty interior in `SN n`.** -/
theorem exists_not_Bset (k : ℕ) {x : L2I} (hx : x ∈ SN n) (hxB : x ∈ Bset k) {ε : ℝ}
    (hε : 0 < ε) : ∃ y ∈ SN n, ‖y - x‖ < ε ∧ y ∉ Bset k := by
  rw [Bset_eq] at hxB ⊢
  exact exists_not_BsetL zero_le_one k hx hxB hε

/-! ### Meagreness -/

/-- `Bset k` in `SN n`. -/
noncomputable def BsetS (n : ℕ) (k : ℕ) : Set (SN n) := Subtype.val ⁻¹' Bset k

lemma isNowhereDense_BsetS (k : ℕ) : IsNowhereDense (BsetS n k) :=
  isNowhereDense_D2Set (by positivity)
    (by simpa using tendsto_mul_rpow_div_sqrt (L := 1) (p := 1) (by norm_num))

/-- `ρ` has a profile `K` that is `C¹` on `[0, 1]` and vanishes at the walls. -/
def C1Dens (ρ : C01 → ℝ) : Prop :=
  ∃ K K' : ℝ → ℝ, ContinuousOn K' (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K (K' t) (Icc 0 1) t) ∧ K 0 = 0 ∧ K 1 = 0 ∧
    ρ = fun u => ∫ t, iccExt u t * K t ∂vol01

/-- A `C¹` profile has second differences at most `h` for small `h`. -/
lemma D2_le_of_C1 {K K' : ℝ → ℝ} (hK' : ContinuousOn K' (Icc 0 1))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K (K' t) (Icc 0 1) t) :
    ∃ k : ℕ, ∀ t h : ℝ, 0 ≤ h → h ≤ 1 / ((k : ℝ) + 1) → 0 ≤ t - h → t + h ≤ 1 →
      |D2 K t h| ≤ h := by
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hK') (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
  refine ⟨k, fun t h h0 hk' h1 h2 => ?_⟩
  have hhd : h < d := lt_of_le_of_lt hk' hk
  have m2 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- `|K(t+h) - K(t) - h K'(t)| ≤ h/2` and `|K(t) - K(t-h) - h K'(t)| ≤ h/2`
  have side : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → t ∈ Icc a b → b - a ≤ h →
      ‖(K b - b * K' t) - (K a - a * K' t)‖ ≤ 1 / 2 * (b - a) := by
    intro a b ha hab hb hta hba
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => K s - s * K' t)
      (f' := fun s => K' s - K' t) (fun s hs => ?_) (fun s hs => ?_) b ⟨hab, le_rfl⟩
    · exact (((hK s (hsub hs)).mono hsub).sub
        ((hasDerivWithinAt_id s _).mul_const (K' t))).congr_deriv (by simp)
    · have hs' : s ∈ Icc (0 : ℝ) 1 := hsub (Ico_subset_Icc_self hs)
      have hdist : dist s t < d := by
        rw [Real.dist_eq]
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, hta.1, hta.2]
      have := hu s hs' t m2 hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]; linarith
  have s1 := side t (t + h) m2.1 (by linarith) h2 ⟨le_rfl, by linarith⟩ (by linarith)
  have s2 := side (t - h) t h1 (by linarith) m2.2 ⟨by linarith, le_rfl⟩ (by linarith)
  rw [Real.norm_eq_abs] at s1 s2
  rw [D2]
  have e : K (t + h) - 2 * K t + K (t - h) =
      ((K (t + h) - (t + h) * K' t) - (K t - t * K' t)) -
        ((K t - t * K' t) - (K (t - h) - (t - h) * K' t)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : t + h - t = h := by ring
  have : t - (t - h) = h := by ring
  nlinarith [abs_nonneg ((K (t + h) - (t + h) * K' t) - (K t - t * K' t))]

lemma mem_BsetS_of_C1Dens (x : SN n) (h : C1Dens (rhoF x)) : ∃ k : ℕ, x ∈ BsetS n k := by
  obtain ⟨K, K', hK', hK, hK0, hK1, hρ⟩ := h
  obtain ⟨k, hk⟩ := D2_le_of_C1 hK' hK
  have heq := prim_sq_eq_of_profile x (fun t ht => (hK t ht).continuousWithinAt) hK0 hK1 hρ
  refine ⟨k, fun t h h0 hk' h1 h2 => ?_⟩
  have m1 : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have m2 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : t - h ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have e : D2 (fun s => prim (x : L2I) s ^ 2) t h = D2 K t h := by
    simp only [D2]; rw [heq _ m1, heq _ m2, heq _ m3]
  rw [e]
  exact hk t h h0 hk' h1 h2

/-- **Densities with a `C¹` profile are meagre** in the space of `N`-representable densities. -/
theorem meagre_C1Dens : IsMeagre {x : SN n | C1Dens (rhoF x)} :=
  (isMeagre_iUnion fun k : ℕ => (isNowhereDense_BsetS (n := n) k).isMeagre).mono
    fun x hx => mem_iUnion.2 (mem_BsetS_of_C1Dens x hx)

end DFT.Continuum.Line.GroundState
