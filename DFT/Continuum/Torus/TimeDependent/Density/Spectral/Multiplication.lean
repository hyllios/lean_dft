/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GraphEnergy

/-!
# The multiplication term in the spectral limit

## Main results

The physical potential action on the exchange sector is continuous under the mixed Sobolev
bounds and preserves H² for H² potentials. Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool}

local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- Lift the full multiplication term to the sector whenever its coefficients define a vector. -/
noncomputable def sectorPotentialAction (W : Fn D) (x : S) : S := by
  classical
  exact if h : ∃ y : S, ⇑y.val = potAct W x.val then h.choose else 0

/-- On the physical domain the lifted multiplication term has its full coefficients. -/
theorem sectorPotentialAction_apply (hD : D ≤ 3) (W : Fn D) (x : S) (hw : MemL2 W)
    (hx : MemHsN 2 x.val) : ⇑(sectorPotentialAction W x).val = potAct W x.val := by
  classical
  obtain ⟨_, _, hb⟩ := nx_potAct_L2 (N := N) hD
  have hm := (hb W x.val hw hx).1
  have hl : Memℓp (potAct W x.val) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using hm
  have hs : IsSymm fermionic (potAct W x.val) := by
    intro σ p
    let ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1
    have he : permWf σ x.val = ε • (x.val : Wf N D) := funext (x.property σ)
    change permWf σ (potAct W x.val) p = ε * potAct W x.val p
    rw [← potAct_permWf, he, nx_potAct_smul]
    rfl
  have he : ∃ y : S, ⇑y.val = potAct W x.val := ⟨⟨⟨_, hl⟩, hs⟩, rfl⟩
  simp only [sectorPotentialAction, dite_eq_left he]
  exact he.choose_spec

/-- The mixed H¹₁ norm controls the product with an L² one-body potential. -/
theorem spectral_potAct_h11 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (x : Wf N D), MemL2 W → MemHsN 2 x → NxH11 x →
      normL2SqN (potAct W x) ≤ C * normL2Sq W * normH11Sq x := by
  have hdim : (D : ℝ) / 2 < 0 + 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  obtain ⟨C, hC, hb⟩ := ne_inner_potAct_bound (N := N) (D := D) (s₁ := 0) (s₂ := 2)
    le_rfl (by norm_num) hdim
  obtain ⟨_, _, hm⟩ := nx_potAct_L2 (N := N) hD
  refine ⟨C * N, by positivity, fun W x hW hx h11 => ?_⟩
  have hw : Summable (fun q => (1 + kSq q) ^ (0 : ℝ) * ‖W q‖ ^ 2) := by simpa [MemL2] using hW
  obtain ⟨hs, hle⟩ := nx_totNormSq_u_le h11
  have h := (hb W x (potAct W x) hw hs (hm W x hW hx).1).2
  simp only [ne_inner_self, norm_real, Real.norm_eq_abs, abs_of_nonneg (ne_normL2SqN_nonneg _),
    Real.rpow_zero, one_mul] at h
  change normL2SqN (potAct W x) ^ 2 ≤
    C * normL2SqN (potAct W x) * normL2Sq W * totNormSq 2 (fun p => ‖x p‖) at h
  have hpow : normL2SqN (potAct W x) ≤ C * normL2Sq W * totNormSq 2 (fun p => ‖x p‖) := by
    by_cases hz : normL2SqN (potAct W x) = 0
    · rw [hz]
      exact mul_nonneg (mul_nonneg hC (nx_normL2Sq_nonneg W))
        (tsum_nonneg fun _ => mul_nonneg (ne_totWeight_nonneg ..) (sq_nonneg _))
    · have hp := lt_of_le_of_ne (ne_normL2SqN_nonneg (potAct W x)) (Ne.symm hz)
      exact (le_of_mul_le_mul_left (a := normL2SqN (potAct W x)) (by nlinarith) hp)
  calc _ ≤ _ := hpow
    _ ≤ C * normL2Sq W * (N * normH11Sq x) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg hC (nx_normL2Sq_nonneg W))
    _ = _ := by ring

/-- Strong convergence of the product along any filter, including within-interval time limits. -/
theorem spectral_potAct_tendsto (hD : D ≤ 3) {α : Type*} {l : Filter α}
    (w : α → Fn D) (x : α → S) (W : Fn D) (y : S) {B : ℝ}
    (hw : MemL2 W) (hy : MemHsN 2 y.val) (hyw : NxH11 y.val)
    (hb : ∀ᶠ n in l, MemL2 (w n) ∧ MemHsN 2 (x n).val ∧
      NxH11 (x n).val ∧ normHsSqN 2 (x n).val ≤ B)
    (h₁ : Tendsto (fun n => normL2Sq (w n - W)) l (𝓝 0))
    (h₂ : Tendsto (fun n => normH11Sq ((x n).val - y.val)) l (𝓝 0)) :
    Tendsto (fun n => sectorPotentialAction (w n) (x n)) l (𝓝 (sectorPotentialAction W y)) := by
  obtain ⟨C, hC, hc⟩ := nx_potAct_L2 (N := N) hD
  obtain ⟨K, _, hk⟩ := spectral_potAct_h11 (N := N) hD
  have hn (z : S) : normL2SqN z.val = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val).symm
  have hlim := (((h₁.const_mul C).mul_const B).const_mul 2).add
    ((h₂.const_mul (K * normL2Sq W)).const_mul 2)
  simp only [mul_zero, zero_mul, add_zero] at hlim
  have hsq : Tendsto (fun n => ‖sectorPotentialAction (w n) (x n) -
      sectorPotentialAction W y‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hlim
    filter_upwards [hb] with n hh
    obtain ⟨hwn, hxn, h11, hbd⟩ := hh
    let a : Wf N D := (x n).val
    let z : Wf N D := y.val
    have hA := hc (w n - W) a (qb_memL2_sub hwn hw) hxn
    have hB := hc W (z - a) hw (ne_memHsN_sub hy hxn)
    have hA' := hA.2.trans (mul_le_mul_of_nonneg_left hbd
      (mul_nonneg hC (nx_normL2Sq_nonneg _)))
    have hB' := hk W (a - z) hw (ne_memHsN_sub hxn hy) (h11.sub hyw)
    have hflip : normL2SqN (potAct W (z - a)) = normL2SqN (potAct W (a - z)) := by
      rw [potAct_sub hw hy.memL2N hxn.memL2N, potAct_sub hw hxn.memL2N hy.memL2N]
      exact tsum_congr fun p => congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev _ _)
    have h := normL2SqN_sub_le hA.1 hB.1
    rw [hflip] at h
    rw [ne_potAct_sub_left hwn hw hxn.memL2N, potAct_sub hw hy.memL2N hxn.memL2N] at h
    rw [← hn]
    change normL2SqN (⇑(sectorPotentialAction (w n) (x n)).val -
      ⇑(sectorPotentialAction W y).val) ≤ _
    rw [sectorPotentialAction_apply hD _ _ hwn hxn, sectorPotentialAction_apply hD _ _ hw hy]
    have he : potAct (w n) a - potAct W z =
        (potAct (w n) a - potAct W a) - (potAct W z - potAct W a) := by abel
    rw [ne_potAct_sub_left hwn hw hxn.memL2N] at hA'
    exact (congrArg normL2SqN he).le.trans (h.trans (add_le_add
      (mul_le_mul_of_nonneg_left hA' (by norm_num)) (mul_le_mul_of_nonneg_left hB' (by norm_num))))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- The spatial H² product bound for the sum of multipliers over every particle. -/
theorem spectral_potAct_h2 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (x : Wf N D), MemHs 2 W → MemHsN 2 x →
      MemHsN 2 (potAct W x) ∧ normHsSqN 2 (potAct W x) ≤ C * normHsSq 2 W * normHsSqN 2 x := by
  classical
  obtain ⟨C, hC, h⟩ := mulOne_bound_Hs (N := N) hD (s := 2) le_rfl
  have h0 (W : Fn D) (x : Wf N D) (hw : MemHs 2 W) (hx : MemHsN 2 x) :
      MemHsN 2 (mulOne W x) ∧
      normHsSqN 2 (mulOne W x) ≤ C * normHsSq 2 W * normHsSqN 2 x := by
    have hm : Summable (fun p => (1 + kSqN p ^ 2) * totWeight (2 - (2 : ℕ)) p * ‖x p‖ ^ 2) := by
      simpa only [Nat.cast_ofNat, sub_self, totWeight, Real.rpow_zero, mul_one, MemHsN] using hx
    simpa only [Nat.cast_ofNat, sub_self, totWeight, Real.rpow_zero, mul_one, normHsSqN] using
      h W x hw hm
  refine ⟨N * (N * C), by positivity, fun W x hw hx => ?_⟩
  have hj (j : Fin N) : MemHsN 2 (neMj j W x) ∧
      normHsSqN 2 (neMj j W x) ≤ C * normHsSq 2 W * normHsSqN 2 x := by
    let σ := Equiv.swap (0 : Fin N) j
    have he : permWf σ (neMj j W x) = mulOne W (permWf σ x) := by
      funext p
      simp only [permWf, neMj, σ, mulOne, ne_comp_swap_apply]
      exact tsum_congr fun q => by rw [ne_update_swap]
    have hm := h0 W (permWf σ x) hw ((memHsN_permWf σ 2 x).2 hx)
    rw [← he, normHsSqN_permWf, normHsSqN_permWf] at hm
    exact ⟨(memHsN_permWf σ 2 _).1 hm.1, hm.2⟩
  let d (p : Fin N → Mom D) := 1 + kSqN p ^ 2
  have hd (p) : 0 ≤ d p := by dsimp [d]; positivity
  have hdom (p) : d p * ‖potAct W x p‖ ^ 2 ≤
      (N : ℝ) * ∑ j, d p * ‖neMj j W x p‖ ^ 2 := by
    rw [ne_potAct_eq_sum, Finset.sum_apply, ← Finset.mul_sum]
    have h₁ := norm_sum_le (Finset.univ : Finset (Fin N)) fun j => neMj j W x p
    have h₂ := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun j => ‖neMj j W x p‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h₂
    have h₃ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂) (hd p)
    linarith
  have hs : Summable (fun p => (N : ℝ) * ∑ j, d p * ‖neMj j W x p‖ ^ 2) :=
    (summable_sum fun j _ => (hj j).1).mul_left _
  have hm : MemHsN 2 (potAct W x) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (hd p) (sq_nonneg _)) hdom hs
  refine ⟨hm, (Summable.tsum_le_tsum hdom hm hs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => (hj j).1]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hj j).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : 0 ≤ (N : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left hsum hN).trans_eq (by ring)

end DFT.Continuum.Torus.TimeDependent.Density
