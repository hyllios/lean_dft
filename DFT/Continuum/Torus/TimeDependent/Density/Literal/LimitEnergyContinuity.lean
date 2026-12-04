/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Main
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12

/-!
# The limiting energy in the proof of Lemma 3.12

## Main results

* `reproducing_energy_lipschitz` bounds the increments of the actual, unshifted energy
  after the cutoff is removed. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set
open scoped Topology

variable {N D : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool}

private theorem cutoff_energy_tendsto (hv : VeeAssumption Vee) {f : Wf N D}
    (h2 : MemHsN 2 f) (h12 : MemH12 f) :
    Tendsto (fun n : ℕ => rgEM Vee 0 n f) atTop (𝓝 (energyTwo Vee 0 f)) := by
  have h := rg_Qf_tendsto hv (K := 0) le_rfl (Eventually.of_forall fun n : ℕ =>
    (ne_memHsN_one (rg_memHsN_rgMul_b 2 n h2)).1) (rg_normH12Sq_eq h12).2.1 (rg_bM_tendsto h12)
  simp_rw [rg_EM_eq hv 0 _ h2]
  exact h.const_add (rgQf Vee 0 f)

/-- The last limit in Lemma 3.12 gives a Lipschitz estimate for the unshifted energy.
The cutoff is removed in both endpoint forms of the increment inequality. -/
theorem reproducing_energy_lipschitz (hD : D ≤ 3) (hv : VeeAssumption Vee)
    {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c τ : ℝ}
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T)
    {W : ℝ → Fn D} {Ψ : ℝ → Wf N D} (hW : BddHs 2 W τ)
    (hr : ∀ t ∈ Icc 0 τ, IsReal (W t)) (hsol : IsSolution Vee W Ψ₀ τ Ψ)
    (hd : ∀ t ∈ Icc 0 τ, density (Ψ t) = ρ t) :
    ∃ L ≥ (0 : ℝ), ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
      |energyTwo Vee 0 (Ψ t) - energyTwo Vee 0 (Ψ s)| ≤ L * |t - s| := by
  obtain ⟨B, hB⟩ := (data.regularity hD hv τ hτ W Ψ hW hr hsol hd).bdd
  obtain ⟨A, hA⟩ := hW
  obtain ⟨F, hF⟩ := rg_contHsN_bdd hsol.1
  obtain ⟨J, hJ⟩ := data.mem_D.2.2.1.bdd
  have hwl t ht := And.intro (hr t ht) (memHs_mono (Nat.zero_le _) (hA t ht).1)
  have hdiv := divCurrent_eq_of_density hD hv data hτ hwl hsol hd
  obtain ⟨C, hC, hrate⟩ := rg_D_bound (N := N) hD hv (K := 0) le_rfl
  let L := C * √A * (√J + √F * √B + max B 0)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, hL, fun s hs t ht => ?_⟩
  have rate (M : ℕ) (u : ℝ) (hu : u ∈ Icc 0 τ) : |rgD Vee 0 M (W u) (Ψ u)| ≤ L := by
    have htT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hτ.2⟩
    have he : divCurrent (Ψ u) = -ρ' u := neg_eq_iff_eq_neg.mp (hdiv u hu)
    have h2 := hsol.1.1 u hu
    have h1 := (ne_memHsN_one h2).1
    have hsym := IsSolution.isSymm hD hv hwl data.symm hsol u hu
    have hb := (rg_rgEbar_le_H12 M h1 (hB u hu).1).trans (hB u hu).2
    have hx := hrate M (W u) (Ψ u) fermionic (Nat.cast_nonneg _) (hr u hu) (hA u hu).1 h2 hsym
      (he ▸ (hJ u htT).1.neg)
    have hj : normHsSq 2 (divCurrent (Ψ u)) ≤ J := by simpa [he, normHsSq] using (hJ u htT).2
    refine hx.trans ?_
    dsimp [L]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hA u hu).2) hC)
      (add_le_add (add_le_add (Real.sqrt_le_sqrt hj)
        (mul_le_mul (Real.sqrt_le_sqrt (hF u hu)) (Real.sqrt_le_sqrt hb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (hb.trans (le_max_left _ _)))
      (by have := rg_rgEbar_nonneg (M : ℝ) (Ψ u); positivity) (by positivity)
  refine le_of_tendsto (((cutoff_energy_tendsto hv (hsol.1.1 t ht) (hB t ht).1).sub
    (cutoff_energy_tendsto hv (hsol.1.1 s hs) (hB s hs).1)).abs) (Eventually.of_forall fun n => ?_)
  have deriv := (rg_EM_deriv hv hD 0 n hsol (fun u hu => (hA u hu).1)).2
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) deriv
    (fun u hu => by simpa [Real.norm_eq_abs] using rate n u hu) (convex_Icc 0 τ) hs ht
  simpa [Real.norm_eq_abs] using h

end DFT.Continuum.Torus.TimeDependent.Density
