/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.SquareRoot
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.FullSquareRoot
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# The composed graph domain in Definition 2.5

## Main results

* `spectral_sqrt_weighted_domain` gives the domain of the composition of the
  actual positive Hamiltonian square root and the total-momentum weight
  `(1+|P|)^s` on every exchange-sector vector.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
section Sector
local notation3 "S" => ↥(exchangeSector N D fermionic)
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)

omit [NeZero N] in
private theorem power_domain (s : ℝ) (hs : 0 ≤ s) (a : Wf N D) :
    MemHsN 1 (rgMul (fun q => (1 + √(kSq q)) ^ s) a) ↔
      MemHsN 1 a ∧ MemHsN 1 (rgMul (fun q => (√(kSq q)) ^ s) a) := by
  let r (p : Fin N → Mom D) := √(kSq (totalMom p))
  let w (p : Fin N → Mom D) := (1 + kSqN p ^ 1) * ‖a p‖^2
  let e := 2 * s
  have he : 0 ≤ e := mul_nonneg (by norm_num) hs
  have hr p : 0 ≤ r p := Real.sqrt_nonneg _
  have hw p : 0 ≤ w p := by dsimp [w]; positivity [kSqN_nonneg p]
  have hsimp (g : Mom D → ℝ) (hg : ∀ q, 0 ≤ g q) (p : Fin N → Mom D) :
      (1 + kSqN p ^ 1) * ‖rgMul (fun q => (g q) ^ s) a p‖ ^ 2 =
        g (totalMom p) ^ e * w p := by
    simp only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, w]
    rw [← Real.rpow_mul_natCast (hg _)]
    dsimp only [e]
    norm_num
    ring_nf
  have hU := hsimp (fun q => 1 + √(kSq q)) (fun q => by positivity)
  have hV := hsimp (fun q => √(kSq q)) (fun q => Real.sqrt_nonneg _)
  change Summable _ ↔ Summable w ∧ Summable _
  simp only [hU, hV]
  change Summable (fun p => (1 + r p) ^ e * w p) ↔
    Summable w ∧ Summable (fun p => r p ^ e * w p)
  constructor
  · intro h
    refine ⟨Summable.of_nonneg_of_le hw (fun p => ?_) h,
      Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.rpow_nonneg (hr p) _) (hw p))
        (fun p => ?_) h⟩
    · exact le_mul_of_one_le_left (hw p) (Real.one_le_rpow (by linarith [hr p]) he)
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hr p) (le_add_of_nonneg_left zero_le_one) he) (hw p)
  · rintro ⟨ha, hb⟩
    apply Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.rpow_nonneg (by linarith [hr p]) _)
      (hw p)) _ ((ha.add hb).mul_left (2 ^ e))
    intro p
    have h := mul_le_mul_of_nonneg_right (paper_aux_rpow_le (hr p) he) (hw p)
    exact h.trans_eq (by ring)

include hf he hv in
/-- Definition 2.5 for every nonnegative real exponent in the physical Hilbert
eigenbasis. Both powers of the total momentum have their maximal domains. -/
theorem spectral_sqrt_weighted_domain (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u)
    (s : ℝ) (hs : 0 ≤ s) (x : S) :
    (∃ u y : S, (u.val : Wf N D) = rgMul (fun q => (1 + √(kSq q)) ^ s) x.val ∧
      HasHamiltonianSqrt b E K u y) ↔
      MemHsN 1 x.val ∧ MemHsN 1 (rgMul (fun q => (√(kSq q)) ^ s) x.val) := by
  let g (q : Mom D) := (1 + √(kSq q)) ^ s
  constructor
  · rintro ⟨u, y, hu, hy⟩
    apply (power_domain s hs x.val).1
    rw [← hu]
    exact (spectral_sqrt_domain b E hf he hv K hK hfloor u).1 ⟨y, hy⟩
  · intro hx
    have hm := (power_domain s hs x.val).2 hx
    have hL : Memℓp (rgMul g x.val) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa [MemL2N] using memL2N_of_memHsN hm
    let u : S := ⟨⟨rgMul g x.val, hL⟩, rg_isSymm_rgMul _ x.prop⟩
    obtain ⟨y, hy⟩ := (spectral_sqrt_domain b E hf he hv K hK hfloor u).2 hm
    exact ⟨u, y, rfl, hy⟩

end Sector

section Full

open scoped lp
variable {ι : Type}
local notation "X" => ℓ²(Fin N → Mom D, ℂ)
variable (b : HilbertBasis ι ℂ (ℓ²(Fin N → Mom D, ℂ))) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i) ∧ hamAct Vee 0 (b i) = (E i : ℂ) • (b i : Wf N D))

variable (hv : VeeAssumption Vee)

include hf he hv in
/-- The displayed maximal graph domain of Definition 2.5 on the full
many-body Hilbert space, with no particle exchange restriction. -/
theorem full_spectral_sqrt_weighted_domain (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u)
    (s : ℝ) (hs : 0 ≤ s) (x : X) :
    (∃ u y : X, (u : Wf N D) = rgMul (fun q => (1 + √(kSq q)) ^ s) x ∧
      HasFullHamiltonianSqrt b E K u y) ↔
      MemHsN 1 x ∧ MemHsN 1 (rgMul (fun q => (√(kSq q)) ^ s) x) := by
  constructor
  · rintro ⟨u, y, hu, hy⟩
    apply (power_domain s hs x).1
    rw [← hu]
    exact (full_spectral_sqrt_domain b E hf he hv K hK hfloor u).1 ⟨y, hy⟩
  · intro hx
    have hm := (power_domain s hs x).2 hx
    have hL : Memℓp (rgMul (fun q => (1 + √(kSq q)) ^ s) x) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa [MemL2N] using memL2N_of_memHsN hm
    let u : X := ⟨_, hL⟩
    obtain ⟨y, hy⟩ := (full_spectral_sqrt_domain b E hf he hv K hK hfloor u).2 hm
    exact ⟨u, y, rfl, hy⟩

end Full
end DFT.Continuum.Torus.TimeDependent.Density
