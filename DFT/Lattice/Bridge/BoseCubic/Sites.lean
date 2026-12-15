/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Fourier
import DFT.Lattice.Bridge.BoseCubic.Inverse
import DFT.Lattice.Bridge.BoseLattice.Inverse

/-!
# From the cubic momentum sum to the full site inverse

## Main results

* `local_density` computes the incoherent density at each site.
* `site_inverse` identifies the unique fields even among nonuniform references.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section
open QM.Finite Matrix Matrix.Spectral
open scoped ComplexOrder ComplexConjugate

variable {n : ℕ}
variable {β d e : ℝ}

theorem stable (n : ℕ) (he : 0 < e) :
    (field (hopping n) (fun _ ↦ 6 + e)).PosDef := by
  rw [diagonalize]
  have hp : (diagonal (fun k : Mode n ↦ ((e + energy k : ℝ) : ℂ))).PosDef :=
    PosDef.diagonal fun k ↦ Complex.zero_lt_real.mpr
      (add_pos_of_pos_of_nonneg he (energy_nonneg k))
  apply hp.mul_mul_conjTranspose_same
  intro u v huv
  have hh := congrArg (fun z ↦ z ᵥ* (fourier n)ᴴ) huv
  simpa only [vecMul_vecMul, complete, vecMul_one] using hh

lemma hermitian_hopping (n : ℕ) : (hopping n).IsHermitian := by
  have hh := (stable n zero_lt_one).isHermitian
  unfold field at hh
  have hd : (diagonal (fun _ : Site n ↦ ((6 + 1 : ℝ) : ℂ))).IsHermitian := by
    simp [IsHermitian, diagonal_conjTranspose]
  simpa only [add_sub_cancel_right] using hh.sub hd

theorem local_density (β : ℝ) (he : 0 < e) (x : Site n) :
    site (cfc (depletion β) (field (hopping n) (fun _ ↦ 6 + e))) x = density β n e := by
  let H := field (hopping n) (fun _ ↦ 6 + e)
  let f (k : Mode n) := depletion β (e + energy k)
  have hc : cfc (depletion β) H * fourier n =
      fourier n * diagonal (fun k ↦ (f k : ℂ)) := by
    ext y k
    rw [Matrix.mul_diagonal, mul_comm]
    have hh := (stable n he).isHermitian.cfc_mulVec_of_mulVec_eq
      (E := e + energy k) (eigen e k) (depletion β)
    exact congrFun hh y
  have hh : cfc (depletion β) H =
      fourier n * diagonal (fun k ↦ (f k : ℂ)) * (fourier n)ᴴ := by
    rw [← hc, Matrix.mul_assoc, complete, Matrix.mul_one]
  change site (cfc (depletion β) H) x = _
  rw [site, hh, Matrix.mul_apply, Complex.re_sum, density, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply, mul_right_comm, modulus]
  have heq : Fintype.card (Site n) = (n + 1) ^ 3 := by simp [Site]
  rw [heq, Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]

/-- The gap and source lifted to the site variables of the general thermal inverse. -/
def fields (n : ℕ) (p : ℝ × ℂ) : (Site n → ℝ) × (Site n → ℂ) :=
  (fun _ ↦ onsite p, fun _ ↦ p.2)

theorem site_inverse (hb : 0 < β) (hd : 0 < d) (z : ℂ)
    (p : (Site n → ℝ) × (Site n → ℂ)) :
    BoseLattice.Thermal (hopping n) β (fun _ ↦ ‖z‖ ^ 2 + d) (fun _ ↦ z) p ↔
      p = fields n (inverse hb n d z) := by
  have ht : BoseLattice.Thermal (hopping n) β (fun _ ↦ ‖z‖ ^ 2 + d) (fun _ ↦ z)
      (fields n (inverse hb n d z)) := by
    obtain ⟨hp, he, _⟩ := (uniform_inverse hb n hd z _).mpr rfl
    apply (BoseLattice.thermal_iff hb).mpr
    refine ⟨⟨stable n hp, ?_⟩, (uniform_action _ z).symm⟩
    funext x
    exact (local_density β hp x).trans (he.trans (add_sub_cancel_left _ _).symm)
  exact ⟨fun h ↦ (BoseLattice.thermal_inverse (hermitian_hopping n) hb _ _).2 _ _ h ht,
    fun he ↦ he.symm ▸ ht⟩

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
