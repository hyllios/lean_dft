/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Kernel
import DFT.Lattice.Bridge.Onsite.Parity

/-!
# An exact interacting ground branch

The staggered vector has zero hopping energy for every source
strength. At the endpoint it remains a ground state.

## Main results

* `simple` gives the ground energy and uniqueness for d greater than one.
* `observations` evaluates the local data, including at the endpoint.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

def scale (d : ℝ) := (Real.sqrt (2*(d^2+1)))⁻¹
def state (d : ℝ) : Fock 4 := WithLp.toLp 2 ((scale d : ℂ) • raw d)
def amplitude (d : ℝ) := d / (d^2+1)

def Data (Ψ : Fock 4) (r : ℝ) : Prop :=
  siteA Ψ = 1 ∧ siteB Ψ = 1 ∧ pairingMatrix (fockDensity Ψ) 1 0 = r ∧
    pairingMatrix (fockDensity Ψ) 3 2 = -(r : ℂ)

variable (d : ℝ)

lemma scale_pos : 0 < scale d := by unfold scale; positivity

lemma scale_sq : scale d ^ 2 = (2*(d^2+1))⁻¹ := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity)]

lemma unit : ‖state d‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, all_configs]
  norm_num [state, raw, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ, norm_mul,
    mul_pow, Complex.norm_real,Real.norm_eq_abs,sq_abs,scale_sq]
  field_simp
  ring

lemma zero_mode (hd : 1 ≤ d) : shifted d *ᵥ (state d).ofLp = 0 := by
  apply (positive hd).dotProduct_mulVec_zero_iff.mp
  rw [form]
  norm_num [state,raw,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,
    energy,evenForm,oddForm,mul_comm]
  ring_nf

theorem observations : Data (state d) (amplitude d) := by
  unfold Data
  rw [charge_A _ (unit d),charge_B _ (unit d),pair_A,pair_B]
  have hs : (scale d : ℂ)^2 = (2*((d : ℂ)^2+1))⁻¹ := by
    rw [← Complex.ofReal_pow, scale_sq]; simp
  norm_num [state,raw,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,evenEven,evenOdd,
    oddEven,Table.delta,Table.pair,Table.flip,amplitude]
  constructor <;> ring_nf <;> rw [hs,_root_.mul_inv_rev] <;> ring

theorem simple (hd : 1 < d) : SimpleBottom (system d) (-(d^2+1)) (state d) := by
  have he : system d - (-(d^2+1)) • (1 : Op) = shifted d := by
    rw [neg_smul,sub_neg_eq_add,← Complex.coe_smul]
    simp [shifted]
  have hz (x : Vec) : system d *ᵥ x = (-(d^2+1)) • x ↔ shifted d *ᵥ x = 0 := by
    rw [← he, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  refine ⟨unit d,(hz _).mpr (zero_mode d hd.le),he.symm ▸ positive hd.le,?_⟩
  intro x hx
  refine ⟨x ∅ / (scale d : ℂ),?_⟩
  have hn : (scale d : ℂ) ≠ 0 := by exact_mod_cast (scale_pos d).ne'
  rw [state, WithLp.ofLp_toLp, smul_smul, div_mul_cancel₀ _ hn]
  exact kernel hd ((hz _).mp hx)

end

end DFT.Lattice.Bridge.Staggered
