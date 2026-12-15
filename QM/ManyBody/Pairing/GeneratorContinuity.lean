/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ThermalGenerator
import QM.Finite.Ensemble.SpectralCooling

/-!
# Excitation energies modulo additive constants

## Main results

* `generator_gaps` passes from convergence of the doubled generator
  to convergence of every ordered many-body energy difference.
-/

namespace QM.ManyBody.Nambu
open Matrix QM.Finite QM.Finite.SpectralCooling Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

section
variable {d : Type*} [Fintype d] [DecidableEq d] {A B : Matrix d d ℂ}

lemma energy_affine (hA : A.IsHermitian) (hB : B.IsHermitian)
    {r c : ℝ} (hr : 0 ≤ r) (he : B = r • A + c • (1 : Matrix d d ℂ))
    (i : Fin (Fintype.card d)) : energy hB i = r * energy hA i + c := by
  have hn : -A = cfc (fun x : ℝ => -id x) A := by
    rw [cfc_neg, cfc_id ℝ A hA.isSelfAdjoint]
  have ha := decreasing_cfc hA _ (fun _ _ h => neg_le_neg h) hn hA.neg
  have hc : B = cfc (fun x : ℝ => c - r * id x) (-A) := by
    rw [cfc_sub, cfc_const c _ hA.neg.isSelfAdjoint, cfc_const_mul,
      cfc_id ℝ _ hA.neg.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, smul_neg,
      sub_neg_eq_add, add_comm, he]
  have hb := decreasing_cfc hA.neg _
    (fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hr) c) hc hB
  rw [energy, energy, hb, ha]
  simp [add_comm]

lemma energy_shift (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c : ℂ} (he : A = B + c • (1 : Matrix d d ℂ)) (i j : Fin (Fintype.card d)) :
    energy hA i - energy hA j = energy hB i - energy hB j := by
  have h : (c : ℂ) = c.re := by
    have hh := hA.sub hB
    rw [he, add_sub_cancel_left] at hh
    let k := (Fintype.equivOfCardEq (Fintype.card_fin _)) i
    have hk := hh.apply k k
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.star_def] at hk
    exact (Complex.conj_eq_iff_re.mp hk).symm
  have he' : A = (1 : ℝ) • B + c.re • (1 : Matrix d d ℂ) := by
    rw [one_smul, ← Complex.coe_smul, ← h, he]
  rw [energy_affine hB hA zero_le_one he', energy_affine hB hA zero_le_one he']
  ring

end

variable {M : ℕ}
local notation "Op" => FockOp M
local notation "Idx" => Fin (Fintype.card (Finset (Fin M)))

private lemma shift {A : Op} (ha : A.IsHermitian) (hq : QuadraticFermion A) :
    (lift (generator A)).IsHermitian :=
  lift_hermitian (hermitian_commute ha hq zero_lt_one).1

theorem generator_gaps {A : ℝ → FockOp M} {B : Op}
    (ha : ∀ β, (A β).IsHermitian) (hb : B.IsHermitian)
    (hq : ∀ β, QuadraticFermion (A β)) (hk : QuadraticFermion B)
    (ht : Tendsto (fun β => generator (A β)) atTop (𝓝 (generator B)))
    (i j : Idx) :
    Tendsto (fun β => energy (ha β) i - energy (ha β) j) atTop
      (𝓝 (energy hb i - energy hb j)) := by
  have hp := shift hb hk
  have hg (β) := shift (ha β) (hq β)
  have hc : Tendsto (fun β => lift (generator (A β))) atTop (𝓝 (lift (generator B))) :=
    lift.continuous_of_finiteDimensional.continuousAt.tendsto.comp ht
  have he (k : Idx) : Tendsto (fun β => energy (hg β) k) atTop (𝓝 (energy hp k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun β => (Real.norm_eq_abs _).le.trans (ordered_bound (hg β) hp k.rev))
    simpa using (hc.sub_const (lift (generator B))).norm
  obtain ⟨_, h⟩ := reconstruct hk
  rw [energy_shift hb hp h i j]
  exact (he i |>.sub (he j)).congr fun β =>
    (energy_shift (ha β) (hg β) (reconstruct (hq β)).choose_spec i j).symm

end
end QM.ManyBody.Nambu
