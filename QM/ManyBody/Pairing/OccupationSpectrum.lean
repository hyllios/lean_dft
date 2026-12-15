/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Algebra.BigOperators.PowerSums
import QM.ManyBody.Pairing.Moments

/-!
# Many-body probabilities from generalized occupations

## Main results

* `Exchange.probabilities` identifies the complete spectrum, counting multiplicities.
-/

namespace QM.ManyBody.Nambu
open Matrix QM.Finite
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

lemma trace_powers {ρ : Op} (hh : ρ.IsHermitian) (n : ℕ) :
    (ρ ^ n).trace = ↑(∑ i, hh.eigenvalues i ^ n) := by
  rw [← cfc_pow_id (R := ℝ) ρ n hh.isSelfAdjoint,
    hh.trace_cfc hh.eigenvectorBasis (E := hh.eigenvalues) (mulVec_eigenvectorBasis' hh),
    Complex.ofReal_sum]
  rfl

/-- All configuration weights for the selected natural modes. -/
def probabilitiesOf (s : Finset (I)) (p : (I) → ℝ) : Multiset ℝ :=
  s.powerset.val.map (fun t => (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i))

/-- The eigenvalue multiset of a paired state is a product distribution. -/
theorem Exchange.probabilities {ρ : Op} {V : Mat} {s : Finset (I)} {p : (I) → ℝ}
    (he : Exchange ρ) (ht : ρ.trace = 1) (hh : ρ.IsHermitian)
    (hu : V ∈ unitaryGroup (I) ℂ) (hd : Diagonalizes (generalizedRDM ρ) V p)
    (hn : s.card = M) (hp : ∀ i ∈ s, p i < 1 / 2) :
    Finset.univ.val.map hh.eigenvalues = probabilitiesOf s p := by
  apply Multiset.eq_of_power_sums
  intro n
  rw [probabilitiesOf, Multiset.map_map, Multiset.map_map]
  change ∑ i, hh.eigenvalues i ^ n =
    ∑ t ∈ s.powerset, ((∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)) ^ n
  have hm := he.moments ht hu hd hn hp n
  rw [trace_powers hh, Complex.ofReal_inj] at hm
  rw [hm]
  simp_rw [add_comm ((1 - p _) ^ n), Finset.prod_add, mul_pow, Finset.prod_pow]

end
end QM.ManyBody.Nambu
