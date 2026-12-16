/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Rows
import QM.Finite.Gibbs

/-!
# Low-temperature limit of a positive shifted Hamiltonian

For the unnormalized exponential the limit is the orthogonal
kernel projector. It suffices to check a candidate directly on
the kernel and the image.

## Main results

* `heat_limit` gives the limit with an explicit projector.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator

lemma heat_limit {H Q : Op} (hp : H.PosSemidef) (hz : Q * H = 0)
    (hi : ∀ x, H *ᵥ x = 0 → Q *ᵥ x = x) :
    Tendsto (boltzmann H) atTop (𝓝 Q) := by
  let h := hp.isHermitian
  let V := h.eigenvectorBasis
  let E := h.eigenvalues
  have he (i : Config) : H *ᵥ (V i).ofLp = (E i : ℂ) • (V i).ofLp :=
    mulVec_eigenvectorBasis' h i
  have hu : ∑ i, proj (V i) = (1 : Op) := by
    have hu' := boltzmann_eq_sum h V he 0
    simpa [boltzmann,cfc_const_one,h.isSelfAdjoint] using hu'.symm
  have hq : Q = ∑ i, Q * proj (V i) := by rw [← Matrix.mul_sum,hu,Matrix.mul_one]
  conv_rhs => rw [hq]
  change Tendsto (fun β => boltzmann H β) _ _
  simp_rw [boltzmann_eq_sum h V he]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hh : E i = 0
  · have hi' := hi _ (show H *ᵥ (V i).ofLp = 0 by rw [he,hh]; simp)
    rw [proj,mul_vecMulVec,hi']
    simp [hh]
  have ha : Q *ᵥ (V i).ofLp = 0 := by
    have hk : Q *ᵥ H *ᵥ (V i).ofLp = 0 := by rw [mulVec_mulVec,hz,zero_mulVec]
    rw [he,mulVec_smul] at hk
    exact (smul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr hh)
  have ht : 0 < E i := lt_of_le_of_ne (hp.eigenvalues_nonneg _) (Ne.symm hh)
  have hl : Tendsto (fun β : ℝ => Real.exp (-β * E i)) atTop (𝓝 0) := by
    simp_rw [neg_mul, ← mul_neg, mul_comm _ (-E i)]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ht))
  rw [proj,mul_vecMulVec,ha,zero_vecMulVec]
  simpa only [Complex.ofReal_zero,zero_smul,Function.comp_def] using
    ((Complex.continuous_ofReal.tendsto _).comp hl).smul_const (proj (V i))

end

end DFT.Lattice.Bridge.Staggered
