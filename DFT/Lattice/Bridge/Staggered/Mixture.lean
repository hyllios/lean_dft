/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Bond

/-!
# A degenerate ground ensemble for every staggered amplitude

Mix the staggered product with weight twice the target amplitude
and the bonding pair with the remaining probability.

## Main results

* `mixture_fit` gives the four observed data of a density matrix.
* `mixture_ground` verifies support in the quadratic ground space.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

open DFT.Scope

structure Fit (ρ : Op) (r : ℝ) : Prop where
  density : ρ ∈ densMats
  left : (ρ * countA).trace = 1
  right : (ρ * countB).trace = 1
  pairLeft : (ρ * pairA).trace = r
  pairRight : (ρ * pairB).trace = -(r : ℂ)

theorem pure_fit {Ψ : Fock 4} {r : ℝ} (hu : ‖Ψ‖ = 1) (h : Data Ψ r) :
    Fit (fockDensity Ψ) r := by
  have hn (i : Fin 4) : (fockDensity Ψ * num i).trace = rdm1 Ψ i i := by
    have hg := congrFun (congrFun (generalizedRDM_blocks hu) (.inl i)) (.inl i)
    simpa [generalizedRDM,doubledField,num,ann,nambuMatrix] using hg
  refine ⟨pure_state hu,?_,?_,h.2.2.1,h.2.2.2⟩
  · rw [countA,Matrix.mul_add,trace_add,hn,hn]
    exact h.1
  rw [countB,Matrix.mul_add,trace_add,hn,hn]
  exact h.2.1

def mix (r : ℝ) : Op :=
  (2*r) • fockDensity (state 1) + (1-2*r) • fockDensity bond

lemma mix_trace (r : ℝ) (H : Op) :
    (mix r * H).trace = 2*r*(fockDensity (state 1) * H).trace +
      (1-2*(r : ℂ))*(fockDensity bond * H).trace := by
  simp [mix, Matrix.add_mul,Complex.real_smul]

theorem mixture_fit {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1 / 2) : Fit (mix r) r := by
  have a := pure_fit (unit 1) end_data
  have b := pure_fit bond_unit bond_data
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact (a.density.1.smul (by positivity : 0 ≤ 2*r)).add
      (b.density.1.smul (by linarith : 0 ≤ 1-2*r))
  · simp [mix,trace_fockDensity (unit 1),trace_fockDensity bond_unit,Complex.real_smul]
  · rw [mix_trace,a.left,b.left]; ring
  · rw [mix_trace,a.right,b.right]; ring
  · rw [mix_trace,a.pairLeft,b.pairLeft]; push_cast; ring
  rw [mix_trace,a.pairRight,b.pairRight]; push_cast; ring

lemma pure_zero {H : Op} {Ψ : Fock 4} (h : H *ᵥ Ψ.ofLp = 0) : H * fockDensity Ψ = 0 := by
  rw [fockDensity, mul_vecMulVec,h,zero_vecMulVec]

theorem mixture_ground (r : ℝ) : shifted 1 * mix r = 0 := by
  rw [mix,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,pure_zero end_zero,pure_zero bond_zero,
    smul_zero,smul_zero,zero_add]

lemma endpoint : shifted 1 = hop - drive + (2 : ℂ) • (1 : Op) := by
  norm_num [shifted,system]

theorem endpoint_quad : QuadraticFermion (shifted 1) := by
  have h : QuadraticFermion (cre (0 : Fin 4) * ann 2 + cre 1 * ann 3) :=
    .add (.normal _ _) (.normal _ _)
  have a : QuadraticFermion pairA := .anomalous _ _
  have b : QuadraticFermion pairB := .anomalous _ _
  rw [endpoint,drive,sub_eq_add_neg,sub_eq_add_neg]
  exact .add (.add (.neg (.add h h.adjoint))
    (.neg (.add (.add a a.adjoint) (.neg (.add b b.adjoint))))) (.smul _ .one)

end

end DFT.Lattice.Bridge.Staggered
