/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Mixture

/-!
# Every local reference shares both endpoint ground vectors

Equality of the onsite data gives equality of the expectation
of the difference of two shifted Hamiltonians. Positivity on
both sides forces both members of the mixture into the new kernel.

## Main results

* `shared` transfers the two independent ground vectors.
* `no_simple` excludes every simple local reference at unit hopping.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open scoped MatrixOrder

def reference (v w : ℝ) (a b : ℂ) : Op :=
  hop + (v : ℂ) • countA + (w : ℂ) • countB +
    (a • pairA + star a • pairAᴴ) + (b • pairB + star b • pairBᴴ)

def residual (v w : ℝ) (a b : ℂ) (e : ℝ) :=
  reference v w a b - (e : ℂ) • (1 : Op)

variable {v w e r : ℝ} {a b : ℂ} {ρ : Op}

lemma trace_adj {ρ : Op} (h : ρ.IsHermitian) (P : Op) :
    (ρ * Pᴴ).trace = star (ρ * P).trace := by
  rw [← trace_conjTranspose,conjTranspose_mul,h.eq,trace_mul_comm]

private lemma cross_trace (h : Fit ρ r) (g : Fit (mix r) r) :
    (ρ * residual v w a b e).trace - (ρ * shifted 1).trace =
      (mix r * residual v w a b e).trace - (mix r * shifted 1).trace := by
  simp only [residual,reference,endpoint,drive,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_sub,trace_smul,smul_eq_mul,trace_adj h.density.1.isHermitian,
    trace_adj g.density.1.isHermitian,h.density.2,g.density.2,h.left,g.left,h.right,g.right,
    h.pairLeft,g.pairLeft,h.pairRight,g.pairRight]
  ring

private lemma nonneg {H : Op} (h : ρ.PosSemidef) (g : H.PosSemidef) :
    0 ≤ (ρ * H).trace := by
  have hh := (g.mul_mul_conjTranspose_same (CFC.sqrt ρ)).trace_nonneg
  have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)
  rwa [trace_mul_cycle,hs,CFC.sqrt_mul_sqrt_self _ h.nonneg] at hh

private lemma trace_vec (Ψ : Fock 4) (H : Op) :
    (fockDensity Ψ * H).trace = star Ψ.ofLp ⬝ᵥ H *ᵥ Ψ.ofLp := by
  rw [trace_mul_comm,fockDensity,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem shared (hr : 0 < r) (hs : r < 1 / 2) (h : Fit ρ r)
    (hp : (residual v w a b e).PosSemidef)
    (hz : (ρ * residual v w a b e).trace = 0) :
    residual v w a b e *ᵥ (state 1).ofLp = 0 ∧ residual v w a b e *ᵥ bond.ofLp = 0 := by
  have g := mixture_fit hr.le hs.le
  have he := cross_trace (v := v) (w := w) (a := a) (b := b) (e := e) h g
  rw [hz,trace_mul_comm (mix r) (shifted 1),mixture_ground,trace_zero,sub_zero,zero_sub] at he
  have hk := le_antisymm (he ▸ neg_nonpos.mpr (nonneg h.density.1 (positive le_rfl)) :
    (mix r * residual v w a b e).trace ≤ 0) (nonneg g.density.1 hp)
  have hc : (0 : ℂ) < 2 * r := by
    simpa using Complex.zero_lt_real.mpr (show 0 < 2*r by positivity)
  have hd : (0 : ℂ) < 1 - 2 * (r : ℂ) := by
    simpa using Complex.zero_lt_real.mpr (show 0 < 1-2*r by linarith)
  rw [mix_trace,trace_vec,trace_vec,
    add_eq_zero_iff_of_nonneg (mul_nonneg hc.le (hp.dotProduct_mulVec_nonneg _))
      (mul_nonneg hd.le (hp.dotProduct_mulVec_nonneg _))] at hk
  exact ⟨hp.dotProduct_mulVec_zero_iff.mp ((mul_eq_zero.mp hk.1).resolve_left hc.ne'),
    hp.dotProduct_mulVec_zero_iff.mp ((mul_eq_zero.mp hk.2).resolve_left hd.ne')⟩

lemma residual_zero {x : Vec} :
    residual v w a b e *ᵥ x = 0 ↔ reference v w a b *ᵥ x = e • x := by
  rw [residual,sub_mulVec,smul_mulVec,one_mulVec,Complex.coe_smul,sub_eq_zero]

theorem no_simple (hr : 0 < r) (hs : r < 1 / 2) {Ψ : Fock 4} (h : Data Ψ r)
    (hg : SimpleBottom (reference v w a b) e Ψ) : False := by
  have hp : (residual v w a b e).PosSemidef := by
    rw [residual,Complex.coe_smul]
    exact hg.2.2.1
  have hz : (fockDensity Ψ * residual v w a b e).trace = 0 := by
    rw [trace_mul_comm,pure_zero (residual_zero.mpr hg.2.1),trace_zero]
  obtain ⟨hx,hy⟩ := shared hr hs (pure_fit hg.1 h) hp hz
  obtain ⟨u,hu⟩ := hg.2.2.2 _ (residual_zero.mp hx)
  obtain ⟨z,hz'⟩ := hg.2.2.2 _ (residual_zero.mp hy)
  exact independent hz' hu

end

end DFT.Lattice.Bridge.Staggered
