/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3
import QM.ManyBody.Torus.SpinComponents

/-!
# The current cancellation in finite-spin uniqueness

The orbital defect in the difference energy vanishes after tracing over spin.
Particle symmetry is required only for the joint spin and position variables.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ] {fermi : Bool}

private noncomputable def kineticTerm (v : Fn D) (x : Wf N D) (j : Fin N) : ℂ :=
  ∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ) *
    (conj (x p) * (v q * x (Function.update p j (p j - q))))

private theorem spin_swap {x : (Fin N → σ) → Wf N D} (h : SpinExchange fermi x)
    (v : Fn D) (j : Fin N) :
    ∑ i, kineticTerm v (x i) j = ∑ i, kineticTerm v (x i) 0 := by
  classical
  let π := Equiv.swap (0 : Fin N) j
  let s : (Fin N → σ) ≃ (Fin N → σ) :=
    ⟨fun i => i ∘ π, fun i => i ∘ π.symm, fun i => by ext; simp, fun i => by ext; simp⟩
  let ε : ℂ := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
  have hr : conj ε * ε = 1 := by
    dsimp [ε]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he | he <;> simp [he]
    · simp
  rw [← s.sum_comp (fun i => kineticTerm v (x i) j)]
  apply Finset.sum_congr rfl
  intro i _
  unfold kineticTerm
  rw [← (fbPermEquiv (D := D) π).tsum_eq]
  refine tsum_congr fun p => tsum_congr fun q => ?_
  change ((kSq ((p ∘ π) j - q) - kSq ((p ∘ π) j) : ℝ) : ℂ) *
    (conj (x (i ∘ π) (p ∘ π)) * (v q * x (i ∘ π) (Function.update (p ∘ π) j ((p ∘ π) j - q)))) = _
  have hp : (p ∘ π) j = p 0 := by simp [π]
  rw [hp, ← ne_update_swap, h π, h π]
  change _ * (conj (ε * _) * (_ * (ε * _))) = _
  rw [map_mul]
  linear_combination (((kSq (p 0 - q) - kSq (p 0) : ℝ) : ℂ) * (conj (x i p) *
    (v q * x i (Function.update p 0 (p 0 - q))))) * hr

private theorem kinetic_trace {x : (Fin N → σ) → Wf N D} (h : SpinExchange fermi x)
    (hD : D ≤ 3) (hx : ∀ i, MemHsN 2 (x i)) (h12 : ∀ i, MemH12 (x i))
    {v : Fn D} (hr : IsReal v) (hv : MemL2 v) :
    (∑ i, (innerN (potAct v (x i)) (kinAct (x i)) -
      conj (innerN (potAct v (x i)) (kinAct (x i))))) =
      N * ∑' q, v q * ((∑ i, divCurrent (x i) (-q)) / (I * N)) := by
  classical
  simp_rw [ne_potAct_kin_sub_conj hD hr hv (hx _)]
  change (∑ i, ∑ j, kineticTerm v (x i) j) = _
  rw [Finset.sum_comm]
  simp_rw [spin_swap h v]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have he i : kineticTerm v (x i) 0 = ∑' q, v q * (divCurrent (x i) (-q) / (I * N)) :=
    ne_comm_zero_eq (hx i) (ne_comm_identity hD hr hv (hx i) 0).1
  have hm i : Summable (fun q => v q * (divCurrent (x i) (-q) / (I * N))) := by
    have hc := (kx_summable_conj_mul (divCurrent_memHs_zero hD (h12 i)).memL2 hv).mul_right
      (I * (N : ℂ))⁻¹
    exact hc.congr fun q => by rw [isReal_divCurrent, div_eq_mul_inv]; ring
  simp_rw [he]
  rw [← Summable.tsum_finsetSum (fun i _ => hm i)]
  apply tsum_congr
  intro q
  rw [Finset.sum_div, Finset.mul_sum]

/-- Equal spin-traced current divergences cancel the kinetic commutator in
the difference energy. Individual orbital currents can differ. -/
theorem spin_kinetic_defect_zero {a b : (Fin N → σ) → Wf N D}
    (ha : SpinExchange fermi a) (hb : SpinExchange fermi b) (hD : D ≤ 3)
    (ha2 : ∀ i, MemHsN 2 (a i)) (hb2 : ∀ i, MemHsN 2 (b i))
    (ha12 : ∀ i, MemH12 (a i)) (hb12 : ∀ i, MemH12 (b i)) {v : Fn D}
    (hr : IsReal v) (hv : MemL2 v) (hj : ∀ m, ∑ i, divCurrent (a i) m = ∑ i, divCurrent (b i) m) :
    ∑ i, ((innerN (potAct v (a i)) (kinAct (a i))).im -
      (innerN (potAct v (b i)) (kinAct (b i))).im) = 0 := by
  have h₁ := kinetic_trace ha hD ha2 ha12 hr hv
  have h₂ := kinetic_trace hb hD hb2 hb12 hr hv
  simp_rw [hj] at h₁
  have h := congrArg Complex.im (h₁.trans h₂.symm)
  simp only [Complex.im_sum, Complex.sub_im, Complex.conj_im, sub_neg_eq_add,
    Finset.sum_add_distrib] at h
  rw [Finset.sum_sub_distrib]
  linarith

end DFT.Continuum.Torus.TimeDependent.Density
