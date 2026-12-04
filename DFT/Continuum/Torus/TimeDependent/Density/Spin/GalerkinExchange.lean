/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinField

/-!
# Joint exchange along a spatially truncated spin evolution

## Main results

* `spin_cutoff_exchange` propagates joint exchange by a linear comparison in
  the actual common time-dependent field. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1200000 in -- Coordinate projection traverses two nested PiLp instances.
/-- The derivative in the direct sum gives the compressed equation for each orbital. -/
theorem spin_cutoff_component {S : Finset (Fin N → Mom D)} {v : Fn D} {W : ℝ → Fn D}
    {ψ : ℝ → SpinCutoffSpace (Fin N → σ) S} {T t : ℝ} (ξ : Fin N → σ)
    (hd : HasDerivWithinAt ψ (spinCutoffLin S v (W t) (ψ t)) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => ψ s ξ) (nxLin v S (W t) (ψ t ξ)) (Icc 0 T) t :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N → σ => NxE S) ξ).hasFDerivAt.comp_hasDerivWithinAt t hd

/-- Components may fail individual symmetry while the joint exchange sector is invariant. -/
theorem spin_cutoff_exchange {S : Finset (Fin N → Mom D)} (hS : NxPermInv S)
    {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v) {W : ℝ → Fn D} {T : ℝ}
    (hW : ∀ t, IsReal (W t) ∧ MemHs 2 (W t)) {ψ : ℝ → SpinCutoffSpace (Fin N → σ) S}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (spinCutoffLin S v (W t) (ψ t)) (Icc 0 T) t)
    {fermi : Bool} (hs : SpinExchange fermi (spinCutoffExt S (ψ 0))) :
    ∀ t ∈ Icc 0 T, SpinExchange fermi (spinCutoffExt S (ψ t)) := by
  intro t ht π ξ p
  let e : ℂ := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
  let A := LinearMap.toContinuousLinearMap (nxPermL S π)
  let y := fun u => A (ψ u (ξ ∘ π)) - e • ψ u ξ
  have hinit : y 0 = 0 := by
    apply sub_eq_zero.mpr
    apply_fun nxExt S using fun a b h => by rw [← nxRes_ext a,← nxRes_ext b,h]
    change nxExt S (nxPermL S π (ψ 0 (ξ ∘ π))) = _
    rw [nx_ext_permL hS,nxExt_smul]
    exact funext (hs π ξ)
  have hdy u (hu : u ∈ Icc 0 T) : HasDerivWithinAt y (nxLin v S (W u) (y u)) (Icc 0 T) u := by
    have ha := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (spin_cutoff_component (ξ ∘ π) (hd u hu))
    have hb := (spin_cutoff_component ξ (hd u hu)).const_smul e
    convert ha.sub hb using 1
    · ext s i; rfl
    change nxLin v S (W u) (nxPermL S π (ψ u (ξ ∘ π)) - e • ψ u ξ) =
      nxPermL S π (nxLin v S (W u) (ψ u (ξ ∘ π))) - e • nxLin v S (W u) (ψ u ξ)
    rw [nx_permL_lin hS hv, ← nx_lin_smul]
    simp only [nxLin,nxExt_sub,hamAct_sub hv.summable_sq (hW u).2.memL2
      (nx_supp_ext _).memL2N (nx_supp_ext _).memL2N,smul_sub,nxRes_sub]
  have hn := ForMathlib.norm_sq_const_of_norm_preserving
    (F := fun u z => nxLin v S (W u) z) (fun u z => nx_re_inner_lin hD hv (hW u).1 (hW u).2 z) hdy t ht
  rw [hinit,norm_zero,zero_pow (by decide)] at hn
  have hz : y t = 0 := norm_eq_zero.mp ((sq_eq_zero_iff).mp hn)
  have he := congrArg (nxExt S) (sub_eq_zero.mp hz)
  change nxExt S (nxPermL S π (ψ t (ξ ∘ π))) = nxExt S (e • ψ t ξ) at he
  rw [nx_ext_permL hS,nxExt_smul] at he
  exact congrFun he p

end DFT.Continuum.Torus.TimeDependent.Density
