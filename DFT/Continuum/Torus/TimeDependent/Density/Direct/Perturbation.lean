/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.FullHamiltonian
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication

/-!
# Bounded perturbation in the shifted Hamiltonian coordinates

## Main results

Multiplication by a continuous H² external potential is a uniformly bounded perturbation
of the shifted Hamiltonian domain. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp NNReal

variable {N D : ℕ} [NeZero N] {Vee : Fn D}

local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

/-- In full graph coordinates the one-body potential is jointly continuous in time and state
and globally Lipschitz in the state with a common constant on the prescribed interval. -/
theorem direct_graph_perturbation (hD : D ≤ 3) (hv : VeeAssumption Vee) {a : ℝ}
    {R : X →L[ℂ] X} {U : ℝ → X ≃ₗᵢ[ℂ] X} (d : FullHamiltonianData Vee a R U)
    {V : ℝ → Fn D} {T : ℝ} (hV : ContHs 2 V T) :
    ∃ (B : ℝ → X → X) (K : ℝ≥0),
      ContinuousOn (fun p : ℝ × X => B p.1 p.2) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, LipschitzWith K (B t)) ∧ (∀ t ∈ Icc 0 T, B t 0 = 0) ∧
      ∀ t ∈ Icc 0 T, ∀ z, ⇑(R (B t z)) = potAct (V t) (R z) := by
  classical
  obtain ⟨Q, hQ, hprod⟩ := spectral_potAct_h2 (N := N) hD
  obtain ⟨G, hG, hgraph⟩ := rg_hamK_bound (N := N) hv a
  obtain ⟨M, hM⟩ := hV.bdd
  let mk (f : Wf N D) : X := if h : Memℓp f 2 then ⟨f, h⟩ else 0
  have hmk (f : Wf N D) (hf : MemL2N f) : ⇑(mk f) = f := by
    have h : Memℓp f 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa [MemL2N] using hf
    simp [mk, h]
  let A (W : Fn D) (z : X) := mk (hamK Vee a (potAct W (R z)))
  have hp (W : Fn D) (z : X) (hw : MemHs 2 W) := hprod W (R z) hw (d.inverse z).1
  have hA (W : Fn D) (z : X) (hw : MemHs 2 W) : ⇑(A W z) = hamK Vee a (potAct W (R z)) :=
    hmk _ (hgraph _ (hp W z hw).1).1
  have hR (W : Fn D) (z : X) (hw : MemHs 2 W) : ⇑(R (A W z)) = potAct W (R z) := by
    let x := mk (potAct W (R z))
    have hx : ⇑x = potAct W (R z) := hmk _ (hp W z hw).1.memL2N
    have he := d.unique x (A W z) (hx.symm ▸ (hp W z hw).1) (by rw [hx, hA W z hw])
    rw [he, hx]
  let C := 4 * G * Q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have bound (W : Fn D) (z : X) (hw : MemHs 2 W) :
      ‖A W z‖ ^ 2 ≤ C * normHsSq 2 W * ‖z‖ ^ 2 := by
    have hn (u : X) : ‖u‖ ^ 2 = normL2SqN u := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    rw [hn (A W z), hA W z hw]
    calc
      _ ≤ G * normHsSqN 2 (potAct W (R z)) := (hgraph _ (hp W z hw).1).2
      _ ≤ G * (Q * normHsSq 2 W * (4 * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left ((hp W z hw).2.trans (mul_le_mul_of_nonneg_left
          (d.inverse z).2.1 (mul_nonneg hQ (nx_normHsSq_nonneg _ _)))) hG
      _ = _ := by dsimp [C]; ring
  have hright (W : Fn D) (hw : MemHs 2 W) (x y : X) :
      A W (x - y) = A W x - A W y := by
    apply lp.ext
    change ⇑(A W (x - y)) = ⇑(A W x) - ⇑(A W y)
    rw [hA W _ hw, hA W _ hw, hA W _ hw, map_sub]
    change hamK Vee a (potAct W (⇑(R x) - ⇑(R y))) = _
    rw [potAct_sub hw.memL2 (d.inverse x).1.memL2N (d.inverse y).1.memL2N,
      rg_hamK_sub hv a (hp W x hw).1 (hp W y hw).1]
  have hleft (W S : Fn D) (hw : MemHs 2 W) (hs : MemHs 2 S) (z : X) :
      A (W - S) z = A W z - A S z := by
    apply lp.ext
    change ⇑(A (W - S) z) = ⇑(A W z) - ⇑(A S z)
    rw [hA _ _ (hw.sub hs), hA W _ hw, hA S _ hs, ne_potAct_sub_left hw.memL2 hs.memL2
      (d.inverse z).1.memL2N, rg_hamK_sub hv a (hp W z hw).1 (hp S z hs).1]
  let K : ℝ≥0 := ⟨√(C * max 0 M), Real.sqrt_nonneg _⟩
  have hlip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith K (A (V t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← hright _ (hV.1 t ht)]
    have he := (bound _ (x - y) (hV.1 t ht)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hM t ht).2.trans (le_max_right 0 M)) hC) (sq_nonneg _))
    have hCM := mul_nonneg hC (le_max_left 0 M)
    change _ ≤ √(C * max 0 M) * ‖x - y‖
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCM] using Real.sqrt_le_sqrt he
  have htime (z : X) : ContinuousOn (fun t => A (V t) z) (Icc 0 T) := by
    intro t ht
    have hlim := ((hV.2 t ht).const_mul C).mul_const (‖z‖ ^ 2)
    simp only [mul_zero, zero_mul] at hlim
    have hsq : Tendsto (fun s => ‖A (V s) z - A (V t) z‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← hleft _ _ (hV.1 s hs) (hV.1 t ht)]
      exact bound _ _ ((hV.1 s hs).sub (hV.1 t ht))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  refine ⟨fun t => A (V t), K, ?_, hlip, ?_, fun t ht z => hR _ z (hV.1 t ht)⟩
  · exact continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
      (fun t ht => (hlip t ht).lipschitzOnWith) (fun z _ => htime z)
  · intro t ht
    simpa only [sub_self] using hright (V t) (hV.1 t ht) 0 0

end DFT.Continuum.Torus.TimeDependent.Density
