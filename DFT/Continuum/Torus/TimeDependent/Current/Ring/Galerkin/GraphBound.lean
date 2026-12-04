/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.UniformControl

/-!
# Control of the graph norm by the ring current dissipation

The current penalty in the projected energy rate absorbs the same squared current
gradient that enters the graph estimate. Adding a multiple of the mixed energy to
the logarithmic graph energy gives a pointwise bound for its derivative.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set ForMathlib Real

private theorem compensated_graph_bound {S A H V P : ℝ} (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hV : 0 ≤ V)
    {Y Y' G J U : ℝ → ℝ}
    (rates : ∀ t ∈ Icc 0 S, 0 ≤ Y t ∧ Y t ≤ P ∧ 0 ≤ G t ∧
      HasDerivWithinAt Y (Y' t) (Icc 0 S) t ∧ Y' t + J t / 2 ≤ A * (Y t) ^ 2 ∧
      U t ≤ V * (Y t) ^ 2 + 2 * J t ∧
      ∃ d, HasDerivWithinAt (fun s => log (1 + G s)) d (Icc 0 S) t ∧ d ≤ H * (1 + U t)) :
    ∀ t ∈ Icc 0 S, G t ≤
      exp (G 0 + 4*H*Y 0 + (H + (H*V+4*H*A)*P^2)*S) := by
  let F s := log (1+G s) + (4*H)*Y s
  let C := H + (H*V+4*H*A)*P^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have der t (ht : t ∈ Icc 0 S) : ∃ r, HasDerivWithinAt F r (Icc 0 S) t ∧ r ≤ C := by
    obtain ⟨hy, hP, _, hd, hY, hU, d, hlog, hG⟩ := rates t ht
    refine ⟨d+(4*H)*Y' t, hlog.add (hd.const_mul _), ?_⟩
    have sq := pow_le_pow_left₀ hy hP 2
    have m := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ H*V+4*H*A)
    dsimp only [C]
    linarith only [m, hG, mul_le_mul_of_nonneg_left hU hH,
      mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hH)]
  have hc : ContinuousOn F (Icc 0 S) := fun t ht => (der t ht).choose_spec.1.continuousWithinAt
  have atInt x (hx : x ∈ interior (Icc 0 S)) :=
    (der x (interior_subset hx)).choose_spec.1.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  intro t ht
  have est := (convex_Icc (0:ℝ) S).image_sub_le_mul_sub_of_deriv_le hc
    (fun x hx => (atInt x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (atInt x hx).deriv.trans_le (der x (interior_subset hx)).choose_spec.2)
    0 (left_mem_Icc.mpr hS) t ht ht.1
  obtain ⟨hy, _, hg, _⟩ := rates t ht
  have hg₀ := (rates 0 (left_mem_Icc.mpr hS)).2.2.1
  have h0 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+G 0)
  have inc := mul_le_mul_of_nonneg_left ht.2 hC
  have hl : log (1+G t) ≤ G 0 + 4*H*Y 0 + C*S := by
    dsimp only [F] at est
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hH) hy]
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by linarith)] at he
  linarith

variable {N : ℕ} [NeZero N] {fermionic : Bool} {w : Fn 1} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)

set_option maxHeartbeats 800000 in -- Combine the graph and mixed energy on the spectral subtype.
include he in
/-- A normalized cutoff flow has an H² bound independent of its projection threshold
on a common short interval. The mixed and graph energies are differentiated in the
same frame, so the current dissipation controls the scalar multiplier in H². -/
theorem cutoff_graph_bound (hw : VeeAssumption w) {c B T : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hT : 0 < T) (x₀ : exchangeSector N 1 fermionic) (hx : MemH12 x₀.val)
    (hx₂ : MemHsN 2 x₀.val) (a₀ : ℝ) :
    ∃ τ ∈ Ioc 0 T, ∃ C ≥ 0, ∀ L : ℝ, 1/2 < ‖b.energyProjection E hf L x₀‖ →
      let Z := ↥(b.energyProjection E hf L).range
      let p : Z := ⟨b.energyProjection E hf L x₀, x₀, rfl⟩
      ∀ (u : ℝ → Inputs) (φ : ℝ → Z) (a d : ℝ → ℝ) (S : ℝ), 0 ≤ S → S ≤ τ →
        (∀ t ∈ Icc 0 S, (u t).Regular c B) → IsCutoffFlow b E hf L w u φ a d S →
        φ 0 = (‖p‖⁻¹ : ℝ) • p → a 0 = a₀ → (∀ t ∈ Icc 0 S, ‖φ t‖ = 1) →
        ∀ t ∈ Icc 0 S, normHsSqN 2 (φ t).val.val ≤ C := by
  obtain ⟨K, _, form, A, hA, rate⟩ := cutoff_energy_rate b E hf he hw hc hB
  obtain ⟨H, hH, logRate⟩ := spectralGraph_log_deriv_le b E hf he hw (by decide) K
  obtain ⟨Q, hQ, feedbackBound⟩ := feedback_energy_bound (N := N) hw hB hc
  obtain ⟨U, hU, graph⟩ := spectralGraph_h2_le (N := N) hw K
  let Y₀ := 1 + 4*energyTwo w K x₀.val + a₀^2
  let G₀ := 4*normL2SqN (hamK w K x₀.val)
  let P := 2*max Y₀ 1
  let V := 8*Q
  let D := H + (H*V+4*H*A)*P^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let τ := min T (riccatiTime A 0 Y₀)
  refine ⟨τ, ⟨lt_min hT (riccatiTime_pos hA le_rfl _), min_le_left _ _⟩,
    U*(exp (G₀+4*H*Y₀+D*T)+1), by positivity, ?_⟩
  intro L hp Z p u φ a d S hS hSτ reg flow init ia unit
  let ψ t : Wf N 1 := (φ t).val.val
  let W t := ((u t).translate (d t)).scalar w (a t) (ψ t)
  let Y t := 1+energyTwo w K (ψ t)+(a t)^2
  let G t := normL2SqN (hamK w K (ψ t))
  obtain ⟨_, _, domain⟩ := spectral_current_control b E hf L he (by decide) hw
  obtain ⟨Y', yr⟩ := rate L u φ a d S reg flow
  have y0 : Y 0 ≤ Y₀ := by
    dsimp only [Y, Y₀, ψ]
    rw [init, ia]
    exact add_le_add (add_le_add le_rfl
      (spectral_initial_energy_le b E hf L he hw K form x₀ hx hp)) le_rfl
  have g0 : G 0 ≤ G₀ := by
    dsimp only [G,G₀,ψ]
    rw [init]
    exact spectralGraph_initial_le b E hf L he hw K x₀ hx₂ hp
  have ric := riccati_bound hA (le_refl 0) (E := Y) (E' := Y')
    (fun t ht => (yr t ht).1.continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc (yr t (Ico_subset_Icc_self ht)).1 ht)
    (fun t ht => by
      have q := (yr t (Ico_subset_Icc_self ht)).2.1
      change _ ≤ A*(Y t)^2 at q
      linarith [nx_normHsSq_nonneg 2 (divCurrent (ψ t))]) y0
  have gbound := compensated_graph_bound (Y := Y) (Y' := Y') (G := G)
    (J := fun t => normHsSq 2 (divCurrent (ψ t))) (U := fun t => normHsSq 2 (W t))
    (P := P) hS hA hH hV (fun t ht => by
      obtain ⟨dy, ey, lower⟩ := yr t ht
      change 1+normH12Sq (ψ t)+(a t)^2 ≤ 2*Y t at lower
      have hm := (domain (φ t)).2.1
      have hj := (domain (φ t)).2.2.2.1
      have pos := normH12Sq_nonneg' hm
      have rr := (reg t ht).translate (d t)
      obtain ⟨_, bm, be⟩ := feedbackBound _ _ _ rr.n_hs rr.n_bound rr.j_hs rr.j_bound
        rr.jt_hs rr.jt_bound rr.floor (a t) (ψ t) hm
      have z := logRate L φ _ t (W t) (bm.sub hj) (unit t ht) (flow.state t ht)
      refine ⟨by linarith [sq_nonneg (a t)], ric t ht (ht.2.trans (hSτ.trans (min_le_right _ _))),
        ne_normL2SqN_nonneg _, dy, ey, ?_, z⟩
      apply (du_normHsSq_sub_le bm hj).trans
      let i := (u t).translate (d t)
      have q : normHsSq 2 (penaltyBase i.n i.J i.Jt w (a t) (ψ t)) ≤
          Q*(1+normH12Sq (ψ t)+(a t)^2)^2 :=
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (nx_normHsSq_nonneg 2 _))).trans be
      have py := pow_le_pow_left₀ (by linarith [sq_nonneg (a t)] :
        0 ≤ 1+normH12Sq (ψ t)+(a t)^2) lower 2
      dsimp only [V]
      linarith only [q, mul_le_mul_of_nonneg_left py hQ])
  intro t ht
  have h1 : normL2SqN (ψ t) = 1 := by
    have h : ‖(φ t).val.val‖^2 = normL2SqN (ψ t) := by
      simpa [normL2SqN, ψ] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (φ t).val.val
    change ‖φ t‖^2 = _ at h
    simpa only [unit t ht, one_pow] using h.symm
  have h2 := graph (ψ t) (domain (φ t)).1
  rw [h1] at h2
  apply h2.trans
  apply mul_le_mul_of_nonneg_left _ hU
  apply add_le_add _ le_rfl
  apply (gbound t ht).trans (Real.exp_le_exp.mpr ?_)
  change G 0 + 4*H*Y 0 + D*S ≤ G₀ + 4*H*Y₀ + D*T
  exact add_le_add (add_le_add g0 (mul_le_mul_of_nonneg_left y0 (by positivity)))
    (mul_le_mul_of_nonneg_left (hSτ.trans (min_le_left _ _)) hD)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
