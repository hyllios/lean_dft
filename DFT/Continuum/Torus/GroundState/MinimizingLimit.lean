/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.ExcessBounds
import ForMathlib.Analysis.Fourier.TorusRellich

/-!
# Attainment and compactness of minimizing sequences for ring fermions

## Main results

* `ground_of_minimizing_limit` proves that a strong L² limit of a minimizing sequence
  attains the full ground energy, including the distributional potential and the interaction.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open ForMathlib Filter Set Topology

variable {n spin : ℕ}

private def componentSize (x : FormDomain n spin) (s : Fin (n + 1) → Fin (spin + 1)) : ℝ :=
  ‖x.val s‖ ^ 2 + ∑ j : Fin (n + 1), ‖(x.prop.1 s (Pi.single j 1) (by simp)).choose‖ ^ 2

private lemma component_nonneg (x : FormDomain n spin) (s) : 0 ≤ componentSize x s :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma formSize_eq_sum (x : FormDomain n spin) : formSize x = ∑ s, componentSize x s := by
  simp only [formSize, spinMass, spinorKinetic, componentSize, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_comm)

lemma mem_component_ball (x : FormDomain n spin) (s) :
    x.val s ∈ torusH1Ball (n + 1) (formSize x) := by
  apply (mem_torusH1Ball_iff _ (x.prop.1 s) _).mpr
  rw [formSize_eq_sum]
  exact Finset.single_le_sum (fun a _ => component_nonneg x a) (Finset.mem_univ s)

/-- Compactness of scalar Sobolev balls gives the Fatou step for each spin component. -/
private lemma formSize_sub_tendsto {x : ℕ → FormDomain n spin} {z : FormDomain n spin}
    (hl : ∀ s, Tendsto (fun k => (x k).val s) atTop (𝓝 (z.val s)))
    (hc : Tendsto (fun p : ℕ × ℕ => formSize (x p.1 - x p.2)) atTop (𝓝 0)) :
    Tendsto (fun k => formSize (x k - z)) atTop (𝓝 0) := by
  have hs (s) : Tendsto (fun k => componentSize (x k - z) s) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (component_nonneg _ _), ?_⟩
    intro b hb
    obtain ⟨p, hp⟩ := eventually_atTop.mp (hc.eventually_lt_const (half_pos hb))
    refine eventually_atTop.mpr ⟨p.1, fun k hk => ?_⟩
    apply lt_of_le_of_lt _ (half_lt_self hb)
    apply (mem_torusH1Ball_iff _ ((x k - z).prop.1 s) _).mp
    apply (isCompact_torusH1Ball _ _).isClosed.mem_of_tendsto
      (tendsto_const_nhds.sub (hl s))
    refine eventually_atTop.mpr ⟨p.2, fun l hle => ?_⟩
    apply (mem_torusH1Ball_iff _ ((x k - x l).prop.1 s) _).mpr
    have hh := hp (k,l) ⟨hk, hle⟩
    rw [formSize_eq_sum] at hh
    exact (Finset.single_le_sum (fun a _ => component_nonneg (x k - x l) a)
      (Finset.mem_univ s)).trans hh.le
  simpa only [formSize_eq_sum, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun s _ => hs s)

theorem ground_of_minimizing_limit (W : RingInteraction n spin) (v : RingDual)
    (u : ℕ → UnitFermion n spin) (z : UnitFermion n spin)
    (hl : ∀ s, Tendsto (fun k => (u k).val.val s) atTop (𝓝 (z.val.val s)))
    (hmin : Tendsto (fun k => internalEnergy W (u k) + v (stateDensity (u k)))
      atTop (𝓝 (ringGroundEnergy W v))) :
    internalEnergy W z + v (stateDensity z) = ringGroundEnergy W v := by
  let Q := excessForm W v
  let x (k : ℕ) := (u k).val
  have unit (a : UnitFermion n spin) : Q a.val a.val =
      internalEnergy W a + v (stateDensity a) - ringGroundEnergy W v := by
    rw [excessForm_apply, a.prop, mul_one]
    rfl
  have hq : Tendsto (fun k => Q (x k) (x k)) atTop (𝓝 0) := by
    simpa only [x, unit, sub_self] using hmin.sub_const (ringGroundEnergy W v)
  have f₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have f₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  let d (p : ℕ × ℕ) := x p.1 - x p.2
  have hm : Tendsto (fun p => spinMass (d p)) atTop (𝓝 0) := by
    have hs (s) := (((hl s).comp f₁).sub ((hl s).comp f₂)).norm.pow 2
    simpa only [spinMass, d, x, Submodule.coe_sub, Pi.sub_apply, Function.comp_def, sub_self,
      norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun s _ => hs s)
  obtain ⟨C, _, hC⟩ := formSize_le_excess W v
  have hsize : Tendsto (fun p => formSize (d p)) atTop (𝓝 0) := by
    apply squeeze_zero (fun p => by
      rw [formSize_eq_sum]
      exact Finset.sum_nonneg fun _ _ => component_nonneg _ _)
      (fun p => (hC (d p)).trans (show _ ≤
        4 * (Q (x p.1) (x p.1) + Q (x p.2) (x p.2)) + C * spinMass (d p) by
        have hpar := excess_add_sub W v (x p.1) (x p.2)
        have hpos := excess_nonneg W v (x p.1 + x p.2)
        dsimp only [d, Q]
        linarith))
    simpa using (((hq.comp f₁).add (hq.comp f₂)).const_mul 4).add (hm.const_mul C)
  have hz := formSize_sub_tendsto (x := x) (z := z.val) hl hsize
  obtain ⟨A, _, hA⟩ := excess_le_formSize W v
  have hd : Tendsto (fun k => Q (x k - z.val) (x k - z.val)) atTop (𝓝 0) := by
    exact squeeze_zero (fun _ => excess_nonneg _ _ _) (fun _ => hA _)
      (by simpa using hz.const_mul A)
  have he : Q z.val z.val ≤ 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (show Tendsto
      (fun k => 2 * (Q (x k) (x k) + Q (x k - z.val) (x k - z.val))) atTop (𝓝 0) by
        simpa using (hq.add hd).const_mul 2)
    intro k
    have h := excess_add_sub W v (x k) (x k - z.val)
    rw [sub_sub_cancel] at h
    linarith [excess_nonneg W v (x k + (x k - z.val))]
  exact le_antisymm (by linarith [unit z]) (ringGroundEnergy_le W v z)

end DFT.Continuum.Torus.GroundState
