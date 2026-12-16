/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshKinetic
import DFT.Continuum.Torus.Bose.MeshMeasure

/-!
# Strong compactness of the thermal inverse on the unit ring

## Main results

* `potential_limit` upgrades weak-star convergence of fitted potentials to norm convergence.
* `strong_mesh_subsequence` extracts potentials and sources converging in periodic H⁻¹.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology DFT.Lattice.Bridge

private def timesProfile (f : periodicSpace) (u : RingDual) : RingDual :=
  orbitalForm u f - orbitalForm 0 f

private lemma times_apply (f g : periodicSpace) (u : RingDual) :
    timesProfile f u g = u (periodicProduct f g) := by
  simp [timesProfile, orbitalForm_apply]

private lemma times_continuous (f : periodicSpace) : Continuous (timesProfile f) := by
  let c := (1 + 2 * ‖evE‖) * ‖f‖
  have hc : 0 ≤ c := by unfold c; positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨c, hc⟩) (f := timesProfile f) ?_).continuous
  intro u v
  rw [dist_eq_norm (timesProfile f u) (timesProfile f v), dist_eq_norm u v]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hc (norm_nonneg (u - v)))
  intro g hg
  rw [sub_apply, times_apply, times_apply, ← sub_apply]
  have h : ‖periodicProduct f g‖ ≤ c * ‖g‖ := norm_dE2_le f.val g.val
  rw [hg, mul_one] at h
  exact ((u - v).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h
    (norm_nonneg (u - v))).trans_eq (mul_comm _ _))

private lemma inverse_profile (d : periodicSpace)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t) :
    ∃ r : periodicSpace, ∀ u, timesProfile r (timesProfile d u) = u := by
  obtain ⟨x, hx, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  have hp : PositiveProfile (fnE d.val) :=
    ⟨h1N_fnE _, (periodic_iff d.val).mp d.prop, _, hd x hx, fun _ ht ↦ low ht⟩
  let r := periodicRep hp.invH1 (congrArg Inv.inv hp.trace_eq)
  refine ⟨r, fun u ↦ ?_⟩
  ext g
  rw [times_apply, times_apply]
  apply congrArg u
  apply Subtype.ext
  apply eq_of_fnE
  intro t ht
  have hr : fnE r.val t = (fnE d.val t)⁻¹ := periodicRep_eval _ _ ht
  change fnE (dE2 d.val (dE2 r.val g.val)) t = _
  rw [fnE_dE2 _ _ ht, fnE_dE2 _ _ ht, hr, ← mul_assoc, mul_inv_cancel₀ (hd t ht).ne', one_mul]

lemma cancel_profile {v w : RingDual} {d : periodicSpace}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (h : ∀ q, v (periodicProduct d q) = w (periodicProduct d q)) : v = w := by
  obtain ⟨r, hr⟩ := inverse_profile d hd
  have he : timesProfile d v = timesProfile d w := by
    ext q
    rw [times_apply, times_apply, h]
  exact (hr v).symm.trans ((congrArg (timesProfile r) he).trans (hr w))

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)] {d : periodicSpace} {φ : Amplitude}
  {p : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)} {v : RingDual}

private lemma remove_kinetic (w : Fin M → ℝ) (d : periodicSpace) :
    (1 / 2 : ℝ) • (meshBalance w d - meshKinetic M d) = timesProfile d (atomic w) := by
  ext g
  rw [smul_apply, smul_eq_mul, sub_apply, meshBalance_apply, meshKinetic_apply, times_apply]
  ring

theorem potential_limit (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop)
    (lim : ∀ g, Tendsto (fun j ↦ atomic (p j).1 g) atTop (𝓝 (v g))) :
    Tendsto (fun j ↦ atomic (p j).1) atTop (𝓝 v) := by
  obtain ⟨r, hr⟩ := inverse_profile d hd
  have h := (balance_limit hb hd fit hm lim).sub (kinetic_limit hm d)
  have H := h.const_smul (1 / 2 : ℝ)
  have eq : (1 / 2 : ℝ) • (orbitalForm ((2 : ℝ) • v) d - orbitalForm 0 d) =
      timesProfile d v := by
    ext g
    simp [orbitalForm_apply, times_apply]
  simp only [eq, remove_kinetic] at H
  simpa only [Function.comp_def, hr] using ((times_continuous r).tendsto _).comp H

theorem action_limit {w : ∀ j, Fin (m j) → ℝ} (hm : Tendsto m atTop atTop)
    (lim : Tendsto (fun j ↦ atomic (w j)) atTop (𝓝 v)) (f : periodicSpace) :
    Tendsto (fun j ↦ atomic (action (w j) f)) atTop (𝓝 (orbitalForm v f)) := by
  have H := (kinetic_limit hm f).add (((times_continuous f).tendsto _).comp lim)
  rw [show orbitalForm 0 f + timesProfile f v = orbitalForm v f by
    unfold timesProfile
    abel] at H
  refine H.congr fun j ↦ ?_
  ext g
  simp only [Function.comp_apply, add_apply, times_apply, split_action]

theorem strong_mesh_subsequence (hb : 0 < β)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    {R : ℝ} (hr : ∀ t ∈ Icc (0 : ℝ) 1, fnE d.val t ≤ R)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop) :
    ∃ (v : RingDual) (k : ℕ → ℕ), StrictMono k ∧
      (∀ g : periodicSpace, BoseMode.gap β R * ‖JE g.val‖ ^ 2 ≤ orbitalForm v g g) ∧
      Tendsto (fun j ↦ atomic (p (k j)).1) atTop (𝓝 v) ∧
      Tendsto (fun j ↦ sourceRe (p (k j)).2) atTop (𝓝 (source v φ).1) ∧
      Tendsto (fun j ↦ sourceIm (p (k j)).2) atTop (𝓝 (source v φ).2) := by
  obtain ⟨v, k, hk, H⟩ := mesh_subsequence hb hd hr fit hm
  let : ∀ j, NeZero ((m ∘ k) j) := fun j ↦ inferInstanceAs (NeZero (m (k j)))
  have ht := hm.comp hk.tendsto_atTop
  have hv := potential_limit (m := m ∘ k) (p := fun j ↦ p (k j)) hb hd
    (fun j ↦ fit (k j)) ht (v := v) (fun g ↦ (H g).2.1)
  have act := action_limit (m := m ∘ k) (w := fun j ↦ (p (k j)).1) ht hv
  refine ⟨v, k, hk, fun g ↦ (H g).1, hv, (act φ.1).congr ?_, (act φ.2).congr ?_⟩
  · intro j
    apply congrArg atomic
    funext i
    simpa using congrArg Complex.re (mesh_source hb (fit (k j)) i).symm
  · intro j
    apply congrArg atomic
    funext i
    simpa using congrArg Complex.im (mesh_source hb (fit (k j)) i).symm

end DFT.Continuum.Torus.Bose
