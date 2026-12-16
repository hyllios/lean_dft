/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Projection

/-!
# Geometric lattice evolution

The unconstrained velocity may depend smoothly on continuous external
parameters. Only the first derivative of the prescribed density is needed.

## Main results

* `local_evolution` gives a locally unique normalized trajectory with the
  prescribed density, for regular compatible initial data.
-/

namespace DFT.Lattice.TDDFT.Geometric

open Matrix Set Metric Filter Topology

noncomputable section

variable {C V P : Type*} [Fintype C] [Fintype V] [DecidableEq V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (n : V → C → ℝ) (free : State C × P → State C)

/-- External input consists of Hamiltonian parameters and density rates. -/
abbrev Input (V P : Type*) := P × (V → ℝ)

/-- The free field corrected by the normal velocity. -/
def flow (z : State C × Input V P) : State C :=
  let u := free (z.1, z.2.1)
  u + normal n z.1 (multiplier n z.1 u z.2.2)

omit [Fintype V] [DecidableEq V] in
private lemma smooth_entry (i j : V) :
    ContDiff ℝ ⊤ (fun x => gram n x i j) := by
  simp only [gram, half, pair, act, Pi.mul_apply, dotProduct]
  fun_prop

lemma smooth_gram : ContDiff ℝ ⊤ (fun x => (gram n x).det) :=
  contDiff_det_of_entries _ (smooth_entry n)

variable {n free}

lemma smooth_flow (hf : ContDiff ℝ ⊤ free) {z : State C × Input V P}
    (hd : (gram n z.1).det ≠ 0) : ContDiffAt ℝ ⊤ (flow n free) z := by
  let u : State C × Input V P → State C := fun p => free (p.1, p.2.1)
  have hu : ContDiff ℝ ⊤ u := hf.comp (by fun_prop : ContDiff ℝ ⊤
    (fun p : State C × Input V P => (p.1, p.2.1)))
  have hm (j : V) : ContDiffAt ℝ ⊤
      (fun p : State C × Input V P => multiplier n p.1 (u p) p.2.2 j) z := by
    simp only [multiplier, inv_def, Ring.inverse_eq_inv', smul_mulVec,
      ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply, smul_eq_mul]
    refine (((smooth_gram n).comp contDiff_fst).contDiffAt.inv hd).mul ?_
    apply ContDiff.contDiffAt
    apply contDiff_det_of_entries
    intro a b
    by_cases h : b = j
    · subst b
      simp only [updateCol_self, defect, half, pair, act, dotProduct, Pi.mul_apply]
      fun_prop
    · simp only [updateCol_ne h]
      exact (smooth_entry n a b).comp contDiff_fst
  refine hu.contDiffAt.add ?_
  have hact (c : C) : ContDiffAt ℝ ⊤ (fun p : State C × Input V P =>
      ∑ i, multiplier n p.1 (u p) p.2.2 i * n i c) z :=
    ContDiffAt.sum fun i _ => (hm i).mul contDiffAt_const
  exact ContDiffAt.prodMk
    (contDiffAt_pi.mpr fun c => (hact c).mul (by fun_prop))
    (contDiffAt_pi.mpr fun c => (hact c).mul (by fun_prop))

variable [DecidableEq C]

omit [Fintype V] [DecidableEq V] in
/-- The diagonal density derivative along an arbitrary state curve. -/
lemma rate {x : ℝ → State C} {v : State C} {t : ℝ} (h : HasDerivAt x v t)
    (n : V → C → ℝ) (i : V) :
    HasDerivAt (fun r => tdens n (x r) i) (2 * half n (x t) v i) t := by
  have ha := hasDerivAt_fst' h
  have hb := hasDerivAt_snd' h
  refine ((hasDerivAt_bil (Nmat n i) ha ha).add
    (hasDerivAt_bil (Nmat n i) hb hb)).congr_deriv ?_
  simp only [Nmat, half, pair, act, mulVec_diagonal, dotProduct, Pi.mul_apply,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma normalized {N : ℝ} (hN : ∀ c, ∑ i, n i c = N) (hne : N ≠ 0)
    (x : State C) (hx : ∑ i, tdens n x i = N) : pair x x = 1 := by
  change ∑ i, Qf (Nmat n i) x = N at hx
  rw [← Qf_sum, sum_Nmat hN, Qf_smul, Qf, one_mulVec, one_mulVec] at hx
  exact mul_left_cancel₀ hne (hx.trans (mul_one N).symm)

/-- Local geometric dynamics for a differentiable target with continuous rates.
Uniqueness is as a germ, among all solutions of the projected equation. -/
theorem local_evolution {N : ℝ} (hN : ∀ c, ∑ i, n i c = N) (hne : N ≠ 0)
    (hf : ContDiff ℝ ⊤ free) {b : ℝ → P} (hb : Continuous b)
    {r s : ℝ → V → ℝ} (hr : ∀ t i, HasDerivAt (fun z => r z i) (s t i) t)
    (hs : Continuous s) (hm : ∀ t, ∑ i, r t i = N)
    {t₀ : ℝ} {x₀ : State C} (hd : (gram n x₀).det ≠ 0) (hx : tdens n x₀ = r t₀) :
    ∃ x : ℝ → State C, x t₀ = x₀ ∧
      (∀ᶠ t in 𝓝 t₀, HasDerivAt x (flow n free (x t, b t, s t)) t ∧
        (gram n (x t)).det ≠ 0 ∧ tdens n (x t) = r t ∧ pair (x t) (x t) = 1) ∧
      ∀ y : ℝ → State C, y t₀ = x₀ →
        (∀ᶠ t in 𝓝 t₀, HasDerivAt y (flow n free (y t, b t, s t)) t) → x =ᶠ[𝓝 t₀] y := by
  let Ω := {z : State C | (gram n z).det ≠ 0}
  have ho : IsOpen Ω := isOpen_ne_fun (smooth_gram n).continuous continuous_const
  obtain ⟨ε, he, a, ha, K, x, h0, hΩ, hder, hL⟩ :=
    local_with_parameters (t0 := t₀) (F := flow n free) (ψ0 := x₀)
      ho hd (hb.prodMk hs) (smooth_flow hf hd)
  let I := Ioo (t₀ - ε) (t₀ + ε)
  have hi : I ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt x t₀ := (hder t₀ (mem_of_mem_nhds hi)).continuousAt
  have ball : closedBall x₀ a ∈ 𝓝 (x t₀) := by rw [h0]; exact closedBall_mem_nhds _ ha
  have hball : ∀ᶠ t in 𝓝 t₀, x t ∈ closedBall x₀ a := hc.preimage_mem_nhds ball
  refine ⟨x, h0, ?_, ?_⟩
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hi hball)
    have hdiff (i : V) (t : ℝ) (ht : t ∈ Ioo l u) :
        HasDerivAt (fun z => tdens n (x z) i - r z i) 0 t := by
      obtain ⟨hit, hbt⟩ := hsub ht
      have hd' : (gram n (x t)).det ≠ 0 := hΩ hbt
      have hfit : Fits n (x t) (flow n free (x t, b t, s t)) (s t) :=
        (fits_iff ..).mpr ((multiplier_iff hd').mpr rfl)
      exact ((rate (hder t hit) n i).sub (hr t i)).congr_deriv (sub_eq_zero.mpr (hfit i))
    filter_upwards [Ioo_mem_nhds hlt htu] with t ht
    have hxt : tdens n (x t) = r t := by
      funext i
      have h := const_of_hasDerivAt_zero (hdiff i) ht (show t₀ ∈ Ioo l u from ⟨hlt, htu⟩)
      simpa only [h0, hx, sub_self, sub_eq_zero] using h
    exact ⟨hder t (hsub ht).1, hΩ (hsub ht).2, hxt,
      normalized hN hne (x t) (by rw [hxt]; exact hm t)⟩
  · intro y hy hdy
    have hby : ∀ᶠ t in 𝓝 t₀, y t ∈ closedBall x₀ a :=
      hdy.self_of_nhds.continuousAt.preimage_mem_nhds (by rw [hy]; exact closedBall_mem_nhds _ ha)
    exact ODE_solution_unique_of_eventually
      (v := fun t z => flow n free (z, b t, s t)) (s := fun _ => closedBall x₀ a)
      (K := K) (Filter.eventually_of_mem hi hL)
      ((Filter.eventually_of_mem hi hder).and hball) (hdy.and hby) (h0.trans hy.symm)

end

end DFT.Lattice.TDDFT.Geometric
