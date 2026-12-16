/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Evolution
import DFT.Lattice.TDDFT.Geometric.Scaling

/-!
# Local geometric representability from any interior occupation vector

Write an arbitrary continuous complex Hamiltonian using its two component
arrays. The geometric correction is a real diagonal term in the velocity.

## Main results

* `local_tracking` gives a unique germ of both the physical state and the
  multiplier, among solutions tracking the target with the same initial state.
* `interior_tracking` chooses a regular determinant for any interior density.
-/

namespace DFT.Lattice.TDDFT.Geometric

open QM.ManyBody DFT.Lattice.Fermions Filter Topology

noncomputable section

/-- Component arrays of the Hamiltonian, with the pointwise topology. -/
abbrev Coeff (C : Type*) := (C → C → ℝ) × (C → C → ℝ)

variable {C V : Type*} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]

/-- Multiplication by `-i(A+iB)` in real coordinates. -/
def drift (p : State C × Coeff C) : State C :=
  (fun c => ∑ d, (p.2.1 c d * p.1.2 d + p.2.2 c d * p.1.1 d),
   fun c => ∑ d, (p.2.2 c d * p.1.2 d - p.2.1 c d * p.1.1 d))

omit [DecidableEq C] in
lemma smooth_drift : ContDiff ℝ ⊤ (drift (C := C)) := by
  unfold drift
  fun_prop

/-- Tracking in the original equation with unknown multipliers. -/
def Tracks (n : V → C → ℝ) (H : ℝ → Coeff C) (r : ℝ → V → ℝ) (t₀ : ℝ)
    (x : ℝ → State C) (w : ℝ → V → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 t₀, HasDerivAt x (drift (x t, H t) + normal n (x t) (w t)) t ∧
    tdens n (x t) = r t

/-- A regular initial state determines both germs. -/
theorem local_tracking {n : V → C → ℝ} {N : ℝ} (hN : ∀ c, ∑ i, n i c = N)
    (hne : N ≠ 0) {H : ℝ → Coeff C} (hH : Continuous H)
    {r s : ℝ → V → ℝ} (hr : ∀ t i, HasDerivAt (fun z => r z i) (s t i) t)
    (hs : Continuous s) (hm : ∀ t, ∑ i, r t i = N)
    {t₀ : ℝ} {x₀ : State C} (hd : (gram n x₀).det ≠ 0) (hx : tdens n x₀ = r t₀) :
    ∃ x w, x t₀ = x₀ ∧ Tracks n H r t₀ x w ∧
      (∀ᶠ t in 𝓝 t₀, pair (x t) (x t) = 1) ∧
      ∀ y v, y t₀ = x₀ → Tracks n H r t₀ y v → x =ᶠ[𝓝 t₀] y ∧ w =ᶠ[𝓝 t₀] v := by
  obtain ⟨x, h0, hx', hu⟩ := local_evolution hN hne smooth_drift hH hr hs hm hd hx
  let W (t : ℝ) (z : State C) := multiplier n z (drift (z, H t)) (s t)
  refine ⟨x, fun t => W t (x t), h0, hx'.mono (fun _ h => ⟨h.1, h.2.2.1⟩),
    hx'.mono (fun _ h => h.2.2.2), ?_⟩
  intro y v hy ht
  have hc : ContinuousAt (fun t => (gram n (y t)).det) t₀ :=
    (smooth_gram n).continuous.continuousAt.comp ht.self_of_nhds.1.continuousAt
  have hreg : ∀ᶠ t in 𝓝 t₀, (gram n (y t)).det ≠ 0 :=
    hc.eventually_ne (by simpa only [hy] using hd)
  have he : ∀ᶠ t in 𝓝 t₀, v t = W t (y t) := by
    filter_upwards [hreg, ht.eventually_nhds] with t hdet he
    apply (multiplier_iff hdet).mp
    apply (fits_iff ..).mp
    intro i
    have hden : (fun z => tdens n (y z) i) =ᶠ[𝓝 t] (fun z => r z i) :=
      he.mono fun _ hz => congrFun hz.2 i
    exact (rate he.self_of_nhds.1 n i).unique ((hr t i).congr_of_eventuallyEq hden)
  have hxy := hu y hy (by
    filter_upwards [ht, he] with t ht he
    have h := ht.1
    rw [he] at h
    exact h)
  refine ⟨hxy, ?_⟩
  filter_upwards [hxy, he] with t h hv
  rw [h, hv]

/-- Only the initial occupations need to be strictly interior. -/
theorem interior_tracking {M N : ℕ} (hN : 0 < N) (hM : N < M)
    {H : ℝ → Coeff (Conf M N)} (hH : Continuous H)
    {r s : ℝ → Fin M → ℝ} (hr : ∀ t i, HasDerivAt (fun z => r z i) (s t i) t)
    (hs : Continuous s) (hm : ∀ t, ∑ i, r t i = N)
    {t₀ : ℝ} (hi : ∀ i, 0 < r t₀ i ∧ r t₀ i < 1) :
    ∃ φ : Fin N → Fin M → ℝ, ∃ x w, x t₀ = (slaterC φ, 0) ∧ Tracks occF H r t₀ x w ∧
      (∀ᶠ t in 𝓝 t₀, pair (x t) (x t) = 1) ∧
      ∀ y v, y t₀ = (slaterC φ, 0) → Tracks occF H r t₀ y v →
        x =ᶠ[𝓝 t₀] y ∧ w =ᶠ[𝓝 t₀] v := by
  obtain ⟨φ, -, -, hd, hg⟩ := regular_slater hN hM hi (hm t₀)
  exact ⟨φ, local_tracking sum_occF (by positivity) hH hr hs hm hg hd⟩

end

end DFT.Lattice.TDDFT.Geometric
