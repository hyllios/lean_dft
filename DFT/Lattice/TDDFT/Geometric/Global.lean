/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Continuation
import DFT.Lattice.TDDFT.Geometric.Singlet
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Global classification for densities of the interacting singlet

## Main results

* `assemble` glues independent solutions on all open components.
* `Trajectory.unique` classifies the state everywhere and the field away from poles.
* `Singlet.reconstruct` supplies the hypotheses and a Lipschitz bound.
-/

namespace DFT.Lattice.TDDFT.Geometric
namespace Bloch

open Set Filter Topology
noncomputable section

variable {J : Set ℝ} {a b τ : ℝ} {r z x y w : ℝ → ℝ}

/-- The regular part of a time domain. -/
def regular (J : Set ℝ) (z : ℝ → ℝ) := {t ∈ J | z t ^ 2 ≠ 1}

/-- Choose a time and a unit direction on each component. -/
structure Data (U : Set ℝ) where
  time : Set ℝ → ℝ
  u : Set ℝ → ℝ
  v : Set ℝ → ℝ
  inside : ∀ t ∈ U, time (connectedComponentIn U t) ∈ connectedComponentIn U t
  circle : ∀ t ∈ U, u (connectedComponentIn U t) ^ 2 + v (connectedComponentIn U t) ^ 2 = 1

/-- For example, take the same direction in every component and choose
an arbitrary interior time in each. This also covers an empty regular set. -/
def Data.constant (U : Set ℝ) (p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) : Data U := by
  classical
  exact {
    time := fun L => if hL : L.Nonempty then hL.some else 0
    u := fun _ => p
    v := fun _ => q
    inside := by
      intro t ht
      have hL : (connectedComponentIn U t).Nonempty := ⟨t, mem_connectedComponentIn ht⟩
      rw [dite_eq_left hL]
      exact hL.some_mem
    circle := fun _ _ => h }

/-- State and multiplier equations with the chosen data. -/
structure Trajectory (J : Set ℝ) (τ : ℝ) (r z : ℝ → ℝ) (d : Data (regular J z))
    (x y w : ℝ → ℝ) : Prop where
  sphere : ∀ t ∈ J, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1
  motion : Branch (regular J z) τ x y z w
  agrees : ∀ t ∈ regular J z, let K := connectedComponentIn (regular J z) t
    x (d.time K) / r (d.time K) = d.u K ∧ y (d.time K) / r (d.time K) = d.v K

lemma Profile.restrict {U : Set ℝ} (h : Profile J r z) (hu : U ⊆ J) : Profile U r z :=
  ⟨fun t ht => h.positive t (hu ht), fun t ht => h.sphere t (hu ht),
    fun t ht => h.radial t (hu ht), fun t ht => h.vertical t (hu ht)⟩

theorem assemble (ho : IsOpen (regular J z)) (hp : Profile (regular J z) r z)
    (τ : ℝ) (d : Data (regular J z)) :
    ∃ x y w, Trajectory J τ r z d x y w := by
  classical
  let U := regular J z
  let K := connectedComponentIn U
  let F := fun L => Circle.factor (coeff τ r z) (d.time L)
  let X := fun L t => r t * Circle.first (F L t) (d.u L) (d.v L)
  let Y := fun L t => r t * Circle.second (F L t) (d.v L)
  let W := fun L => field τ r z (Y L)
  let glue := fun (f : Set ℝ → ℝ → ℝ) (t : ℝ) => if t ∈ U then f (K t) t else 0
  have eq (f : Set ℝ → ℝ → ℝ) (t : ℝ) : EqOn (glue f) (f (K t)) (K t) := by
    intro s hs
    have e : K t = K s := connectedComponentIn_eq hs
    exact (ite_eq_left (connectedComponentIn_subset U t hs)).trans (by rw [e])
  have sol (t : ℝ) (ht : t ∈ U) :
      Branch (K t) τ (X (K t)) (Y (K t)) z (W (K t)) ∧
      X (K t) (d.time (K t)) = r (d.time (K t)) * d.u (K t) ∧
      Y (K t) (d.time (K t)) = r (d.time (K t)) * d.v (K t) :=
    construct (hp.restrict (connectedComponentIn_subset U t)) ho.connectedComponentIn
      isPreconnected_connectedComponentIn (d.inside t ht) τ (d.circle t ht)
  have hg : Branch U τ (glue X) (glue Y) z (glue W) := fun t ht =>
    ((sol t ht).1.replace ho.connectedComponentIn (eq X t) (eq Y t) (eq W t))
      t (mem_connectedComponentIn ht)
  refine ⟨glue X, glue Y, glue W, ?_, hg, ?_⟩
  · intro t ht
    by_cases h : t ∈ U
    · exact (hg t h).1
    have hz : z t ^ 2 = 1 := by_contra fun hn => h ⟨ht, hn⟩
    simp [glue, h, hz]
  · intro t ht
    have h := d.inside t ht
    have hr := (hp.positive _ (connectedComponentIn_subset U t h)).ne'
    dsimp only
    rw [eq X t h, eq Y t h, (sol t ht).2.1, (sol t ht).2.2,
      mul_div_cancel_left₀ _ hr, mul_div_cancel_left₀ _ hr]
    exact ⟨rfl, rfl⟩

lemma at_empty {t : ℝ} (hs : x t ^ 2 + y t ^ 2 + z t ^ 2 = 1)
    (hz : z t ^ 2 = 1) : x t = 0 ∧ y t = 0 :=
  ⟨by nlinarith [sq_nonneg (y t)], by nlinarith [sq_nonneg (x t)]⟩

theorem Trajectory.unique {d : Data (regular J z)} {X Y W : ℝ → ℝ}
    (h : Trajectory J τ r z d x y w) (g : Trajectory J τ r z d X Y W)
    (ho : IsOpen (regular J z)) (hp : Profile (regular J z) r z) :
    EqOn x X J ∧ EqOn y Y J ∧ EqOn w W (regular J z) := by
  have same (t : ℝ) (ht : t ∈ J) : x t = X t ∧ y t = Y t := by
    by_cases hz : z t ^ 2 = 1
    · obtain ⟨hx, hy⟩ := at_empty (h.sphere t ht) hz
      obtain ⟨hX, hY⟩ := at_empty (g.sphere t ht) hz
      exact ⟨hx.trans hX.symm, hy.trans hY.symm⟩
    have hu : t ∈ regular J z := ⟨ht, hz⟩
    have sub := connectedComponentIn_subset (regular J z) t
    have rep {p q l : ℝ → ℝ} (m : Trajectory J τ r z d p q l) :=
      classify (hp.restrict sub) ho.connectedComponentIn isPreconnected_connectedComponentIn
        (d.inside t hu) (τ := τ) (x := p) (y := q) (w := l)
        (fun s hs => m.motion s (sub hs)) (mem_connectedComponentIn hu)
    obtain ⟨hx, hy, _⟩ := rep h
    obtain ⟨hX, hY, _⟩ := rep g
    rw [(h.agrees t hu).1, (h.agrees t hu).2] at hx
    rw [(g.agrees t hu).1, (g.agrees t hu).2] at hX
    rw [(h.agrees t hu).2] at hy
    rw [(g.agrees t hu).2] at hY
    exact ⟨hx.trans hX.symm, hy.trans hY.symm⟩
  refine ⟨fun t ht => (same t ht).1, fun t ht => (same t ht).2, ?_⟩
  intro t ht
  rw [recover hp h.motion ht, recover hp g.motion ht]
  simp only [field, (same t ht.1).2]

lemma Trajectory.controlled {d : Data (regular (Ioo a b) z)}
    (h : Trajectory (Ioo a b) τ r z d x y w)
    (hp : Profile (regular (Ioo a b) z) r z) (hτ : 0 ≤ τ)
    (hf : {t ∈ Ioo a b | z t ^ 2 = 1}.Finite)
    (hc : ContinuousOn z (Ioo a b))
    (hs : ∀ t ∈ regular (Ioo a b) z, |deriv z t| ≤ 2 * τ * r t) :
    Controlled a b τ x ∧ Controlled a b τ y ∧ Controlled a b τ z := by
  have B (t : ℝ) (ht : t ∈ Ioo a b) (hn : t ∉ {u ∈ Ioo a b | z u ^ 2 = 1}) :=
    bounds hp h.motion hτ ⟨ht, fun he => hn ⟨ht, he⟩⟩ (hs t ⟨ht, fun he => hn ⟨ht, he⟩⟩)
  have cont (f : ℝ → ℝ) (h1 : ∀ t ∈ Ioo a b, f t ^ 2 ≤ 1 - z t ^ 2)
      (h2 : ∀ t ∈ regular (Ioo a b) z, ContinuousAt f t) : ContinuousOn f (Ioo a b) := by
    intro t ht
    by_cases hz : z t ^ 2 = 1
    · have hft : f t = 0 := by nlinarith [h1 t ht]
      have hlim : Tendsto (fun u => √(1 - z u ^ 2)) (𝓝[Ioo a b] t) (𝓝 0) := by
        simpa only [hz, sub_self, Real.sqrt_zero] using
          (tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((hc t ht).tendsto.pow 2)).sqrt
      rw [ContinuousWithinAt, hft]
      apply squeeze_zero_norm' _ hlim
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (h1 u hu)
    exact (h2 t ⟨ht, hz⟩).continuousWithinAt
  have cx := cont x (fun t ht => by nlinarith [h.sphere t ht, sq_nonneg (y t)])
    (fun t ht => (h.motion t ht).2.1.continuousAt)
  have cy := cont y (fun t ht => by nlinarith [h.sphere t ht, sq_nonneg (x t)])
    (fun t ht => (h.motion t ht).2.2.1.continuousAt)
  refine ⟨through_finite x hf cx ?_, through_finite y hf cy ?_, through_finite z hf hc ?_⟩
  · exact fun t ht hn => ⟨(h.motion t ⟨ht, fun he => hn ⟨ht, he⟩⟩).2.1.differentiableAt,
      (B t ht hn).2.1.trans (by linarith)⟩
  · exact fun t ht hn => ⟨(h.motion t ⟨ht, fun he => hn ⟨ht, he⟩⟩).2.2.1.differentiableAt,
      (B t ht hn).2.2.1⟩
  · exact fun t ht hn => ⟨hp.vertical t ⟨ht, fun he => hn ⟨ht, he⟩⟩,
      (B t ht hn).2.2.2.trans (by linarith)⟩

/-- The state is unique on the whole open interval for fixed component data.
The multiplier at an empty site is immaterial. -/
theorem Singlet.reconstruct {A B C : ℝ → ℂ} (h : Singlet (Icc a b) τ A B C)
    (d : Data (regular (Ioo a b) (imbalance A C))) :
    let z := imbalance A C
    let r := radius A C
    ∃ x y w, Trajectory (Ioo a b) τ r z d x y w ∧
      Controlled a b τ x ∧ Controlled a b τ y ∧ Controlled a b τ z ∧
      ∀ X Y W, Trajectory (Ioo a b) τ r z d X Y W →
        EqOn x X (Ioo a b) ∧ EqOn y Y (Ioo a b) ∧ EqOn w W (regular (Ioo a b) z) := by
  let z := imbalance A C
  have hp : Profile (regular (Ioo a b) z) (radius A C) z :=
    h.profile.restrict fun _ ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  have ho : IsOpen (regular (Ioo a b) z) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hc : ContinuousAt (fun u => z u ^ 2) t :=
      (h.derivative (Ioo_subset_Icc_self ht.1)).continuousAt.pow 2
    exact inter_mem (isOpen_Ioo.mem_nhds ht.1) (hc.eventually (isOpen_ne.mem_nhds ht.2))
  obtain ⟨x, y, w, hg⟩ := assemble ho hp τ d
  have hf : {t ∈ Ioo a b | z t ^ 2 = 1}.Finite :=
    (h.finite_poles isCompact_Icc).subset fun _ ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  obtain ⟨hx, hy, hz⟩ := hg.controlled hp h.hopping.le hf
    (fun t ht => (h.derivative (Ioo_subset_Icc_self ht)).continuousAt.continuousWithinAt)
    (fun t ht => h.speed (Ioo_subset_Icc_self ht.1))
  exact ⟨x, y, w, hg, hx, hy, hz, fun _ _ _ hg' => hg.unique hg' ho hp⟩

end
end Bloch

end DFT.Lattice.TDDFT.Geometric
