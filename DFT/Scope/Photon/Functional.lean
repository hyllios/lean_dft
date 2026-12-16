/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Range

/-!
# Displacement dependence of the pure photon functional

A translation changes the internal energy by the same amount on every
state with the prescribed data. This argument uses the full oscillator.

## Main results

* `displacement_cost` gives the exact parabola at fixed electronic imbalance.
* `minimum_bounds` bounds its minimum between the bare and coherent energies.
* `ks_reference` recovers the uncoupled fields for interacting ground data.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer

variable {z t g q : ℝ}

private lemma trial_upper (t g : ℝ) {s : State} (hm : 0 < mass s)
    (hd : densities s = (z,q)) :
    functional t g (fun _ => True) (z,q) ≤ rayleigh t g 0 0 s := by
  unfold functional
  refine csInf_le ?_ ⟨s,hm,⟨trivial,hd⟩,rfl⟩
  refine ⟨groundEnergy t g 0 0, ?_⟩
  rintro _ ⟨u,hu,_,rfl⟩
  exact groundEnergy_le _ _ _ _ hu

private lemma trial_lower (hz : z ∈ Set.Icc (-1 : ℝ) 1) {b : ℝ}
    (h : ∀ s, 0 < mass s → densities s = (z,q) → b ≤ rayleigh t g 0 0 s) :
    b ≤ functional t g (fun _ => True) (z,q) := by
  obtain ⟨x,hx,_,hd⟩ := all_pairs hz q
  unfold functional
  refine le_csInf ⟨_,x,hx,⟨trivial,hd⟩,rfl⟩ ?_
  rintro _ ⟨u,hu,⟨_,he⟩,rfl⟩
  exact h u hu he

private lemma compare_pair (t g : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (q r : ℝ) :
    functional t g (fun _ => True) (z,r) - (r/2 + g*z)^2 + (q/2 + g*z)^2 ≤
      functional t g (fun _ => True) (z,q) := by
  apply trial_lower hz
  intro s hm hd
  let a := (r-q)/2
  have hp : 0 < mass (translate a s) := by rwa [translated_mass]
  have he : densities (translate a s) = (z,r) := by
    rw [translated_densities _ hm,hd]
    exact Prod.ext rfl (by dsimp [a]; ring)
  have hh := trial_upper t g hp he
  rw [translated_energy _ _ _ _ _ hm,hd] at hh
  dsimp [a] at hh
  linarith

theorem displacement_cost (t g : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (q : ℝ) :
    functional t g (fun _ => True) (z,q) =
      functional t g (fun _ => True) (z,-2*g*z) + (q/2 + g*z)^2 := by
  linarith [compare_pair t g hz q (-2*g*z),compare_pair t g hz (-2*g*z) q]

theorem minimum_bounds (ht : 0 < t) (g : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    -t*√(1-z^2) ≤ functional t g (fun _ => True) (z,-2*g*z) ∧
    functional t g (fun _ => True) (z,-2*g*z) ≤ -t*√(1-z^2) + g^2*(1-z^2) := by
  constructor
  · apply trial_lower hz
    intro s hm hd
    obtain ⟨hl,hr,hc⟩ := lower_terms ht hm g
    rw [hd] at hc
    have he : rayleigh t g 0 0 s = -hopping t s + leftCost g s + rightCost g s := by
      unfold rayleigh energy internal hopping leftCost rightCost
      ring
    rw [he]
    change hopping t s ≤ t*√(1-z^2) at hc
    linarith
  obtain ⟨hx,hy,hr⟩ := roots hz
  obtain ⟨hm,hb,hd⟩ := trial_data (√((1+z)/2)) (√((1-z)/2)) (-g*z)
  rw [hx,hy,show (1+z)/2+(1-z)/2 = 1 by ring] at hm
  rw [hx,hy] at hb hd
  have hp := trial_upper t g (by rw [hm]; norm_num : 0 < mass
    (trial (√((1+z)/2)) (√((1-z)/2)) (-g*z))) (z := z) (q := -2*g*z)
    (by rw [densities,hm,hb,hd]; apply Prod.ext <;> dsimp <;> ring)
  rw [rayleigh,trial_energy,hm,hx,hy,div_one] at hp
  rw [← hr]
  exact hp.trans (le_of_eq (by ring))

theorem ks_reference (ht : 0 < t) {v j : ℝ} (h : Fits t g z q (v,j)) :
    let vs := -t*z / √(1-z^2)
    let js := -q/2
    (∀ p, Fits t 0 z q p ↔ p = (vs,js)) ∧ js-j = g*z ∧ |v-vs-2*g*j| ≤ 2*g^2 := by
  obtain ⟨s,hs,hd⟩ := h
  have he := edge_bound ht hs
  have hb := balance hs
  rw [hd] at he hb
  dsimp only at he hb ⊢
  obtain ⟨⟨a,b⟩,hp,hu⟩ := (ground_range ht 0 z q).mpr he.1
  obtain ⟨y,hy,hy'⟩ := hp
  have ha := (edge_bound ht hy).2
  have hf := balance hy
  rw [hy'] at ha hf
  norm_num at ha hf
  have hk : (a,b) = (-t*z / √(1-z^2),-q/2) := by
    apply Prod.ext
    · dsimp
      rw [neg_mul,neg_div]
      linarith
    · dsimp
      linarith
  refine ⟨fun p => ?_,by linarith,?_⟩
  · rw [← hk]
    exact ⟨hu p,fun h => h.symm ▸ (show Fits t 0 z q (a,b) from ⟨y,hy,hy'⟩)⟩
  · rw [show v- -t*z / √(1-z^2)-2*g*j = v-2*g*j+t*z / √(1-z^2) by ring]
    exact he.2

end
end DFT.Scope.Photon
