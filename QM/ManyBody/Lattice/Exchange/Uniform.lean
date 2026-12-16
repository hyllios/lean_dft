/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Mirror
import QM.ManyBody.Lattice.Exchange.Plateau
import QM.ManyBody.Lattice.Lieb

/-!
# Uniform exact density of a balanced repulsive cluster

The balanced case of Lieb's theorem makes every normalized
ground vector equivalent to its reflected partner. The spin
singlet has unit site density even on an inhomogeneous graph.

## Main results

* `simple_density` uses only simplicity and the particle–hole symmetry.
* `balanced` combines the spin theorem with the density conclusion.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

variable {t : Bonds M} {A : Finset (Fin M)} {U E : ℝ} {p : State M}

lemma phase_density {c : ℂ} (hp : ‖p‖ = 1) (hq : ‖c • p‖ = 1) (i : Fin M) :
    density (c • p) i = density p i := by
  have he : star c * c = 1 := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (c • p)
    rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hp,hq] at hh
    simpa using hh
  rw [density,density,map_smul,inner_smul_left,inner_smul_right,← mul_assoc]
  change ((star c * c) * _ : ℂ).re = _
  rw [he,one_mul]

theorem simple_density (ht : t.IsSymm) (ha : Crosses t A)
    (hs : Module.finrank ℂ (eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E) = 1)
    (hp : p ∈ eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E)
    (hn : ‖p‖ = 1) (i : Fin M) : density p i = 1 := by
  let L := eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E
  let a : L := ⟨p,hp⟩
  let b : L := ⟨mirror A p,mirror_eigen ht ha hp⟩
  have hz : a ≠ 0 := by
    intro he
    have h : p = 0 := congrArg Subtype.val he
    simp [h] at hn
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' a hz).mp hs b
  have he : c • p = mirror A p := congrArg Subtype.val hc
  have hh := mirror_average A hn i
  rw [← he,phase_density hn (by rw [he,mirror_norm,hn])] at hh
  linarith

theorem balanced (ht : t.IsSymm) {G : SimpleGraph (Fin M)} (hg : G.Connected)
    (he : ∀ i j, t i j ≠ 0 ↔ G.Adj i j)
    (ha : ∀ i j, G.Adj i j → (i ∈ A ↔ j ∉ A)) (hc : A.card = Aᶜ.card)
    (hu : 0 < U) :
    ∃ E, Ground t U M E ∧
      ∀ p ∈ eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E, ‖p‖ = 1 →
        toFockCLM spinSq p = 0 ∧ ∀ i, density p i = 1 := by
  obtain ⟨E,hE,hs,hspin⟩ := lieb_hubbard_const ht hg he A ha hu
  have hd : Module.finrank ℂ (eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E) = 1 :=
    by simpa [hc] using hs
  have hA : Crosses t A := fun i j h => ha i j ((he i j).mp h)
  exact ⟨E,hE,fun q hq hn => ⟨by simpa [hc] using hspin q hq,simple_density ht hA hd hq hn⟩⟩

end

end QM.ManyBody.Exchange
