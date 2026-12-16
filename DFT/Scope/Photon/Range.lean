/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Support
import DFT.Scope.Photon.Edge

/-!
# Exact range of the two-field photon inverse

## Main results

* `ground_range` characterizes all pairs and proves uniqueness of their fields.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

def Fits (t g z q : ℝ) (p : ℝ × ℝ) :=
  ∃ s, Minimizes t g p.1 p.2 s ∧ densities s = (z,q)

theorem ground_range {t : ℝ} (ht : 0 < t) (g z q : ℝ) :
    (∃! p, Fits t g z q p) ↔ z ∈ Set.Ioo (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨p,⟨s,h,hd⟩,_⟩
    have hh := (edge_bound ht h).1
    rwa [hd] at hh
  intro hz
  obtain ⟨w,u,hu,hd⟩ := electronic_fit ht g hz
  let j := -q/2 - g*z
  let v := w + 2*g*j
  have he : Fits t g z q (v,j) := by
    apply (inverse t g v j z q).mpr
    rw [show v-2*g*j = w by unfold v; ring]
    exact ⟨rfl,u,hu,hd⟩
  refine ⟨(v,j),he,?_⟩
  rintro p ⟨s,hs,hsd⟩
  obtain ⟨y,hy,hyd⟩ := he
  exact Prod.ext_iff.mpr (unique_fields ht hs hy (hsd.trans hyd.symm))

end
end DFT.Scope.Photon
