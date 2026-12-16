/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Differential
import DFT.Lattice.Bridge.Ensemble.Kinetic

/-!
# Single and double excitations at fixed ensemble density

At the benchmark both searches and the common reference potential are
constructed explicitly. At boundary weights the path stays on the
physical side of the weight triangle.

## Main results

* `Dimer.correction` removes the fixed-search assumptions of D18.
* `Dimer.one_sided` includes the first-excited ray and the equally
  populated excited pair from the ground-state corner.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Filter Topology Set

def referenceGap (p q : ℝ) := gap (field (capacity p q) (central p q))

def difference (x p q : ℝ) :=
  searchReal singletH x p q - searchReal hopping x p q

variable {p q : ℝ}

theorem correction (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q) :
    2 = referenceGap p q + deriv (fun z => difference (central p q) z q) p ∧
    7 / 2 = 2 * referenceGap p q + deriv (fun z => difference (central p q) p z) q := by
  have hc : 0 < capacity p q := by unfold capacity; linarith
  have hx := strict_range ⟨h₁.le,h₂.le,h₃.le⟩ hc
  let v := field (capacity p q) (central p q)
  have he := fixed_density_correction h₁ h₂ h₃ inter_ham
    (interacting_fixed h₁ h₂ h₃) (free_fixed h₁ h₂ h₃ hx)
    (gap_pos v) (basis v) (by rw [free_ham]; exact eigen v)
  have hu : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q),
      searchReal hopping (central p q) z.1 z.2 = ks (central p q) z.1 z.2 := by
    have hc' : Continuous (fun z : ℝ × ℝ => capacity z.1 z.2) := by unfold capacity; fun_prop
    have ht : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), |central p q| < capacity z.1 z.2 :=
      hc'.continuousAt.eventually (lt_mem_nhds hx)
    filter_upwards [interior h₁ h₂ h₃,ht] with z hz ht'
    exact ks_eq hz.1 ht'
  have ha : Tendsto (fun z => (z,q)) (𝓝 p) (𝓝 (p,q)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hb : Tendsto (fun z => (p,z)) (𝓝 q) (𝓝 (p,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hA : (fun z => difference (central p q) z q) =ᶠ[𝓝 p]
      fun z => searchReal singletH (central p q) z q - ks (central p q) z q :=
    (ha.eventually hu).mono fun z hz => congrArg (searchReal singletH (central p q) z q - ·) hz
  have hB : (fun z => difference (central p q) p z) =ᶠ[𝓝 q]
      fun z => searchReal singletH (central p q) p z - ks (central p q) p z :=
    (hb.eventually hu).mono fun z hz => congrArg (searchReal singletH (central p q) p z - ·) hz
  rw [hA.deriv_eq, hB.deriv_eq]
  exact he

theorem one_sided {P Q : ℝ → ℝ} {a u v : ℝ} (hp : HasDerivAt P u a)
    (hq : HasDerivAt Q v a) (hs : 0 < spread (P a) (Q a))
    (hw : ∀ᶠ t in 𝓝[≥] a, Allowed (P t) (Q t)) :
    HasDerivWithinAt (fun z => difference (central (P a) (Q a)) (P z) (Q z))
      ((2 - referenceGap (P a) (Q a)) * u + (7 / 2 - 2 * referenceGap (P a) (Q a)) * v)
      (Ici a) a := by
  have h := hw.self_of_nhdsWithin self_mem_Ici
  have hc : 0 < capacity (P a) (Q a) := by
    have he := h.2.1
    unfold spread at hs
    unfold capacity
    linarith
  have hx := strict_range h hc
  have hd := (path_deriv hp hq hs).sub (kinetic_deriv hp hq hx)
  have ht : ContinuousAt (fun t => capacity (P t) (Q t)) a := by
    unfold capacity
    exact (continuousAt_const.sub hp.continuousAt).sub (continuousAt_const.mul hq.continuousAt)
  have hu := ht.eventually (lt_mem_nhds hx)
  have he : (fun z => difference (central (P a) (Q a)) (P z) (Q z)) =ᶠ[𝓝[≥] a]
      fun z => searchReal singletH (central (P a) (Q a)) (P z) (Q z) -
        ks (central (P a) (Q a)) (P z) (Q z) := by
    filter_upwards [hw,hu.filter_mono nhdsWithin_le_nhds] with z hz hz'
    rw [difference, ks_eq hz hz']
  refine (hd.congr_deriv ?_).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he self_mem_Ici
  unfold referenceGap
  ring

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
