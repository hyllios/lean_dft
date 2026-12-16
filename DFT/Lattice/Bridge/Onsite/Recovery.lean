/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.RealBlocks

/-!
# An onsite vacuum for the paired two-site ground-state data

Both local defects are one over 225. Set the normal and anomalous
intersite entries in the ratio five to minus three. This realizes
the two local densities and pair amplitudes simultaneously.

## Main results

* `completion` computes a specific projector for the interacting data.
* `recovery` obtains the vacuum and distinguishes it from a full fit.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Real Matrix QM.ManyBody PairedSites

def bridge := 1 / (15 * √34)

lemma bridge_sq : bridge^2 = 1/(225*34) := by
  rw [bridge, div_pow, mul_pow, sq_sqrt (by norm_num)]
  norm_num

def γFit := normal (2/3) (5/6) (5*bridge)
def αFit := anomalous (7/15) (11/30) (-3*bridge)

theorem completion : Projector γFit αFit ∧
    LocalData γFit αFit (2/3) (5/6) (7/15) (11/30) := by
  constructor
  · apply real_projection
    constructor <;> nlinarith [bridge_sq]
  · constructor <;> norm_num [γFit, αFit, normal, anomalous]

theorem recovery :
    ∃ (Ψ : Fock 4) (U : Doubled), IsBogoliubovVacuum Ψ U ∧
      siteA Ψ = siteA ground ∧ siteB Ψ = siteB ground ∧
      pairingMatrix (fockDensity Ψ) 1 0 = pairingMatrix (fockDensity ground) 1 0 ∧
      pairingMatrix (fockDensity Ψ) 3 2 = pairingMatrix (fockDensity ground) 3 2 ∧
      pairingMatrix (fockDensity Ψ) ≠ pairingMatrix (fockDensity ground) := by
  obtain ⟨Ψ,U,hv,hγ,hα⟩ := completion.1.realize
  have ha : siteA Ψ = siteA ground := by
    rw [site_densities.1,siteA,hγ,completion.2.a₀,completion.2.a₁]
    norm_num
  have hb : siteB Ψ = siteB ground := by
    rw [site_densities.2,siteB,hγ,completion.2.b₀,completion.2.b₁]
    norm_num
  refine ⟨Ψ,U,hv,ha,hb,?_,?_,fun he => no_vacuum Ψ U ha hb he hv⟩
  · rw [hα, completion.2.siteA, anomalous_density]; rfl
  · rw [hα, completion.2.siteB, anomalous_density]; rfl

end

end DFT.Lattice.Bridge.Onsite
