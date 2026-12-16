/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Square

/-!
# Local high-frequency information about a hidden field

With a fixed density interaction the Hartree and exchange contributions
to the first diagonal moment are identical at equal occupations.

## Main results

* `local_moment` extracts the field from the free Green function.
* `interaction_difference` compares interacting eigenstates directly.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green
open scoped InnerProductSpace
open QM.ManyBody Filter Topology

def momentAt (G : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (η : ℝ) :=
  let z := Complex.I * η
  z * (z * G z 0 0 - 1)

lemma momentAt_limit {G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {A : Matrix (Fin 4) (Fin 4) ℂ} (h : HasFirstMoment G A) :
    Tendsto (momentAt G) atTop (𝓝 (A 0 0)) := by
  unfold momentAt
  simpa only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_eq,smul_eq_mul]
    using (h.apply_nhds 0).apply_nhds 0

theorem local_moment (a : ℝ) :
    Tendsto (momentAt (greenFree (ringC a))) atTop (𝓝 (11/4+(a : ℂ))) := by
  simpa [ringC,ringH] using momentAt_limit (hasFirstMoment_greenFree (ringC a))

def interacting (U : Fin 4 → Fin 4 → ℝ) (a : ℝ) := QM.ManyBody.ham (ringC a) (densityV U)

theorem interaction_difference {U : Fin 4 → Fin 4 → ℝ} {a b E F : ℝ} {Ψ Φ : Fock 4}
    (hH : (interacting U a).IsHermitian) (hK : (interacting U b).IsHermitian)
    (hΨ : toFockCLM (interacting U a) Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hΦ : toFockCLM (interacting U b) Φ = (F : ℂ) • Φ) (hm : ‖Φ‖ = 1)
    (he : ∀ i, rdm1 Ψ i i = rdm1 Φ i i) :
    Tendsto (fun η => momentAt (greenMat (interacting U a) Ψ) η -
      momentAt (greenMat (interacting U b) Φ) η) atTop (𝓝 ((a : ℂ)-b)) := by
  have ha := momentAt_limit (hasFirstMoment_greenMat hH hΨ hn)
  have hb := momentAt_limit (hasFirstMoment_greenMat hK hΦ hm)
  have hd := ha.sub hb
  simp only [fockMat_densityV_diag, he] at hd
  have hs : ∀ x, ringC x 0 0 = 11/4+(x : ℂ) := by
    intro x
    simp [ringC,ringH]
  rw [hs,hs,show ∀ x y : ℂ,
      11/4 + (a : ℂ) + x - y - (11/4 + b + x - y) = (a : ℂ)-b by intros; ring] at hd
  exact hd

end

end DFT.Lattice.Bridge.Propagator
