/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Winding

/-!
# Overlaps on the momentum–time torus

The gauges at the poles are fixed independently of the adjacent leg.
This keeps the transition phase in the two time links beside the south pole.

## Main results

* `links_ne` excludes zero determinants on the whole mesh.
* `faces` gives the four oriented plaquettes for each momentum.
-/

namespace QM.Finite.Pump

noncomputable section
open Real Matrix ComplexConjugate
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L]

def mesh (b c : Bool) (p : ZMod L × Fin 4) : Matrix (Fin 2) Unit ℂ :=
  ![band false 0 p.1, band b (π / 2) p.1, band false π p.1, band c (π / 2) p.1] p.2

def mid (L : ℕ) [NeZero L] (b : Bool) := chord L b (π / 2)

def root : ℂ := ↑(cos (π / 4))

theorem root_ne : root ≠ 0 := by
  simp only [root, Complex.ofReal_ne_zero, cos_pi_div_four]
  positivity

theorem klinks (b c : Bool) (k : ZMod L) (i : Fin 4) :
    overlapLink (mesh b c) (1,0) (k,i) = ![1, mid L b, 1, mid L c] i := by
  have eq (d : Bool) (t : ℝ) :
      ((band d t k)ᴴ * band d t (k + 1)) () () = chord L d t := by
    simpa [overlapLink] using band_link d t k
  fin_cases i <;> simp [overlapLink, mesh, eq, mid]

theorem tlinks (b c : Bool) (k : ZMod L) (i : Fin 4) :
    overlapLink (mesh b c) (0,1) (k,i) =
      ![root, conj (phase b k) * root, phase c k * root, root] i := by
  have e : π / 2 / 2 = π / 4 := by ring
  have es : sin (π / 4) = cos (π / 4) := by rw [sin_pi_div_four, cos_pi_div_four]
  have dot (s t : ℝ) (d f : Bool) :
      ((band d s k)ᴴ * band f t k) () () =
        (cos (s / 2) : ℂ) * cos (t / 2) +
        conj (phase d k) * phase f k * (sin (s / 2) : ℂ) * sin (t / 2) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, band,
      -Complex.ofReal_sin, -Complex.ofReal_cos]
    ring
  have hp : phase false k = 1 := rfl
  have e1 : (1 : Fin 4) + 1 = 2 := by decide
  have e2 : (2 : Fin 4) + 1 = 3 := by decide
  have e3 : (3 : Fin 4) + 1 = 0 := by decide
  fin_cases i <;> simp [overlapLink, mesh, dot, hp, e, es, root, e1, e2, e3,
    -Complex.ofReal_sin, -Complex.ofReal_cos, -cos_pi_div_four, -sin_pi_div_four]

theorem mid_ne (hL : 3 ≤ L) (b : Bool) : mid L b ≠ 0 :=
  Complex.slitPlane_ne_zero (chord_slit hL b _)

theorem phase_ne (b : Bool) (k : ZMod L) : phase b k ≠ 0 := by
  intro h; simpa [h] using phase_norm b k

theorem links_ne (hL : 3 ≤ L) (b c : Bool) (p : ZMod L × Fin 4) :
    overlapLink (mesh b c) (1,0) p ≠ 0 ∧ overlapLink (mesh b c) (0,1) p ≠ 0 := by
  obtain ⟨k,i⟩ := p
  rw [klinks, tlinks]
  fin_cases i <;> simp [root_ne, phase_ne, mid_ne hL]

theorem faces (b c : Bool) (k : ZMod L) (i : Fin 4) :
    chernPlaquette (mesh b c) (1,0) (0,1) (k,i) =
      ![(mid L b)⁻¹, mid L b * conj (phase b (1 : ZMod L)),
        phase c (1 : ZMod L) / mid L c, mid L c] i := by
  have e1 : (1 : Fin 4) + 1 = 2 := by decide
  have e2 : (2 : Fin 4) + 1 = 3 := by decide
  have e3 : (3 : Fin 4) + 1 = 0 := by decide
  have hr := root_ne
  have hb : conj (phase b k) ≠ 0 := by simp [phase_ne]
  have hc := phase_ne c k
  fin_cases i <;>
    simp [chernPlaquette, klinks, tlinks, phase_add, e1, e2, e3, map_mul] <;> field_simp

end

end QM.Finite.Pump
