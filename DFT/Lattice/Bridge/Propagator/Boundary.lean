/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Signs

/-!
# Boundary values from the upper half-plane

The Green function is evaluated by approaching the real axis
from strictly positive imaginary part. This distinction matters
for the resolvent at spectral points. At a self-energy pole
compute the limit after multiplication by the displacement.

## Main results

* `boundary` connects the real sign calculation to the Fock Green matrix.
* `residues` gives the two limits at the self-energy poles.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace
open Filter Topology
attribute [local irreducible] dimerH

def above (μ η : ℝ) : ℂ := μ + η*Complex.I

def value (t U w : ℝ) :=
  (channel t U t w : ℂ) • projB rD + (channel t U (-t) w : ℂ) • projA rD

variable {t U w : ℝ}

lemma bond_cont (ht : 0 < t) (hw : Inside t U w) :
    ContinuousAt (bond t U) ((U/2+w : ℝ) : ℂ) := by
  obtain ⟨hl,hr⟩ := sides hw (abs_of_pos ht)
  have ha : ((U/2+w : ℝ) : ℂ) - ↑((U-cD t U)/2+t) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show U/2+w ≠ (U-cD t U)/2+t by linarith))
  have hb : ((U/2+w : ℝ) : ℂ) - ↑((U+cD t U)/2+t) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show U/2+w ≠ (U+cD t U)/2+t by linarith))
  unfold bond gB
  fun_prop (disch := assumption)

lemma anti_cont (ht : 0 < t) (hw : Inside t U w) :
    ContinuousAt (anti t U) ((U/2+w : ℝ) : ℂ) := by
  obtain ⟨hl,hr⟩ := sides hw (show |-t| = t by simp [abs_of_pos ht])
  have ha : ((U/2+w : ℝ) : ℂ) - ↑((U-cD t U)/2-t) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show U/2+w ≠ (U-cD t U)/2-t by linarith))
  have hb : ((U/2+w : ℝ) : ℂ) - ↑((U+cD t U)/2-t) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show U/2+w ≠ (U+cD t U)/2-t by linarith))
  unfold anti gA
  fun_prop (disch := assumption)

lemma approach (μ : ℝ) : Tendsto (above μ) (𝓝[>] 0) (𝓝 (μ : ℂ)) := by
  have he : Continuous (above μ) := by unfold above; fun_prop
  simpa [above] using he.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem boundary (ht : 0 < t) (hw : Inside t U w) :
    Tendsto (fun η => greenMat (dimerH t U) (psi0 (aD t U) (bD t U)) (above (U/2+w) η))
      (𝓝[>] 0) (𝓝 (value t U w)) := by
  have hb := (bond_cont ht hw).tendsto.comp (approach _)
  have ha := (anti_cont ht hw).tendsto.comp (approach _)
  rw [bonding ht hw] at hb
  rw [antibonding ht hw] at ha
  have he := (hb.smul_const (projB rD)).add (ha.smul_const (projA rD))
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with η (hp : 0 < η)
  exact (greenMat_hubbardDimer ht.ne' (by simp [above,hp])).symm

lemma residue (U μ : ℝ) :
    Tendsto (fun η => (above μ η - μ) *
      ((U : ℂ)/2 + ((U : ℂ)^2/4)/(above μ η-μ))) (𝓝[>] 0) (𝓝 ((U : ℂ)^2/4)) := by
  have he := (((approach μ).sub_const (μ : ℂ)).mul_const ((U : ℂ)/2)).add_const ((U : ℂ)^2/4)
  rw [sub_self,zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with η (hp : 0 < η)
  have hn : above μ η - μ ≠ 0 := by simp [above,hp.ne']
  rw [mul_add,mul_div_cancel₀ _ hn]

theorem residues (t U : ℝ) :
    (let μ := U/2+3*t
     Tendsto (fun η => (above μ η - μ)*sigB t U (above μ η))
       (𝓝[>] 0) (𝓝 ((U : ℂ)^2/4))) ∧
    (let μ := U/2-3*t
     Tendsto (fun η => (above μ η - μ)*sigA t U (above μ η))
       (𝓝[>] 0) (𝓝 ((U : ℂ)^2/4))) :=
  ⟨residue U _,residue U _⟩

end

end DFT.Lattice.Bridge.Propagator
