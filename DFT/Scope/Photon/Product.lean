/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Source
import QM.Finite.GroundState

/-!
# Common coherent photon states as trials

Using the same oscillator on both sites retains the entire electronic
hopping. Its displacement is free, even at a fully localized charge.

## Main results

* `all_pairs` realizes every kinematically allowed density pair.
* `below_edges` excludes complete localization at finite bias.
* `coherent_bound` bounds the energy cost of the oscillator at fixed charge.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

def vac (a : ℝ) : Orbital where
  amp := a • basisVec 0
  lower := 0
  lower_apply n := by simp [basisVec,lp.coeFn_smul,lp.single_apply]

def trial (x y a : ℝ) : State := translate a (vac x,vac y)

lemma vac_norm (x : ℝ) : ‖(vac x).amp‖ ^ 2 = x^2 := by
  simp [vac,basisVec,norm_smul,lp.norm_single]

lemma trial_data (x y a : ℝ) :
    mass (trial x y a) = x^2+y^2 ∧ imbalance (trial x y a) = x^2-y^2 ∧
    displacement (trial x y a) = 2*a*(x^2+y^2) := by
  rw [trial,translated_mass,translated_imbalance,translated_displacement]
  simp only [mass,imbalance,vac_norm]
  simp [displacement,vac]

lemma trial_energy (t g w x y a : ℝ) :
    energy t g w 0 (trial x y a) =
      -2*t*x*y + (a+g)^2*x^2 + (a-g)^2*y^2 + w*(x^2-y^2) := by
  rw [energy,trial,translated_internal,translated_imbalance]
  simp only [internal,shift_sq,mass,imbalance,vac_norm,displacement]
  simp [vac,real_inner_smul_left,real_inner_smul_right,
    basisVec,lp.norm_single]
  ring

lemma roots {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (√((1+z)/2))^2 = (1+z)/2 ∧ (√((1-z)/2))^2 = (1-z)/2 ∧
    2 * √((1+z)/2) * √((1-z)/2) = √(1-z^2) := by
  have hp : 0 ≤ (1+z)/2 := by linarith [hz.1]
  have hq : 0 ≤ (1-z)/2 := by linarith [hz.2]
  refine ⟨Real.sq_sqrt hp,Real.sq_sqrt hq,?_⟩
  rw [← Real.sqrt_sq (show 0 ≤ 2 * √((1+z)/2) * √((1-z)/2) by positivity),
    mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
  ring_nf

theorem all_pairs {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (q : ℝ) :
    Representable (fun _ => True) (z,q) := by
  obtain ⟨hx,hy,_⟩ := roots hz
  obtain ⟨hm,hb,hd⟩ := trial_data (√((1+z)/2)) (√((1-z)/2)) (q/2)
  rw [hx,hy] at hm hb hd
  refine ⟨_,by rw [hm]; linarith,trivial,?_⟩
  rw [densities,hm,hb,hd,show (1+z)/2+(1-z)/2 = 1 by ring]
  congr 1 <;> ring

lemma trial_bound (t g w x y a : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    groundEnergy t g w 0 * (x^2+y^2) ≤
      -2*t*x*y + (a+g)^2*x^2 + (a-g)^2*y^2 + w*(x^2-y^2) := by
  have he := (trial_data x y a).1
  have hh := groundEnergy_le t g w 0 (s := trial x y a) (by rwa [he])
  rw [rayleigh,trial_energy,he] at hh
  exact (le_div_iff₀ h).mp hh

theorem below_edges {t : ℝ} (ht : 0 < t) (g w : ℝ) :
    groundEnergy t g w 0 < w ∧ groundEnergy t g w 0 < -w := by
  constructor
  · by_contra! h
    have hh : -2*t = 0 := by
      apply QM.Finite.lin_coeff_zero (b := 4*g^2-2*w)
      intro a
      have hp : 0 < (1:ℝ)^2+a^2 := by positivity
      linarith [trial_bound t g w 1 a (-g) hp,mul_le_mul_of_nonneg_right h hp.le]
    linarith
  by_contra! h
  have hh : -2*t = 0 := by
    apply QM.Finite.lin_coeff_zero (b := 4*g^2+2*w)
    intro a
    have hp : 0 < a^2+(1:ℝ)^2 := by positivity
    linarith [trial_bound t g w a 1 g hp,mul_le_mul_of_nonneg_right h hp.le]
  linarith

theorem coherent_bound (t g w : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    groundEnergy t g w 0 ≤ w*z - t*√(1-z^2) + g^2*(1-z^2) := by
  obtain ⟨hx,hy,hr⟩ := roots hz
  have he := trial_bound t g w (√((1+z)/2)) (√((1-z)/2)) (-g*z)
    (by rw [hx,hy]; linarith)
  rw [hx,hy] at he
  rw [← hr]
  linarith

end
end DFT.Scope.Photon
