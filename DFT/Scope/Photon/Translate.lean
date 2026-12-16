/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Domain

/-!
# Translating the two-component Rayleigh quotient

## Main results

* `translated_densities` keeps the charge imbalance and shifts the displacement.
* `translated_energy` gives the energy cost of a common displacement.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

lemma moved_lower (a : ℝ) (u : Orbital) :
    (move a u).lower = displace a u.lower + a • displace a u.amp := by
  rfl

lemma inner_move (a : ℝ) (u v : Ladder) :
    ⟪displace a u,displace a v⟫_ℝ = ⟪u,v⟫_ℝ := by
  have h := norm_add_sq_real (displace a u) (displace a v)
  rw [← map_add,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,norm_add_sq_real] at h
  linarith

lemma moved_amp (a : ℝ) (u : Orbital) : (move a u).amp = displace a u.amp := rfl

lemma translated_mass (a : ℝ) (s : State) : mass (translate a s) = mass s := by
  simp [mass,translate,moved_amp]

lemma translated_imbalance (a : ℝ) (s : State) :
    imbalance (translate a s) = imbalance s := by
  simp [imbalance,translate,moved_amp]

lemma translated_displacement (a : ℝ) (s : State) :
    displacement (translate a s) = displacement s + 2 * a * mass s := by
  simp only [displacement,translate,moved_lower,moved_amp,inner_add_left,real_inner_smul_left,
    inner_move,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map,mass]
  ring

theorem translated_densities (a : ℝ) {s : State} (h : 0 < mass s) :
    densities (translate a s) = ((densities s).1,(densities s).2 + 2*a) := by
  simp only [densities,translated_mass,translated_imbalance,translated_displacement]
  rw [add_div,mul_div_cancel_right₀ _ h.ne']

lemma moved_norm (a b : ℝ) (u : Orbital) :
    ‖(move a u).lower + b • (move a u).amp‖ ^ 2 =
    ‖u.lower + b • u.amp‖ ^ 2 + 2*a*⟪u.lower,u.amp⟫_ℝ +
      (a^2+2*a*b)*‖u.amp‖^2 := by
  rw [moved_lower,moved_amp,add_assoc,← add_smul,shift_sq,shift_sq,
    inner_move,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  ring

lemma translated_internal (t g a : ℝ) (s : State) :
    internal t g (translate a s) = internal t g s + a*displacement s +
      a^2*mass s + 2*a*g*imbalance s := by
  simp only [internal,translate,moved_norm]
  rw [moved_amp,moved_amp,inner_move]
  unfold displacement mass imbalance
  ring

theorem translated_energy (t g v j a : ℝ) {s : State} (h : 0 < mass s) :
    rayleigh t g v j (translate a s) = rayleigh t g v j s +
      a*((densities s).2 + 2*g*(densities s).1 + 2*j) + a^2 := by
  simp only [rayleigh,energy,translated_mass,translated_imbalance,translated_displacement,
    translated_internal,densities]
  field_simp
  ring

end
end DFT.Scope.Photon
