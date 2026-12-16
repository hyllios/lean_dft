/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Translate

/-!
# Removing the linear oscillator source

Displace both electronic components together. The shift in electronic bias
has opposite signs on the two sites. The remaining energy offset is scalar.

## Main results

* `eliminate` reduces the energy to the source-free dimer.
* `balance_bound` controls the photon residual by the variational error.
* `inverse` reduces joint ground-state fitting to electronic inversion.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

variable {t g v j z q : ℝ} {s : State}

lemma remove (t g v j : ℝ) (h : 0 < mass s) :
    rayleigh t g (v-2*g*j) 0 (translate j s) = rayleigh t g v j s + j^2 := by
  rw [translated_energy _ _ _ _ _ h,affine t g (v-2*g*j),affine t g v]
  ring

lemma restore (t g v j : ℝ) (h : 0 < mass s) :
    rayleigh t g v j (translate (-j) s) = rayleigh t g (v-2*g*j) 0 s - j^2 := by
  rw [translated_energy _ _ _ _ _ h,affine t g v,affine t g (v-2*g*j)]
  ring

theorem eliminate (t g v j : ℝ) :
    groundEnergy t g v j = groundEnergy t g (v-2*g*j) 0 - j^2 := by
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    apply le_groundEnergy
    intro u hu
    have hh := groundEnergy_le t g v j (s := translate (-j) u) (by rwa [translated_mass])
    rw [restore _ _ _ _ hu] at hh
    linarith
  apply le_groundEnergy
  intro u hu
  have hh := groundEnergy_le t g (v-2*g*j) 0 (s := translate j u) (by rwa [translated_mass])
  rw [remove _ _ _ _ hu] at hh
  linarith

def residual (g j : ℝ) (s : State) := (densities s).2 + 2*g*(densities s).1 + 2*j

theorem balance_bound (t g v j : ℝ) (h : 0 < mass s) :
    residual g j s ^ 2 ≤ 4 * (rayleigh t g v j s - groundEnergy t g v j) := by
  have hh := groundEnergy_le t g v j (s := translate (-residual g j s/2) s)
    (by rwa [translated_mass])
  rw [translated_energy _ _ _ _ _ h] at hh
  unfold residual at *
  linarith

def Minimizes (t g v j : ℝ) (s : State) :=
  0 < mass s ∧ rayleigh t g v j s = groundEnergy t g v j

lemma balance (h : Minimizes t g v j s) :
    (densities s).2 = -2*g*(densities s).1 - 2*j := by
  have hh := balance_bound t g v j h.1
  rw [h.2,sub_self,mul_zero] at hh
  have he := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  unfold residual at he
  linarith

theorem inverse (t g v j z q : ℝ) :
    (∃ s, Minimizes t g v j s ∧ densities s = (z,q)) ↔
    j = -q/2 - g*z ∧ (∃ u, Minimizes t g (v-2*g*j) 0 u ∧ (densities u).1 = z) := by
  constructor
  · rintro ⟨s,h,hd⟩
    have hb := balance h
    rw [hd] at hb
    dsimp at hb
    refine ⟨by linarith,translate j s,⟨by rw [translated_mass]; exact h.1,?_⟩,?_⟩
    · rw [remove _ _ _ _ h.1,h.2,eliminate t g v j,sub_add_cancel]
    rw [translated_densities _ h.1,hd]
  rintro ⟨hj,u,h,he⟩
  have hm : Minimizes t g v j (translate (-j) u) := by
    refine ⟨by rw [translated_mass]; exact h.1,?_⟩
    rw [restore _ _ _ _ h.1,h.2,eliminate t g v j]
  refine ⟨_,hm,?_⟩
  rw [translated_densities _ h.1,balance h,he]
  congr 1
  linarith

end
end DFT.Scope.Photon
