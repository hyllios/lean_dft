/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Product

/-!
# Exact onsite domain with particle-number coherence

All allowed local data can be combined without intersite constraints.
This addresses ensemble representability. In the saturating case the
product representative is itself an orthogonal projection.

## Main results

* `domain` and `paired_domain` give the two exact ensemble criteria.
* `saturation` gives a projection at simultaneous saturation.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody DFT.Scope

variable {L : ℕ} {m : Fin L → ℝ} {Φ : Fin L → ℂ}

def productState (m : Fin L → ℝ) (Φ : Fin L → ℂ) := tensor fun i => site (m i) (Φ i)

theorem product_data (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    data (productState m Φ) m Φ := by
  intro i
  obtain ⟨hm,hz⟩ := reduced_entries (productState m Φ) i
  rw [← hm, ← hz, productState, tensor_reduced (fun j => site_trace (m j) (Φ j))]
  simp [site]

theorem domain :
    (∃ ρ ∈ densMats, data ρ m Φ) ↔ ∀ i, Allowed (m i) (Φ i) := by
  constructor
  · rintro ⟨ρ,hρ,hd⟩
    exact necessary hρ hd
  · intro h
    exact ⟨productState m Φ, ⟨tensor_pos (fun i => (local_iff _ _).mpr (h i)),
      tensor_trace (fun i => site_trace _ _)⟩,product_data m Φ⟩

theorem paired_domain :
    (∃ Γ ∈ restricted L, pairData Γ m Φ) ↔ ∀ i, Allowed (m i) (Φ i) := by
  rw [← domain]
  constructor
  · rintro ⟨Γ,hΓ,hd⟩
    obtain ⟨ρ,hρ,rfl⟩ := (bijection L).surjOn hΓ
    exact ⟨ρ,hρ,(data_iff ρ m Φ).mp hd⟩
  · rintro ⟨ρ,hρ,hd⟩
    exact ⟨_,lift_mem hρ,(data_iff ρ m Φ).mpr hd⟩

lemma tensor_mul (R S : Fin L → Local) :
    tensor R * tensor S = tensor (fun i => R i * S i) := by
  ext u v
  let f (i : Fin L) (b : Fin 2) := R i (bits L u i) b * S i b (bits L v i)
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact ((bits L).sum_comp (fun w => ∏ i, f i (w i))).trans (Fintype.prod_sum f).symm

theorem saturation (h : ∀ i, ‖Φ i‖ ^ 2 = m i * (1 - m i)) :
    productState m Φ * productState m Φ = productState m Φ := by
  rw [productState, tensor_mul]
  congr 1
  funext i
  have he := site_sq (m i) (Φ i)
  rw [(site_herm _ _).eq, site_det, h, sub_self, Complex.ofReal_zero,
    zero_smul, add_zero] at he
  exact he.symm

theorem bose_comparison {r : ℝ} {z : ℂ} (h : Allowed r z) (hr : 0 < r) :
    ‖z‖^2 < r := by nlinarith [h.2.2]

end

end DFT.Lattice.Bridge.HardCore
