/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import DFT.Lattice.KohnSham.Representability

/-!
# The lattice adiabatic connection

## Main results

* `lieb_concaveOn_coupling`: at fixed ensemble-representable density, the lattice Lieb
  functional for the internal Hamiltonian `T + t • W` is concave in the coupling on `[0, 1]`.
* `deriv_lieb_coupling_eq_trv`: at an interior differentiability point, every minimizing
  ensemble has interaction energy equal to the coupling derivative.
-/

namespace DFT.Lattice.KohnSham

open Matrix

variable {C V : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype V]

private lemma lieb_le_ensemble_energy {H : Matrix C C ℝ} (hH : H.IsSymm) (n : V → C → ℝ)
    {Γ : Matrix C C ℝ} (hΓ : Γ ∈ Scope.densMats) :
    lieb H n (ensDens n Γ) ≤ Scope.trv H Γ := by
  let S := latticeScope H hH n
  have hd : S.dens Γ = ensDens n Γ := latticeScope_dens hH Γ
  have hρ : S.dens Γ ∈ DensDomain n := (latticeScope_Be hH n) ▸
    (show S.dens Γ ∈ S.Be from ⟨Γ, hΓ, rfl⟩)
  rw [← hd, lieb_eq_Fe hH n hρ]
  exact S.Fe_toReal_le hΓ

/-- At fixed representable density, the constrained-search energy is concave in the
interaction strength along the lattice adiabatic connection. -/
theorem lieb_concaveOn_coupling {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => lieb (T + t • W) n ρ) := by
  let S (t : ℝ) := latticeScope (T + t • W) (hT.add (hW.smul t)) n
  have energy (t : ℝ) : lieb (T + t • W) n ρ = ((S t).Fe ρ).toReal :=
    lieb_eq_Fe (hT.add (hW.smul t)) n hρ
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hz : ρ ∈ (S z).Be := (latticeScope_Be _ n).symm ▸ hρ
  obtain ⟨Γ, hΓ, hdens, hmin⟩ := (S z).Fe_attained hz
  have hd : ensDens n Γ = ρ := (latticeScope_dens _ Γ).symm.trans hdens
  have bound (t : ℝ) : lieb (T + t • W) n ρ ≤ Scope.trv T Γ + t * Scope.trv W Γ := by
    simpa only [hd, Scope.trv_add, Scope.trv_smul] using
      lieb_le_ensemble_energy (hT.add (hW.smul t)) n hΓ
  change a * lieb (T + x • W) n ρ + b * lieb (T + y • W) n ρ ≤ lieb (T + z • W) n ρ
  rw [energy z, hmin, EReal.toReal_coe]
  change _ ≤ Scope.trv (T + z • W) Γ
  rw [Scope.trv_add, Scope.trv_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (bound x) ha)
    (mul_le_mul_of_nonneg_left (bound y) hb)).trans_eq ?_
  dsimp [z]
  linear_combination (Scope.trv T Γ) * hab

/-- At an interior differentiability point, the coupling derivative equals the interaction
energy of every ensemble attaining the constrained search at the prescribed density. -/
theorem deriv_lieb_coupling_eq_trv {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableWithinAt ℝ (fun s => lieb (T + s • W) n ρ) (Set.Icc 0 1) t)
    {Γ : Matrix C C ℝ} (hΓ : Γ ∈ Scope.densMats) (hdens : ensDens n Γ = ρ)
    (hmin : lieb (T + t • W) n ρ = Scope.trv (T + t • W) Γ) :
    deriv (fun s => lieb (T + s • W) n ρ) t = Scope.trv W Γ := by
  let F (s : ℝ) := lieb (T + s • W) n ρ
  let A (s : ℝ) := Scope.trv T Γ + s * Scope.trv W Γ
  have contact : F t = A t := by simpa [F, A, Scope.trv_add, Scope.trv_smul] using hmin
  have hmax : IsLocalMax (fun s => F s - A s) t := by
    apply Filter.Eventually.of_forall
    intro s
    change F s - A s ≤ F t - A t
    rw [contact, sub_self, sub_nonpos]
    simpa only [F, A, hdens, Scope.trv_add, Scope.trv_smul] using
      lieb_le_ensemble_energy (hT.add (hW.smul s)) n hΓ
  have hF : HasDerivAt F (deriv F t) t :=
    (hdiff.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hA : HasDerivAt A (Scope.trv W Γ) t := by
    simpa [A] using ((hasDerivAt_id t).mul_const (Scope.trv W Γ)).const_add (Scope.trv T Γ)
  exact sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (hF.sub hA))

end DFT.Lattice.KohnSham
