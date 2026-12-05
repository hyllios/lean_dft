/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import DFT.Lattice.KohnSham.Representability

/-!
# The lattice adiabatic connection

## Main results

* `correlation_energy_signs`: at a common density, the kinetic correlation energy is
  nonnegative and the interaction and total correlation energies satisfy `Uc ≤ Ec ≤ 0`.
* `lieb_concaveOn_coupling`: at fixed ensemble-representable density, the lattice Lieb
  functional for the internal Hamiltonian `T + t • W` is concave in the coupling on `[0, 1]`.
* `deriv_lieb_coupling_eq_trv`: at an interior differentiability point, every minimizing
  ensemble has interaction energy equal to the coupling derivative.
* `exists_lipschitzWith_lieb_coupling`: the fixed-density energy is Lipschitz in the coupling.
* `integral_deriv_lieb_coupling`, `integral_trv_lieb_coupling`: integrating the derivative or the
  interaction energy of any minimizing family gives the difference of the endpoint energies.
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

/-- Sign constraints for the kinetic, interaction, and total correlation energies.
Both ensembles minimize at the same density, each for its own Hamiltonian.
The inequalities hold for every choice of minimizers. -/
theorem correlation_energy_signs {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} {Γs Γ : Matrix C C ℝ}
    (hΓs : Γs ∈ Scope.densMats) (hΓ : Γ ∈ Scope.densMats)
    (hds : ensDens n Γs = ρ) (hd : ensDens n Γ = ρ)
    (hmin_s : lieb T n ρ = Scope.trv T Γs)
    (hmin : lieb (T + W) n ρ = Scope.trv (T + W) Γ) :
    let Tc := Scope.trv T Γ - Scope.trv T Γs
    let Uc := Scope.trv W Γ - Scope.trv W Γs
    let Ec := Tc + Uc
    0 ≤ Tc ∧ Uc ≤ Ec ∧ Ec ≤ 0 := by
  have hkin := lieb_le_ensemble_energy hT n hΓ
  rw [hd, hmin_s] at hkin
  have htotal := lieb_le_ensemble_energy (hT.add hW) n hΓs
  rw [hds, hmin, Scope.trv_add, Scope.trv_add] at htotal
  dsimp only
  exact ⟨sub_nonneg.mpr hkin, le_add_of_nonneg_left (sub_nonneg.mpr hkin), by linarith⟩

private lemma exists_minimizing_ensemble {H : Matrix C C ℝ} (hH : H.IsSymm) (n : V → C → ℝ)
    {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) :
    ∃ Γ ∈ Scope.densMats, ensDens n Γ = ρ ∧ lieb H n ρ = Scope.trv H Γ := by
  let S := latticeScope H hH n
  have hmem : ρ ∈ S.Be := (latticeScope_Be hH n).symm ▸ hρ
  obtain ⟨Γ, hΓ, hd, he⟩ := S.Fe_attained hmem
  refine ⟨Γ, hΓ, (latticeScope_dens hH Γ).symm.trans hd, ?_⟩
  rw [lieb_eq_Fe hH n hρ]
  change (S.Fe ρ).toReal = _
  rw [he, EReal.toReal_coe]
  rfl

/-- At fixed representable density, the constrained-search energy is concave in the
interaction strength along the lattice adiabatic connection. -/
theorem lieb_concaveOn_coupling {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => lieb (T + t • W) n ρ) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  obtain ⟨Γ, hΓ, hd, hmin⟩ := exists_minimizing_ensemble (hT.add (hW.smul z)) n hρ
  have bound (t : ℝ) : lieb (T + t • W) n ρ ≤ Scope.trv T Γ + t * Scope.trv W Γ := by
    simpa only [hd, Scope.trv_add, Scope.trv_smul] using
      lieb_le_ensemble_energy (hT.add (hW.smul t)) n hΓ
  change a * lieb (T + x • W) n ρ + b * lieb (T + y • W) n ρ ≤ lieb (T + z • W) n ρ
  rw [hmin, Scope.trv_add, Scope.trv_smul]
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

open MeasureTheory
open scoped NNReal

/-- The fixed-density energy is Lipschitz in the coupling. A uniform bound on the absolute
interaction energy of density matrices is a Lipschitz constant. -/
theorem exists_lipschitzWith_lieb_coupling {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) :
    ∃ K : ℝ≥0, LipschitzWith K (fun t : ℝ => lieb (T + t • W) n ρ) := by
  obtain ⟨K, hK⟩ := Scope.isCompact_densMats.exists_bound_of_continuousOn
    (Scope.continuous_trv W).continuousOn
  refine ⟨K.toNNReal, LipschitzWith.of_le_add_mul' K fun x y => ?_⟩
  obtain ⟨Γ, hΓ, hd, hmin⟩ := exists_minimizing_ensemble (hT.add (hW.smul y)) n hρ
  have htrial := lieb_le_ensemble_energy (hT.add (hW.smul x)) n hΓ
  rw [hd, Scope.trv_add, Scope.trv_smul] at htrial
  rw [hmin, Scope.trv_add, Scope.trv_smul, Real.dist_eq]
  have hbound : |Scope.trv W Γ| ≤ K := hK Γ hΓ
  have hstep : (x - y) * Scope.trv W Γ ≤ K * |x - y| := calc
    _ ≤ |(x - y) * Scope.trv W Γ| := le_abs_self _
    _ = |Scope.trv W Γ| * |x - y| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  linarith only [htrial, hstep]

/-- Integrating the coupling derivative gives the change in the fixed-density functional
from the noninteracting to the fully interacting lattice. -/
theorem integral_deriv_lieb_coupling {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) :
    (∫ t in (0 : ℝ)..1, deriv (fun s => lieb (T + s • W) n ρ) t) =
      lieb (T + W) n ρ - lieb T n ρ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_lieb_coupling hT hW n hρ
  simpa using (hK.lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval
    |>.integral_deriv_eq_sub

/-- The interaction energy of a minimizing family agrees almost everywhere with the
coupling derivative, independently of how the minimizers are selected. -/
theorem trv_ae_eq_deriv_lieb_coupling {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) (Γ : ℝ → Matrix C C ℝ)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Γ t ∈ Scope.densMats ∧ ensDens n (Γ t) = ρ ∧
      lieb (T + t • W) n ρ = Scope.trv (T + t • W) (Γ t)) :
    (fun t => Scope.trv W (Γ t)) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)]
      deriv (fun s => lieb (T + s • W) n ρ) := by
  apply (ae_restrict_iff' measurableSet_uIoc).2
  obtain ⟨K, hK⟩ := exists_lipschitzWith_lieb_coupling hT hW n hρ
  filter_upwards [hK.ae_differentiableAt_real, volume.ae_ne (1 : ℝ)] with t hdiff hne ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hi : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  obtain ⟨hΓ, hd, he⟩ := hmin t hi
  exact (deriv_lieb_coupling_eq_trv hT hW n hi hdiff.differentiableWithinAt hΓ hd he).symm

/-- Any choice of minimizing ensembles on the open coupling interval gives the same
integrated interaction energy. -/
theorem integral_trv_lieb_coupling {T W : Matrix C C ℝ} (hT : T.IsSymm) (hW : W.IsSymm)
    (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n) (Γ : ℝ → Matrix C C ℝ)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Γ t ∈ Scope.densMats ∧ ensDens n (Γ t) = ρ ∧
      lieb (T + t • W) n ρ = Scope.trv (T + t • W) (Γ t)) :
    (∫ t in (0 : ℝ)..1, Scope.trv W (Γ t)) = lieb (T + W) n ρ - lieb T n ρ :=
  (intervalIntegral.integral_congr_ae_restrict
    (trv_ae_eq_deriv_lieb_coupling hT hW n hρ Γ hmin)).trans
    (integral_deriv_lieb_coupling hT hW n hρ)

end DFT.Lattice.KohnSham
