/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.CutoffSolutions
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.CutoffBounds

/-!
# A uniformly controlled sequence of actual ring approximations

The same strictly increasing sequence of eigenvalue thresholds carries the state,
the circulation and the moving coordinate. Their initial conditions and projected
equations hold on one common positive interval.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter Topology ForMathlib UnitAddTorus

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)

structure CutoffFamily (w : Fn 1) (u : ℝ → Inputs) (x₀ : exchangeSector N 1 fermionic)
    (a₀ τ C : ℝ) where
  L : ℕ → ℝ
  increasing : StrictMono L
  cofinal : Tendsto L atTop atTop
  z : (m : ℕ) → ℝ → ↥(b.energyProjection E hf (L m)).range × ℝ × ℝ
  initial : ∀ m, let p : (b.energyProjection E hf (L m)).range :=
      ⟨b.energyProjection E hf (L m) x₀, x₀, rfl⟩
    z m 0 = ((‖p‖⁻¹ : ℝ) • p, a₀, 0)
  flow : ∀ m, IsCutoffFlow b E hf (L m) w u (fun t => (z m t).1) (fun t => (z m t).2.1)
    (fun t => (z m t).2.2) τ
  normalized : ∀ m, ∀ t ∈ Icc 0 τ, ‖(z m t).1‖ = 1
  norms : ∀ m, ∀ t ∈ Icc 0 τ, let p := z m t
    1 + normH12Sq p.1.val.val + p.2.1 ^ 2 ≤ C ∧ normHsSqN 2 p.1.val.val ≤ C
  velocity : ∀ m, ∀ t ∈ Icc 0 τ, let p := z m t
    let i := (u t).translate p.2.2
    ‖spectralLin b E hf (L m) w (i.scalar w p.2.1 p.1.val.val) p.1‖ ≤ C ∧
      |i.rate w p.2.1 p.1.val.val| ≤ C ∧ |-2*p.2.1| ≤ C

variable {w : Fn 1}
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
variable {ψ₀ : State N} {J n n' n'' : ℝ → Field} {T c : ℝ}

set_option maxHeartbeats 900000 in -- Choose curves in the cutoff-dependent spectral spaces.
include he in
/-- Construct a cofinal family from the data, with the Hilbert, mixed, H² and velocity
bounds required for the compactness passage. -/
theorem Data.cutoff_family (hd : Data fermionic ψ₀ J n n' n'' T c) (hw : VeeAssumption w)
    (x₀ : exchangeSector N 1 fermionic) (hx : MemH12 x₀.val) (hx₂ : MemHsN 2 x₀.val)
    (hunit : ‖x₀‖ = 1) (a₀ : ℝ) :
    ∃ Jt : ℝ → Field, ContHs 1 (fun t => mFourierCoeff (Jt t)) T ∧
      HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T ∧
      let u := fun t => Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t)) (mFourierCoeff (Jt t))
      ∃ B ≥ 0, (∀ t ∈ Icc 0 T, (u t).Regular c B) ∧ ∃ τ ∈ Ioc 0 T,
        ∃ C ≥ 0, Nonempty (CutoffFamily b E hf w u x₀ a₀ τ C) := by
  classical
  obtain ⟨Jt, jt, deriv, B, hB, reg, S, hS, M, hM, solutions⟩ :=
    hd.cutoff_solutions b E hf he hw x₀ hx hunit a₀
  refine ⟨Jt, jt, deriv, ?_⟩
  intro u
  refine ⟨B, hB, reg, ?_⟩
  obtain ⟨S', hS', G, hG, graph⟩ := cutoff_graph_bound b E hf he hw hd.c_pos hB
    hd.T_pos x₀ hx hx₂ a₀
  obtain ⟨V, hV, vel⟩ := cutoff_velocity_bound (M := M) (G := G) b E hf he hw hd.c_pos hB
  let τ := min S S'
  have hτ : τ ∈ Ioc 0 T := ⟨lt_min hS.1 hS'.1, (min_le_left _ _).trans hS.2⟩
  have sub : Icc 0 τ ⊆ Icc 0 S := Icc_subset_Icc_right (min_le_left _ _)
  have subT : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have normp := ((spectralCutoff_projection b E hf).2 x₀).norm
  rw [hunit] at normp
  obtain ⟨e, all⟩ := eventually_atTop.1
    (solutions.and (normp.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)))
  let l (m : ℕ) := (m : ℝ) + e
  have elig m := all (l m) (by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) m])
  choose z init eqn bound using fun m => (elig m).1
  have gr m t (ht : t ∈ Icc 0 τ) := graph (l m) (elig m).2 u _ _ _ τ hτ.1.le (min_le_right _ _)
      (fun s hs => reg s (subT hs)) ((eqn m).restrict b E hf (min_le_left _ _))
      (congrArg Prod.fst (init m)) (congrArg (fun p => p.2.1) (init m))
      (fun s hs => (bound m s (sub hs)).1) t ht
  let C := M + G + V
  refine ⟨τ, hτ, C, by dsimp [C]; positivity, ⟨⟨l, fun i j hij => by
    dsimp only [l]; exact add_lt_add_left (Nat.cast_lt.mpr hij) e,
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop, z, init,
    fun m => (eqn m).restrict b E hf (min_le_left _ _), fun m t ht => (bound m t (sub ht)).1,
    ?_, ?_⟩⟩⟩
  · intro m t ht
    exact ⟨((bound m t (sub ht)).2).trans (by dsimp [C]; linarith),
      (gr m t ht).trans (by dsimp [C]; linarith)⟩
  · intro m t ht
    have v := vel (l m) _ _ (z m t).1 ((reg t (subT ht)).translate (z m t).2.2)
      (bound m t (sub ht)).2 (gr m t ht)
    have leC : V ≤ C := by dsimp [C]; linarith
    exact ⟨v.1.trans leC, v.2.1.trans leC, v.2.2.trans leC⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
