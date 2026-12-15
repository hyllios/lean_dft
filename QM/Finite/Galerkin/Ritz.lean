/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Galerkin.Spectral

/-!
# Monotonicity of Ritz values

## Main results

* `ritz_interlacing` bounds each Ritz value for nested trial spaces by its
  smaller-space counterpart and the exact energy at the same index.
-/

namespace QM.Finite.Galerkin

open Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {H : E →ₗ[ℂ] E} {K : F →ₗ[ℂ] F}

/-- In a (k + 1)-dimensional low-energy space there is a nonzero vector whose image
has zero components in the first k eigenstates of the larger problem. -/
theorem level_le_of_form_bound (hH : H.IsSymmetric) (hK : K.IsSymmetric)
    (f : E →ₗ[ℂ] F) (hn : ∀ x, ‖f x‖ = ‖x‖) (C : ℝ)
    (he : ∀ x, energy K (f x) ≤ energy H x + C * ‖x‖ ^ 2)
    (k : ℕ) (hE : k < finrank ℂ E) (hF : k < finrank ℂ F) :
    level hK ⟨k, hF⟩ ≤ level hH ⟨k, hE⟩ + C := by
  classical
  let extend : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    LinearMap.pi fun i => if hi : i.val < k + 1 then LinearMap.proj ⟨i.val, hi⟩ else 0
  let toEuclidean := (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ E) → ℂ)).symm
  let lift := (eigenbasis hH).repr.symm.toLinearEquiv.toLinearMap ∘ₗ
    toEuclidean.toLinearMap ∘ₗ extend
  have coord (c : Fin (k + 1) → ℂ) (i : Fin (finrank ℂ E)) :
      (eigenbasis hH).repr (lift c) i = if hi : i.val < k + 1 then c ⟨i.val, hi⟩ else 0 := by
    simp only [lift, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
    change extend c i = _
    dsimp only [extend, LinearMap.pi_apply]
    split <;> rfl
  let test : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (EuclideanSpace.projₗ (𝕜 := ℂ) ⟨i.val, i.isLt.trans hF⟩) ∘ₗ
      (eigenbasis hK).repr.toLinearEquiv.toLinearMap ∘ₗ f ∘ₗ lift
  have hk : LinearMap.ker test ≠ ⊥ := by
    intro hz
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    simp at this
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let x := lift c
  have hx : x ≠ 0 := by
    intro hz
    apply hc0
    funext j
    have hj := coord c ⟨j.val, by omega⟩
    rw [show lift c = 0 from hz, map_zero] at hj
    simpa [j.isLt] using hj.symm
  have small := energy_le_of_support hH x (level hH ⟨k, hE⟩) fun i hi => by
    apply level_mono hH
    by_contra! h
    change k < i.val at h
    have outside : ¬ i.val < k + 1 := by omega
    exact hi (by simp [x, coord, outside])
  have large := le_energy_of_support hK (f x) (level hK ⟨k, hF⟩) fun i hi => by
    apply level_mono hK
    by_contra! h
    have hz := congrFun (LinearMap.mem_ker.mp hc) (⟨i.val, h⟩ : Fin k)
    exact hi hz
  rw [hn] at large
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [add_mul]
  exact large.trans ((he x).trans (add_le_add_left small _))

private theorem level_le_of_embedding (hH : H.IsSymmetric) (hK : K.IsSymmetric)
    (f : E →ₗ[ℂ] F) (hn : ∀ x, ‖f x‖ = ‖x‖) (he : ∀ x, energy K (f x) = energy H x)
    (k : ℕ) (hE : k < finrank ℂ E) (hF : k < finrank ℂ F) :
    level hK ⟨k, hF⟩ ≤ level hH ⟨k, hE⟩ := by
  simpa only [add_zero] using level_le_of_form_bound hH hK f hn 0
    (by intro x; simp [he]) k hE hF

private theorem level_shift {B : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (hB : B.IsSymmetric)
    (i : Fin (finrank ℂ E)) :
    level hB i ≤ level hH i + ‖(B - H).toContinuousLinearMap‖ := by
  refine level_le_of_form_bound hH hB LinearMap.id (fun _ => rfl) _ ?_ i.val i.isLt i.isLt
  intro x
  let T := (B - H).toContinuousLinearMap
  have he : energy B x - energy H x = (inner ℂ x (T x)).re := by
    change _ = (inner ℂ x (B x - H x)).re
    rw [inner_sub_right, Complex.sub_re]
    rfl
  change energy B x ≤ _
  rw [← sub_le_iff_le_add', he]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)).trans_eq (by ring)

/-- Ordered eigenvalues are 1-Lipschitz in the operator norm. -/
theorem level_lipschitz {B : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (hB : B.IsSymmetric)
    (i : Fin (finrank ℂ E)) :
    |level hB i - level hH i| ≤ ‖(B - H).toContinuousLinearMap‖ := by
  have h₁ := level_shift hH hB i
  have h₂ := level_shift hB hH i
  rw [← neg_sub B H, map_neg, norm_neg] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Decreasing order, allowing an explicit dimension equality. -/
theorem ordered_lipschitz {B : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (hB : B.IsSymmetric)
    {n : ℕ} (hn : finrank ℂ E = n) (i : Fin n) :
    |hB.eigenvalues hn i - hH.eigenvalues hn i| ≤ ‖(B - H).toContinuousLinearMap‖ := by
  subst n
  simpa [level] using level_lipschitz hH hB i.rev

/-- The kth exact energy is a lower bound for the kth Ritz value (zero-based index). -/
theorem level_le_ritz (hH : H.IsSymmetric) (V : Submodule ℂ E) (k : Fin (finrank ℂ V)) :
    level hH ⟨k.val, k.isLt.trans_le V.finrank_le⟩ ≤ ritz hH V k :=
  level_le_of_embedding (compression_symmetric hH V) hH V.subtype (fun _ => rfl)
    (fun x => (energy_compression V x).symm) k.val k.isLt _

/-- Enlarging the trial space can only lower each ordered Ritz value. The exact
Hamiltonian bounds both from below, including in the presence of multiplicities. -/
theorem ritz_interlacing (hH : H.IsSymmetric) {V W : Submodule ℂ E} (hVW : V ≤ W)
    (k : Fin (finrank ℂ V)) :
    let j : Fin (finrank ℂ W) := ⟨k.val, k.isLt.trans_le (Submodule.finrank_mono hVW)⟩
    level hH ⟨k.val, k.isLt.trans_le V.finrank_le⟩ ≤ ritz hH W j ∧
      ritz hH W j ≤ ritz hH V k := by
  let j : Fin (finrank ℂ W) := ⟨k.val, k.isLt.trans_le (Submodule.finrank_mono hVW)⟩
  have he (x : V) : energy (compression H W) (Submodule.inclusion hVW x) =
      energy (compression H V) x := by rw [energy_compression, energy_compression]; rfl
  exact ⟨level_le_ritz hH W j, level_le_of_embedding (compression_symmetric hH V)
    (compression_symmetric hH W) (Submodule.inclusion hVW) (fun _ => rfl) he k.val k.isLt j.isLt⟩

end QM.Finite.Galerkin
