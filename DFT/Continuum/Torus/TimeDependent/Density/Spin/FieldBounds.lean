/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Potential
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Sobolev

/-!
# Uniform bounds for the spin-summed density, current and elliptic field

## Main results

* `spin_density_current_bounds` bounds the genuine spin-summed sources in H³ and H¹.
* `spin_field_bounded` bounds a shared mean-zero potential using only the density
  trajectory and the bounded states. Statements pending approval.
-/

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus

open Set
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Uniform time bounds respect subtraction in the paper's squared Fourier norm. -/
theorem _root_.DFT.Continuum.Torus.TDDFT.BddHs.sub {s : ℕ} {T : ℝ} {f g : ℝ → Fn D} (hf : BddHs s f T) (hg : BddHs s g T) :
    BddHs s (fun t => f t - g t) T := by
  obtain ⟨A, ha⟩ := hf
  obtain ⟨B, hb⟩ := hg
  refine ⟨2*A+2*B, fun t ht => ⟨(ha t ht).1.sub (hb t ht).1, ?_⟩⟩
  linarith [du_normHsSq_sub_le (ha t ht).1 (hb t ht).1, (ha t ht).2, (hb t ht).2]

private theorem bounded_neg {s : ℕ} {T : ℝ} {f : ℝ → Fn D} (hf : BddHs s f T) :
    BddHs s (fun t => -f t) T := by
  obtain ⟨A, ha⟩ := hf
  exact ⟨A, fun t ht => ⟨(ha t ht).1.neg, (du_normHsSq_neg _).le.trans (ha t ht).2⟩⟩

private theorem bounded_add {s : ℕ} {T : ℝ} {f g : ℝ → Fn D} (hf : BddHs s f T)
    (hg : BddHs s g T) : BddHs s (fun t => f t + g t) T := by
  simpa only [sub_neg_eq_add] using hf.sub (bounded_neg hg)

/-- A finite spin sum preserves uniform Sobolev bounds. -/
theorem _root_.DFT.Continuum.Torus.TDDFT.BddHs.finite_sum {ι : Type*} [Fintype ι] {s : ℕ} {T : ℝ} (f : ι → ℝ → Fn D)
    (hf : ∀ i, BddHs s (f i) T) : BddHs s (fun t => ∑ i, f i t) T := by
  classical
  suffices hs : ∀ S : Finset ι, BddHs s (fun t => ∑ i ∈ S, f i t) T from hs _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => by simp [MemHs, normHsSq]⟩
  | insert i S hi ih => simpa only [Finset.sum_insert hi] using bounded_add (hf i) ih

/-- Monotonicity in the spatial Sobolev order for bounded time curves. -/
theorem _root_.DFT.Continuum.Torus.TDDFT.BddHs.lower {s k : ℕ} {T : ℝ} {f : ℝ → Fn D} (hf : BddHs s f T) (hk : k ≤ s) :
    BddHs k f T := by
  obtain ⟨B, hb⟩ := hf
  exact ⟨2*B, fun t ht => ⟨memHs_mono hk (hb t ht).1,
    (du_normHsSq_le_of_le hk (hb t ht).1).trans (by linarith [(hb t ht).2])⟩⟩

private theorem bounded_quadratic {s : ℕ} {T C : ℝ} (hC : 0 ≤ C) (F : Wf N D → Fn D)
    (hF : ∀ u, MemH12 u → MemHs s (F u) ∧ normHsSq s (F u) ≤ C * normH12Sq u ^ 2)
    (u : ℝ → Wf N D) (hu : ∃ B, ∀ t ∈ Icc 0 T, MemH12 (u t) ∧ normH12Sq (u t) ≤ B) :
    BddHs s (fun t => F (u t)) T := by
  obtain ⟨B, hb⟩ := hu
  refine ⟨C*B^2, fun t ht => ⟨(hF _ (hb t ht).1).1, (hF _ (hb t ht).1).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (du_normH12Sq_nonneg _) (hb t ht).2 2) hC

/-- The actual spin density and negative current divergence have uniform H³ and H¹
bounds whenever each component belongs to the uniform H¹₂ class. -/
theorem spin_density_current_bounds (hD : D ≤ 3) {T : ℝ} (x : ℝ → (Fin N → σ) → Wf N D)
    (hx : ∀ ξ, ∃ B, ∀ t ∈ Icc 0 T, MemH12 (x t ξ) ∧ normH12Sq (x t ξ) ≤ B) :
    BddHs 3 (fun t => spinSummedDensity (x t)) T ∧
      BddHs 1 (fun t => ∑ ξ, -divCurrent (x t ξ)) T := by
  obtain ⟨_, hC, hb⟩ := density_H3_bound (N := N) hD
  obtain ⟨_, hJ, hj⟩ := du_divCurrent_bound (N := N) hD
  exact ⟨BddHs.finite_sum _ fun ξ => bounded_quadratic hC density hb _ (hx ξ),
    BddHs.finite_sum _ fun ξ => bounded_neg (bounded_quadratic hJ divCurrent hj _ (hx ξ))⟩

/-- Lower density bound and uniform state estimates control the common inverse field
of a general spinor throughout the closed time interval. -/
theorem spin_field_bounded (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {ρ ρ' ρ'' V : ℝ → Fn D} {T c : ℝ} (hc : 0 < c) (hd : InD ρ ρ' ρ'' T)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re)
    (x : ℝ → (Fin N → σ) → Wf N D)
    (hx : ∀ ξ, ∃ B, ∀ t ∈ Icc 0 T, MemH12 (x t ξ) ∧ normH12Sq (x t ξ) ≤ B)
    (he : ∀ t ∈ Icc 0 T, IsSpinVPsi v (ρ t) (ρ'' t) (x t) (V t)) : BddHs 2 V T := by
  obtain ⟨C,hC,hQ⟩ := nx_qPsi_bound (N := N) hD hv
  have hqb : BddHs 0 (fun t => spinSummedQ v (x t)) T := by
    apply BddHs.finite_sum
    intro ξ
    refine bounded_quadratic (C := 2*C) (by positivity) (qPsi v) (fun u hu => ?_) _ (hx ξ)
    obtain ⟨hm, hb⟩ := hQ u hu
    exact ⟨(qb_memHs_zero hm).1, by rw [vc_normHsSq_zero]; linarith⟩
  obtain ⟨A, ha⟩ := paper_aux_uniform_l1 hD hd
  obtain ⟨K, hK, hinv⟩ := kAct_H2_estimate (D := D) hc A
  obtain ⟨R, hr⟩ := hd.1.bdd
  have hb : BddHs 0 (fun t => bilap (ρ t)) T := by
    refine ⟨2*R, fun t ht => ?_⟩
    obtain ⟨hm, he⟩ := vc_bilap_bound (hr t ht).1
    exact ⟨(qb_memHs_zero hm).1, by rw [vc_normHsSq_zero]; linarith [(hr t ht).2]⟩
  let F t := -ρ'' t - bilap (ρ t) + spinSummedQ v (x t)
  obtain ⟨B, hB⟩ : BddHs 0 F T := bounded_add ((bounded_neg hd.2.2.2.2.bdd).sub hb) hqb
  refine ⟨K*B, fun t ht => ⟨(he t ht).1, ?_⟩⟩
  obtain ⟨hm, hb⟩ := hinv _ (ha t ht).1 (ha t ht).2 (hp t ht) _ (he t ht).1 (he t ht).2.1
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hK
  have hF (m : Mom D) : kAct (ρ t) (V t) m = F t m / 2 := by
    dsimp [F]; linear_combination (he t ht).2.2 m / 2
  have hle := hm.tsum_le_tsum (g := fun m => ‖F t m‖^2) (fun m => by
    rw [hF, norm_div]; norm_num; nlinarith [sq_nonneg ‖F t m‖]) (hB t ht).1.memL2
  exact hle.trans ((du_tsum_sq_le_normHsSq (hB t ht).1).trans (hB t ht).2)

end DFT.Continuum.Torus.TimeDependent.Density
