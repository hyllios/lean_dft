/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.KohnSham.Dirichlet.Baire

/-!
# Kohn–Sham `v`-representable densities are meagre

In the complete metric space `SN n` of `N`-representable densities (`ρ_f = (∫₀ᵗ f)²`, `f ∈ L²`,
see `Line/GroundState/KohnSham/Dirichlet/Prim`), the densities with a `C²` profile form a set of first Baire category. Kohn–Sham
densities `Σ_j φ_j²` (fermions) and `N φ₀²` (bosons) are `C²`, and so are the ground-state densities
of one particle, so all of these are **meagre**: dense (`Line/GroundState/KohnSham/Dirichlet/Dense`) but of first category. Their
complement, the non-`v`-representable densities, is residual, in particular dense.

On a lattice the picture is the opposite: there the `v`-representable densities fill the interior
of the density polytope. The difference is the potential class: with continuous potentials the
ground-state densities are too regular. With distributional potentials (`H⁻¹`) every positive
`H¹` density on an interval is `v`-representable (Corso, Lett. Math. Phys. 2026).

The proof:
* `D2_bound_of_C2`: a `C²` function has second differences `|K(t+h) - 2K(t) + K(t-h)| ≤ L h²`;
* `Cond L = D2Set (L h²) 1`: densities with that bound, closed in `L²` (`isClosed_Cond`);
* `exists_not_Cond`: **empty interior**, from `exists_not_D2Set` (`Line/GroundState/KohnSham/Dirichlet/Baire`): add a
  small tent to `g = √ρ` at a point where `g ≠ 0` and renormalise.
* `meagre_C2Dens`, **`ks_meagre`**, **`ks_nonrep_dense`**, **`one_vrep_meagre`**.
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set Box SturmLiouville Real Filter Topology

/-! ### `C²` functions have bounded second differences -/

theorem D2_bound_of_C2 {K : ℝ → ℝ} (hK : ContDiff ℝ 2 K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t h, 0 ≤ h → 0 ≤ t - h → t + h ≤ 1 → |D2 K t h| ≤ L * h ^ 2 := by
  have h1 : ContDiff ℝ 1 (deriv K) := (contDiff_succ_iff_deriv.mp hK).2.2
  have hdd : Continuous (deriv (deriv K)) := h1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hdd.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨2 * M, by positivity, fun t h h0 ht0 ht1 => ?_⟩
  have hK1 : ∀ r, HasDerivAt K (deriv K r) r := fun r =>
    ((hK.differentiable (by norm_num)) r).hasDerivAt
  have hK2 : ∀ r, HasDerivAt (deriv K) (deriv (deriv K) r) r := fun r =>
    (h1.differentiable one_ne_zero r).hasDerivAt
  have hd : ∀ s ∈ Icc (0 : ℝ) h, ‖deriv K (t + s) - deriv K (t - s)‖ ≤ M * (2 * s) := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv K) (f' := deriv (deriv K))
      (a := t - s) (b := t + s) (C := M) (fun r _ => (hK2 r).hasDerivWithinAt)
      (fun r hr => hM r ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.2]⟩) (t + s)
      ⟨by linarith [hs.1], le_rfl⟩
    calc _ ≤ M * (t + s - (t - s)) := this
      _ = M * (2 * s) := by ring
  set F : ℝ → ℝ := fun s => K (t + s) + K (t - s)
  have hF : ∀ s, HasDerivAt F (deriv K (t + s) - deriv K (t - s)) s := fun s => by
    have a := (hK1 (t + s)).comp s ((hasDerivAt_id s).const_add t)
    have b := (hK1 (t - s)).comp s ((hasDerivAt_id s).const_sub t)
    exact (a.add b).congr_deriv (by simp; ring)
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (a := 0) (b := h)
    (C := 2 * M * h) (fun s _ => (hF s).hasDerivWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).trans (by nlinarith [hs.1, hs.2])) h ⟨h0, le_rfl⟩
  simp only [F, add_zero, sub_zero, Real.norm_eq_abs] at this
  rw [D2]
  calc |K (t + h) - 2 * K t + K (t - h)| = |K (t + h) + K (t - h) - (K t + K t)| := by
        congr 1; ring
    _ ≤ 2 * M * h * h := this
    _ = 2 * M * h ^ 2 := by ring

/-! ### The closed sets `Cond L` -/

/-- `ρ_f` has second differences at most `L h²` on `[0, 1]`. -/
abbrev Cond (L : ℝ) : Set L2I := D2Set (fun h => L * h ^ 2) 1

lemma isClosed_Cond (L : ℝ) : IsClosed (Cond L) := isClosed_D2Set _ _

/-! ### Empty interior -/

variable {n : ℕ}

/-- **The sets `Cond L` have empty interior in `SN n`**: every `x ∈ SN n` with `ρ_x ∈ Cond L` is a
limit of `y ∈ SN n` with `ρ_y ∉ Cond L`. -/
theorem exists_not_Cond {L : ℝ} (_hL : 0 ≤ L) {x : L2I} (hx : x ∈ SN n) (hxL : x ∈ Cond L)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ SN n, ‖y - x‖ < ε ∧ y ∉ Cond L :=
  exists_not_D2Set one_pos
    (by simpa using tendsto_mul_rpow_div_sqrt (L := L) (p := 2) (by norm_num)) hx hxL hε

/-! ### Meagreness -/

/-- `Cond L` as a subset of `SN n`. -/
def CondS (n : ℕ) (L : ℝ) : Set (SN n) := Subtype.val ⁻¹' Cond L

lemma isClosed_CondS (L : ℝ) : IsClosed (CondS n L) :=
  (isClosed_Cond L).preimage continuous_subtype_val

lemma isNowhereDense_CondS {L : ℝ} (_hL : 0 ≤ L) : IsNowhereDense (CondS n L) :=
  isNowhereDense_D2Set one_pos
    (by simpa using tendsto_mul_rpow_div_sqrt (L := L) (p := 2) (by norm_num))

lemma interior_CondS {L : ℝ} (hL : 0 ≤ L) : interior (CondS n L) = ∅ := by
  have := isNowhereDense_CondS (n := n) hL
  rwa [IsNowhereDense, (isClosed_CondS L).closure_eq] at this

/-- `ρ` has a `C²` profile vanishing at the walls. -/
def C2Dens (ρ : C01 → ℝ) : Prop :=
  ∃ K : ℝ → ℝ, ContDiff ℝ 2 K ∧ K 0 = 0 ∧ K 1 = 0 ∧ ρ = fun u => ∫ t, iccExt u t * K t ∂vol01

lemma mem_CondS_of_C2Dens (x : SN n) (h : C2Dens (rhoF x)) : ∃ L : ℕ, x ∈ CondS n L := by
  obtain ⟨K, hK, hK0, hK1, hρ⟩ := h
  obtain ⟨L, -, hL⟩ := D2_bound_of_C2 hK
  have heq := prim_sq_eq_of_profile x hK.continuous.continuousOn hK0 hK1 hρ
  refine ⟨⌈L⌉₊, fun t h h0 _ h1 h2 => ?_⟩
  have m1 : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have m2 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : t - h ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have e : D2 (fun s => prim (x : L2I) s ^ 2) t h = D2 K t h := by
    simp only [D2]; rw [heq _ m1, heq _ m2, heq _ m3]
  rw [e]
  exact (hL t h h0 h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil L) (sq_nonneg h))

/-- **Densities with a `C²` profile are meagre** in the space of `N`-representable densities. -/
theorem meagre_C2Dens : IsMeagre {x : SN n | C2Dens (rhoF x)} :=
  (isMeagre_iUnion fun L : ℕ => (isNowhereDense_CondS (n := n) (Nat.cast_nonneg L)).isMeagre).mono
    fun x hx => mem_iUnion.2 (mem_CondS_of_C2Dens x hx)

/-! ### Kohn–Sham and one particle -/

variable {τ : Stat}

lemma C2Dens_of_ksRep {ρ : C01 → ℝ} (h : KSRep τ n ρ) : C2Dens ρ := by
  obtain ⟨vs, hvs⟩ := h
  cases τ
  · obtain ⟨φ, hφ, h1, hiff⟩ := ksDens_bos (n := n) vs
    refine ⟨fun t => (n + 1) * φ t ^ 2, contDiff_const.mul (hφ.1.1.pow 2), by simp [hφ.1.2.1],
      by simp [hφ.1.2.2], (hiff ρ).1 hvs⟩
  · obtain ⟨φ, lam, hφ, -, -, hiff⟩ := ksDens_fer (n := n) vs
    refine ⟨fun t => ∑ j, φ j t ^ 2, ContDiff.sum fun j _ => (hφ j).1.pow 2,
      by simp [fun j => (hφ j).2.1], by simp [fun j => (hφ j).2.2], (hiff ρ).1 hvs⟩

/-- **Kohn–Sham `v`-representable densities are meagre** in the complete metric space of
`N`-representable densities (bosons or fermions). -/
theorem ks_meagre : IsMeagre {x : SN n | KSRep τ n (rhoF x)} :=
  meagre_C2Dens.mono fun _ hx => C2Dens_of_ksRep hx

/-- **The non-Kohn–Sham-`v`-representable densities are residual, hence dense.** -/
theorem ks_nonrep_dense : Dense {x : SN n | ¬ KSRep τ n (rhoF x)} := by
  have : CompleteSpace (SN n) := (isClosed_SN n).completeSpace_coe
  exact dense_of_mem_residual (ks_meagre (τ := τ) (n := n))

/-- **One particle**: interacting `v`-representable densities are meagre. -/
theorem one_vrep_meagre {w : Cfg 0 → ℝ} {hw : Continuous w} :
    IsMeagre {x : SN 0 | PureVRep (settingW τ 0 w hw) (rhoF x)} :=
  meagre_C2Dens.mono fun x hx => by
    obtain ⟨g, q, hg, hρ⟩ := (pureVRep_one_iff_boxRep _).1 hx
    exact ⟨fun t => g t ^ 2, hg.1.1.pow 2, by simp [hg.1.2.1], by simp [hg.1.2.2], hρ⟩

end DFT.Continuum.Line.GroundState
