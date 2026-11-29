/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SturmLiouville.Extend
import ForMathlib.Analysis.SturmLiouville.Prufer
import ForMathlib.Analysis.SturmLiouville.Sturm

/-!
# The Sturm oscillation theorem on `[0, 1]`

For `W ∈ C([0, 1])` the Dirichlet eigenvalues of `-d²/dx² + W` form a strictly increasing sequence
`E₀ < E₁ < ⋯ → ∞`, each is simple, and every eigenfunction of `Eₙ` has exactly `n` zeros in
`(0, 1)`; between two zeros of an eigenfunction lies a zero of every eigenfunction of a larger
eigenvalue.

Proof via the Prüfer angle (`Prufer`): for `E ∈ ℝ` let `y_E` be the shooting solution of
`y'' = (W - E) y`, `y(0) = 0`, `y'(0) = 1`, and `θ_E` its Prüfer angle. Every eigenfunction is a
multiple of `y_E` (uniqueness for the ODE on `[0, 1]`), the zeros of `y_E` are the times with
`θ_E ∈ πℤ`, and `θ_E(1)` is continuous and strictly increasing in `E`, below `π` for `E ≤ -‖W‖`
and unbounded above (Sturm comparison with `sin`). The eigenvalues are the `E` with
`θ_E(1) ∈ π ℤ_{>0}`.

* `IsDirichletEigen`: Dirichlet eigenpairs.
* `IsDirichletEigen.eq_smul`, `IsDirichletEigen.deriv_ne_zero`: simplicity.
* `shoot`, `angle`: the shooting solution and its Prüfer angle; `exists_eigen_iff`: `E` is an
  eigenvalue iff `sin θ_E(1) = 0`.
* `strictMono_angle_one`, `continuous_angle_one`, `angle_one_lt_pi`, `exists_angle_one_gt`:
  `θ_E(1)` as a function of `E`; `exists_zero_Ico`: Sturm comparison with `sin (K (t - a))`.
* `encard_zeros`: if `θ_E(1) = (n + 1) π`, the shooting solution has `n` zeros in `(0, 1)`.
* `exists_eigenvalues_oscillation`: the oscillation theorem.
* `zeros_interlace`: interlacing of zeros (for any two eigenvalues `E < E'`).
-/

namespace SturmLiouville

open Set Filter Topology Real

/-- `(E, y)` is a **Dirichlet eigenpair** of `-d²/dx² + W` on `[0, 1]`. -/
def IsDirichletEigen (W : C01) (E : ℝ) (y : ℝ → ℝ) : Prop :=
  y ∈ Dom ∧ (∃ t ∈ Ioo (0 : ℝ) 1, y t ≠ 0) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, -deriv (deriv y) t + iccExt W t * y t = E * y t

/-! ### Uniqueness on `[0, 1]` -/

/-- A solution of the linear system on `[0, 1]` vanishing at one point of `[0, 1]` vanishes on
`[0, 1]`. -/
lemma eq_zero_on_Icc {V : ℝ → ℝ} {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, |V t| ≤ B)
    {β : ℝ → ℝ × ℝ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (field V t (β t)) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : β t₀ = 0) : ∀ t ∈ Icc (0 : ℝ) 1, β t = 0 := by
  have hc : ContinuousOn β (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hz : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (field V t 0) t := fun t => by
    convert hasDerivAt_const t (0 : ℝ × ℝ) using 1
    simp [field]
  intro t ht
  rcases le_total t₀ t with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := field V) (s := fun _ => univ)
      (K := Real.toNNReal (1 + B)) (f := β) (g := fun _ => 0)
      (fun s hs => lipschitz_field' (hB s ⟨ht₀.1.trans hs.1, hs.2.le.trans ht.2⟩))
      (hc.mono (Icc_subset_Icc ht₀.1 ht.2))
      (fun s hs => (hd s ⟨ht₀.1.trans hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun s _ => (hz s).hasDerivWithinAt)
      (fun _ _ => mem_univ _) h0 ⟨h, le_rfl⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := field V) (s := fun _ => univ)
      (K := Real.toNNReal (1 + B)) (f := β) (g := fun _ => 0)
      (fun s hs => lipschitz_field' (hB s ⟨ht.1.trans hs.1.le, hs.2.trans ht₀.2⟩))
      (hc.mono (Icc_subset_Icc ht.1 ht₀.2))
      (fun s hs => (hd s ⟨ht.1.trans hs.1.le, hs.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun s _ => (hz s).hasDerivWithinAt)
      (fun _ _ => mem_univ _) h0 ⟨le_rfl, h⟩

/-! ### The coefficient `W - E` -/

/-- The coefficient `W - E` of `y'' = (W - E) y`, extended to `ℝ`. -/
noncomputable def pot (W : C01) (E t : ℝ) : ℝ := iccExt W t - E

variable {W : C01} {E : ℝ} {y : ℝ → ℝ}

lemma continuous_pot (W : C01) (E : ℝ) : Continuous (pot W E) :=
  (continuous_iccExt W).sub continuous_const

lemma abs_iccExt_le (W : C01) (t : ℝ) : |iccExt W t| ≤ ‖W‖ := by
  have := W.norm_coe_le_norm (projIcc 0 1 zero_le_one t)
  rwa [Real.norm_eq_abs] at this

lemma abs_pot_le (W : C01) (E t : ℝ) : |pot W E t| ≤ ‖W‖ + |E| := by
  have h1 := abs_le.mp (abs_iccExt_le W t)
  have h2 := le_abs_self E
  have h3 := neg_abs_le E
  simp only [pot]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- An eigenfunction together with its derivative solves the first-order system on `[0, 1]`. -/
lemma IsDirichletEigen.hasDerivAt (hy : IsDirichletEigen W E y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (y s, deriv y s)) (field (pot W E) t (y t, deriv y t)) t := by
  have h1 : HasDerivAt y (deriv y t) t := (diff_of_mem hy.1 t).hasDerivAt
  have hc1 : ContDiff ℝ 1 (deriv y) := (contDiff_succ_iff_deriv.1 hy.1.1).2.2
  have h2 : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
    (hc1.differentiable (by norm_num) t).hasDerivAt
  have heq := hy.2.2 t ht
  convert h1.prodMk h2 using 1
  simp only [field, pot, Prod.mk.injEq, true_and]
  linarith

/-! ### Simplicity -/

/-- **Simple zeros.** An eigenfunction and its derivative do not vanish together on `[0, 1]`. -/
theorem IsDirichletEigen.deriv_ne_zero (hy : IsDirichletEigen W E y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : y t = 0) : deriv y t ≠ 0 := by
  intro h1
  have hz := eq_zero_on_Icc (fun s _ => abs_pot_le W E s) (fun s hs => hy.hasDerivAt hs) ht
    (by simp [h0, h1])
  obtain ⟨s, hs, hys⟩ := hy.2.1
  exact hys (congrArg Prod.fst (hz s (Ioo_subset_Icc_self hs)))

/-- The shooting solution of `y'' = (W - E) y`, `(y, y')(0) = (0, 1)`, on `(-1, 2)`. -/
noncomputable def shoot (W : C01) (E : ℝ) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_sol (continuous_pot W E))

lemma shoot_zero (W : C01) (E : ℝ) : shoot W E 0 = (0, 1) :=
  (Classical.choose_spec (exists_sol (continuous_pot W E))).1

lemma hasDerivAt_shoot (W : C01) (E : ℝ) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (shoot W E) (field (pot W E) t (shoot W E t)) t :=
  (Classical.choose_spec (exists_sol (continuous_pot W E))).2

lemma Icc01_sub_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun t ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Every eigenfunction is `y'(0)` times the shooting solution on `[0, 1]`. -/
lemma IsDirichletEigen.eq_mul_shoot (hy : IsDirichletEigen W E y) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t = deriv y 0 * (shoot W E t).1 := by
  set c := deriv y 0
  set β : ℝ → ℝ × ℝ := fun s => (y s, deriv y s) - c • shoot W E s
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (field (pot W E) t (β t)) t := by
    intro t ht
    convert (hy.hasDerivAt ht).sub ((hasDerivAt_shoot W E t (Icc01_sub_Ioo ht)).const_smul c)
      using 1
    simp only [β, field, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
    ext
    · simp
    · simp
      ring
  have h0 : β 0 = 0 := by
    simp [β, shoot_zero, hy.1.2.1, c]
  intro t ht
  have := congrArg Prod.fst (eq_zero_on_Icc (fun s _ => abs_pot_le W E s) hd
    ⟨le_rfl, zero_le_one⟩ h0 t ht)
  simp only [β, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
  linarith

/-- **Simplicity.** Two eigenfunctions of the same eigenvalue are proportional on `[0, 1]`. -/
theorem IsDirichletEigen.eq_smul {z : ℝ → ℝ} (hy : IsDirichletEigen W E y)
    (hz : IsDirichletEigen W E z) : ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, z t = c * y t := by
  have hy0 := hy.deriv_ne_zero ⟨le_rfl, zero_le_one⟩ hy.1.2.1
  refine ⟨deriv z 0 / deriv y 0, fun t ht => ?_⟩
  rw [hz.eq_mul_shoot t ht, hy.eq_mul_shoot t ht]
  field_simp

/-! ### The Prüfer angle of the shooting solution -/

/-- The Prüfer angle of `shoot W E`. -/
noncomputable def angle (W : C01) (E : ℝ) : ℝ → ℝ :=
  Classical.choose (exists_angle (continuous_pot W E))

lemma angle_zero (W : C01) (E : ℝ) : angle W E 0 = 0 :=
  (Classical.choose_spec (exists_angle (continuous_pot W E))).1

lemma hasDerivAt_angle (W : C01) (E : ℝ) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (angle W E) (prufer (pot W E) t (angle W E t)) t :=
  (Classical.choose_spec (exists_angle (continuous_pot W E))).2

lemma shoot_eq_zero_iff (W : C01) (E : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    (shoot W E t).1 = 0 ↔ sin (angle W E t) = 0 :=
  fst_eq_zero_iff (continuous_pot W E) (shoot_zero W E) (hasDerivAt_shoot W E) (angle_zero W E)
    (hasDerivAt_angle W E) ht

/-- The zeros of an eigenfunction in `[0, 1]` are the times where `sin θ_E = 0`. -/
lemma IsDirichletEigen.eq_zero_iff (hy : IsDirichletEigen W E y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : y t = 0 ↔ sin (angle W E t) = 0 := by
  have hy0 := hy.deriv_ne_zero ⟨le_rfl, zero_le_one⟩ hy.1.2.1
  rw [hy.eq_mul_shoot t ht, mul_eq_zero, or_iff_right hy0]
  exact shoot_eq_zero_iff W E (Icc01_sub_Ioo ht)

/-- The angle is positive after time `0`. -/
lemma angle_pos (W : C01) (E : ℝ) {t : ℝ} (ht : 0 < t) (ht2 : t < 2) : 0 < angle W E t :=
  lt_of_le_of_sin_eq_zero (hasDerivAt_angle W E) sin_zero (by norm_num) ht2 ht
    (angle_zero W E).ge

/-- `E` is a Dirichlet eigenvalue iff `sin θ_E(1) = 0`. -/
theorem exists_eigen_iff (W : C01) (E : ℝ) :
    (∃ y, IsDirichletEigen W E y) ↔ sin (angle W E 1) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    exact (hy.eq_zero_iff ⟨zero_le_one, le_rfl⟩).mp hy.1.2.2
  · intro h1
    have hs1 : (shoot W E 1).1 = 0 :=
      (shoot_eq_zero_iff W E ⟨by norm_num, by norm_num⟩).mpr h1
    obtain ⟨ψ, hψ, hψeq⟩ := exists_contDiff_ext
      (contDiffOn_sol (continuous_pot W E) (hasDerivAt_shoot W E))
    have hev : ∀ t ∈ Icc (0 : ℝ) 1, ψ =ᶠ[𝓝 t] fun s => (shoot W E s).1 := fun t ht => by
      filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < t by linarith [ht.1])
        (show t < 3 / 2 by linarith [ht.2])] with s hs
      exact hψeq s hs
    have hψ0 : ψ 0 = 0 := by
      rw [hψeq 0 ⟨by norm_num, by norm_num⟩, shoot_zero]
    have hψ1 : ψ 1 = 0 := by
      rw [hψeq 1 ⟨by norm_num, by norm_num⟩, hs1]
    obtain ⟨δ, hδ, hδ1, hpos⟩ := pos_near_zero (shoot_zero W E) (hasDerivAt_shoot W E)
    refine ⟨ψ, ⟨⟨hψ, hψ0, hψ1⟩, ⟨δ / 2, ⟨by linarith, by linarith⟩, ?_⟩, fun t ht => ?_⟩⟩
    · rw [hψeq (δ / 2) ⟨by linarith, by linarith⟩]
      exact (hpos (δ / 2) ⟨by linarith, by linarith⟩).ne'
    · have ht' := Icc01_sub_Ioo ht
      have hd1 : deriv ψ =ᶠ[𝓝 t] fun s => (shoot W E s).2 := by
        filter_upwards [(hev t ht).deriv, Ioo_mem_nhds ht'.1 ht'.2] with s hs hs'
        rw [hs]
        exact (hasDerivAt_fst_of (hasDerivAt_shoot W E) hs').deriv
      have hd2 : deriv (deriv ψ) t = pot W E t * (shoot W E t).1 := by
        rw [hd1.deriv_eq]
        exact (hasDerivAt_snd_of (hasDerivAt_shoot W E) ht').deriv
      rw [hd2, (hev t ht).eq_of_nhds]
      simp only [pot]
      ring

/-! ### The angle at `1` as a function of `E` -/

/-- `θ_E(1)` is strictly increasing in `E`. -/
theorem strictMono_angle_one (W : C01) : StrictMono fun E => angle W E 1 := by
  intro E E' hE
  refine angle_lt_angle (continuous_pot W E) (hasDerivAt_angle W E) (hasDerivAt_angle W E')
    (by norm_num) (by norm_num) zero_lt_one (fun t _ => ?_) (by rw [angle_zero, angle_zero])
  simp only [pot]
  linarith

/-- `θ_E(1)` is continuous in `E`. -/
theorem continuous_angle_one (W : C01) : Continuous fun E => angle W E 1 := by
  rw [continuous_iff_continuousAt]
  intro E
  set K := 1 + (‖W‖ + |E|)
  have hK : 0 < K := by positivity
  refine continuousAt_of_locally_lipschitz zero_lt_one ((exp K - 1) / K) fun E' _ => ?_
  have := abs_angle_sub_le (hasDerivAt_angle W E) (hasDerivAt_angle W E')
    (by rw [angle_zero, angle_zero]) (fun t _ => abs_pot_le W E t)
    (ε := |E' - E|) (fun t _ => by
      simp only [pot]
      rw [show iccExt W t - E - (iccExt W t - E') = E' - E by ring])
    1 ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hK.ne'] at this
  simp only [zero_mul, zero_add, mul_one] at this
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm]
  calc |angle W E 1 - angle W E' 1| ≤ |E' - E| / K * (exp K - 1) := this
    _ = (exp K - 1) / K * |E' - E| := by ring

/-- For `E ≤ -‖W‖` the shooting solution has no zero in `(0, 1]`, so `θ_E(1) < π`. -/
theorem angle_one_lt_pi (W : C01) {E : ℝ} (hE : E ≤ -‖W‖) : angle W E 1 < π := by
  have hpos := pos_of_nonneg (shoot_zero W E) (hasDerivAt_shoot W E) fun t _ => by
    have := (abs_le.mp (abs_iccExt_le W t)).1
    simp only [pot]
    linarith
  by_contra h
  push Not at h
  obtain ⟨t, ht, htπ⟩ := intermediate_value_Icc zero_le_one
    (continuousOn_angle (hasDerivAt_angle W E) (by norm_num) (by norm_num))
    (show π ∈ Icc (angle W E 0) (angle W E 1) from ⟨by rw [angle_zero]; positivity, h⟩)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [angle_zero] at htπ
    exact pi_ne_zero htπ.symm
  have := (shoot_eq_zero_iff W E (Icc01_sub_Ioo ht)).mpr (by rw [htπ, sin_pi])
  exact (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩).ne' this

/-! ### Large `E`: Sturm comparison with `sin` -/

section zero

variable {V : ℝ → ℝ} {α : ℝ → ℝ × ℝ}

/-- A solution cannot stay positive on `[a, a + π/K)` where `V ≤ -K²` (Wronskian with
`sin (K (t - a))`). -/
lemma not_pos_Ico (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (field V t (α t)) t) {a K : ℝ}
    (hK : 0 < K) (ha : -1 < a) (hb : a + π / K < 2)
    (hV : ∀ t ∈ Icc a (a + π / K), V t ≤ -K ^ 2) :
    ¬ ∀ t ∈ Ico a (a + π / K), 0 < (α t).1 := by
  intro hpos
  set b := a + π / K
  have hab : a < b := by simp only [b]; linarith [div_pos pi_pos hK]
  have hKb : K * (b - a) = π := by simp only [b]; field_simp; ring
  have hsub : ∀ t ∈ Icc a b, t ∈ Ioo (-1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn (fun t => (α t).1) (Icc a b) := fun t ht =>
    (hasDerivAt_fst_of hd (hsub t ht)).continuousAt.continuousWithinAt
  have hya := hpos a ⟨le_rfl, hab⟩
  have hyb : 0 ≤ (α b).1 := by
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hab.le hcont ⟨h.le, hya.le⟩
    have htb : t ≠ b := fun e => by rw [e] at ht0; linarith
    exact (hpos t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩).ne' ht0
  set w : ℝ → ℝ := fun t => (α t).1 * (K * cos (K * (t - a))) - (α t).2 * sin (K * (t - a))
  have hw : ∀ t ∈ Icc a b, HasDerivAt w (-(K ^ 2 + V t) * (α t).1 * sin (K * (t - a))) t := by
    intro t ht
    have e1 := hasDerivAt_fst_of hd (hsub t ht)
    have e2 := hasDerivAt_snd_of hd (hsub t ht)
    have hl : HasDerivAt (fun s => K * (s - a)) K t := by
      simpa using ((hasDerivAt_id' t).sub_const a).const_mul K
    have := (e1.mul (hl.cos.const_mul K)).sub (e2.mul hl.sin)
    convert this using 1
    ring
  have hmono : MonotoneOn w (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hw t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    have hs : 0 < sin (K * (t - a)) := sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1])
      (by rw [← hKb]; exact mul_lt_mul_of_pos_left (by linarith [ht.2]) hK)
    have hy := hpos t ⟨ht.1.le, ht.2⟩
    have hVt : 0 ≤ -(K ^ 2 + V t) := by linarith [hV t ⟨ht.1.le, ht.2.le⟩]
    positivity
  have := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  simp only [w, sub_self, mul_zero, cos_zero, sin_zero, hKb, cos_pi, sin_pi] at this
  nlinarith

/-- **Sturm comparison.** Where `V ≤ -K²` on `[a, a + π/K]`, every solution vanishes in
`[a, a + π/K)`. -/
theorem exists_zero_Ico (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (field V t (α t)) t)
    {a K : ℝ} (hK : 0 < K) (ha : -1 < a) (hb : a + π / K < 2)
    (hV : ∀ t ∈ Icc a (a + π / K), V t ≤ -K ^ 2) : ∃ t ∈ Ico a (a + π / K), (α t).1 = 0 := by
  by_contra hno
  push Not at hno
  set b := a + π / K
  have hab : a < b := by simp only [b]; linarith [div_pos pi_pos hK]
  -- a function without zeros on `[a, b)` that is positive at `a` is positive on `[a, b)`
  have hsign : ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → (∀ t ∈ Ico a b, f t ≠ 0) → 0 < f a →
      ∀ t ∈ Ico a b, 0 < f t := by
    intro f hf hne hfa t ht
    by_contra h
    push Not at h
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2.le))
      ⟨h, hfa.le⟩
    exact hne s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ hs0
  have hcont : ContinuousOn (fun t => (α t).1) (Icc a b) := fun t ht =>
    (hasDerivAt_fst_of hd ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hno a ⟨le_rfl, hab⟩) with h | h
  · refine not_pos_Ico (α := fun t => -α t) (fun t ht => ?_) hK ha hb hV
      (hsign (fun t => -(α t).1) hcont.neg (fun t ht => neg_ne_zero.mpr (hno t ht)) (by
        simpa using h))
    convert (hd t ht).neg using 1
    simp [field]
  · exact not_pos_Ico hd hK ha hb hV (hsign _ hcont hno h)

end zero

/-- `θ_E(1)` is unbounded above. -/
theorem exists_angle_one_gt (W : C01) (m : ℕ) : ∃ E, (m : ℝ) * π < angle W E 1 := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  set K := ((m : ℝ) + 1) * π with hKdef
  have hK1 : 1 ≤ K := by nlinarith [pi_gt_three, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hK : 0 < K := by linarith
  have hπK : π / K = 1 / (m + 1) := by rw [hKdef]; field_simp
  refine ⟨‖W‖ + K ^ 2, ?_⟩
  have hV : ∀ t ∈ Icc (0 : ℝ) 1, pot W (‖W‖ + K ^ 2) t ≤ -K ^ 2 := fun t _ => by
    have := (abs_le.mp (abs_iccExt_le W t)).2
    simp only [pot]
    linarith
  have hmono : StrictMonoOn (angle W (‖W‖ + K ^ 2)) (Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (continuousOn_angle (hasDerivAt_angle W _) (by norm_num) (by norm_num))
      (fun t ht => (hasDerivAt_angle W _ t (Icc01_sub_Ioo (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => ?_)
    have hVt := hV t (interior_subset ht)
    have h1 := sin_sq_add_cos_sq (angle W (‖W‖ + K ^ 2) t)
    have h3 : 0 ≤ (-1 - pot W (‖W‖ + K ^ 2) t) * sin (angle W (‖W‖ + K ^ 2) t) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    simp only [prufer]
    nlinarith
  have key : ∀ j : ℕ, j ≤ m + 1 →
      ((j : ℝ) - 1) * π < angle W (‖W‖ + K ^ 2) (j / (m + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, angle_zero]
      linarith [pi_pos]
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ) + 1 ≤ m + 1 := by exact_mod_cast hj
      have hIH := ih (by omega)
      have ha0 : (0 : ℝ) ≤ j / (m + 1) := by positivity
      have hab : (j : ℝ) / (m + 1) + π / K = ((j + 1 : ℕ) : ℝ) / (m + 1) := by
        rw [hπK]; push_cast; field_simp
      have hb1 : ((j + 1 : ℕ) : ℝ) / (m + 1) ≤ 1 := by
        rw [div_le_one hm1]; push_cast; linarith
      obtain ⟨t, ht, ht0⟩ := exists_zero_Ico (hasDerivAt_shoot W (‖W‖ + K ^ 2)) hK
        (a := (j : ℝ) / (m + 1)) (by linarith) (by linarith)
        (fun s hs => hV s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsin := (shoot_eq_zero_iff W _ (Icc01_sub_Ioo ht01)).mp ht0
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsin
      have hπK0 : 0 < π / K := div_pos pi_pos hK
      have hat := hmono.monotoneOn ⟨ha0, by linarith⟩ ht01 ht.1
      have hkj : (j : ℝ) ≤ k := by
        have h1 : ((j : ℝ) - 1) * π < k * π := by linarith
        have h2 : (j : ℝ) - 1 < k := lt_of_mul_lt_mul_right h1 pi_pos.le
        have h3 : (j : ℤ) - 1 < k := by exact_mod_cast h2
        exact_mod_cast (show (j : ℤ) ≤ k by omega)
      have htb := hmono ht01 ⟨by positivity, hb1⟩ (by linarith [ht.2])
      have hjπ : (j : ℝ) * π ≤ k * π := mul_le_mul_of_nonneg_right hkj pi_pos.le
      push_cast at htb ⊢
      linarith
  have := key (m + 1) le_rfl
  push_cast at this
  rwa [div_self hm1.ne', add_sub_cancel_right] at this

/-! ### Counting zeros -/

/-- If `θ_E(1) = (n + 1) π`, then `sin θ_E` vanishes at exactly `n` times in `(0, 1)`. -/
theorem encard_zeros (W : C01) {E : ℝ} {n : ℕ} (hn : angle W E 1 = (n + 1) * π) :
    {t ∈ Ioo (0 : ℝ) 1 | sin (angle W E t) = 0}.encard = n := by
  set S := {t ∈ Ioo (0 : ℝ) 1 | sin (angle W E t) = 0}
  have hθ := hasDerivAt_angle W E
  have hinj : InjOn (angle W E) S := by
    intro s hs t ht hst
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := lt_of_le_of_sin_eq_zero hθ hs.2 (by linarith [hs.1.1]) (by linarith [ht.1.2])
        h
        le_rfl
      linarith
    · have := lt_of_le_of_sin_eq_zero hθ ht.2 (by linarith [ht.1.1]) (by linarith [hs.1.2])
        h
        le_rfl
      linarith
  have himg : angle W E '' S = (fun k : ℕ => (k : ℝ) * π) '' Icc 1 n := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp ht.2
      have h0 : 0 < angle W E t := angle_pos W E ht.1.1 (by linarith [ht.1.2])
      have h1 : angle W E t < angle W E 1 := lt_of_le_of_sin_eq_zero hθ ht.2
        (by linarith [ht.1.1])
        (by norm_num) ht.1.2 le_rfl
      rw [hn, ← hk] at h1
      rw [← hk] at h0
      have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left h0 pi_pos.le
      have hkn : (k : ℝ) < n + 1 := lt_of_mul_lt_mul_right h1 pi_pos.le
      have hk0' : 0 < k := by exact_mod_cast hk0
      have hkn' : k < (n : ℤ) + 1 := by exact_mod_cast hkn
      refine ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩
      rw [← hk]
      show ((k.toNat : ℕ) : ℝ) * π = k * π
      have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by rw [Int.toNat_of_nonneg hk0'.le]
      rw [← this]
      rfl
    · rintro ⟨k, hk, rfl⟩
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
      obtain ⟨t, ht, htk⟩ := intermediate_value_Icc zero_le_one
        (continuousOn_angle hθ (by norm_num) (by norm_num))
        (show (k : ℝ) * π ∈ Icc (angle W E 0) (angle W E 1) from
          ⟨by rw [show angle W E 0 = 0 from angle_zero W E]; positivity,
            by rw [hn]; nlinarith [pi_pos]⟩)
      refine ⟨t, ⟨⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, ?_⟩, htk⟩
      · rintro rfl
        rw [show angle W E 0 = 0 from angle_zero W E] at htk
        nlinarith [pi_pos]
      · rintro rfl
        rw [hn] at htk
        nlinarith [pi_pos]
      · rw [htk]
        exact sin_nat_mul_pi k
  have hinjk : Function.Injective fun k : ℕ => (k : ℝ) * π := fun a b h => by
    simpa [pi_ne_zero] using h
  rw [← hinj.encard_image, himg, hinjk.encard_image, ← Finset.coe_Icc,
    Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  simp

/-! ### The oscillation theorem -/

/-- **Sturm oscillation theorem.** The Dirichlet eigenvalues of `-d²/dx² + W` on `[0, 1]` form a
strictly increasing sequence tending to `∞`, and every eigenfunction of the `n`-th eigenvalue has
exactly `n` zeros in `(0, 1)`. -/
theorem exists_eigenvalues_oscillation (W : C01) :
    ∃ E : ℕ → ℝ, StrictMono E ∧ Tendsto E atTop atTop ∧
      (∀ e, (∃ y, IsDirichletEigen W e y) ↔ ∃ n, e = E n) ∧
      ∀ n y, IsDirichletEigen W (E n) y → {t ∈ Ioo (0 : ℝ) 1 | y t = 0}.encard = n := by
  have hmono := strictMono_angle_one W
  have hex : ∀ n : ℕ, ∃ E, angle W E 1 = (n + 1) * π := by
    intro n
    obtain ⟨E₁, hE₁⟩ := exists_angle_one_gt W (n + 1)
    have hE₀ := angle_one_lt_pi W (le_refl (-‖W‖))
    have hlt : angle W (-‖W‖) 1 < angle W E₁ 1 := by
      push_cast at hE₁
      nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨E, -, hE⟩ := intermediate_value_Icc (hmono.lt_iff_lt.mp hlt).le
      (continuous_angle_one W).continuousOn
      (show ((n : ℝ) + 1) * π ∈ Icc (angle W (-‖W‖) 1) (angle W E₁ 1) from ⟨by
        nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by
        push_cast at hE₁; exact hE₁.le⟩)
    exact ⟨E, hE⟩
  choose E hE using hex
  have hEmono : StrictMono E := fun n m h => hmono.lt_iff_lt.mp (by
    rw [hE, hE]
    have : (n : ℝ) < m := by exact_mod_cast h
    nlinarith [pi_pos])
  refine ⟨E, hEmono, tendsto_atTop_atTop_of_monotone hEmono.monotone fun b => ?_, fun e => ?_,
    fun n y hy => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (angle W b 1 / π)
    refine ⟨n, (hmono.lt_iff_lt.mp ?_).le⟩
    rw [hE, div_lt_iff₀ pi_pos] at *
    nlinarith [pi_pos]
  · rw [exists_eigen_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
      have h0 : 0 < angle W e 1 := angle_pos W e zero_lt_one (by norm_num)
      rw [← hk] at h0
      have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left h0 pi_pos.le
      have hk0' : 0 < k := by exact_mod_cast hk0
      refine ⟨(k - 1).toNat, hmono.injective ?_⟩
      show angle W e 1 = angle W (E (k - 1).toNat) 1
      rw [hE, ← hk]
      congr 1
      have : (((k - 1).toNat : ℤ) : ℝ) = (k : ℝ) - 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      push_cast at this ⊢
      linarith
    · rintro ⟨n, rfl⟩
      show sin (angle W (E n) 1) = 0
      rw [hE]
      exact_mod_cast sin_nat_mul_pi (n + 1)
  · have hset : {t ∈ Ioo (0 : ℝ) 1 | y t = 0} =
        {t ∈ Ioo (0 : ℝ) 1 | sin (angle W (E n) t) = 0} := by
      ext t
      simp only [mem_ofPred_eq]
      constructor
      · exact fun ⟨ht, h⟩ => ⟨ht, (hy.eq_zero_iff (Ioo_subset_Icc_self ht)).mp h⟩
      · exact fun ⟨ht, h⟩ => ⟨ht, (hy.eq_zero_iff (Ioo_subset_Icc_self ht)).mpr h⟩
    rw [hset]
    exact encard_zeros W (hE n)

/-! ### Interlacing -/

/-- **Interlacing of zeros.** If `(E, y)` and `(E', z)` are Dirichlet eigenpairs with `E < E'`,
then between two zeros of `y` in `[0, 1]` (the walls included) lies a zero of `z`. -/
theorem zeros_interlace {E E' : ℝ} {z : ℝ → ℝ} (hy : IsDirichletEigen W E y)
    (hz : IsDirichletEigen W E' z) (hEE : E < E') {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hya : y a = 0) (hyb : y b = 0) (hab : a < b) :
    ∃ t ∈ Ioo a b, z t = 0 := by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp ((hy.eq_zero_iff ha).mp hya)
  obtain ⟨k', hk'⟩ := sin_eq_zero_iff.mp ((hy.eq_zero_iff hb).mp hyb)
  have hθb : (k : ℝ) * π < angle W E b := lt_of_le_of_sin_eq_zero (hasDerivAt_angle W E)
    (sin_int_mul_pi k) (by linarith [ha.1]) (by linarith [hb.2]) hab hk.le
  have hkk : (k : ℝ) + 1 ≤ k' := by
    rw [← hk'] at hθb
    have h1 : (k : ℝ) < k' := lt_of_mul_lt_mul_right hθb pi_pos.le
    have h2 : k < k' := by exact_mod_cast h1
    exact_mod_cast (show k + 1 ≤ k' by omega)
  set m := ⌊angle W E' a / π⌋
  have hma : angle W E' a < ((m : ℝ) + 1) * π := by
    have := Int.lt_floor_add_one (angle W E' a / π)
    rwa [div_lt_iff₀ pi_pos] at this
  have hma' : (m : ℝ) * π ≤ angle W E' a := by
    have := Int.floor_le (angle W E' a / π)
    rwa [le_div_iff₀ pi_pos] at this
  -- compare the shifted angles `θ - kπ` and `φ - mπ` on `[a, b]`
  have hcmp := angle_lt_angle (θ₁ := fun t => angle W E t - k * π)
    (θ₂ := fun t => angle W E' t - m * π)
    (continuous_pot W E)
    (fun t ht => by
      rw [prufer_sub_int_mul_pi]; exact (hasDerivAt_angle W E t ht).sub_const _)
    (fun t ht => by
      rw [prufer_sub_int_mul_pi]; exact (hasDerivAt_angle W E' t ht).sub_const _)
    (by linarith [ha.1]) (by linarith [hb.2]) hab (fun t _ => by simp only [pot]; linarith)
    (by rw [← hk]; linarith)
  have hφb : ((m : ℝ) + 1) * π < angle W E' b := by
    rw [← hk'] at hcmp
    nlinarith [pi_pos]
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc hab.le
    (continuousOn_angle (hasDerivAt_angle W E') (by linarith [ha.1]) (by linarith [hb.2]))
    (show ((m : ℝ) + 1) * π ∈ Icc (angle W E' a) (angle W E' b) from ⟨hma.le, hφb.le⟩)
  have hta : t ≠ a := by rintro rfl; linarith
  have htb : t ≠ b := by rintro rfl; linarith
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩, ?_⟩
  refine (hz.eq_zero_iff ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).mpr ?_
  show sin (angle W E' t) = 0
  rw [htv]
  exact_mod_cast sin_int_mul_pi (m + 1)

end SturmLiouville
