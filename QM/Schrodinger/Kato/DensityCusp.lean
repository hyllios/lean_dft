/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.JastrowCut
import ForMathlib.Analysis.SphericalAvgIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The one-electron density and its cusp (K6.1, core)

Stage K6.1 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`) (blueprint `def:one-density`,
`thm:steiner-cusp`). A configuration is split as `(r, y)` with `r ∈ ℝ³` the position of electron `i`
and `y` the remaining `3N - 3` coordinates (`embedPos`). The density of a continuous `ψ̃` is
`ρ(r) = Σ_i ∫ |ψ̃(r, y)|² dy` (`oneDensity`).

This file proves the density cusp for `ψ̃ = e^{F_c} (φ_re + i φ_im)` from abstract hypotheses on
`φ_re`, `φ_im`: they are `C¹`, `φ² + |∇φ|²` is integrable, and the weighted local bound of
K6.0 holds.
The application to eigenfunctions is `steiner_cusp`.

## Main results

* `embedPos`, `oneDensity`.
* `density_cusp_core`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology Metric

namespace QM.Schrodinger.Kato

open ForMathlib

variable {N K : ℕ}

/-! ### Splitting off one electron -/

/-- The coordinate indices not belonging to electron `i`. -/
def OtherIdx (i : Fin N) : Type := {a : Fin (N * 3) // ∀ α, a ≠ idx i α}

instance (i : Fin N) : Fintype (OtherIdx i) := by unfold OtherIdx; infer_instance
instance (i : Fin N) : DecidableEq (OtherIdx i) := by unfold OtherIdx; infer_instance

/-- The coordinates of the other electrons. -/
abbrev OtherSpace (i : Fin N) := EuclideanSpace ℝ (OtherIdx i)

/-- `Σ_a y_a e_a` over the coordinates of the other electrons. -/
noncomputable def otherAdj (i : Fin N) (y : OtherSpace i) : Space (N * 3) :=
  ∑ a, y a • Space.basis a.1

/-- The configuration with electron `i` at `r` and the other coordinates `y`. -/
noncomputable def embedPos (i : Fin N) (r : R3) (y : OtherSpace i) : Space (N * 3) :=
  posAdj i r + otherAdj i y

/-- The coordinates of the other electrons of a configuration. -/
noncomputable def otherProj (i : Fin N) (x : Space (N * 3)) : OtherSpace i :=
  WithLp.toLp 2 fun a => inner ℝ (Space.basis a.1) x

/-- **The one-electron density** (blueprint `def:one-density`):
`ρ(r) = Σ_i ∫ |ψ̃(r, y)|² dy`. -/
noncomputable def oneDensity (ψt : Space (N * 3) → ℂ) (r : R3) : ℝ :=
  ∑ i, ∫ y : OtherSpace i, ‖ψt (embedPos i r y)‖ ^ 2

lemma inner_basis_basis (a b : Fin (N * 3)) :
    inner ℝ (Space.basis a) (Space.basis b) = if a = b then (1 : ℝ) else 0 :=
  orthonormal_iff_ite.mp Space.basis.orthonormal a b

lemma inner_basis_otherAdj (i : Fin N) (b : Fin (N * 3)) (y : OtherSpace i) :
    inner ℝ (Space.basis b) (otherAdj i y) =
      if h : ∀ α, b ≠ idx i α then y ⟨b, h⟩ else 0 := by
  simp only [otherAdj, inner_sum, inner_smul_right, inner_basis_basis, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨b, h⟩]
    · simp
    · intro a _ ha; rw [ite_eq_right_iff]; intro hb; exact absurd (Subtype.ext hb.symm) ha
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd a.2 h

lemma inner_basis_posAdj (i : Fin N) (b : Fin (N * 3)) (r : R3) :
    inner ℝ (Space.basis b) (posAdj i r) = ∑ α, if b = idx i α then r α else 0 := by
  simp only [posAdj, inner_sum, inner_smul_right, inner_basis_basis, mul_ite, mul_one, mul_zero]

lemma coord_otherAdj (i j : Fin N) (β : Fin 3) (y : OtherSpace i) :
    coord j β (otherAdj i y) =
      if h : j = i then 0 else y ⟨idx j β, fun _ he => h (idx_eq_idx.mp he).1⟩ := by
  rw [coord, inner_basis_otherAdj]
  split_ifs with h1 h2 h2
  · exact absurd (h2 ▸ rfl : idx j β = idx i β) (h1 β)
  · rfl
  · exact rfl
  · exact absurd (fun α he => h2 (idx_eq_idx.mp he).1) h1

lemma coord_posAdj (i j : Fin N) (β : Fin 3) (r : R3) :
    coord j β (posAdj i r) = if j = i then r β else 0 := by
  rw [coord, inner_basis_posAdj]
  simp only [idx_eq_idx]
  split_ifs with h
  · subst h; simp
  · exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h' => absurd h'.1 h

lemma coord_embedPos (i j : Fin N) (β : Fin 3) (r : R3) (y : OtherSpace i) :
    coord j β (embedPos i r y) = coord j β (posAdj i r) + coord j β (otherAdj i y) := by
  simp only [coord, embedPos, inner_add_right]

@[simp] lemma pos_embedPos_self (i : Fin N) (r : R3) (y : OtherSpace i) :
    pos i (embedPos i r y) = r := by
  ext β
  change coord i β (embedPos i r y) = r β
  rw [coord_embedPos, coord_posAdj, coord_otherAdj]
  simp

lemma pos_embedPos_of_ne {i j : Fin N} (h : j ≠ i) (r : R3) (y : OtherSpace i) (β : Fin 3) :
    pos j (embedPos i r y) β = y ⟨idx j β, fun _ he => h (idx_eq_idx.mp he).1⟩ := by
  change coord j β (embedPos i r y) = _
  rw [coord_embedPos, coord_posAdj, coord_otherAdj]
  simp [h]

lemma setPos_embedPos (i : Fin N) (r r' : R3) (y : OtherSpace i) :
    setPos i r (embedPos i r' y) = embedPos i r y := by
  rw [setPos]
  have hc : ∀ α, coord i α (embedPos i r' y) = r' α := fun α => by
    simpa [pos] using congrArg (· α) (pos_embedPos_self i r' y)
  simp only [hc]
  simp only [embedPos, posAdj, sub_smul, Finset.sum_sub_distrib]
  abel

lemma embedPos_sub_embedPos (i : Fin N) (r r' : R3) (y : OtherSpace i) :
    embedPos i r y - embedPos i r' y = posAdj i (r - r') := by
  simp only [embedPos, posAdj, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

lemma norm_posAdj (i : Fin N) (w : R3) : ‖posAdj i w‖ = ‖w‖ := by
  have h := inner_posAdj i i w w
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_embedPos_sub (i : Fin N) (r r' : R3) (y : OtherSpace i) :
    ‖embedPos i r y - embedPos i r' y‖ = ‖r - r'‖ := by
  rw [embedPos_sub_embedPos, norm_posAdj]

lemma continuous_posAdj (i : Fin N) : Continuous (posAdj (N := N) i) := by
  unfold posAdj; fun_prop

lemma continuous_otherAdj (i : Fin N) : Continuous (otherAdj (N := N) i) := by
  unfold otherAdj; fun_prop

lemma continuous_embedPos (i : Fin N) :
    Continuous fun p : R3 × OtherSpace i => embedPos i p.1 p.2 :=
  ((continuous_posAdj i).comp continuous_fst).add ((continuous_otherAdj i).comp continuous_snd)

/-- **Projection bound**: `‖x - (r, y)‖ ≥ ‖x_{≠i} - y‖`. -/
lemma norm_otherProj_sub_le (i : Fin N) (x : Space (N * 3)) (r : R3) (y : OtherSpace i) :
    ‖otherProj i x - y‖ ≤ ‖x - embedPos i r y‖ := by
  set w := x - embedPos i r y
  have hcoord : ∀ a : OtherIdx i, (otherProj i x - y) a = inner ℝ (Space.basis a.1) w := by
    intro a
    simp only [w, otherProj, PiLp.sub_apply, inner_sub_right, embedPos, inner_add_right,
      inner_basis_posAdj, inner_basis_otherAdj]
    rw [dite_eq_left_of_eq_true (eq_true a.2),
      Finset.sum_eq_zero fun α _ => ite_eq_right_iff.mpr fun h => absurd h (a.2 α),
      zero_add]
    rfl
  have hon : Orthonormal ℝ fun a : OtherIdx i => Space.basis a.1 :=
    Space.basis.orthonormal.comp _ Subtype.val_injective
  have hB := hon.sum_inner_products_le (x := w) (s := Finset.univ)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  refine le_trans (le_of_eq ?_) hB
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcoord]

/-! ### Integrability of the exponential weight on the other coordinates -/

lemma exp_neg_le_one_add_rpow {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (m : ℕ) :
    Real.exp (-(c * t)) ≤ Real.exp c * (m.factorial / c ^ m) * (1 + t) ^ (-(m : ℝ)) := by
  have h1 : (c * (1 + t)) ^ m / m.factorial ≤ Real.exp (c * (1 + t)) :=
    Real.pow_div_factorial_le_exp (c * (1 + t)) (by positivity) m
  have hpos : 0 < (1 + t) ^ (m : ℝ) := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [Real.rpow_natCast] at hpos
  rw [mul_pow, div_le_iff₀ (by positivity)] at h1
  have hexp : Real.exp (-(c * t)) = Real.exp c * Real.exp (-(c * (1 + t))) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h1

/-- `e^{-c‖y‖}` is integrable on a finite-dimensional space. -/
lemma integrable_exp_neg_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {c : ℝ} (hc : 0 < c) :
    Integrable fun y : V => Real.exp (-(c * ‖y‖)) := by
  set m := Module.finrank ℝ V + 1
  have hm : (Module.finrank ℝ V : ℝ) < (m : ℝ) := by simp [m]
  refine ((integrable_one_add_norm hm).const_mul
    (Real.exp c * (m.factorial / c ^ m))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_le_one_add_rpow hc (norm_nonneg y) m

/-! ### Coalescences are null in the other coordinates -/

lemma volume_setOf_clm_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (t : ℝ) : volume {y | ℓ y = t} = 0 := by
  rcases Set.eq_empty_or_nonempty {y | ℓ y = t} with h | ⟨y₀, hy₀⟩
  · rw [h, measure_empty]
  have hS : {y | ℓ y = t} = (fun y => y + -y₀) ⁻¹' (LinearMap.ker ℓ.toLinearMap : Set V) := by
    ext y
    simp only [mem_ofPred_eq] at hy₀
    simp [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg, hy₀,
      add_neg_eq_zero]
  rw [hS, measure_preimage_add_right]
  refine Measure.addHaar_submodule _ _ fun htop => hℓ ?_
  refine ContinuousLinearMap.ext fun y => ?_
  have : y ∈ LinearMap.ker ℓ.toLinearMap := by rw [htop]; trivial
  simpa using this

/-- The coordinate `β` of electron `j ≠ i` among the other coordinates. -/
def otherCoord {i j : Fin N} (h : j ≠ i) (β : Fin 3) : OtherIdx i :=
  ⟨idx j β, fun _ he => h (idx_eq_idx.mp he).1⟩

lemma proj_single_otherCoord {i : Fin N} (a b : OtherIdx i) :
    EuclideanSpace.proj a (WithLp.toLp 2 (Pi.single b (1 : ℝ))) = if a = b then 1 else 0 := by
  simp

lemma ae_pos_embedPos_ne {i j : Fin N} (h : j ≠ i) (r v : R3) :
    ∀ᵐ y : OtherSpace i, pos j (embedPos i r y) ≠ v := by
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_)
    (volume_setOf_clm_eq (EuclideanSpace.proj (otherCoord h 0)) (fun h0 => ?_) (v 0))
  · simp only [mem_ofPred_eq, ne_eq, not_not] at hy
    change y (otherCoord h 0) = v 0
    rw [← hy, pos_embedPos_of_ne h]
    rfl
  · have := congrArg (fun ℓ : StrongDual ℝ (OtherSpace i) =>
      ℓ (WithLp.toLp 2 (Pi.single (otherCoord h 0) (1 : ℝ)))) h0
    simp only [proj_single_otherCoord, ↓reduceIte, zero_apply] at this
    exact one_ne_zero this

lemma ae_pos_embedPos_ne_pos {i j l : Fin N} (hj : j ≠ i) (hl : l ≠ i) (hjl : j ≠ l) (r : R3) :
    ∀ᵐ y : OtherSpace i, pos j (embedPos i r y) ≠ pos l (embedPos i r y) := by
  have hne : otherCoord hj 0 ≠ otherCoord hl 0 := fun he =>
    hjl (idx_eq_idx.mp (congrArg Subtype.val he)).1
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) (volume_setOf_clm_eq
    (EuclideanSpace.proj (otherCoord hj 0) - EuclideanSpace.proj (otherCoord hl 0))
    (fun h0 => ?_) 0)
  · simp only [mem_ofPred_eq, ne_eq, not_not] at hy
    have h1 := congrArg (· 0) hy
    simp only [pos_embedPos_of_ne hj, pos_embedPos_of_ne hl] at h1
    change y (otherCoord hj 0) - y (otherCoord hl 0) = 0
    exact sub_eq_zero.mpr h1
  · have := congrArg (fun ℓ : StrongDual ℝ (OtherSpace i) =>
      ℓ (WithLp.toLp 2 (Pi.single (otherCoord hj 0) (1 : ℝ)))) h0
    simp only [sub_apply, proj_single_otherCoord, ↓reduceIte,
      Ne.symm hne, zero_apply, sub_zero] at this
    exact one_ne_zero this

/-- For almost every choice of the other electrons, the configuration with electron `i` at `R_k`
has no other coalescence. -/
lemma ae_noCoalescence {R : Fin K → R3} (hR : Function.Injective R) (i : Fin N) (k : Fin K) :
    ∀ᵐ y : OtherSpace i,
      (∀ j k', (j, k') ≠ (i, k) → pos j (embedPos i (R k) y) ≠ R k') ∧
      (∀ p : ElecPair N, pos p.1.1 (embedPos i (R k) y) ≠ pos p.1.2 (embedPos i (R k) y)) := by
  have hA : ∀ᵐ y : OtherSpace i, ∀ j : Fin N, ∀ k' : Fin K, j ≠ i →
      pos j (embedPos i (R k) y) ≠ R k' := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k'
    by_cases hj : j = i
    · exact ae_of_all _ fun _ h => absurd hj h
    · filter_upwards [ae_pos_embedPos_ne hj (R k) (R k')] with y hy _ using hy
  have hB : ∀ᵐ y : OtherSpace i, ∀ p : ElecPair N, p.1.1 ≠ i → p.1.2 ≠ i →
      pos p.1.1 (embedPos i (R k) y) ≠ pos p.1.2 (embedPos i (R k) y) := by
    rw [ae_all_iff]; intro p
    by_cases h1 : p.1.1 = i
    · exact ae_of_all _ fun _ h => absurd h1 h
    by_cases h2 : p.1.2 = i
    · exact ae_of_all _ fun _ _ h => absurd h2 h
    filter_upwards [ae_pos_embedPos_ne_pos h1 h2 p.2.ne (R k)] with y hy _ _ using hy
  filter_upwards [hA, hB] with y hA hB
  refine ⟨fun j k' hjk => ?_, fun p => ?_⟩
  · by_cases hj : j = i
    · subst hj
      have hk : k' ≠ k := fun h => hjk (by rw [h])
      rw [pos_embedPos_self]
      exact fun h => hk (hR h).symm
    · exact hA j k' hj
  · by_cases h1 : p.1.1 = i
    · rw [h1, pos_embedPos_self]
      have h2 : p.1.2 ≠ i := fun h => p.2.ne (h1.trans h.symm)
      exact (hA _ k h2).symm
    by_cases h2 : p.1.2 = i
    · rw [h2, pos_embedPos_self]
      exact hA _ k h1
    exact hB p h1 h2

/-! ### Lipschitz bounds -/

lemma exists_lipschitz_jastrowCut (R : Fin K → R3) (Z : Fin K → ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ x x' : Space (N * 3),
      |jastrowCut R Z x - jastrowCut R Z x'| ≤ L * ‖x - x'‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_cutProfile
  refine ⟨∑ q, |(molTerms (N := N) R Z q).coef| * (C * Real.sqrt (molTerms (N := N) R Z q).lam),
    by positivity, fun x x' => ?_⟩
  unfold jastrowCut termSum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (hC _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((molTerms R Z q).abs_dist_sub_le x x') hC0

lemma continuous_jastrowCut' (R : Fin K → R3) (Z : Fin K → ℝ) :
    Continuous (jastrowCut (N := N) R Z) := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_jastrowCut (N := N) R Z
  refine Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / (L + 1), div_pos hε (by linarith), fun x' hx' => ?_⟩
  rw [Real.dist_eq]
  refine (hL x' x).trans_lt ?_
  rw [← dist_eq_norm]
  calc L * dist x' x ≤ L * (ε / (L + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

lemma abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have := (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (C := Real.exp M)
    (fun x _ => Real.differentiableAt_exp) (fun x hx => by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hx) hv hu
  simpa [Real.norm_eq_abs] using this

/-! ### The weighted integral and its integral over the other coordinates -/

/-- The weighted integral `∫ e^{-c|z - x₀|} g(z) dz`. -/
noncomputable def wInt (c : ℝ) (g : Space (N * 3) → ℝ) (x₀ : Space (N * 3)) : ℝ :=
  ∫ z, Real.exp (-(c * ‖z - x₀‖)) * g z

lemma wInt_nonneg (c : ℝ) {g : Space (N * 3) → ℝ} (hg : ∀ z, 0 ≤ g z) (x₀ : Space (N * 3)) :
    0 ≤ wInt c g x₀ :=
  integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (hg z)

lemma integrable_exp_mul {c : ℝ} (hc : 0 ≤ c) {g : Space (N * 3) → ℝ} (hg : Integrable g)
    (x₀ : Space (N * 3)) : Integrable fun z => Real.exp (-(c * ‖z - x₀‖)) * g z :=
  hg.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := norm_nonneg (z - x₀)
    nlinarith)

/-- **The weighted integral is integrable over the other coordinates.** -/
lemma integrable_wInt_embedPos {c : ℝ} (hc : 0 < c) {g : Space (N * 3) → ℝ} (hgc : Continuous g)
    (hgi : Integrable g) (hg0 : ∀ z, 0 ≤ g z) (i : Fin N) (a : R3) :
    Integrable fun y : OtherSpace i => wInt c g (embedPos i a y) := by
  set F : OtherSpace i × Space (N * 3) → ℝ :=
    fun p => Real.exp (-(c * ‖p.2 - embedPos i a p.1‖)) * g p.2 with hF
  have hFc : Continuous F := by
    refine (Real.continuous_exp.comp ((continuous_const.mul (continuous_snd.sub
      ((continuous_embedPos i).comp (continuous_const.prodMk continuous_fst))).norm).neg)).mul
      (hgc.comp continuous_snd)
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ y : OtherSpace i, Real.exp (-(c * ‖y‖)) := ⟨_, rfl⟩
  have hE := integrable_exp_neg_norm (V := OtherSpace i) hc
  have hEz : ∀ z : Space (N * 3), Integrable fun y : OtherSpace i =>
      Real.exp (-(c * ‖otherProj i z - y‖)) * g z := fun z =>
    (hE.comp_sub_left (otherProj i z)).mul_const _
  have hFle : ∀ y z, ‖F (y, z)‖ ≤ Real.exp (-(c * ‖otherProj i z - y‖)) * g z := fun y z => by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg0 z))]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hg0 z)
    have := norm_otherProj_sub_le i z a y
    nlinarith
  have hint : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => (hEz z).mono' (hFc.comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable (ae_of_all _ fun y =>
        hFle y z), ?_⟩
    refine (hgi.const_mul I).mono'
      (hFc.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    calc ∫ y, ‖F (y, z)‖ ≤ ∫ y, Real.exp (-(c * ‖otherProj i z - y‖)) * g z :=
          integral_mono ((hEz z).mono' (hFc.comp (continuous_id.prodMk
            continuous_const)).aestronglyMeasurable.norm (ae_of_all _ fun y => by
              rw [norm_norm]; exact hFle y z)) (hEz z) fun y => hFle y z
      _ = I * g z := by
          have hI : ∫ y : OtherSpace i, Real.exp (-(c * ‖otherProj i z - y‖)) =
              ∫ y : OtherSpace i, Real.exp (-(c * ‖y‖)) :=
            integral_sub_left_eq_self (μ := volume)
              (fun y : OtherSpace i => Real.exp (-(c * ‖y‖))) (otherProj i z)
          rw [integral_mul_const, hI, hIdef]
  exact hint.integral_prod_left

/-! ### The state `ψ̃ = e^{F_c} (φ_re + i φ_im)` and its bounds -/

/-- `φ² + |∇φ|²`. -/
noncomputable def gradSq (φ : Space (N * 3) → ℝ) (y : Space (N * 3)) : ℝ :=
  φ y ^ 2 + ‖fderiv ℝ φ y‖ ^ 2

lemma gradSq_nonneg (φ : Space (N * 3) → ℝ) (y : Space (N * 3)) : 0 ≤ gradSq φ y := by
  unfold gradSq; positivity

/-- The output of K6.0 for one real function: `C¹`, `φ² + |∇φ|² ∈ L¹`, and the weighted local
bound. -/
structure LocalBound (φ : Space (N * 3) → ℝ) (C c : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  integrable : Integrable (gradSq φ)
  bound : ∀ x₀ x : Space (N * 3), ‖x - x₀‖ ≤ 1 →
    (|φ x| + ‖fderiv ℝ φ x‖) ^ 2 ≤ C * wInt c (gradSq φ) x₀

lemma LocalBound.continuous_gradSq {φ : Space (N * 3) → ℝ} {C c : ℝ} (h : LocalBound φ C c) :
    Continuous (gradSq φ) :=
  (h.contDiff.continuous.pow 2).add ((h.contDiff.continuous_fderiv one_ne_zero).norm.pow 2)

/-- `ψ̃ = e^{F_c} (φ_re + i φ_im)`. -/
noncomputable def cutState (R : Fin K → R3) (Z : Fin K → ℝ) (φr φi : Space (N * 3) → ℝ)
    (x : Space (N * 3)) : ℂ :=
  ((Real.exp (jastrowCut R Z x) * φr x : ℝ) : ℂ) +
    ((Real.exp (jastrowCut R Z x) * φi x : ℝ) : ℂ) * Complex.I

/-- `φ_re² + φ_im²`. -/
noncomputable def sqSum (φr φi : Space (N * 3) → ℝ) (x : Space (N * 3)) : ℝ :=
  φr x * φr x + φi x * φi x

lemma sqSum_nonneg (φr φi : Space (N * 3) → ℝ) (x : Space (N * 3)) : 0 ≤ sqSum φr φi x := by
  unfold sqSum; nlinarith [mul_self_nonneg (φr x), mul_self_nonneg (φi x)]

lemma norm_cutState_sq (R : Fin K → R3) (Z : Fin K → ℝ) (φr φi : Space (N * 3) → ℝ)
    (x : Space (N * 3)) :
    ‖cutState R Z φr φi x‖ ^ 2 = Real.exp (2 * jastrowCut R Z x) * sqSum φr φi x := by
  rw [cutState, Complex.sq_norm, Complex.normSq_add_mul_I, sqSum,
    show 2 * jastrowCut R Z x = jastrowCut R Z x + jastrowCut R Z x by ring, Real.exp_add]
  ring

lemma continuous_cutState (R : Fin K → R3) (Z : Fin K → ℝ) {φr φi : Space (N * 3) → ℝ}
    (hr : Continuous φr) (hi : Continuous φi) : Continuous (cutState R Z φr φi) := by
  have he := Real.continuous_exp.comp (continuous_jastrowCut' (N := N) R Z)
  unfold cutState
  exact (Complex.continuous_ofReal.comp (he.mul hr)).add
    ((Complex.continuous_ofReal.comp (he.mul hi)).mul continuous_const)

section Bounds

variable {φr φi : Space (N * 3) → ℝ} {C c : ℝ}

/-- The common weighted bound `C (W_re(x₀) + W_im(x₀))`. -/
noncomputable def wBound (C c : ℝ) (φr φi : Space (N * 3) → ℝ) (x₀ : Space (N * 3)) : ℝ :=
  C * (wInt c (gradSq φr) x₀ + wInt c (gradSq φi) x₀)

lemma wBound_nonneg (hC : 0 ≤ C) (x₀ : Space (N * 3)) : 0 ≤ wBound C c φr φi x₀ :=
  mul_nonneg hC (add_nonneg (wInt_nonneg c (gradSq_nonneg φr) x₀)
    (wInt_nonneg c (gradSq_nonneg φi) x₀))

lemma sqSum_le (hr : LocalBound φr C c) (hi : LocalBound φi C c) {x₀ x : Space (N * 3)}
    (hx : ‖x - x₀‖ ≤ 1) : sqSum φr φi x ≤ wBound C c φr φi x₀ := by
  have h1 := hr.bound x₀ x hx
  have h2 := hi.bound x₀ x hx
  have a1 := norm_nonneg (fderiv ℝ φr x)
  have a2 := norm_nonneg (fderiv ℝ φi x)
  have b1 : φr x * φr x ≤ (|φr x| + ‖fderiv ℝ φr x‖) ^ 2 := by
    nlinarith [abs_mul_abs_self (φr x), abs_nonneg (φr x)]
  have b2 : φi x * φi x ≤ (|φi x| + ‖fderiv ℝ φi x‖) ^ 2 := by
    nlinarith [abs_mul_abs_self (φi x), abs_nonneg (φi x)]
  unfold sqSum wBound
  linarith

/-- The derivative of `φ_re² + φ_im²`. -/
noncomputable def sqSumDeriv (φr φi : Space (N * 3) → ℝ) (x : Space (N * 3)) :
    Space (N * 3) →L[ℝ] ℝ :=
  (φr x • fderiv ℝ φr x + φr x • fderiv ℝ φr x) + (φi x • fderiv ℝ φi x + φi x • fderiv ℝ φi x)

lemma hasFDerivAt_sqSum (hr : ContDiff ℝ 1 φr) (hi : ContDiff ℝ 1 φi) (x : Space (N * 3)) :
    HasFDerivAt (sqSum φr φi) (sqSumDeriv φr φi x) x := by
  have dr := (hr.differentiable one_ne_zero x).hasFDerivAt
  have di := (hi.differentiable one_ne_zero x).hasFDerivAt
  exact (dr.mul dr).add (di.mul di)

lemma norm_sqSumDeriv_le (hr : LocalBound φr C c) (hi : LocalBound φi C c)
    {x₀ x : Space (N * 3)} (hx : ‖x - x₀‖ ≤ 1) :
    ‖sqSumDeriv φr φi x‖ ≤ wBound C c φr φi x₀ := by
  have h1 := hr.bound x₀ x hx
  have h2 := hi.bound x₀ x hx
  have a1 := norm_nonneg (fderiv ℝ φr x)
  have a2 := norm_nonneg (fderiv ℝ φi x)
  have e1 : ‖φr x • fderiv ℝ φr x + φr x • fderiv ℝ φr x‖ ≤ 2 * (|φr x| * ‖fderiv ℝ φr x‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]; linarith
  have e2 : ‖φi x • fderiv ℝ φi x + φi x • fderiv ℝ φi x‖ ≤ 2 * (|φi x| * ‖fderiv ℝ φi x‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]; linarith
  have b1 : 2 * (|φr x| * ‖fderiv ℝ φr x‖) ≤ (|φr x| + ‖fderiv ℝ φr x‖) ^ 2 := by
    nlinarith [sq_nonneg (|φr x| - ‖fderiv ℝ φr x‖)]
  have b2 : 2 * (|φi x| * ‖fderiv ℝ φi x‖) ≤ (|φi x| + ‖fderiv ℝ φi x‖) ^ 2 := by
    nlinarith [sq_nonneg (|φi x| - ‖fderiv ℝ φi x‖)]
  unfold sqSumDeriv wBound
  refine (norm_add_le _ _).trans ?_
  linarith

lemma abs_sqSum_sub_le (hr : LocalBound φr C c) (hi : LocalBound φi C c)
    {x₀ x : Space (N * 3)} (hx : ‖x - x₀‖ ≤ 1) :
    |sqSum φr φi x - sqSum φr φi x₀| ≤ wBound C c φr φi x₀ * ‖x - x₀‖ := by
  have := (convex_closedBall x₀ 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := sqSum φr φi) (f' := sqSumDeriv φr φi) (C := wBound C c φr φi x₀)
    (fun z _ => (hasFDerivAt_sqSum hr.contDiff hi.contDiff z).hasFDerivWithinAt)
    (fun z hz => norm_sqSumDeriv_le hr hi (by rwa [mem_closedBall, dist_eq_norm] at hz))
    (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall, dist_eq_norm])
  rwa [Real.norm_eq_abs] at this

variable (R : Fin K → R3) (Z : Fin K → ℝ)

/-- The bound `e^{2F_c} ≤ B`. -/
noncomputable def expBound : ℝ := Real.exp (2 * (2 * ∑ q, |(molTerms (N := N) R Z q).coef|))

lemma exp_two_jastrowCut_le (x : Space (N * 3)) :
    Real.exp (2 * jastrowCut R Z x) ≤ expBound (N := N) R Z := by
  refine Real.exp_le_exp.mpr ?_
  have := abs_jastrowCut_le (N := N) R Z x
  have := le_abs_self (jastrowCut R Z x)
  linarith

/-- **Pointwise bounds for `|ψ̃|²`** near `x₀`: size and Lipschitz-type bound by the weighted
integral. -/
lemma cutState_bounds (hr : LocalBound φr C c) (hi : LocalBound φi C c) (hC : 0 ≤ C) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x x' : Space (N * 3),
      |jastrowCut R Z x - jastrowCut R Z x'| ≤ L * ‖x - x'‖)
    {x₀ x : Space (N * 3)} (hx : ‖x - x₀‖ ≤ 1) :
    |‖cutState R Z φr φi x‖ ^ 2| ≤ expBound (N := N) R Z * (2 * L + 1) * wBound C c φr φi x₀ ∧
      |‖cutState R Z φr φi x‖ ^ 2 - ‖cutState R Z φr φi x₀‖ ^ 2| ≤
        ‖x - x₀‖ * (expBound (N := N) R Z * (2 * L + 1) * wBound C c φr φi x₀) := by
  rw [norm_cutState_sq, norm_cutState_sq]
  set B := expBound (N := N) R Z
  set W := wBound C c φr φi x₀
  have hW : 0 ≤ W := wBound_nonneg hC x₀
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hS := sqSum_le hr hi hx
  have hS0 := sqSum_nonneg φr φi x
  have hS00 := sqSum_nonneg φr φi x₀
  have heB := exp_two_jastrowCut_le (N := N) R Z x
  have heB0 := exp_two_jastrowCut_le (N := N) R Z x₀
  have he0 := (Real.exp_pos (2 * jastrowCut R Z x)).le
  have he00 := (Real.exp_pos (2 * jastrowCut R Z x₀)).le
  have hd := abs_sqSum_sub_le hr hi hx
  have hn := norm_nonneg (x - x₀)
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg he0 hS0)]
    calc Real.exp (2 * jastrowCut R Z x) * sqSum φr φi x ≤ B * W := mul_le_mul heB hS hS0 hB
      _ ≤ B * (2 * L + 1) * W := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith) hB
  · have hM : ∀ z : Space (N * 3),
        2 * jastrowCut R Z z ≤ 2 * (2 * ∑ q, |(molTerms (N := N) R Z q).coef|) := by
      intro z
      have := abs_jastrowCut_le (N := N) R Z z
      have := le_abs_self (jastrowCut R Z z)
      linarith
    have hexp : |Real.exp (2 * jastrowCut R Z x) - Real.exp (2 * jastrowCut R Z x₀)| ≤
        B * (2 * L * ‖x - x₀‖) := by
      refine (abs_exp_sub_exp_le (hM x) (hM x₀)).trans (mul_le_mul_of_nonneg_left ?_ hB)
      rw [← mul_sub, abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL x x₀) zero_le_two
    have split : Real.exp (2 * jastrowCut R Z x) * sqSum φr φi x -
        Real.exp (2 * jastrowCut R Z x₀) * sqSum φr φi x₀ =
        (Real.exp (2 * jastrowCut R Z x) - Real.exp (2 * jastrowCut R Z x₀)) * sqSum φr φi x +
          Real.exp (2 * jastrowCut R Z x₀) * (sqSum φr φi x - sqSum φr φi x₀) := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_nonneg he00]
    calc _ ≤ B * (2 * L * ‖x - x₀‖) * W + B * (W * ‖x - x₀‖) :=
          add_le_add (mul_le_mul hexp hS hS0 (by positivity)) (mul_le_mul heB0 hd
            (abs_nonneg _) hB)
      _ = ‖x - x₀‖ * (B * (2 * L + 1) * W) := by ring

end Bounds

/-! ### The cusp for almost every choice of the other electrons -/

lemma differentiableAt_jastrowRestN (R : Fin K → R3) (Z : Fin K → ℝ) {i : Fin N} {k : Fin K}
    {X : Space (N * 3)} (hN : ∀ j k', (j, k') ≠ (i, k) → pos j X ≠ R k')
    (hE : ∀ p : ElecPair N, pos p.1.1 X ≠ pos p.1.2 X) :
    DifferentiableAt ℝ (jastrowRestN R Z i k) X := by
  unfold jastrowRestN
  refine (DifferentiableAt.neg ?_).add ((DifferentiableAt.fun_sum fun p _ =>
    differentiableAt_normPos_pair (hE p)).const_mul _)
  refine DifferentiableAt.fun_sum fun q _ => ?_
  by_cases hq : q = (i, k)
  · simp only [hq, ↓reduceIte]; exact differentiableAt_const _
  · simp only [hq, ↓reduceIte]
    exact (differentiableAt_normPos_sub (hN q.1 q.2 hq)).const_mul _

lemma continuous_jastrowRestN (R : Fin K → R3) (Z : Fin K → ℝ) (i : Fin N) (k : Fin K) :
    Continuous (jastrowRestN (N := N) R Z i k) := by
  unfold jastrowRestN
  refine (continuous_finsetSum _ fun q _ => ?_).neg.add
    ((continuous_finsetSum _ fun p _ => continuous_normPos_pair _ _).const_mul _)
  by_cases hq : q = (i, k)
  · simp only [hq, ↓reduceIte]; exact continuous_const
  · simp only [hq, ↓reduceIte]; exact (continuous_normPos_sub _ _).const_mul _

/-- **The density cusp of one configuration** (Kato's cusp for `|ψ̃|²`): at a configuration with
electron `i` at `R_k` and no other coalescence, the spherical average of `|ψ̃|²` over electron `i`
has right derivative `-2 Z_k |ψ̃|²`. -/
lemma cusp_normSq_cutState (R : Fin K → R3) (Z : Fin K → ℝ) {φr φi : Space (N * 3) → ℝ}
    (hr : ContDiff ℝ 1 φr) (hi : ContDiff ℝ 1 φi) {i : Fin N} {k : Fin K} {y : OtherSpace i}
    (hN : ∀ j k', (j, k') ≠ (i, k) → pos j (embedPos i (R k) y) ≠ R k')
    (hE : ∀ p : ElecPair N, pos p.1.1 (embedPos i (R k) y) ≠ pos p.1.2 (embedPos i (R k) y)) :
    HasDerivWithinAt (sphericalAvg (fun r => ‖cutState R Z φr φi (embedPos i r y)‖ ^ 2) (R k))
      (-2 * Z k * ‖cutState R Z φr φi (embedPos i (R k) y)‖ ^ 2) (Ici 0) 0 := by
  set X := embedPos i (R k) y
  set Φ : Space (N * 3) → ℝ := fun x =>
    Real.exp (2 * (jastrowCut R Z x - jastrow R Z x)) * sqSum φr φi x
  have hΦ : ContDiff ℝ 1 Φ :=
    ((contDiff_const.mul ((contDiff_jastrowCut_sub (N := N) R Z).of_le (by simp))).exp).mul
      ((hr.mul hr).add (hi.mul hi))
  have hfun : ∀ x, ‖cutState R Z φr φi x‖ ^ 2 = Real.exp (2 * jastrow R Z x) * Φ x := fun x => by
    rw [norm_cutState_sq, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have hm : ∀ r, embedPos i r y = setPos i r X := fun r => (setPos_embedPos i r (R k) y).symm
  have h := cusp_of_split (m := fun r => setPos i r X)
    ((contDiff_setPos i X).differentiable (by simp)) (by rw [← hm])
    (J := fun x => 2 * jastrow R Z x) (Jr := fun x => 2 * jastrowRestN R Z i k x) (c := -2 * Z k)
    (fun r => by
      show 2 * jastrow R Z (setPos i r X) = _
      rw [jastrow_eq_restN R Z i k, pos_setPos_self]
      ring)
    ((differentiableAt_jastrowRestN R Z hN hE).const_mul 2)
    ((continuous_jastrowRestN R Z i k).const_mul 2)
    (hΦ.differentiable one_ne_zero X) (Eventually.of_forall fun x => hΦ.continuous.continuousAt)
  have hfun' : (fun r => ‖cutState R Z φr φi (embedPos i r y)‖ ^ 2) =
      fun r => Real.exp (2 * jastrow R Z (setPos i r X)) * Φ (setPos i r X) := by
    funext r; rw [hm, hfun]
  rw [hfun', hfun]
  convert h using 1

/-! ### The density cusp -/

section Core

variable {R : Fin K → R3} {Z : Fin K → ℝ} {φr φi : Space (N * 3) → ℝ} {C c : ℝ}

/-- The dominating function `B (2L + 1) C (W_re + W_im)(a, y)` of the other coordinates. -/
noncomputable def densityDom (R : Fin K → R3) (Z : Fin K → ℝ) (L C c : ℝ)
    (φr φi : Space (N * 3) → ℝ) (i : Fin N) (a : R3) (y : OtherSpace i) : ℝ :=
  expBound (N := N) R Z * (2 * L + 1) * wBound C c φr φi (embedPos i a y)

lemma integrable_densityDom (hc : 0 < c) (hr : LocalBound φr C c) (hi : LocalBound φi C c)
    (L : ℝ) (i : Fin N) (a : R3) : Integrable (densityDom R Z L C c φr φi i a) := by
  unfold densityDom wBound
  exact (((integrable_wInt_embedPos hc hr.continuous_gradSq hr.integrable (gradSq_nonneg φr) i
    a).add (integrable_wInt_embedPos hc hi.continuous_gradSq hi.integrable
      (gradSq_nonneg φi) i a)).const_mul C).const_mul _

lemma densityDom_bounds (hr : LocalBound φr C c) (hi : LocalBound φi C c) (hC : 0 ≤ C) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x x' : Space (N * 3),
      |jastrowCut R Z x - jastrowCut R Z x'| ≤ L * ‖x - x'‖)
    (i : Fin N) (a : R3) (y : OtherSpace i) (r : R3) (hra : r ∈ closedBall a 1) :
    |‖cutState R Z φr φi (embedPos i r y)‖ ^ 2| ≤ densityDom R Z L C c φr φi i a y ∧
      |‖cutState R Z φr φi (embedPos i r y)‖ ^ 2 - ‖cutState R Z φr φi (embedPos i a y)‖ ^ 2| ≤
        ‖r - a‖ * densityDom R Z L C c φr φi i a y := by
  have hx : ‖embedPos i r y - embedPos i a y‖ ≤ 1 := by
    rw [norm_embedPos_sub, ← dist_eq_norm]; exact hra
  have h := cutState_bounds R Z hr hi hC hL0 hL hx
  rw [norm_embedPos_sub] at h
  exact h

/-- **Steiner's density cusp, core form** (K6.1). For `ψ̃ = e^{F_c} (φ_re + i φ_im)` with `φ_re`,
`φ_im` satisfying the conclusions of K6.0 and distinct nuclei, the density `ρ` is finite and
continuous, and `ρ̄_{R_k}'(0⁺) = -2 Z_k ρ(R_k)` for every nucleus. -/
theorem density_cusp_core (hR : Function.Injective R) (hc : 0 < c) (hC : 0 ≤ C)
    (hr : LocalBound φr C c) (hi : LocalBound φi C c) :
    Continuous (oneDensity (cutState (N := N) R Z φr φi)) ∧
      (∀ (i : Fin N) (r : R3),
        Integrable fun y : OtherSpace i => ‖cutState R Z φr φi (embedPos i r y)‖ ^ 2) ∧
      ∀ k, HasDerivWithinAt (sphericalAvg (oneDensity (cutState (N := N) R Z φr φi)) (R k))
        (-2 * Z k * oneDensity (cutState (N := N) R Z φr φi) (R k)) (Ici 0) 0 := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_jastrowCut (N := N) R Z
  set ψt := cutState (N := N) R Z φr φi
  have hψc : Continuous ψt := continuous_cutState R Z hr.contDiff.continuous hi.contDiff.continuous
  set H : (i : Fin N) → R3 → OtherSpace i → ℝ := fun i r y => ‖ψt (embedPos i r y)‖ ^ 2
  have hH : ∀ i, Continuous (Function.uncurry (H i)) := fun i =>
    (hψc.comp (continuous_embedPos i)).norm.pow 2
  have hD := fun i a => integrable_densityDom (R := R) (Z := Z) hc hr hi L i a
  have hb := fun i a y r hra => densityDom_bounds (R := R) (Z := Z) hr hi hC hL0 hL i a y r hra
  have hcont : ∀ i, Continuous fun r => ∫ y, H i r y :=
    fun i => continuous_integral_of_locally_dominated (hH i) fun a =>
      ⟨_, hD i a, fun y r hra => (hb i a y r hra).1⟩
  have hint : ∀ i r, Integrable (H i r) := fun i r =>
    integrable_of_dominated (hH i) (hD i r) fun y =>
      (hb i r y r (mem_closedBall_self zero_le_one)).1
  have hρ : oneDensity ψt = fun r => ∑ i, ∫ y, H i r y := rfl
  refine ⟨?_, hint, fun k => ?_⟩
  · rw [hρ]; exact continuous_finsetSum _ fun i _ => hcont i
  have hcusp : ∀ i, HasDerivWithinAt (sphericalAvg (fun r => ∫ y, H i r y) (R k))
      (-2 * Z k * ∫ y, H i (R k) y) (Ici 0) 0 := fun i => by
    refine hasDerivWithinAt_sphericalAvg_integral (hH i) (hD i (R k))
      (fun y r hra => (hb i (R k) y r hra).1) (fun y r hra => (hb i (R k) y r hra).2) ?_
    filter_upwards [ae_noCoalescence (N := N) hR i k] with y hy
    exact cusp_normSq_cutState R Z hr.contDiff hi.contDiff hy.1 hy.2
  have hsum : sphericalAvg (oneDensity ψt) (R k) =
      fun t => ∑ i, sphericalAvg (fun r => ∫ y, H i r y) (R k) t := by
    funext t
    rw [hρ]
    exact sphericalAvg_finset_sum _ (fun i _ => hcont i) _ _
  rw [hsum, hρ]
  simp only
  rw [Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum fun i _ => hcusp i

/-- For almost every choice of the other electrons, the configuration with electron `i` at
`r₀ ∉ {R_k}` has no coalescence at all. -/
lemma ae_regPt_embedPos {R : Fin K → R3} (Z : Fin K → ℝ) (i : Fin N) {r₀ : R3}
    (hr₀ : ∀ k, r₀ ≠ R k) : ∀ᵐ y : OtherSpace i, RegPt (molTerms R Z) (embedPos i r₀ y) := by
  have hA : ∀ᵐ y : OtherSpace i, ∀ j : Fin N, ∀ k : Fin K, j ≠ i →
      pos j (embedPos i r₀ y) ≠ R k := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
    by_cases hj : j = i
    · exact ae_of_all _ fun _ h => absurd hj h
    · filter_upwards [ae_pos_embedPos_ne hj r₀ (R k)] with y hy _ using hy
  have hA' : ∀ᵐ y : OtherSpace i, ∀ j : Fin N, j ≠ i → pos j (embedPos i r₀ y) ≠ r₀ := by
    rw [ae_all_iff]; intro j
    by_cases hj : j = i
    · exact ae_of_all _ fun _ h => absurd hj h
    · filter_upwards [ae_pos_embedPos_ne hj r₀ r₀] with y hy _ using hy
  have hB : ∀ᵐ y : OtherSpace i, ∀ p : ElecPair N, p.1.1 ≠ i → p.1.2 ≠ i →
      pos p.1.1 (embedPos i r₀ y) ≠ pos p.1.2 (embedPos i r₀ y) := by
    rw [ae_all_iff]; intro p
    by_cases h1 : p.1.1 = i
    · exact ae_of_all _ fun _ h => absurd h1 h
    by_cases h2 : p.1.2 = i
    · exact ae_of_all _ fun _ _ h => absurd h2 h
    filter_upwards [ae_pos_embedPos_ne_pos h1 h2 p.2.ne r₀] with y hy _ _ using hy
  filter_upwards [hA, hA', hB] with y hA hA' hB
  rw [regPt_molTerms_iff]
  refine ⟨fun j k => ?_, fun p => ?_⟩
  · by_cases hj : j = i
    · rw [hj, pos_embedPos_self]; exact hr₀ k
    · exact hA j k hj
  · by_cases h1 : p.1.1 = i
    · rw [h1, pos_embedPos_self]
      exact (hA' _ fun h => p.2.ne (h1.trans h.symm)).symm
    by_cases h2 : p.1.2 = i
    · rw [h2, pos_embedPos_self]; exact hA' _ h1
    exact hB p h1 h2

lemma differentiableAt_embedPos (i : Fin N) (y : OtherSpace i) (r : R3) :
    DifferentiableAt ℝ (fun r => embedPos i r y) r := by
  have h : (fun r => embedPos i r y) =
      fun r => ContinuousLinearMap.adjoint (posCLM i) r + otherAdj i y := by
    funext r; rw [adjoint_posCLM]; rfl
  rw [h]
  exact (ContinuousLinearMap.adjoint (posCLM i)).differentiableAt.add_const _

/-- **The density is differentiable off the nuclei, core form** (D1). -/
theorem differentiableAt_oneDensity_core (hc : 0 < c) (hC : 0 ≤ C) (hr : LocalBound φr C c)
    (hi : LocalBound φi C c) {r₀ : R3} (hr₀ : ∀ k, r₀ ≠ R k) :
    DifferentiableAt ℝ (oneDensity (cutState (N := N) R Z φr φi)) r₀ := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_jastrowCut (N := N) R Z
  have hψc := continuous_cutState R Z hr.contDiff.continuous hi.contDiff.continuous
  have hΦ : ContDiff ℝ 1 (sqSum φr φi) := (hr.contDiff.mul hr.contDiff).add
    (hi.contDiff.mul hi.contDiff)
  have hρ : oneDensity (cutState (N := N) R Z φr φi) =
      fun r => ∑ i, ∫ y : OtherSpace i, ‖cutState R Z φr φi (embedPos i r y)‖ ^ 2 := rfl
  rw [hρ]
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have hb := fun y r hra => densityDom_bounds (R := R) (Z := Z) hr hi hC hL0 hL i r₀ y r hra
  refine differentiableAt_integral_of_dominated ((hψc.comp (continuous_embedPos i)).norm.pow 2)
    (integrable_densityDom (R := R) (Z := Z) hc hr hi L i r₀)
    (fun y => (hb y r₀ (mem_closedBall_self zero_le_one)).1) (fun y r hra => (hb y r hra).2) ?_
  filter_upwards [ae_regPt_embedPos (N := N) Z i hr₀] with y hy
  have hF : DifferentiableAt ℝ (jastrowCut (N := N) R Z) (embedPos i r₀ y) :=
    (contDiffAt_termSum (molTerms R Z) hy fun q =>
      (contDiff_cutProfile (n := 2)).contDiffAt).differentiableAt (by norm_num)
  have hfun : (fun r => ‖cutState R Z φr φi (embedPos i r y)‖ ^ 2) =
      fun r => Real.exp (2 * jastrowCut R Z (embedPos i r y)) * sqSum φr φi (embedPos i r y) := by
    funext r; exact norm_cutState_sq R Z φr φi _
  rw [hfun]
  have he := differentiableAt_embedPos i y r₀
  exact ((hF.comp r₀ he).const_mul 2).exp.mul
    ((hΦ.differentiable one_ne_zero _).comp r₀ he)

end Core

end QM.Schrodinger.Kato
