/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Adiabatic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Coupled Born–Oppenheimer dynamics on a finite nuclear lattice

## Main results

* `compression` identifies the potential surface and overlap-weighted nuclear hopping.
* `berry_gauge` gives the change of hopping under local phase choices.
* `born_oppenheimer` and `heavy_mass_limit` compare the propagators in operator norm.
* `physical_time` gives a uniform wave-packet error bound up to the nuclear mass.
-/

namespace QM.Finite
namespace BornOppenheimer
open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

section Comparison

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private lemma comp_deriv {f : ℝ → F →L[ℂ] G} {g : ℝ → E →L[ℂ] F}
    {A : F →L[ℂ] G} {B : E →L[ℂ] F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f A s t) (hg : HasDerivWithinAt g B s t) :
    HasDerivWithinAt (fun u => (f u).comp (g u)) (A.comp (g t) + (f t).comp B) s t := by
  let L := (ContinuousLinearMap.restrictScalarsL ℂ (E →L[ℂ] F) (E →L[ℂ] G) ℝ ℝ).comp
    ((ContinuousLinearMap.compL ℂ E F G).restrictScalars ℝ)
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := L) hf hg

variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [CompleteSpace E] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private lemma compare_deriv {H : F →L[ℂ] F} {D : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ε : ℝ} {U : ℝ → F →L[ℂ] F} {V : ℝ → E →L[ℂ] E}
    (hU : IsPropagator (fun _ => H) ε U) (hV : IsPropagator (fun _ => D) ε V)
    (J : E →L[ℂ] F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => ((star (U s)).comp J).comp (V s))
      ((I / ε) • (((star (U t)).comp (H.comp J - J.comp D)).comp (V t))) (Icc 0 1) t := by
  have hu := (hU.2 t ht).star
  rw [star_mul, star_gen hH] at hu
  have hc : HasDerivWithinAt (fun _ : ℝ => J) 0 (Icc 0 1) t :=
    (hasDerivAt_const t J).hasDerivWithinAt
  have hh := comp_deriv (comp_deriv hu hc) (hV.2 t ht)
  convert hh using 1
  ext x
  simp [mul_apply_eq_comp, sub_eq_add_neg]

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private lemma sandwich {A : F →L[ℂ] F} {B : E →L[ℂ] E}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (J : E →L[ℂ] F) :
    ‖(A.comp J).comp B‖ ≤ ‖J‖ := by
  calc
    _ ≤ ‖A.comp J‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * ‖J‖) * 1 := by
      gcongr
      exact (A.opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    _ = _ := by ring

/-- Duhamel bound between propagators on different Hilbert spaces. -/
theorem comparison {H : F →L[ℂ] F} {D : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D) {ε : ℝ} (he : 0 < ε)
    {U : ℝ → F →L[ℂ] F} {V : ℝ → E →L[ℂ] E}
    (hU : IsPropagator (fun _ => H) ε U) (hV : IsPropagator (fun _ => D) ε V)
    (J : E →L[ℂ] F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t).comp J - J.comp (V t)‖ ≤ ε⁻¹ * ‖H.comp J - J.comp D‖ := by
  have hu {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := propagator_mem_unitary (fun _ => hH) hU hs
  have hv {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := propagator_mem_unitary (fun _ => hD) hV hs
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => compare_deriv hH hU hV J hs) (C := ε⁻¹ * ‖H.comp J - J.comp D‖)
    (fun s hs => by
      rw [norm_smul]
      simp only [norm_div, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos he, one_div]
      exact mul_le_mul_of_nonneg_left (sandwich
        (norm_le_one_of_mem_unitary (Unitary.star_mem (hu (Ico_subset_Icc_self hs))))
        (norm_le_one_of_mem_unitary (hv (Ico_subset_Icc_self hs))) _) (by positivity)) t ht
  simp only [hU.1, hV.1, star_one,
    sub_zero] at h
  let R := ((star (U t)).comp J).comp (V t) - J
  have e : (U t).comp R = J.comp (V t) - (U t).comp J := by
    have hh := (Unitary.mem_iff.mp (hu ht)).2
    unfold R
    rw [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, hh]
    rfl
  calc
    _ = ‖(U t).comp R‖ := by rw [e, norm_sub_rev]
    _ ≤ 1 * ‖R‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_one_of_mem_unitary (hu ht)) (norm_nonneg _))
    _ ≤ _ := by rw [one_mul]; exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)

end Comparison
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

abbrev Space (n : Type*) := EuclideanSpace ℂ n

/-- A rectangular matrix acting between the nuclear and coupled spaces. -/
def op : Matrix m n ℂ ≃ₗ[ℂ] (Space n →L[ℂ] Space m) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

omit [DecidableEq m] in
theorem op_mul (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    op (A * B) = (op A).comp (op B) := by
  ext1 x
  congrm WithLp.toLp 2 ($(Matrix.toLin'_mul A B) x)

theorem op_self {A : Matrix m m ℂ} (ha : A.IsHermitian) : IsSelfAdjoint (op A) := by
  exact ha.isSelfAdjoint.map (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ))

/-- Bare intertwining and the first-order correction equation. -/
structure Reduction (H K : Matrix m m ℂ) (D B : Matrix n n ℂ) (J X : Matrix m n ℂ) : Prop where
  bare : H * J = J * D
  correct : H * X - X * D = J * B - K * J

def scaled (H K : Matrix m m ℂ) (ε : ℝ) := H + (ε : ℂ) • K

variable {H K : Matrix m m ℂ} {D B : Matrix n n ℂ} {J X : Matrix m n ℂ}

omit [DecidableEq m] [DecidableEq n] in
theorem residual (r : Reduction H K D B J X) (ε : ℝ) :
    scaled H K ε * (J + (ε : ℂ) • X) - (J + (ε : ℂ) • X) * scaled D B ε =
      ((ε : ℂ)^2) • (K * X - X * B) := by
  have he : H * X = J * B - K * J + X * D := sub_eq_iff_eq_add.mp r.correct
  simp only [scaled, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, r.bare,
    he, smul_add, smul_sub, smul_smul, sq]
  abel

omit [Fintype m] [DecidableEq m] in
theorem scaled_hermitian (hH : H.IsHermitian) (hK : K.IsHermitian) (ε : ℝ) :
    (scaled H K ε).IsHermitian :=
  hH.add (hK.smul (by simp [IsSelfAdjoint]))

/-- The comparison constant is independent of mass and elapsed slow time. -/
def cost (K : Matrix m m ℂ) (B : Matrix n n ℂ) (X : Matrix m n ℂ) :=
  2 * ‖X‖ + ‖K * X - X * B‖

theorem Reduction.estimate (r : Reduction H K D B J X)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hD : D.IsHermitian) (hB : B.IsHermitian)
    {ε : ℝ} (he : 0 < ε)
    {U : ℝ → Space m →L[ℂ] Space m} {V : ℝ → Space n →L[ℂ] Space n}
    (hU : IsPropagator (fun _ => op (scaled H K ε)) ε U)
    (hV : IsPropagator (fun _ => op (scaled D B ε)) ε V)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t).comp (op J) - (op J).comp (V t)‖ ≤ ε * cost K B X := by
  let W := J + (ε : ℂ) • X
  have ha := op_self (scaled_hermitian hH hK ε)
  have hb := op_self (scaled_hermitian hD hB ε)
  have hc := comparison ha hb he hU hV (op W) ht
  rw [← op_mul, ← op_mul, ← map_sub, residual r, map_smul, norm_smul, norm_pow,
    norm_real, Real.norm_eq_abs, abs_of_pos he] at hc
  have hu := norm_le_one_of_mem_unitary (propagator_mem_unitary (fun _ => ha) hU ht)
  have hv := norm_le_one_of_mem_unitary (propagator_mem_unitary (fun _ => hb) hV ht)
  have hn : ‖op W - op J‖ = ε * ‖X‖ := by
    unfold W
    rw [map_add, add_sub_cancel_left, map_smul, norm_smul, norm_real, Real.norm_eq_abs,
      abs_of_pos he]
    rfl
  have hl := (U t).opNorm_comp_le (op W - op J)
  have hr := (op W - op J).opNorm_comp_le (V t)
  rw [ContinuousLinearMap.comp_sub, hn] at hl
  rw [ContinuousLinearMap.sub_comp, hn] at hr
  have hl' := hl.trans (mul_le_of_le_one_left (by positivity) hu)
  have hr' := hr.trans (mul_le_of_le_one_right (by positivity) hv)
  rw [norm_sub_rev] at hl'
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((U t).comp (op W)) _).trans ?_
  refine (add_le_add hl' ((norm_sub_le_norm_sub_add_norm_sub _ ((op W).comp (V t)) _).trans
    (add_le_add hc hr'))).trans ?_
  unfold cost
  rw [show ‖op (K * X - X * B)‖ = ‖K * X - X * B‖ from rfl]
  exact le_of_eq (by field_simp; ring)
section Band

variable {q a : Type*} [Fintype q] [Fintype a] [DecidableEq q] [DecidableEq a]

/-- Injection into one electronic level in local eigenvector coordinates. -/
def includeBand (q : Type*) [DecidableEq q] (b : a) : Matrix (q × a) q ℂ :=
  fun p x => if p = (x,b) then 1 else 0

/-- Energies of all electronic levels at fixed nuclear sites. -/
def levels (E : q × a → ℝ) := diagonal fun p => (E p : ℂ)

/-- Potential surface for the selected level. -/
def surface (E : q × a → ℝ) (b : a) := diagonal fun x => (E (x,b) : ℂ)

/-- Restriction of hopping in the local electronic frames to level b. -/
def bandBlock (K : Matrix (q × a) (q × a) ℂ) (b : a) : Matrix q q ℂ :=
  fun x y => K (x,b) (y,b)

/-- The off-band part of the dressed injection. -/
def dressing (E : q × a → ℝ) (K : Matrix (q × a) (q × a) ℂ) (b : a) :
    Matrix (q × a) q ℂ :=
  fun p y => if p.2 = b then 0 else K p (y,b) / (E (y,b) - (E p : ℂ))

omit [Fintype q] [Fintype a] in
private lemma levels_sa (E : q × a → ℝ) : (levels E).IsHermitian :=
  isHermitian_diagonal_iff.mpr fun i => by simp [IsSelfAdjoint]

omit [Fintype q] [Fintype a] [DecidableEq a] in
private lemma surface_sa (E : q × a → ℝ) (b : a) : (surface E b).IsHermitian :=
  isHermitian_diagonal_iff.mpr fun i => by simp [IsSelfAdjoint]

omit [Fintype q] [Fintype a] [DecidableEq q] [DecidableEq a] in
private lemma block_sa {K : Matrix (q × a) (q × a) ℂ} (hk : K.IsHermitian) (b : a) :
    (bandBlock K b).IsHermitian := by
  ext x y
  exact hk.apply (x,b) (y,b)

omit [Fintype m] [DecidableEq m] in
private lemma mul_include (A : Matrix m (q × a) ℂ)
    (b : a) (i : m) (x : q) :
    (A * includeBand q b) i x = A i (x,b) := by
  simp [Matrix.mul_apply, includeBand]

theorem band_reduction (E : q × a → ℝ) (K : Matrix (q × a) (q × a) ℂ) (b : a)
    (gap : ∀ p : q × a, p.2 ≠ b → ∀ y, K p (y,b) ≠ 0 → E p ≠ E (y,b)) :
    Reduction (levels E) K (surface E b) (bandBlock K b) (includeBand q b) (dressing E K b) := by
  constructor
  · ext p y
    rw [levels, surface, diagonal_mul, mul_diagonal]
    unfold includeBand
    split <;> simp_all
  · ext ⟨x,i⟩ y
    rw [Matrix.sub_apply, Matrix.sub_apply, levels, surface, diagonal_mul, mul_diagonal,
      mul_include]
    by_cases hi : i = b
    · subst i
      simp [dressing, Matrix.mul_apply, includeBand, bandBlock]
    · have h0 : (includeBand q b * bandBlock K b) (x,i) y = 0 := by
        simp [Matrix.mul_apply, includeBand, hi]
      rw [h0]
      by_cases hk : K (x,i) (y,b) = 0
      · simp [dressing, hi, hk]
      have hd : (E (y,b) : ℂ) - E (x,i) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (gap (x,i) hi y hk).symm)
      simp only [dressing, hi, ite_false]
      field_simp
      ring

/-- Electronic eigenframes at the nuclear sites. -/
def frame (W : q → Matrix a a ℂ) : Matrix (q × a) (q × a) ℂ :=
  fun p r => if p.1 = r.1 then W p.1 p.2 r.2 else 0

/-- Nuclear kinetic energy tensored with the electronic identity. -/
def kinetic (a : Type*) [DecidableEq a] (T : Matrix q q ℂ) : Matrix (q × a) (q × a) ℂ :=
  fun p r => if p.2 = r.2 then T p.1 r.1 else 0

variable (E : q × a → ℝ) (W : q → Matrix a a ℂ) (T : Matrix q q ℂ) (b : a)

/-- Electronic Hamiltonian in a fixed basis. -/
def electronic := frame W * levels E * (frame W)ᴴ

/-- Nuclear hopping expressed in the moving electronic basis. -/
def hopping := (frame W)ᴴ * kinetic a T * frame W

/-- The selected electronic eigenvector at each site embeds nuclear amplitudes. -/
def embed := frame W * includeBand q b

/-- Parallel transport factor including the modulus of the electronic overlap. -/
def overlap (x y : q) : ℂ := ∑ i, star (W x i b) * W y i b

/-- The effective kinetic matrix includes the discrete Berry connection. -/
def berry : Matrix q q ℂ := fun x y => T x y * overlap W b x y

theorem frame_unitary (hw : ∀ x, W x ∈ unitaryGroup a ℂ) :
    frame W ∈ unitaryGroup (q × a) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext ⟨x,i⟩ ⟨y,j⟩
  have h := congrArg (fun A : Matrix a a ℂ => A i j) (mem_unitaryGroup_iff'.mp (hw x))
  rw [star_eq_conjTranspose] at h
  by_cases he : x = y
  · subst y
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, frame, Matrix.one_apply,
      apply_ite star, ite_mul] using h
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, frame, he, Ne.symm he,
      apply_ite star, ite_mul]

omit [Fintype q] [Fintype a] [DecidableEq q] in
theorem kinetic_sa (hT : T.IsHermitian) : (kinetic a T).IsHermitian := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [kinetic, conjTranspose_apply, apply_ite star, star_zero, hT.apply, eq_comm]

theorem electronic_sa : (electronic E W).IsHermitian := by
  unfold electronic IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (levels_sa E).eq,
    Matrix.mul_assoc]

theorem hopping_sa (hT : T.IsHermitian) : (hopping W T).IsHermitian := by
  unfold hopping IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (kinetic_sa (a := a) T hT).eq, Matrix.mul_assoc]

theorem hopping_entry (x y : q) (i j : a) :
    hopping W T (x,i) (y,j) = T x y * ∑ k, star (W x k i) * W y k j := by
  have aux (k : a) (z : q) :
      ((frame W)ᴴ * kinetic a T) (x,i) (z,k) = star (W x k i) * T x z := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, frame, kinetic,
      apply_ite star, ite_mul, mul_ite]
  rw [hopping, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [aux, frame, mul_ite, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem berry_eq : berry W T b = bandBlock (hopping W T) b := by
  ext x y
  exact (hopping_entry W T x y b b).symm

theorem embed_isometry (hw : ∀ x, W x ∈ unitaryGroup a ℂ) :
    (embed W b)ᴴ * embed W b = 1 := by
  have hu := mem_unitaryGroup_iff'.mp (frame_unitary W hw)
  rw [star_eq_conjTranspose] at hu
  unfold embed
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (frame W)ᴴ, hu, Matrix.one_mul]
  ext x y
  rw [mul_include]
  simp [includeBand, Matrix.one_apply, eq_comm]
omit [DecidableEq a] in
/-- Changing the phases of the selected eigenvectors conjugates the effective hopping. -/
theorem berry_gauge (W' : q → Matrix a a ℂ) (z : q → ℂ)
    (hz : ∀ x i, W' x i b = W x i b * z x) :
    berry W' T b = (diagonal z)ᴴ * berry W T b * diagonal z := by
  ext x y
  rw [mul_diagonal, diagonal_conjTranspose, diagonal_mul]
  simp only [berry, overlap, hz, Pi.star_apply, star_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Nonresonance is needed only for transitions coupled to the chosen band. -/
def Separated : Prop :=
  ∀ p : q × a, p.2 ≠ b → ∀ y, hopping W T p (y,b) ≠ 0 → E p ≠ E (y,b)

def correction := frame W * dressing E (hopping W T) b

private lemma frame_left (hw : ∀ x, W x ∈ unitaryGroup a ℂ) :
    (frame W)ᴴ * frame W = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (frame_unitary W hw)

private lemma frame_right (hw : ∀ x, W x ∈ unitaryGroup a ℂ) :
    frame W * (frame W)ᴴ = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (frame_unitary W hw)

private lemma electronic_frame (hw : ∀ x, W x ∈ unitaryGroup a ℂ) :
    electronic E W * frame W = frame W * levels E := by
  rw [electronic, Matrix.mul_assoc, frame_left W hw, Matrix.mul_one]

private lemma kinetic_frame (hw : ∀ x, W x ∈ unitaryGroup a ℂ) :
    kinetic a T * frame W = frame W * hopping W T := by
  rw [hopping, ← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_right W hw, Matrix.one_mul]

theorem coupled_reduction (hw : ∀ x, W x ∈ unitaryGroup a ℂ) (gap : Separated E W T b) :
    Reduction (electronic E W) (kinetic a T) (surface E b) (berry W T b)
      (embed W b) (correction E W T b) := by
  have r := band_reduction E (hopping W T) b gap
  constructor
  · rw [embed, ← Matrix.mul_assoc, electronic_frame E W hw, Matrix.mul_assoc, r.bare,
      Matrix.mul_assoc]
  · rw [correction, embed, berry_eq, ← Matrix.mul_assoc, electronic_frame E W hw,
      ← Matrix.mul_assoc (kinetic a T), kinetic_frame W T hw]
    simp only [Matrix.mul_assoc, ← Matrix.mul_sub, r.correct]

/-- Full electron–nuclear Hamiltonian with inverse nuclear mass ε. -/
def full (ε : ℝ) := scaled (electronic E W) (kinetic a T) ε

/-- Nuclear Hamiltonian on the selected potential surface. -/
def effective (ε : ℝ) := scaled (surface E b) (berry W T b) ε

theorem compression (hw : ∀ x, W x ∈ unitaryGroup a ℂ) (ε : ℝ) :
    (embed W b)ᴴ * full E W T ε * embed W b = effective E W T b ε := by
  have h₁ : electronic E W * embed W b = embed W b * surface E b := by
    rw [embed, ← Matrix.mul_assoc, electronic_frame E W hw, Matrix.mul_assoc,
      Matrix.mul_assoc]
    ext p x
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [levels, surface, diagonal_mul, mul_diagonal]
    unfold includeBand
    split <;> simp_all
  have h₂ : (embed W b)ᴴ * kinetic a T * embed W b = berry W T b := by
    rw [embed, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (frame W)ᴴ,
      ← Matrix.mul_assoc _ (frame W), berry_eq]
    ext x y
    rw [Matrix.mul_apply]
    simp [mul_include, includeBand, bandBlock, hopping, ite_mul]
  rw [full, effective, scaled, scaled, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, h₂, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, embed_isometry W b hw,
    Matrix.one_mul]
/-- Propagation on the slow interval [0,1], corresponding to physical times
up to 1/ε in units with ℏ = 1. -/
def Evolves (A : Matrix m m ℂ) (ε : ℝ) (U : ℝ → Space m →L[ℂ] Space m) :=
  IsPropagator (fun _ => op A) ε U

theorem exists_evolution (A : Matrix m m ℂ) (ε : ℝ) : ∃ U, Evolves A ε U :=
  exists_propagator continuous_const ε

/-- Uniform error on the full nuclear time scale. The constant works for every
initial nuclear wave packet and every positive inverse mass. -/
theorem born_oppenheimer (hw : ∀ x, W x ∈ unitaryGroup a ℂ) (hT : T.IsHermitian)
    (gap : Separated E W T b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ U V, Evolves (full E W T ε) ε U → Evolves (effective E W T b ε) ε V →
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(U t).comp (op (embed W b)) - (op (embed W b)).comp (V t)‖ ≤ ε * C := by
  refine ⟨cost (kinetic a T) (berry W T b) (correction E W T b),
    by unfold cost; positivity, ?_⟩
  intro ε he U V hu hv t ht
  have hb : (berry W T b).IsHermitian := by
    rw [berry_eq]
    exact block_sa (hopping_sa W T hT) b
  exact (coupled_reduction E W T b hw gap).estimate (electronic_sa E W)
    (kinetic_sa T hT) (surface_sa E b) hb he hu hv ht

/-- The error tends to zero even for observation times chosen separately
at each mass, provided the slow times lie in the unit interval. -/
theorem heavy_mass_limit (hw : ∀ x, W x ∈ unitaryGroup a ℂ) (hT : T.IsHermitian)
    (gap : Separated E W T b)
    (U : ℝ → ℝ → Space (q × a) →L[ℂ] Space (q × a))
    (V : ℝ → ℝ → Space q →L[ℂ] Space q)
    (hu : ∀ ε > 0, Evolves (full E W T ε) ε (U ε))
    (hv : ∀ ε > 0, Evolves (effective E W T b ε) ε (V ε))
    (t : ℝ → ℝ) (ht : ∀ ε > 0, t ε ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun ε => (U ε (t ε)).comp (op (embed W b)) -
      (op (embed W b)).comp (V ε (t ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := born_oppenheimer E W T b hw hT gap
  apply squeeze_zero_norm' (a := fun ε : ℝ => ε * C)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact hc ε he _ _ (hu ε he) (hv ε he) _ (ht ε he)
  · have hh : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hh.mul_const C
/-- Schrödinger evolution in physical time up to mass M. -/
def Physical (A : Matrix m m ℂ) (M : ℝ) (U : ℝ → Space m →L[ℂ] Space m) : Prop :=
  U 0 = 1 ∧ ∀ t ∈ Icc 0 M, HasDerivWithinAt U (((-I) • op A) * U t) (Icc 0 M) t

/-- For mass M the error is at most C/M on the entire physical interval [0,M].
Both propagators act on quantum nuclear wave packets. -/
theorem physical_time (hw : ∀ x, W x ∈ unitaryGroup a ℂ) (hT : T.IsHermitian)
    (gap : Separated E W T b) :
    ∃ C ≥ 0, ∀ M : ℝ, 0 < M →
      ∀ U V, Physical (full E W T M⁻¹) M U → Physical (effective E W T b M⁻¹) M V →
        ∀ t ∈ Icc 0 M, ∀ ψ : Space q, ‖ψ‖ = 1 →
          ‖U t (op (embed W b) ψ) - op (embed W b) (V t ψ)‖ ≤ C / M := by
  obtain ⟨C,hC,hc⟩ := born_oppenheimer E W T b hw hT gap
  refine ⟨C,hC,?_⟩
  intro M hm U V hu hv t ht ψ hn
  have hs : t / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hm.le, (div_le_one hm).mpr ht.2⟩
  have h := hc M⁻¹ (inv_pos.mpr hm) _ _
    (rescale_propagator (H := fun _ => op (full E W T M⁻¹)) hm hu.1 hu.2)
    (rescale_propagator (H := fun _ => op (effective E W T b M⁻¹)) hm hv.1 hv.2)
    _ hs
  rw [mul_div_cancel₀ t hm.ne', mul_comm, ← div_eq_mul_inv] at h
  have ha := ((U t).comp (op (embed W b)) - (op (embed W b)).comp (V t)).le_opNorm ψ
  rw [hn, mul_one] at ha
  exact ha.trans h

end Band
end
end BornOppenheimer
end QM.Finite
