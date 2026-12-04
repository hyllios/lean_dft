/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.Core.Basic

/-!
# Weak derivatives against a class of test functions

The weak derivatives with Dirichlet walls (`IsWD`, `Line/GroundState/H1/Weak`) and with Neumann walls
(`IsWDN`, `Line/GroundState/Neumann/Weak`) have the same definition and differ only in the class of test
functions. The proofs about them use only four properties of that class, collected in `TestFam`:
its members are `C¹`, it is closed under multiplication by `C¹` functions and under relabelling of
the particles, and it contains the `C¹` functions with compact support in the open cube.

* `TestFam`, `TestFam.all` (all `C¹` functions: Dirichlet walls), `TestFam.loc` (`C¹` functions
  supported in the open cube: interior weak derivatives).
* `IsWDT 𝒯 k Φ G`: `G` is the weak `k`-th derivative of `Φ` against the test class `𝒯`;
  `IsWDT.add`, `IsWDT.const_mul`, `IsWDT.sum`, `IsWDT.unique`, `IsWDT.congr_right`,
  `IsWDT.mul_C1` (the product rule with a `C¹` function), `IsWDT.mul_cutoff` (a cutoff supported
  in the open cube turns interior derivatives into Dirichlet ones); `dWT`: a chosen
  representative (`dWT_spec`, `dWT_ae_eq`).
* `H1T 𝒯`, `DomTS 𝒯 s` (the states of symmetry type `s`), `kinT 𝒯`: the state space and the
  kinetic energy for the test class `𝒯`; `H1W`, `DomWS`, `kinW` (Dirichlet) and `H1NW`, `DomNS`,
  `kinN` (Neumann) are their instances.
* `TestFam.HasChain`: the chain rule holds for the test class (`TestFam.hasChain_all`,
  `Line/GroundState/UCP/Chain`; `TestFam.hasChain_face`, `Line/GroundState/Neumann/Chain`).
* Helpers: `ae_bound_cont`, `memLp_cont`, `int_mul_cont`, `int_mul_L2`, `memLp_mul_cont`,
  `continuous_dk_of_C1`, `dk_mul`.
-/

open DFT.Continuum.General

open QM.Finite

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set

variable {n : ℕ}

/-! ### Functions on the cube -/

/-- Continuous functions are bounded on the cube. -/
lemma ae_bound_cont {f : Cfg n → ℝ} (hf : Continuous f) : ∃ C, ∀ᵐ x ∂μN n, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cubeC.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, (ae_restrict_mem measurableSet_cube).mono fun x hx => hC x (cube_subset hx)⟩

lemma memLp_cont {f : Cfg n → ℝ} (hf : Continuous f) : MemLp f 2 (μN n) := by
  obtain ⟨C, hC⟩ := ae_bound_cont hf
  exact MemLp.of_bound hf.aestronglyMeasurable C hC

/-- An `L²` function times a continuous function is integrable on the cube. -/
lemma int_mul_cont {Φ f : Cfg n → ℝ} (hΦ : MemLp Φ 2 (μN n)) (hf : Continuous f) :
    Integrable (fun x => Φ x * f x) (μN n) := by
  obtain ⟨C, hC⟩ := ae_bound_cont hf
  exact (hΦ.integrable one_le_two).mul_bdd hf.aestronglyMeasurable hC

lemma int_mul_L2 {Φ Ψ : Cfg n → ℝ} (hΦ : MemLp Φ 2 (μN n)) (hΨ : MemLp Ψ 2 (μN n)) :
    Integrable (fun x => Φ x * Ψ x) (μN n) :=
  hΦ.integrable_mul hΨ

lemma memLp_mul_cont {V Ψ : Cfg n → ℝ} (hV : Continuous V) (hΨ : MemLp Ψ 2 (μN n)) :
    MemLp (fun x => V x * Ψ x) 2 (μN n) := by
  obtain ⟨C, hC⟩ := ae_bound_cont hV
  refine hΨ.of_le_mul (c := C) (hV.aestronglyMeasurable.mul hΨ.aestronglyMeasurable) ?_
  filter_upwards [hC] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma continuous_dk_of_C1 {φ : Cfg n → ℝ} (hφ : ContDiff ℝ 1 φ) (k : Fin (n + 1)) :
    Continuous (dk k φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dk_mul {a b : Cfg n → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (k : Fin (n + 1)) (x : Cfg n) :
    dk k (fun y => a y * b y) x = a x * dk k b x + dk k a x * b x := by
  have h := fderiv_mul (ha x) (hb x)
  simp only [dk]
  rw [show (fun y => a y * b y) = a * b from rfl, h]
  simp [mul_comm]

/-! ### Test classes -/

/-- A class of test functions for the weak `k`-th derivatives on the cube. -/
structure TestFam (n : ℕ) where
  /-- The admissible test functions for the `k`-th derivative. -/
  T : Fin (n + 1) → (Cfg n → ℝ) → Prop
  c1 : ∀ {k φ}, T k φ → ContDiff ℝ 1 φ
  mul : ∀ {k θ φ}, ContDiff ℝ 1 θ → T k φ → T k (fun x => θ x * φ x)
  pm : ∀ (σ : Equiv.Perm (Fin (n + 1))) {k φ}, T k φ → T (σ⁻¹ k) (fun y => φ (pm σ⁻¹ y))
  cc : ∀ {k φ}, ContDiff ℝ 1 φ → tsupport φ ⊆ Cube n → T k φ

/-- All `C¹` functions: Dirichlet walls. -/
def TestFam.all (n : ℕ) : TestFam n where
  T _ φ := ContDiff ℝ 1 φ
  c1 h := h
  mul hθ hφ := hθ.mul hφ
  pm σ _ _ hφ := hφ.comp (contDiff_pm σ⁻¹)
  cc h _ := h

/-- The `C¹` functions with support in the open cube: interior weak derivatives. -/
def TestFam.loc (n : ℕ) : TestFam n where
  T _ φ := ContDiff ℝ 1 φ ∧ tsupport φ ⊆ Cube n
  c1 h := h.1
  mul hθ hφ := ⟨hθ.mul hφ.1, (tsupport_mul_subset_right).trans hφ.2⟩
  pm σ _ φ hφ := ⟨hφ.1.comp (contDiff_pm σ⁻¹), fun _ hy =>
    pm_mem_cube.1 (hφ.2 (tsupport_comp_subset_preimage φ (contDiff_pm (m := 0) σ⁻¹).continuous hy))⟩
  cc h hs := ⟨h, hs⟩

/-- `G` is the weak `k`-th derivative of `Φ` against the test class `𝒯`. -/
def IsWDT (𝒯 : TestFam n) (k : Fin (n + 1)) (Φ G : Cfg n → ℝ) : Prop :=
  MemLp G 2 (μN n) ∧ ∀ φ, 𝒯.T k φ → ∫ x, Φ x * dk k φ x ∂μN n = -∫ x, G x * φ x ∂μN n

namespace IsWDT

variable {𝒯 : TestFam n} {k : Fin (n + 1)} {Φ Ψ G H : Cfg n → ℝ}

lemma add (hΦ : MemLp Φ 2 (μN n)) (hΨ : MemLp Ψ 2 (μN n)) (hG : IsWDT 𝒯 k Φ G)
    (hH : IsWDT 𝒯 k Ψ H) : IsWDT 𝒯 k (fun x => Φ x + Ψ x) (fun x => G x + H x) := by
  refine ⟨hG.1.add hH.1, fun φ hφ => ?_⟩
  have hc := (𝒯.c1 hφ).continuous
  have hd := continuous_dk_of_C1 (𝒯.c1 hφ) k
  have e1 : ∫ x, (Φ x + Ψ x) * dk k φ x ∂μN n =
      ∫ x, Φ x * dk k φ x ∂μN n + ∫ x, Ψ x * dk k φ x ∂μN n := by
    rw [← integral_add (int_mul_cont hΦ hd) (int_mul_cont hΨ hd)]
    congr 1; funext x; ring
  have e2 : ∫ x, (G x + H x) * φ x ∂μN n = ∫ x, G x * φ x ∂μN n + ∫ x, H x * φ x ∂μN n := by
    rw [← integral_add (int_mul_cont hG.1 hc) (int_mul_cont hH.1 hc)]
    congr 1; funext x; ring
  rw [e1, e2, hG.2 φ hφ, hH.2 φ hφ]; ring

lemma const_mul (c : ℝ) (hG : IsWDT 𝒯 k Φ G) :
    IsWDT 𝒯 k (fun x => c * Φ x) (fun x => c * G x) := by
  refine ⟨hG.1.const_mul c, fun φ hφ => ?_⟩
  have e1 : ∫ x, c * Φ x * dk k φ x ∂μN n = c * ∫ x, Φ x * dk k φ x ∂μN n := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x, c * G x * φ x ∂μN n = c * ∫ x, G x * φ x ∂μN n := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, e2, hG.2 φ hφ]; ring

lemma sum {ι : Type*} (s : Finset ι) {Φs Gs : ι → Cfg n → ℝ}
    (hΦ : ∀ i ∈ s, MemLp (Φs i) 2 (μN n)) (hG : ∀ i ∈ s, IsWDT 𝒯 k (Φs i) (Gs i)) :
    MemLp (fun x => ∑ i ∈ s, Φs i x) 2 (μN n) ∧
      IsWDT 𝒯 k (fun x => ∑ i ∈ s, Φs i x) (fun x => ∑ i ∈ s, Gs i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by exact MemLp.zero, by exact MemLp.zero, fun φ _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ih' := ih (fun i hi => hΦ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hG i (Finset.mem_insert_of_mem hi))
    have h1 := hΦ a (Finset.mem_insert_self a s)
    exact ⟨by exact h1.add ih'.1, add h1 ih'.1 (hG a (Finset.mem_insert_self a s)) ih'.2⟩

/-- **Uniqueness of weak derivatives** (a.e. on the cube). -/
lemma unique (hG : IsWDT 𝒯 k Φ G) (hH : IsWDT 𝒯 k Φ H) : G =ᵐ[μN n] H := by
  have hint : Integrable (fun x => G x - H x) (μN n) :=
    (hG.1.integrable one_le_two).sub (hH.1.integrable one_le_two)
  have h0 : ∀ φ : Cfg n → ℝ, 𝒯.T k φ → ∫ x, φ x * (G x - H x) ∂μN n = 0 := by
    intro φ hφ
    have a := hG.2 φ hφ
    have b := hH.2 φ hφ
    have hc := (𝒯.c1 hφ).continuous
    have e : ∫ x, φ x * (G x - H x) ∂μN n = ∫ x, G x * φ x ∂μN n - ∫ x, H x * φ x ∂μN n := by
      rw [← integral_sub (int_mul_cont hG.1 hc) (int_mul_cont hH.1 hc)]
      congr 1; funext x; ring
    rw [e]; linarith
  have h := isOpen_cube.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => G x - H x)
    ((show IntegrableOn (fun x => G x - H x) (Cube n) volume from hint).locallyIntegrableOn)
    (fun g hg _ hsupp => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Cube n) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h), zero_smul]]
      exact h0 g (𝒯.cc (hg.of_le (by exact_mod_cast le_top)) hsupp))
  filter_upwards [(ae_restrict_iff' measurableSet_cube).2 h] with x hx
  exact sub_eq_zero.1 hx

lemma congr_right {G' : Cfg n → ℝ} (h : IsWDT 𝒯 k Φ G) (hG : G =ᵐ[μN n] G') :
    IsWDT 𝒯 k Φ G' := by
  refine ⟨h.1.ae_eq hG, fun φ hφ => ?_⟩
  rw [h.2 φ hφ]
  congr 1
  exact integral_congr_ae (by filter_upwards [hG] with x hx; rw [hx])

/-- The product rule, for a cutoff `ζ` that maps the test class `𝒯` into `𝒯'`. -/
private lemma mul_of_test {𝒯' : TestFam n} (h : IsWDT 𝒯' k Φ G) (hf : MemLp Φ 2 (μN n))
    {ζ : Cfg n → ℝ} (hζ : ContDiff ℝ 1 ζ) (hT : ∀ φ, 𝒯.T k φ → 𝒯'.T k (fun x => ζ x * φ x)) :
    IsWDT 𝒯 k (fun x => ζ x * Φ x) (fun x => ζ x * G x + dk k ζ x * Φ x) := by
  have hdζ := continuous_dk_of_C1 hζ k
  refine ⟨(memLp_mul_cont hζ.continuous h.1).add (memLp_mul_cont hdζ hf), fun φ hφ => ?_⟩
  have hφ1 := 𝒯.c1 hφ
  have hd := continuous_dk_of_C1 hφ1 k
  have h1 := h.2 _ (hT φ hφ)
  have hprod : ∀ x, dk k (fun y => ζ y * φ y) x = ζ x * dk k φ x + dk k ζ x * φ x :=
    dk_mul (hζ.differentiable one_ne_zero) (hφ1.differentiable one_ne_zero) k
  simp only [hprod] at h1
  have i1 : Integrable (fun x => Φ x * (ζ x * dk k φ x)) (μN n) :=
    int_mul_cont hf (hζ.continuous.mul hd)
  have i2 : Integrable (fun x => Φ x * (dk k ζ x * φ x)) (μN n) :=
    int_mul_cont hf (hdζ.mul hφ1.continuous)
  have i3 : Integrable (fun x => G x * (ζ x * φ x)) (μN n) :=
    int_mul_cont h.1 (hζ.continuous.mul hφ1.continuous)
  have e1 : ∫ x, Φ x * (ζ x * dk k φ x + dk k ζ x * φ x) ∂μN n =
      ∫ x, Φ x * (ζ x * dk k φ x) ∂μN n + ∫ x, Φ x * (dk k ζ x * φ x) ∂μN n := by
    rw [← integral_add i1 i2]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e1] at h1
  have e2 : ∫ x, ζ x * Φ x * dk k φ x ∂μN n = ∫ x, Φ x * (ζ x * dk k φ x) ∂μN n :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  have e3 : ∫ x, (ζ x * G x + dk k ζ x * Φ x) * φ x ∂μN n =
      ∫ x, G x * (ζ x * φ x) ∂μN n + ∫ x, Φ x * (dk k ζ x * φ x) ∂μN n := by
    rw [← integral_add i3 i2]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e2, e3]
  linarith

/-- **The product rule** with a `C¹` function. -/
lemma mul_C1 (h : IsWDT 𝒯 k Φ G) (hf : MemLp Φ 2 (μN n)) {ζ : Cfg n → ℝ}
    (hζ : ContDiff ℝ 1 ζ) :
    IsWDT 𝒯 k (fun x => ζ x * Φ x) (fun x => ζ x * G x + dk k ζ x * Φ x) :=
  mul_of_test h hf hζ fun _ hφ => 𝒯.mul hζ hφ

/-- **A cutoff supported in the open cube** turns interior weak derivatives (tests in
`C¹_c((0,1)ᴺ)`) into weak derivatives with Dirichlet walls (all `C¹` tests). -/
lemma mul_cutoff (h : IsWDT (TestFam.loc n) k Φ G) (hf : MemLp Φ 2 (μN n)) {ζ : Cfg n → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : tsupport ζ ⊆ Cube n) :
    IsWDT (TestFam.all n) k (fun x => ζ x * Φ x) (fun x => ζ x * G x + dk k ζ x * Φ x) :=
  mul_of_test h hf hζ fun φ hφ => show ContDiff ℝ 1 (fun x => ζ x * φ x) ∧
    tsupport (fun x => ζ x * φ x) ⊆ Cube n from ⟨hζ.mul hφ, tsupport_mul_subset_left.trans hζc⟩

end IsWDT

/-- The `𝒯`-weak derivative (a chosen representative; `0` if there is none). -/
noncomputable def dWT (𝒯 : TestFam n) (k : Fin (n + 1)) (Φ : Cfg n → ℝ) : Cfg n → ℝ :=
  open Classical in if h : ∃ G, IsWDT 𝒯 k Φ G then h.choose else 0

lemma dWT_spec {𝒯 : TestFam n} {k : Fin (n + 1)} {Φ : Cfg n → ℝ} (h : ∃ G, IsWDT 𝒯 k Φ G) :
    IsWDT 𝒯 k Φ (dWT 𝒯 k Φ) := by
  rw [dWT, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

lemma dWT_ae_eq {𝒯 : TestFam n} {k : Fin (n + 1)} {Φ G : Cfg n → ℝ} (h : IsWDT 𝒯 k Φ G) :
    dWT 𝒯 k Φ =ᵐ[μN n] G :=
  (dWT_spec ⟨G, h⟩).unique h

/-! ### The state space and the kinetic energy -/

/-- `L²` functions with all `𝒯`-weak first derivatives. -/
def H1T (𝒯 : TestFam n) (Φ : Cfg n → ℝ) : Prop := MemLp Φ 2 (μN n) ∧ ∀ k, ∃ G, IsWDT 𝒯 k Φ G

/-- `H1T` states of symmetry type `s`: `Φ(σx) = χ(σ) Φ(x)` a.e. for `σ ∈ G`. -/
def DomTS (𝒯 : TestFam n) (s : Sine.SymT n) : Submodule ℝ (Cfg n → ℝ) where
  carrier := {Φ | MemLp Φ 2 (μN n) ∧ (∀ k, ∃ G, IsWDT 𝒯 k Φ G) ∧
    ∀ σ, s.G σ → ∀ᵐ x ∂μN n, Φ (pm σ x) = s.χ σ * Φ x}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun k => by
      obtain ⟨G, hG⟩ := ha.2.1 k
      obtain ⟨H, hH⟩ := hb.2.1 k
      exact ⟨_, IsWDT.add ha.1 hb.1 hG hH⟩,
    fun σ hσ => by
      filter_upwards [ha.2.2 σ hσ, hb.2.2 σ hσ] with x h1 h2
      simp only [Pi.add_apply, h1, h2]; ring⟩
  zero_mem' := ⟨MemLp.zero, fun _ => ⟨0, MemLp.zero, fun φ _ => by simp⟩,
    fun σ _ => ae_of_all _ fun x => by simp⟩
  smul_mem' c a ha := ⟨ha.1.const_smul c, fun k => by
      obtain ⟨G, hG⟩ := ha.2.1 k
      exact ⟨_, IsWDT.const_mul c hG⟩,
    fun σ hσ => by
      filter_upwards [ha.2.2 σ hσ] with x h1
      simp only [Pi.smul_apply, smul_eq_mul, h1]; ring⟩

lemma h1T_of_mem {𝒯 : TestFam n} {s : Sine.SymT n} {Φ : Cfg n → ℝ} (h : Φ ∈ DomTS 𝒯 s) :
    H1T 𝒯 Φ := ⟨h.1, h.2.1⟩

/-- The kinetic energy `Σ_k ∫ |∂ₖΦ|²` with `𝒯`-weak derivatives. -/
noncomputable def kinT (𝒯 : TestFam n) (Φ : Cfg n → ℝ) : ℝ :=
  ∑ k, ∫ x, dWT 𝒯 k Φ x * dWT 𝒯 k Φ x ∂μN n

/-- The chain rule holds for `𝒯`-weak derivatives: `∂ₖ (G ∘ Φ) = G'(Φ) ∂ₖ Φ` for `Φ ∈ H1T 𝒯` and
`G ∈ C¹` with `|G'| ≤ L`, `G 0 = 0`. -/
def TestFam.HasChain (𝒯 : TestFam n) : Prop :=
  ∀ ⦃Φ : Cfg n → ℝ⦄, H1T 𝒯 Φ → ∀ ⦃G G' : ℝ → ℝ⦄, (∀ t, HasDerivAt G (G' t) t) → Continuous G' →
    ∀ ⦃L : ℝ⦄, (∀ t, |G' t| ≤ L) → G 0 = 0 → ∀ k,
      IsWDT 𝒯 k (fun x => G (Φ x)) (fun x => G' (Φ x) * dWT 𝒯 k Φ x)

end DFT.Continuum.Line.GroundState
