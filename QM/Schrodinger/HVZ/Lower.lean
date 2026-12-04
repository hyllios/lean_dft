/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Form

/-!
# The variational HVZ lower bound (H3)

Stage H3 of `docs/proposals/hvz-ground-state-2026-12.md`, the fiberwise part. Removing electron `i`
from a Schwartz function `φ` of `n + 1` electrons, the fibers `z ↦ φ(r, z)` are Schwartz functions
of `n` electrons whose kinetic energies add up to at most that of `φ` (`integral_kinForm_fib_le`), the
potential splits off the attraction and repulsion of electron `i` (`molecule_potential_split`), and
the fibers obey the `n`-electron variational bound. Hence
`q_{n+1}(φ) ≥ E_n ‖φ‖² + ∫ (Σ_k -Z_k/|x_i - R_k|) |φ|²` (`form_ge_split`).

## Main results

* `molecule_formValues_bddBelow`.
* `form_ge_molEnergy`: `q_n(g) ≥ E_n ‖g‖²` for Schwartz `g`.
* `fib`, `integral_kinForm_fib_le`, `molecule_potential_split`.
* `form_ge_split`.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology
open scoped InnerProductSpace

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-! ### The molecule as a Coulomb-sum system -/

lemma molecule_potential_eq (N : ℕ) :
    (molecule N R Z).potential =
      molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)) := rfl

lemma molecule_m (N : ℕ) : (molecule N R Z).m = (ℏ : ℝ) ^ 2 := rfl

lemma molecule_potential (N : ℕ) :
    (molecule N R Z).potential = coulombSum (molecularTerms R (fun (_ : Fin N) k => -Z k)
      (fun _ _ => (1 : ℝ))) :=
  molecularPotential_eq R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ))

lemma molecule_formValues_bddBelow (N : ℕ) : BddBelow (molecule N R Z).formValues := by
  obtain ⟨C, hC⟩ := molecularHamiltonian_bddBelow (molecule N R Z) (R := R)
    (cN := fun (_ : Fin N) k => -Z k) (cE := fun _ _ => (1 : ℝ)) rfl
  exact formValues_bddBelow hC

/-- **Schwartz functions obey the variational bound**: `q_N(g) ≥ E_N ‖g‖²`. -/
theorem form_ge_molEnergy (N : ℕ) (g : 𝓢(Space (N * 3), ℂ)) :
    molEnergy N R Z * ∫ x, ‖g x‖ ^ 2 ≤
      kinForm g + potForm (molecule N R Z).potential g := by
  set Q := molecule N R Z
  have hQ := molecule_potential R Z N
  have hbdd := molecule_formValues_bddBelow R Z N
  set y : Q.hamiltonianOperator.closure.domain :=
    ⟨schwartzIncl volume g, (le_closure _).1 (Q.mem_hamiltonian_domain_schwartz _ hQ g)⟩
  have hle := formEnergy_mul_le hbdd y
  have hcl : Q.hamiltonianOperator.closure y =
      Q.hamiltonianOperator (Q.schwartzDom _ hQ g) := ((le_closure _).2 rfl).symm
  rw [hcl] at hle
  change molEnergy N R Z * ‖(schwartzIncl volume g : SpaceDHilbertSpace (N * 3))‖ ^ 2 ≤ _ at hle
  rw [norm_schwartzIncl_sq] at hle
  rw [← Q.form_schwartz _ (molecule_m R Z N) hQ g]
  exact hle

/-! ### Sums of squares over orthonormal families -/

lemma sum_sq_le_norm_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : StrongDual ℝ E) {m : ℕ} {u : Fin m → E} (hu : Orthonormal ℝ u) :
    ∑ k, L (u k) ^ 2 ≤ ‖L‖ ^ 2 := by
  set g := (InnerProductSpace.toDual ℝ E).symm L
  have hg : ∀ v, L v = inner ℝ g v := fun v => (InnerProductSpace.toDual_symm_apply).symm
  have hB := hu.sum_inner_products_le (x := g) (s := Finset.univ)
  have hn : ‖g‖ = ‖L‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map L
  rw [← hn]
  refine le_trans (le_of_eq ?_) hB
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg, real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- For `D : E →L[ℝ] ℂ` and an orthonormal family `u`, `Σ_k |D u_k|² ≤ Σ_b |D e_b|²`. -/
lemma sum_norm_sq_le_basis {d m : ℕ} (D : Space d →L[ℝ] ℂ) {u : Fin m → Space d}
    (hu : Orthonormal ℝ u) :
    ∑ k, ‖D (u k)‖ ^ 2 ≤ ∑ b, ‖D (Space.basis b)‖ ^ 2 := by
  have hsplit : ∀ v, ‖D v‖ ^ 2 = (Complex.reCLM.comp D) v ^ 2 + (Complex.imCLM.comp D) v ^ 2 :=
    fun v => by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [← Space.basis.norm_dual, ← Space.basis.norm_dual]
  exact add_le_add (sum_sq_le_norm_dual _ hu) (sum_sq_le_norm_dual _ hu)

/-! ### Fibers -/

variable {n : ℕ}

/-- The linear part `z ↦ splitPos i 0 z` as a linear isometry. -/
noncomputable def splitLin (i : Fin (n + 1)) : Space (n * 3) →ₗᵢ[ℝ] Space ((n + 1) * 3) where
  toFun z := splitPos i 0 z
  map_add' z z' := by simpa using splitPos_add i 0 0 z z'
  map_smul' c z := by simpa using splitPos_smul i c 0 z
  norm_map' z := by
    change ‖splitPos i 0 z‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_splitPos_sq]; simp

lemma splitPos_eq (i : Fin (n + 1)) (r : R3) (z : Space (n * 3)) :
    splitPos i r z = posAdj i r + splitLin i z := by
  refine pos_injective fun j => ?_
  change _ = pos j (posAdj i r + splitPos i 0 z)
  rw [pos_add, pos_posAdj]
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

lemma hasTemperateGrowth_splitPos (i : Fin (n + 1)) (r : R3) :
    (fun z => splitPos i r z).HasTemperateGrowth := by
  have : (fun z => splitPos i r z) = fun z => posAdj i r + (splitLin i).toContinuousLinearMap z :=
    funext fun z => splitPos_eq i r z
  rw [this]
  exact (Function.HasTemperateGrowth.const _).add
    (splitLin i).toContinuousLinearMap.hasTemperateGrowth

lemma antilipschitz_splitPos (i : Fin (n + 1)) (r : R3) :
    AntilipschitzWith 1 (fun z => splitPos i r z) :=
  AntilipschitzWith.of_le_mul_dist fun z z' => by
    simp only [splitPos_eq, dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub,
      ← _root_.map_sub]
    rw [LinearIsometry.norm_map]

/-- The fiber `z ↦ φ(splitPos i r z)` of a Schwartz function. -/
noncomputable def fib (i : Fin (n + 1)) (r : R3) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    𝓢(Space (n * 3), ℂ) :=
  compCLMOfAntilipschitz ℂ (hasTemperateGrowth_splitPos i r) (antilipschitz_splitPos i r) φ

lemma fib_apply (i : Fin (n + 1)) (r : R3) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) (z : Space (n * 3)) :
    fib i r φ z = φ (splitPos i r z) := rfl

lemma dB_fib (i : Fin (n + 1)) (r : R3) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) (k : Fin (n * 3))
    (z : Space (n * 3)) :
    dB k (fib i r φ) z = fderiv ℝ (⇑φ) (splitPos i r z) (splitLin i (Space.basis k)) := by
  have hfun : (⇑(fib i r φ) : Space (n * 3) → ℂ) =
      (⇑φ) ∘ fun z => posAdj i r + (splitLin i).toContinuousLinearMap z :=
    funext fun z => by rw [fib_apply, splitPos_eq]; rfl
  have hg : HasFDerivAt (fun z => posAdj i r + (splitLin i).toContinuousLinearMap z)
      (splitLin i).toContinuousLinearMap z :=
    ((splitLin i).toContinuousLinearMap.hasFDerivAt).const_add _
  rw [dB_apply, hfun, ((φ.differentiableAt (x := _)).hasFDerivAt.comp z hg).fderiv]
  simp [splitPos_eq]

/-! ### The kinetic energy of the fibers -/

lemma orthonormal_splitLin (i : Fin (n + 1)) :
    Orthonormal ℝ fun k : Fin (n * 3) => splitLin i (Space.basis k) :=
  Space.basis.orthonormal.comp_linearIsometry (splitLin i)

/-- `Σ_k |∂_{L e_k} φ|²`, the kinetic density of the electrons other than `i`. -/
noncomputable def restKin (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ))
    (x : Space ((n + 1) * 3)) : ℝ :=
  ∑ k, ‖fderiv ℝ (⇑φ) x (splitLin i (Space.basis k))‖ ^ 2

lemma restKin_le (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) (x : Space ((n + 1) * 3)) :
    restKin i φ x ≤ ∑ b, ‖dB b φ x‖ ^ 2 := by
  simp_rw [restKin, dB_apply]
  exact sum_norm_sq_le_basis (fderiv ℝ (⇑φ) x) (orthonormal_splitLin i)

lemma continuous_restKin (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    Continuous (restKin i φ) := by
  have hc : Continuous (fderiv ℝ (⇑φ)) := (φ.smooth ⊤).continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun k _ =>
    ((ContinuousLinearMap.apply ℝ ℂ _).continuous.comp hc).norm.pow 2

lemma integrable_restKin (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    Integrable (restKin i φ) := by
  refine (integrable_finsetSum Finset.univ fun b _ =>
    integrable_norm_sq_schwartz (dB b φ)).mono' (continuous_restKin i φ).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ restKin i φ x := Finset.sum_nonneg fun k _ => by positivity
  rw [Real.norm_of_nonneg h0]
  exact restKin_le i φ x

lemma integral_restKin_fib (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) (r : R3) :
    ∫ z, restKin i φ (splitPos i r z) = 2 * kinForm (fib i r φ) := by
  simp_rw [restKin, ← dB_fib]
  rw [integral_finsetSum _ fun k _ => integrable_norm_sq_schwartz _, kinForm]
  ring

lemma integrable_comp_splitPos (i : Fin (n + 1)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Space ((n + 1) * 3) → E} (hf : Integrable f) :
    Integrable (fun r : R3 => ∫ z : Space (n * 3), f (splitPos i r z)) :=
  (((measurePreserving_splitPos i).integrable_comp_emb (measurableEmbedding_splitPos i)).mpr
    hf).integral_prod_left

/-- **The fibers carry at most the kinetic energy**: `∫ T_n(φ(r, ·)) dr ≤ T_{n+1}(φ)`. -/
lemma integral_kinForm_fib_le (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    Integrable (fun r => kinForm (fib i r φ)) ∧ ∫ r, kinForm (fib i r φ) ≤ kinForm φ := by
  have h1 := integrable_comp_splitPos i (integrable_restKin i φ)
  have heq : (fun r => kinForm (fib i r φ)) =
      fun r => (1 / 2) * ∫ z, restKin i φ (splitPos i r z) := by
    funext r; rw [integral_restKin_fib]; ring
  refine ⟨heq ▸ h1.const_mul _, ?_⟩
  rw [heq, integral_const_mul, ← integral_comp_splitPos i (integrable_restKin i φ), kinForm,
    ← integral_finsetSum _ fun b _ => integrable_norm_sq_schwartz _]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_restKin i φ)
    (integrable_finsetSum _ fun b _ => integrable_norm_sq_schwartz _) fun x => ?_) (by norm_num)
  simpa using restKin_le i φ x

/-! ### The potential energy splits -/

/-- The attraction of electron `i` to the nuclei. -/
noncomputable def nucOf (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) : ℝ :=
  ∑ k, -Z k / ‖pos i x - R k‖

/-- The repulsion between electron `i` and the others. -/
noncomputable def repOf (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) : ℝ :=
  ∑ j, 1 / ‖pos i x - pos (i.succAbove j) x‖

lemma repOf_nonneg (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) : 0 ≤ repOf i x :=
  Finset.sum_nonneg fun j _ => by positivity

lemma molecule_potential_split (i : Fin (n + 1)) (x : Space ((n + 1) * 3)) :
    (molecule (n + 1) R Z).potential x =
      (molecule n R Z).potential (restPos i x) + nucOf R Z i x + repOf i x := by
  have h := molecularPotential_splitPos R Z i (pos i x) (restPos i x)
  rw [splitPos_pos_restPos] at h
  rw [molecule_potential_eq, molecule_potential_eq, h, nucOf, repOf]
  simp only [pos_restPos]

lemma nucOf_eq (i : Fin (n + 1)) :
    nucOf R Z i = molecularPotential R (fun j k => if j = i then -Z k else 0)
      (fun _ _ => (0 : ℝ)) := by
  funext x
  simp only [nucOf, molecularPotential, zero_div, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma repOf_eq (i : Fin (n + 1)) :
    repOf i = molecularPotential R (fun _ _ => (0 : ℝ))
      (fun l m => if l = i ∨ m = i then (1 : ℝ) else 0) := by
  funext x
  simp only [molecularPotential, zero_div, Finset.sum_const_zero, zero_add]
  have h := sum_elecPair_succAbove i
    (fun l m => (if l = i ∨ m = i then (1 : ℝ) else 0) / ‖pos l x - pos m x‖)
    (fun l m => by simp only [norm_sub_rev, or_comm])
  rw [h]
  simp [Fin.succAbove_ne, repOf]

lemma integrable_nucOf_mul (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    Integrable fun x => nucOf R Z i x * ‖φ x‖ ^ 2 := by
  rw [nucOf_eq, molecularPotential_eq]
  exact integrable_coulombSum_mul_sq _ φ

lemma integrable_repOf_mul (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    Integrable fun x => repOf i x * ‖φ x‖ ^ 2 := by
  rw [repOf_eq (R := fun (_ : Fin 0) => (0 : EuclideanSpace ℝ (Fin 3))), molecularPotential_eq]
  exact integrable_coulombSum_mul_sq _ φ

/-! ### Removing one electron from the quadratic form -/

lemma integrable_molecule_potential_mul (N : ℕ) (φ : 𝓢(Space (N * 3), ℂ)) :
    Integrable fun x => (molecule N R Z).potential x * ‖φ x‖ ^ 2 := by
  rw [molecule_potential]
  exact integrable_coulombSum_mul_sq _ φ

/-- A common lower bound for the residual forms on every fibre gives the molecular form
bound after dropping the kinetic energy and repulsions of the distinguished electron. -/
theorem form_ge_split_of_fib (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) {E : ℝ}
    (hE : ∀ r, E * (∫ z, ‖fib i r φ z‖ ^ 2) ≤
      kinForm (fib i r φ) + potForm (molecule n R Z).potential (fib i r φ)) :
    E * (∫ x, ‖φ x‖ ^ 2) + ∫ x, nucOf R Z i x * ‖φ x‖ ^ 2 ≤
      kinForm φ + potForm (molecule (n + 1) R Z).potential φ := by
  obtain ⟨hki, hkle⟩ := integral_kinForm_fib_le i φ
  obtain ⟨P, hPdef⟩ : ∃ P : Space ((n + 1) * 3) → ℝ,
      P = fun x => (molecule n R Z).potential (restPos i x) * ‖φ x‖ ^ 2 := ⟨_, rfl⟩
  have hsplit : ∀ x, (molecule (n + 1) R Z).potential x * ‖φ x‖ ^ 2 =
      P x + nucOf R Z i x * ‖φ x‖ ^ 2 + repOf i x * ‖φ x‖ ^ 2 := fun x => by
    rw [hPdef, molecule_potential_split R Z i x]; ring
  have hV := integrable_molecule_potential_mul R Z (n + 1) φ
  have hnuc := integrable_nucOf_mul R Z i φ
  have hrep := integrable_repOf_mul i φ
  have hP : Integrable P := ((hV.sub hnuc).sub hrep).congr
    (Eventually.of_forall fun x => by simp only [Pi.sub_apply, hsplit]; ring)
  have hpot : (∫ x, P x) + ∫ x, nucOf R Z i x * ‖φ x‖ ^ 2 ≤
      potForm (molecule (n + 1) R Z).potential φ := by
    unfold potForm
    simp_rw [hsplit]
    have hPn : Integrable fun x => P x + nucOf R Z i x * ‖φ x‖ ^ 2 := hP.add hnuc
    have e1 : ∫ x, (P x + nucOf R Z i x * ‖φ x‖ ^ 2 + repOf i x * ‖φ x‖ ^ 2) =
        (∫ x, (P x + nucOf R Z i x * ‖φ x‖ ^ 2)) + ∫ x, repOf i x * ‖φ x‖ ^ 2 :=
      integral_add hPn hrep
    have e2 : ∫ x, (P x + nucOf R Z i x * ‖φ x‖ ^ 2) =
        (∫ x, P x) + ∫ x, nucOf R Z i x * ‖φ x‖ ^ 2 := integral_add hP hnuc
    rw [e1, e2]
    have : 0 ≤ ∫ x, repOf i x * ‖φ x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (repOf_nonneg i x) (by positivity)
    linarith
  have hPfib : (fun r => ∫ z, P (splitPos i r z)) =
      fun r => potForm (molecule n R Z).potential (fib i r φ) := by
    funext r
    simp only [hPdef, potForm, restPos_splitPos, fib_apply]
  have hPint : Integrable fun r => potForm (molecule n R Z).potential (fib i r φ) :=
    hPfib ▸ integrable_comp_splitPos i hP
  have hPeq : ∫ x, P x = ∫ r, potForm (molecule n R Z).potential (fib i r φ) := by
    rw [integral_comp_splitPos i hP, hPfib]
  have hfibfun : (fun r => ∫ z, ‖φ (splitPos i r z)‖ ^ 2) =
      fun r => ∫ z, ‖fib i r φ z‖ ^ 2 := by
    funext r; simp only [fib_apply]
  have hnorm : ∫ x, ‖φ x‖ ^ 2 = ∫ r, ∫ z, ‖fib i r φ z‖ ^ 2 := by
    rw [integral_comp_splitPos i (integrable_norm_sq_schwartz φ)]
    exact congrArg (fun F : R3 → ℝ => ∫ r, F r) hfibfun
  have hnormi : Integrable fun r => ∫ z, ‖fib i r φ z‖ ^ 2 := by
    rw [← hfibfun]
    exact integrable_comp_splitPos i (f := fun x => ‖φ x‖ ^ 2) (integrable_norm_sq_schwartz φ)
  have hfib : ∫ r, E * ∫ z, ‖fib i r φ z‖ ^ 2 ≤
      ∫ r, (kinForm (fib i r φ) + potForm (molecule n R Z).potential (fib i r φ)) :=
    integral_mono (hnormi.const_mul _) (hki.add hPint) hE
  rw [hnorm, ← integral_const_mul]
  rw [integral_add hki hPint] at hfib
  linarith

/-- **Removing electron `i`**: `q_{n+1}(φ) ≥ E_n ‖φ‖² + ∫ (Σ_k -Z_k/|x_i - R_k|) |φ|²`. The kinetic
energy and the repulsion of electron `i` are dropped, and the other electrons are bounded fiberwise
by the `n`-electron ground-state energy. -/
theorem form_ge_split (i : Fin (n + 1)) (φ : 𝓢(Space ((n + 1) * 3), ℂ)) :
    molEnergy n R Z * (∫ x, ‖φ x‖ ^ 2) + ∫ x, nucOf R Z i x * ‖φ x‖ ^ 2 ≤
      kinForm φ + potForm (molecule (n + 1) R Z).potential φ :=
  form_ge_split_of_fib R Z i φ fun _ ↦ form_ge_molEnergy R Z n _

end QM.Schrodinger.HVZ
