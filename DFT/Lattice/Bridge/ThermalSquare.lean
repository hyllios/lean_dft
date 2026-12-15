/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.ThermalInversion
import DFT.Lattice.Bridge.Square

/-!
# Cooling two fermions on four sites

Configuration order is 01, 02, 03, 12, 13, 23. At zero internal
Hamiltonian even a vanishing field can maintain a nonuniform density.
On the hopping square two fixed fields instead become exponentially
hard to distinguish from site occupations.

## Main results

* `uniform_cooling` and `biased_cooling` give two exact canonical states.
* `square_density_bound` bounds the fixed-field density difference.
* `inverse_lower_bound` quantifies the loss of inverse sensitivity.
-/

namespace DFT.Lattice.Bridge.Square

open DFT.Lattice.KohnSham.Thermal DFT.Lattice.HK QM.Finite QM.ManyBody Matrix Filter Topology
open scoped ComplexOrder
noncomputable section

private abbrev Mat := Matrix (Conf 4 2) (Conf 4 2) ℂ

/-- State diagonal in the ordered configuration basis. -/
def mixture (p : Fin 6 → ℝ) : Mat := diagonal fun s => (p (e.symm s) : ℂ)

private lemma diag_gibbs (β : ℝ) (v : Fin 4 → ℝ) (w : Fin 6 → ℝ)
    (hw : ∀ j, Real.exp (-β * ∑ i, v i * occ4 i j) = w j) :
    gibbs (canonicalHam (0 : Mat) v) β = mixture (fun j => w j / ∑ k, w k) := by
  let d := fun s : Conf 4 2 => ∑ i, v i * occF i s
  let D := diagonal fun s => (d s : ℂ)
  have hh : D.IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    ext; simp
  have he (j : Fin 6) : Real.exp (-β * d (e j)) = w j := by
    simp only [d, show ∀ i j, occF i (e j) = occ4 i j from fun i j => (occ4_eq_occF i j).symm]
    exact hw j
  have hm : boltzmann D β = mixture w := by
    ext s t
    obtain ⟨j, rfl⟩ := e.surjective t
    have hu : D *ᵥ Pi.single (e j) 1 = (d (e j) : ℂ) • Pi.single (e j) 1 := by
      unfold D
      rw [diagonal_mulVec_single, ← Pi.single_smul]; rfl
    have hc := hh.cfc_mulVec_of_mulVec_eq (E := d (e j)) hu (fun x => Real.exp (-β * x))
    rw [mulVec_single_one, he] at hc
    change (boltzmann D β).col (e j) s = _
    rw [boltzmann, hc]
    by_cases h : s = e j
    · subst s; simp [mixture]
    · simp [mixture, h]
  have hz : partitionFn D β = ∑ j, w j := by
    rw [partitionFn, hm, trace, ← e.sum_comp]
    simp [mixture, Complex.re_sum]
  rw [canonicalHam, zero_add]
  change gibbs D β = _
  rw [gibbs, hm, hz]
  ext s t
  by_cases h : s = t
  · subst t; simp [mixture, div_eq_mul_inv, mul_comm]
  · simp [mixture, h]

private lemma dens_mix {H : Mat} {β : ℝ} {v : Fin 4 → ℝ} {p : Fin 6 → ℝ}
    (h : gibbs (canonicalHam H v) β = mixture p) (i : Fin 4) :
    density H β v i = ∑ j, p j * occ4 i j := by
  rw [density, ← e.sum_comp]
  simp [h, mixture, show ∀ j, occF i (e j) = occ4 i j from fun j => (occ4_eq_occF i j).symm]

/-- At half filling the uniform mixture is canonical at every temperature. -/
theorem uniform_cooling (β : ℝ) :
    gibbs (canonicalHam (0 : Mat) 0) β = mixture (fun _ => 1 / 6) ∧
    density (0 : Mat) β 0 = fun _ => 1 / 2 := by
  have h := diag_gibbs β 0 (fun _ => 1) (by simp)
  norm_num at h
  refine ⟨h, ?_⟩
  funext i
  rw [dens_mix h]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, occ4]

/-- The compensating field for density (8,8,5,5)/13. -/
def bias (β : ℝ) : Fin 4 → ℝ :=
  let a := Real.log 2 / (2 * β)
  ![-a, -a, a, a]

/-- A nonuniform density persists as the mean-zero field vanishes. -/
theorem biased_cooling (β : ℝ) (hb : 0 < β) :
    (∑ i, bias β i) = 0 ∧
    gibbs (canonicalHam (0 : Mat) (bias β)) β =
      mixture ![4 / 13, 2 / 13, 2 / 13, 2 / 13, 2 / 13, 1 / 13] ∧
    density (0 : Mat) β (bias β) = ![8 / 13, 8 / 13, 5 / 13, 5 / 13] := by
  let a := Real.log 2 / (2 * β)
  have hlo : Real.exp (-(β * (-a + -a))) = 2 := by
    apply Eq.trans _ (Real.exp_log (by norm_num : (0 : ℝ) < 2))
    unfold a
    congr 1; field_simp; ring
  have hhi : Real.exp (-(β * (a + a))) = (2 : ℝ)⁻¹ := by
    rw [show -(β * (a + a)) = -Real.log 2 by unfold a; field_simp; ring, Real.exp_neg,
      Real.exp_log (by norm_num)]
  unfold a at hlo hhi
  have h := diag_gibbs β (bias β) ![2, 1, 1, 1, 1, 1 / 2] (by
    intro j
    fin_cases j <;> simp [bias, occ4, Fin.sum_univ_succ, hlo, hhi])
  have he : gibbs (canonicalHam (0 : Mat) (bias β)) β =
      mixture ![4 / 13, 2 / 13, 2 / 13, 2 / 13, 2 / 13, 1 / 13] := by
    rw [h]; congr 1; funext j
    fin_cases j <;> norm_num [Fin.sum_univ_succ]
  refine ⟨by simp [bias, Fin.sum_univ_succ], he, ?_⟩
  funext i
  rw [dens_mix he]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, occ4]

theorem bias_tendsto : Tendsto bias atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.const_mul (Real.log 2 / 2)
  rw [mul_zero] at h
  apply tendsto_pi_nhds.mpr
  intro i
  have he (x : ℝ) : Real.log 2 / (2 * x) = Real.log 2 / 2 * x⁻¹ := by ring
  have hn := h.neg
  rw [neg_zero] at hn
  fin_cases i <;> simp only [bias, he, Pi.zero_apply]
  · exact hn
  · exact hn
  · exact h
  · exact h

/-- The competing mixture has the same density. All energies at H₀ = 0 agree. -/
theorem complementary_minimizer :
    let X := mixture ![1 / 2, 0, 0, 0, 0, 1 / 2]
    X.PosSemidef ∧ trace X = 1 ∧
    (∀ i, ∑ s, (X s s).re * occF i s = 1 / 2) ∧
    X ≠ mixture (fun _ => 1 / 6) ∧
    ∀ Y : Mat, (trace (X * 0)).re ≤ (trace (Y * 0)).re := by
  dsimp only
  refine ⟨posSemidef_diagonal_iff.mpr ?_, ?_, fun i => ?_, ?_, by simp⟩
  · intro s
    obtain ⟨j, rfl⟩ := e.surjective s
    rw [e.symm_apply_apply]
    apply Complex.nonneg_iff.mpr
    fin_cases j <;> norm_num
  · rw [trace, ← e.sum_comp]
    norm_num [mixture, Fin.sum_univ_succ]
  · rw [← e.sum_comp]
    simp only [mixture, diagonal_apply_eq, e.symm_apply_apply, Complex.ofReal_re,
      show ∀ j, occF i (e j) = occ4 i j from fun j => (occ4_eq_occF i j).symm]
    fin_cases i <;> norm_num [occ4, Fin.sum_univ_succ]
  · intro h
    have := congrArg (fun A : Mat => A (e 1) (e 1)) h
    norm_num [mixture] at this

theorem biased_ne_uniform :
    mixture ![4 / 13, 2 / 13, 2 / 13, 2 / 13, 2 / 13, 1 / 13] ≠
    mixture (fun _ => 1 / 6) := by
  intro h
  have := congrArg (fun A : Mat => A (e 0) (e 0)) h
  norm_num [mixture] at this

/-! ### The hopping square at two fixed potentials -/

/-- The square Hamiltonian in the full configuration space. -/
def squareInternal : Mat := fun s t => (H0sq (e.symm s) (e.symm t) : ℂ)

private lemma square_hermitian : squareInternal.IsHermitian := by
  ext s t
  simp only [conjTranspose_apply, squareInternal, Complex.star_def, Complex.conj_ofReal,
    H0sq_isSymm.apply (e.symm s) (e.symm t)]

private lemma field_herm (v : Fin 4 → ℝ) : (canonicalHam squareInternal v).IsHermitian := by
  apply square_hermitian.add
  apply isHermitian_diagonal_of_self_adjoint
  ext; simp

private lemma square_entry (v : Fin 4 → ℝ) (i j : Fin 6) :
    canonicalHam squareInternal v (e i) (e j) = (hamN H0sq occ4 v i j : ℂ) := by
  simp only [canonicalHam, hamN, Matrix.add_apply, squareInternal, e.symm_apply_apply,
    diagonal_apply, EmbeddingLike.apply_eq_iff_eq,
    show ∀ k j, occF k (e j) = occ4 k j from fun k j => (occ4_eq_occF k j).symm]
  split <;> simp_all

private abbrev Basis6 := OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))

private lemma unit_sq (b : Basis6) (j : Fin 6) :
    (b j).ofLp ⬝ᵥ (b j).ofLp = 1 := by
  have h := EuclideanSpace.norm_sq_eq (b j)
  rw [b.orthonormal.1, one_pow] at h
  simpa [dotProduct, sq] using h.symm

private def pop (u : Fin 6 → ℝ) (i : Fin 4) := ∑ k, u k * u k * occ4 i k

private lemma pop_bounds (b : Basis6) (j : Fin 6) (i : Fin 4) :
    pop (b j).ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
  have h (k : Fin 6) : occ4 i k = 0 ∨ occ4 i k = 1 := by
    rw [occ4_eq_occF]
    unfold occF
    split <;> simp
  constructor
  · apply Finset.sum_nonneg
    intro k _
    rcases h k with hk | hk <;> rw [hk] <;> nlinarith
  · rw [← unit_sq b j]
    apply Finset.sum_le_sum
    intro k _
    rcases h k with hk | hk <;> rw [hk] <;> nlinarith

private lemma thermal_weights (v : Fin 4 → ℝ) (β : ℝ) (b : Basis6) (E : Fin 6 → ℝ)
    (hb : ∀ j, hamN H0sq occ4 v *ᵥ (b j).ofLp = E j • (b j).ofLp) :
    ∃ p : Fin 6 → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      (∀ j k, p j = Real.exp (-β * (E j - E k)) * p k) ∧
      ∀ i, density squareInternal β v i = ∑ j, p j * pop (b j).ofLp i := by
  let K := canonicalHam squareInternal v
  let Z := partitionFn K β
  let G := gibbs K β
  let L : Matrix (Fin 6) (Fin 6) ℝ := fun i j => (G (e i) (e j)).re
  let p := fun j => Z⁻¹ * Real.exp (-β * E j)
  have he (j) : L *ᵥ (b j).ofLp = p j • (b j).ofLp := by
    let u := fun s => ((b j).ofLp (e.symm s) : ℂ)
    have hu : K *ᵥ u = (E j : ℂ) • u := by
      funext s
      obtain ⟨i, rfl⟩ := e.surjective s
      rw [mulVec, dotProduct, ← e.sum_comp]
      simp only [K, square_entry, u, e.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast congrFun (hb j) i
    have hc := (field_herm v).cfc_mulVec_of_mulVec_eq (E := E j) hu
      (fun x => Real.exp (-β * x))
    have hg : G *ᵥ u = (p j : ℂ) • u := by
      unfold G K
      rw [gibbs, smul_mulVec, boltzmann, hc, smul_smul]
      simp only [p, Z, K, Complex.ofReal_mul, Complex.ofReal_inv]
      rfl
    funext i
    have hi := congrArg Complex.re (congrFun hg (e i))
    rw [mulVec, dotProduct, ← e.sum_comp] at hi
    simpa [u, Complex.re_sum, L, mulVec, dotProduct] using hi
  have hl := Matrix.eq_sum_of_mulVec_eq b he
  have diag (i) : (G (e i) (e i)).re = ∑ j, p j * ((b j).ofLp i * (b j).ofLp i) := by
    change L i i = _
    rw [hl]
    simp [Matrix.sum_apply, vecMulVec_apply]
  have : Nonempty (Conf 4 2) := ⟨e 0⟩
  have hz : 0 < Z := partitionFn_pos (field_herm v) β
  refine ⟨p, fun j => mul_nonneg (inv_nonneg.mpr hz.le) (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · have h := congrArg Complex.re (trace_gibbs (field_herm v) β)
    change (trace G).re = _ at h
    rw [trace, ← e.sum_comp, Complex.re_sum, Complex.one_re] at h
    simp only [diag_apply, diag] at h
    rw [Finset.sum_comm] at h
    have hn (j) : ∑ i, (b j).ofLp i * (b j).ofLp i = 1 := unit_sq b j
    simp only [← Finset.mul_sum, hn, mul_one] at h
    exact h
  · intro j k
    unfold p
    rw [mul_sub, Real.exp_sub]
    field_simp
  · intro i
    rw [density, ← e.sum_comp]
    change ∑ j, (G (e j) (e j)).re * occF i (e j) = _
    simp only [diag, pop, Finset.sum_mul, Finset.mul_sum, mul_assoc,
      show ∀ k, occF i (e k) = occ4 i k from fun k => (occ4_eq_occF i k).symm]
    rw [Finset.sum_comm]

private def groundVec : Fin 6 → ℝ := ![0, 2, 1, 4, 2, 0]

private lemma ground_norm : groundVec ⬝ᵥ groundVec = 25 := by
  norm_num [groundVec, dotProduct, Fin.sum_univ_succ]

private lemma gap_estimate {v : Fin 4 → ℝ}
    (hg : IsGroundState (hamN H0sq occ4 v) groundVec)
    (hgap : ∀ u, groundVec ⬝ᵥ u = 0 →
      (qf (hamN H0sq occ4 v) groundVec / (groundVec ⬝ᵥ groundVec) + 527 / 2000) *
        (u ⬝ᵥ u) ≤ qf (hamN H0sq occ4 v) u)
    {β : ℝ} (hβ : 0 < β) (i : Fin 4) :
    |density squareInternal β v i - pop groundVec i / 25| ≤
      5 * Real.exp (-β * (527 / 2000)) := by
  let A := hamN H0sq occ4 v
  have ha : A.IsSymm := hamN_isSymm H0sq_isSymm occ4 v
  have hh := isHermitian_iff_isSymm.mpr ha
  let b := hh.eigenvectorBasis
  let E := hh.eigenvalues
  let E₀ := qf A groundVec / (groundVec ⬝ᵥ groundVec)
  have he (j) : A *ᵥ (b j).ofLp = E j • (b j).ofLp := hh.mulVec_eigenvectorBasis j
  have hq (j) : qf A (b j).ofLp = E j := by
    rw [qf, he j, dotProduct_smul, smul_eq_mul, unit_sq, mul_one]
  obtain ⟨k, hk⟩ : ∃ k, groundVec ⬝ᵥ (b k).ofLp ≠ 0 := by
    by_contra! h
    let x := WithLp.toLp 2 groundVec
    have hz (j) : inner ℝ (b j) x = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact h j
    have hx := b.sum_repr' x
    simp only [hz, zero_smul, Finset.sum_const_zero] at hx
    exact hg.1 (congrArg WithLp.ofLp hx.symm)
  have hE : E k = E₀ := by
    have hsym : groundVec ⬝ᵥ (A *ᵥ (b k).ofLp) = (A *ᵥ groundVec) ⬝ᵥ (b k).ofLp := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ha.eq]
    rw [he, isGroundState_eigen ha hg, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at hsym
    exact mul_right_cancel₀ hk hsym
  have hground : IsGroundState A (b k).ofLp := by
    refine ⟨fun h => hk (by rw [h, dotProduct_zero]), fun u => ?_⟩
    rw [hq, hE, unit_sq, mul_one]
    unfold E₀
    rw [div_mul_eq_mul_div, div_le_iff₀ (by rw [ground_norm]; norm_num)]
    exact hg.2 u
  have hkprop := eq_smul_of_gap ha hg (by norm_num : (0 : ℝ) < 527 / 2000) hgap hground
  let c := (groundVec ⬝ᵥ (b k).ofLp) / (groundVec ⬝ᵥ groundVec)
  change (b k).ofLp = c • groundVec at hkprop
  have hc : c * c = 1 / 25 := by
    have hu := unit_sq b k
    rw [hkprop, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ground_norm] at hu
    linarith
  have hpop : pop (b k).ofLp i = pop groundVec i / 25 := by
    rw [hkprop, pop, pop, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination groundVec j * groundVec j * occ4 i j * hc
  obtain ⟨p, hp, h1, hrel, hd⟩ := thermal_weights v β b E he
  have hsmall (j : Fin 6) (hj : j ≠ k) : p j ≤ Real.exp (-β * (527 / 2000)) := by
    have ho := b.orthonormal.inner_eq_zero hj
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hkprop, smul_dotProduct,
      smul_eq_mul] at ho
    have horth := (mul_eq_zero.mp ho).resolve_left
      (show c ≠ 0 by intro h; rw [h] at hc; norm_num at hc)
    have hge := hgap _ horth
    change (E₀ + 527 / 2000) * _ ≤ qf A _ at hge
    rw [unit_sq, hq] at hge
    have hpk : p k ≤ 1 := (Finset.single_le_sum (f := p) (fun j _ => hp j)
      (Finset.mem_univ k)).trans_eq h1
    rw [hrel j k]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le hpk).trans
    rw [Real.exp_le_exp, hE]
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hβ.le)
  let f := fun j => p j * (pop (b j).ofLp i - pop (b k).ofLp i)
  have hf : ∑ j ∈ Finset.univ.erase k, f j =
      density squareInternal β v i - pop groundVec i / 25 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hd, ← hpop]
    simp only [f, sub_self, sub_zero, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h1, one_mul]
  rw [← hf]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hbound (j) (hj : j ∈ Finset.univ.erase k) : |f j| ≤ Real.exp (-β * (527 / 2000)) := by
    unfold f
    rw [abs_mul, abs_of_nonneg (hp j)]
    apply le_trans _ (hsmall j (Finset.mem_erase.mp hj).1)
    apply mul_le_of_le_one_right (hp j)
    obtain ⟨hj₀, hj₁⟩ := pop_bounds b j i
    obtain ⟨hk₀, hk₁⟩ := pop_bounds b k i
    rw [abs_le]
    constructor <;> linarith
  simpa [Finset.card_erase_of_mem, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul _ (fun j => |f j|) _ hbound

/-- The first mean-zero potential in the square counterexample. -/
def firstField : Fin 4 → ℝ := ![3 / 4, -3 / 4, -3 / 4, 3 / 4]

/-- The second mean-zero potential in the square counterexample. -/
def secondField : Fin 4 → ℝ := ![5 / 4, -1 / 4, -5 / 4, 1 / 4]

/-- Euclidean distance of two four-site profiles. -/
def separation (x y : Fin 4 → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin 4))‖

theorem field_separation : separation firstField secondField = 1 := by
  rw [separation, EuclideanSpace.norm_eq]
  change Real.sqrt (∑ i, ‖firstField i - secondField i‖ ^ 2) = 1
  norm_num [Fin.sum_univ_succ, firstField, secondField]

private lemma distinct_density {β : ℝ} (hb : 0 < β) :
    density squareInternal β firstField ≠ density squareInternal β secondField := by
  intro h
  obtain ⟨hr, hs⟩ := density_interior square_hermitian (by decide) (by decide) β secondField
  have he := (existsUnique_potential square_hermitian hb (by decide) (by decide) hr hs).unique
    (y₁ := firstField) (y₂ := secondField)
    ⟨by norm_num [firstField, Fin.sum_univ_succ], h⟩
    ⟨by norm_num [secondField, Fin.sum_univ_succ], rfl⟩
  have := congrFun he 0
  norm_num [firstField, secondField] at this

/-- At every positive temperature the two densities are distinct. Their
Euclidean separation vanishes at least exponentially fast on cooling. -/
theorem square_density_bound {β : ℝ} (hb : 0 < β) :
    let d := separation (density squareInternal β firstField) (density squareInternal β secondField)
    0 < d ∧ d ≤ 20 * Real.exp (-β * (527 / 2000)) := by
  let x := density squareInternal β firstField
  let y := density squareInternal β secondField
  let r := Real.exp (-β * (527 / 2000))
  have hi (i) : |x i - y i| ≤ 10 * r := by
    have h₀ : |x i - pop groundVec i / 25| ≤ 5 * r :=
      gap_estimate ground_sq0 (fun u hu => by
        apply le_trans _ (square_gap₀ u hu)
        apply mul_le_mul_of_nonneg_right _ (dot_self_nonneg u)
        exact add_le_add_right (by norm_num : (527 : ℝ) / 2000 ≤ 1 / 2) _) hb i
    have h₁ : |y i - pop groundVec i / 25| ≤ 5 * r :=
      gap_estimate ground_sq1 square_gap₁ hb i
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith
  change 0 < separation x y ∧ separation x y ≤ 20 * r
  constructor
  · rw [separation, norm_pos_iff]
    intro h
    exact distinct_density hb (sub_eq_zero.mp (congrArg WithLp.ofLp h))
  · rw [separation, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, ?_⟩
    change ∑ i, ‖x i - y i‖ ^ 2 ≤ _
    calc
      _ ≤ ∑ _i : Fin 4, (10 * r) ^ 2 := by
        exact Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hi i) 2
      _ = _ := by simp; ring

/-- Any inverse Lipschitz bound that covers this pair must grow exponentially. -/
theorem inverse_lower_bound {β L : ℝ} (hb : 0 < β)
    (hL : separation firstField secondField ≤
      L * separation (density squareInternal β firstField) (density squareInternal β secondField)) :
    Real.exp (β * (527 / 2000)) / 20 ≤ L := by
  obtain ⟨hp, hd⟩ := square_density_bound hb
  rw [field_separation] at hL
  have h : 0 ≤ L := by
    by_contra! hneg
    exact (mul_neg_of_neg_of_pos hneg hp).not_ge (zero_le_one.trans hL)
  have hu := hL.trans (mul_le_mul_of_nonneg_left hd h)
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hu
  linarith

end
end DFT.Lattice.Bridge.Square
