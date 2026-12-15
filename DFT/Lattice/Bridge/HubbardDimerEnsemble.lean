/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HubbardDimerKernel
import DFT.Scope.WeightedSearch

/-!
# Singlet ensemble excitations of the asymmetric dimer

## Main results

* `singlet_restriction` relates the three-level system to the original Hamiltonian.
* `ensemble_minimum` computes the minimum on the closed weight triangle.
* `excitation_residues` identifies both interior derivatives with response poles.
* `fixed_density_correction` separates the singlet Kohn–Sham contributions.
-/

namespace DFT.Lattice.Bridge.HubbardDimer.Response

open Filter Topology Matrix QM.Finite.Ensemble DFT.Lattice.HK DFT.Lattice.Spin DFT.Lattice.TDDFT
noncomputable section

private abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Frame := OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))

/-- The middle vector is the normalized symmetric combination in the spin-ordered basis. -/
def singletEmbedding : Matrix (Fin 4) (Fin 3) ℂ :=
  let r : ℂ := ↑(Real.sqrt 2) / 2
  !![1, 0, 0; 0, r, 0; 0, r, 0; 0, 0, 1]

/-- Singlet Hamiltonian at the interacting benchmark. -/
def singletH : Mat₃ := !![1 / 2, -1, 0; -1, 0, -1; 0, -1, 2]

theorem singlet_restriction :
    singletEmbeddingᴴ * singletEmbedding = 1 ∧
    (hamiltonian (5 / 4) (-(3 / 4))).map Complex.ofReal * singletEmbedding =
      singletEmbedding * singletH ∧
    Set.range (singletEmbedding.mulVec) = {x | x 1 = x 2} := by
  have ha : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hh : hamiltonian (5 / 4) (-(3 / 4)) =
      hamN (hubD (Real.sqrt 2 / 2) (5 / 4)) occD ![-(3 / 4) / 2, -(-(3 / 4)) / 2] := rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [singletEmbedding, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, map_ofNat]
    linear_combination ha / 2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [singletEmbedding, singletH, hh, hubD, hamN, occD, Matrix.add_apply,
        vecHead, vecTail,
        Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four, Fin.sum_univ_three,
        Fin.sum_univ_two] <;> ring_nf <;> norm_num [ha]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      change x 1 = x 2 at hx
      refine ⟨![x 0, ↑(Real.sqrt 2) * x 1, x 3], ?_⟩
      ext i
      fin_cases i <;> norm_num [singletEmbedding, mulVec, dotProduct, Fin.sum_univ_three, hx] <;>
        linear_combination x 2 * ha / 2

/-- The state skipped by the singlet search is dark in the imbalance channel. -/
theorem triplet_dark :
    hamiltonian (5 / 4) (-(3 / 4)) *ᵥ interactingStates 1 = 0 ∧
    weight (interactingStates 0) (interactingStates 1) = 0 := by
  exact ⟨by simpa using interacting_spectrum.1 1, interacting_spectrum.2 0⟩

private def levels : Fin 3 → ℝ := ![-1, 1, 5 / 2]

private def rows : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, 3, 1; 2, -1, -1; 1, -2, 4]

private def sqNorm : Fin 3 → ℝ := ![14, 6, 21]

private def vectors (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  (↑(Real.sqrt (sqNorm i)) : ℂ)⁻¹ • WithLp.toLp 2 (rows i)

private lemma ortho : Orthonormal ℂ vectors := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have he : inner ℂ (WithLp.toLp 2 (rows i)) (WithLp.toLp 2 (rows j)) =
      if i = j then (sqNorm i : ℂ) else 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      norm_num [dotProduct, Fin.sum_univ_three,
        rows, sqNorm, map_ofNat]
  rw [vectors, vectors, inner_smul_left, inner_smul_right, he]
  split
  · subst j
    have h : 0 < sqNorm i := by fin_cases i <;> norm_num [sqNorm]
    have hs : (↑(Real.sqrt (sqNorm i)) : ℂ) ^ 2 = ↑(sqNorm i) := by
      exact_mod_cast Real.sq_sqrt h.le
    have hn : (↑(Real.sqrt (sqNorm i)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h).ne'
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp
    exact hs.symm
  · simp

private def singletBasis : Frame :=
  OrthonormalBasis.mk ortho
    (ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

private lemma eigen (i : Fin 3) :
    singletH *ᵥ (singletBasis i).ofLp = (levels i : ℂ) • (singletBasis i).ofLp := by
  have he : singletH *ᵥ rows i = (levels i : ℂ) • rows i := by
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [singletH, rows, levels, mulVec, dotProduct, Fin.sum_univ_three]
  have hi : singletBasis i = vectors i := by simp [singletBasis]
  rw [hi, vectors, WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul, he, smul_comm]

private lemma hermitian : singletH.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [singletH, map_ofNat]

private lemma ordered : Monotone levels := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [levels] at *

/-- The closed triangle of ordered singlet weights. -/
def Allowed (p q : ℝ) : Prop := p ≤ 1 - p - q ∧ q ≤ p ∧ 0 ≤ q

variable {p q : ℝ}

/-- Ground, first excited and second excited singlet probabilities. -/
def weights (h : Allowed p q) : Weights 3 where
  w := ![1 - p - q, p, q]
  ordered := by
    rcases h with ⟨h₁, h₂, h₃⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith
  nonneg := by
    rcases h with ⟨h₁, h₂, h₃⟩
    intro i
    fin_cases i <;> norm_num <;> linarith
  total := by simp [Fin.sum_univ_three]; ring

/-- D16 on the three-dimensional singlet space, including all boundary weights. -/
theorem ensemble_minimum (h : Allowed p q) :
    IsLeast (Set.range (energy singletH (weights h))) (-1 + 2 * p + 7 / 2 * q) := by
  have hm := minimum (d := 2) hermitian ordered eigen (weights h)
  have he : ∑ i, (weights h).w i * levels i = -1 + 2 * p + 7 / 2 * q := by
    simp [Fin.sum_univ_three, weights, levels]
    ring
  exact he ▸ hm

/-- The optimized energy as a function of the two weights. Only values on
the closed triangle enter the derivative results. -/
def optimized (p q : ℝ) : ℝ := by
  classical
  exact if h : Allowed p q then sInf (Set.range (energy singletH (weights h))) else 0

private lemma optimized_eq (h : Allowed p q) : optimized p q = -1 + 2 * p + 7 / 2 * q := by
  unfold optimized
  rw [dite_eq_left h, (ensemble_minimum h).csInf_eq]

private lemma nearby (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q) :
    (∀ᶠ x in 𝓝 p, Allowed x q) ∧ (∀ᶠ y in 𝓝 q, Allowed p y) := by
  constructor
  · filter_upwards [lt_mem_nhds h₂, gt_mem_nhds (show p < (1-q)/2 by linarith)]
      with x hx hx'
    exact ⟨by linarith, hx.le, h₃.le⟩
  · filter_upwards [lt_mem_nhds h₃, gt_mem_nhds h₂,
      gt_mem_nhds (show q < 1-2 * p by linarith)] with y hy hy' hy''
    exact ⟨by linarith, hy'.le, hy.le⟩

private lemma slopes (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q) :
    HasDerivAt (fun x => optimized x q) 2 p ∧ HasDerivAt (optimized p) (7 / 2) q := by
  obtain ⟨hp, hq⟩ := nearby h₁ h₂ h₃
  constructor
  · have hd : HasDerivAt (fun x : ℝ => -1 + 2 * x + 7 / 2 * q) 2 p := by
      simpa using (((hasDerivAt_id' p).const_mul 2).const_add (-1)).add_const (7 / 2 * q)
    exact hd.congr_of_eventuallyEq (hp.mono fun _ hx => optimized_eq hx)
  · have hd : HasDerivAt (fun y : ℝ => -1 + 2 * p + 7 / 2 * y) (7 / 2) q := by
      simpa using ((hasDerivAt_id' q).const_mul (7 / 2)).const_add (-1 + 2 * p)
    exact hd.congr_of_eventuallyEq (hq.mono fun _ hy => optimized_eq hy)

/-- The poles are evaluated at the actual derivatives of the minimized energy. -/
theorem excitation_residues (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q) :
    let a := deriv (fun x => optimized x q) p
    let b := deriv (optimized p) q
    let χ := fun ω => ksResponse (ω ^ 2) / (1 - kernel (ω ^ 2) * ksResponse (ω ^ 2))
    a = 2 ∧ b = 7 / 2 ∧
      Tendsto (fun ω => (ω - a) * χ ω) (𝓝[≠] a) (𝓝 (25 / 21)) ∧
      Tendsto (fun ω => (ω - b) * χ ω) (𝓝[≠] b) (𝓝 (8 / 147)) := by
  obtain ⟨hp, hq⟩ := slopes h₁ h₂ h₃
  dsimp only
  rw [hp.deriv, hq.deriv]
  exact ⟨rfl, rfl, dressed_residues⟩

section Correction

open DFT.Scope
open scoped ComplexOrder

variable {m : Type*} [Fintype m] {S T : Scope ℂ (Fin 3) m}
  {v vₛ ρ : m → ℝ} {F G : ℝ → ℝ → ℝ}

/-- The exact search at one density is finite nearby and differentiable
along each weight axis. Only the central weights need a supporting field. -/
structure FixedSearch (S : Scope ℂ (Fin 3) m) (v ρ : m → ℝ)
    (F : ℝ → ℝ → ℝ) (p q : ℝ) : Prop where
  values : ∀ᶠ z : ℝ × ℝ in 𝓝 (p, q),
    ∃ (ν : Mat₃) (hν : ν ∈ densMats) (e : Fin 3 ≃ Fin 3),
      (∀ i, hν.1.isHermitian.eigenvalues (e i) = ![1 - z.1 - z.2, z.1, z.2] i) ∧
      S.weightedFunctional ν ρ = F z.1 z.2 ∧
      (z = (p, q) → S.Supports (fixedSpectrum ν) v ρ)
  diff₁ : DifferentiableAt ℝ (fun x => F x q) p
  diff₂ : DifferentiableAt ℝ (F p) q

private lemma tangent {f : ℝ → ℝ} {x a : ℝ} (hd : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, f x - a * x ≤ f y - a * y) : HasDerivAt f a x := by
  have hm : IsLocalMin (fun y => f y - a * y) x := h
  have he := hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub ((hasDerivAt_id' x).const_mul a))
  rw [mul_one, sub_eq_zero] at he
  exact he ▸ hd.hasDerivAt

private lemma fixed_slopes (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q)
    (hf : FixedSearch S v ρ F p q) (E : Fin 3 → ℝ) (b : Frame) (hE : Monotone E)
    (hb : ∀ i, S.ham v *ᵥ (b i).ofLp = (E i : ℂ) • (b i).ofLp) :
    HasDerivAt (fun x => F x q) (E 1 - E 0) p ∧ HasDerivAt (F p) (E 2 - E 0) q := by
  let L := fun x y => (1 - x - y)*E 0 + x * E 1 + y * E 2
  have hmin : ∀ᶠ z : ℝ × ℝ in 𝓝 (p, q), Allowed z.1 z.2 →
      L z.1 z.2 ≤ F z.1 z.2 + ρ ⬝ᵥ v ∧
      (z = (p, q) → F z.1 z.2 + ρ ⬝ᵥ v ≤ L z.1 z.2) := by
    filter_upwards [hf.values] with z hz
    obtain ⟨ν, hν, e, hw, hF, hs⟩ := hz
    intro ha
    have hm := S.fixed_minimum (n := 2) hν (weights ha) e hw v E b hE hb
    have he : ∑ i, (weights ha).w i * E i = L z.1 z.2 := by
      simp [Fin.sum_univ_three, weights, L]
    rw [he] at hm
    have hl := hm.2 (Set.mem_range_self ρ)
    change (↑(L z.1 z.2) : EReal) ≤ S.weightedFunctional ν ρ + ↑(ρ ⬝ᵥ v) at hl
    rw [hF, ← EReal.coe_add, EReal.coe_le_coe_iff] at hl
    refine ⟨hl, fun hz => ?_⟩
    obtain ⟨x, hx⟩ := hm.1
    dsimp only at hx
    have hu := hs hz x
    unfold cost at hu
    rw [S.search_fixed, hF, ← EReal.coe_add, hx, EReal.coe_le_coe_iff] at hu
    exact hu
  have hm := (hmin.self_of_nhds ⟨h₁.le, h₂.le, h₃.le⟩).2 rfl
  obtain ⟨hp, hq⟩ := nearby h₁ h₂ h₃
  have tp : Tendsto (fun x => (x, q)) (𝓝 p) (𝓝 (p, q)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tq : Tendsto (fun y => (p, y)) (𝓝 q) (𝓝 (p, q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  constructor
  · apply tangent hf.diff₁
    filter_upwards [hp, tp.eventually hmin] with x hx h
    have hh := (h hx).1
    dsimp [L] at hm hh
    linarith
  · apply tangent hf.diff₂
    filter_upwards [hq, tq.eventually hmin] with y hy h
    have hh := (h hy).1
    dsimp [L] at hm hh
    linarith

/-- At a common minimizing density, the explicit weight derivatives of
the difference of the searches correct the single and double reference gaps. -/
theorem fixed_density_correction (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q)
    (hH : S.ham v = singletH) (hf : FixedSearch S v ρ F p q)
    (hg : FixedSearch T vₛ ρ G p q) {g : ℝ} (hpos : 0 < g) (b : Frame)
    (hb : ∀ i, T.ham vₛ *ᵥ (b i).ofLp = ((![(-g), 0, g] i : ℝ) : ℂ) • (b i).ofLp) :
    2 = g + deriv (fun x => F x q - G x q) p ∧
    7 / 2 = 2 * g + deriv (fun y => F p y - G p y) q := by
  have ho : Monotone (![(-g), 0, g] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith
  obtain ⟨hp, hq⟩ := fixed_slopes h₁ h₂ h₃ hf levels singletBasis ordered (by rw [hH]; exact eigen)
  obtain ⟨hs, ht⟩ := fixed_slopes h₁ h₂ h₃ hg _ b ho hb
  change 2 = g + deriv ((fun x => F x q) - fun x => G x q) p ∧
    7 / 2 = 2 * g + deriv (F p - G p) q
  rw [(hp.sub hs).deriv, (hq.sub ht).deriv]
  norm_num [levels]
  ring

end Correction

end

end DFT.Lattice.Bridge.HubbardDimer.Response
