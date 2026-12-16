/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Kernel
import DFT.Lattice.TDDFT.Counterexample
import DFT.Lattice.TDDFT.SharedGround
import DFT.Lattice.TDDFT.Dimer

/-!
# Separating force balance and geometric inversion

Two occupied orbitals on the Penz–van Leeuwen square vary continuously.
Every site density stays fixed. The force-balance zero mode persists while
the corresponding geometric eigenvalue lifts quadratically.

## Main results

* `dimer_gram` gives the geometric matrix even at zero bond order.
* `square_slater` and `square_density` identify the determinant and density.
* `square_force`, `square_gram` and `square_regular` compare the inverses.
-/

namespace DFT.Lattice.TDDFT.Geometric

open Matrix DFT.Lattice.HK

noncomputable section

theorem dimer_gram (x : State (Fin 2)) :
    gram Dimer.occ x = diagonal (tdens Dimer.occ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dimer.tdens_dimer, gram, half, pair, act, Dimer.occ, dotProduct] <;> ring

theorem dimer_separation (T r : ℝ) (hr : r ≠ 0) :
    let x : State (Fin 2) := (![r, 0], ![0, r])
    x ∉ omega (Dimer.H T) Dimer.occ ∧ (gram Dimer.occ x).det ≠ 0 := by
  simp [Dimer.mem_omega_dimer_iff, Dimer.bond, dimer_gram,
    Dimer.tdens_dimer, hr]

/-- Configurations ordered as in `occ4`. -/
def sites : Fin 6 → Fin 2 → Fin 4 :=
  ![![0, 1], ![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 3]]

/-- Unnormalized orbitals, each of squared length five on the unit circle. -/
def orbitals (a b : ℝ) : Fin 2 → Fin 4 → ℝ :=
  ![![1, 2*b, -2*a, 0], ![0, 2*a, 2*b, 1]]

/-- The state at sine and cosine coordinates `a,b`. -/
def square (a b : ℝ) : State (Fin 6) :=
  (![2*a/5, 2*b/5, 1/5, 4/5, 2*b/5, -2*a/5], 0)

variable (a b : ℝ)

theorem square_slater (hc : a ^ 2 + b ^ 2 = 1) :
    (∀ i j, orbitals a b i ⬝ᵥ orbitals a b j = if i = j then 5 else 0) ∧
    ∀ c, (square a b).1 c = QM.ManyBody.slater (orbitals a b) (sites c) / 5 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [orbitals, dotProduct, Fin.sum_univ_four] <;> nlinarith
  · intro c
    fin_cases c <;>
      norm_num [square, QM.ManyBody.slater, det_fin_two, orbitals, sites]
    nlinarith

theorem square_density (hc : a ^ 2 + b ^ 2 = 1) :
    tdens occ4 (square a b) = ![1/5, 4/5, 4/5, 1/5] ∧
    tcur H0sq occ4 (square a b) = 0 := by
  constructor
  · funext i
    fin_cases i <;>
      norm_num [tdens, Qf, Nmat, mulVec_diagonal, dotProduct, Fin.sum_univ_succ,
        square, occ4] <;> nlinarith
  · funext i
    exact tcur_real _ _ _ _

private lemma config_field :
    potW occ4 wsq = ![2, 0, 0, 0, 0, -2] := by
  funext c
  fin_cases c <;> norm_num [potW, wsq, occ4, Fin.sum_univ_four]

theorem square_gram :
    gram occ4 (square a b) *ᵥ wsq = (8*a^2/25) • wsq := by
  rw [← half_normal]
  change half occ4 (square a b) (act (potW occ4 wsq) (square a b)) = _
  rw [config_field]
  funext i
  fin_cases i <;>
    norm_num [half, act, pair, dotProduct, Fin.sum_univ_succ, square, occ4, wsq] <;> ring

theorem square_force : kfb H0sq occ4 (square a b) *ᵥ wsq = 0 := by
  funext i
  rw [square, kfb_real_mulVec, config_field]
  simp [Fin.sum_univ_succ, H0sq]
  ring

theorem square_regular (ha : a ≠ 0) (hb : b ≠ 0) :
    (gram occ4 (square a b)).det ≠ 0 := by
  rw [regular_iff]
  intro w h
  have hp (c : Fin 6) (hc : (square a b).1 c ≠ 0) := h c (.inl hc)
  have h0 := hp 0 (by simp [square, ha])
  have h1 := hp 1 (by simp [square, hb])
  have h2 := hp 2 (by norm_num [square])
  have h3 := hp 3 (by norm_num [square])
  simp [occ4, Fin.sum_univ_four] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp only [Pi.zero_apply] <;> linarith!

open Filter Topology

/-- Arbitrarily close regular determinants, with an explicit rational parametrization. -/
theorem square_nearby (U : Set (State (Fin 6)))
    (hU : U ∈ 𝓝 (((1 / 5 : ℝ) • ψsq, 0) : State (Fin 6))) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ square a b ∈ U ∧
      (gram occ4 (square a b)).det ≠ 0 ∧ kfb H0sq occ4 (square a b) *ᵥ wsq = 0 := by
  let f (t : ℝ) := 2 * t / (1 + t ^ 2)
  let g (t : ℝ) := (1 - t ^ 2) / (1 + t ^ 2)
  have hc : Continuous (fun t => square (f t) (g t)) := by
    have hf : Continuous f := by unfold f; fun_prop (disch := intro t; positivity)
    have hg : Continuous g := by unfold g; fun_prop (disch := intro t; positivity)
    refine Continuous.prodMk (continuous_pi fun c => ?_) continuous_const
    fin_cases c <;> dsimp <;> fun_prop
  have hz : square (f 0) (g 0) = ((1 / 5 : ℝ) • ψsq, 0) := by
    refine Prod.ext ?_ rfl
    funext c
    fin_cases c <;> norm_num [square, f, g, ψsq]
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), square (f t) (g t) ∈ U :=
    (hc.continuousWithinAt (x := 0)).eventually (hz.symm ▸ hU : U ∈ 𝓝 (square (f 0) (g 0)))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, ht0, ht1⟩ := (hu.and hsmall).exists
  refine ⟨f t, g t, ?_, ht, square_regular _ _ ?_ ?_, square_force _ _⟩
  · unfold f g
    field_simp
    ring
  · unfold f
    positivity
  · have hs : 0 < 1 - t ^ 2 := by nlinarith
    exact (div_pos hs (by positivity : 0 < 1 + t ^ 2)).ne'

end

end DFT.Lattice.TDDFT.Geometric
