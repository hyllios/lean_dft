/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Bridge.HubbardDimerCertificate
import DFT.Lattice.TDDFT.TwoElectron
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# A finite-basis energy certificate for the open Hubbard trimer

The basis records the sites of one up and one down electron. Hopping on the product
of two three-site paths has amplitude `-1`; double occupation costs four.

## Main results

* `lieb_certificate` encloses Lieb's functional at `(1, 2/3, 1/3)` to width 0.000022.
-/

open Matrix QM.Finite DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.TDDFT

namespace DFT.Lattice.Bridge.HubbardTrimer

private abbrev Site := Fin 3
private abbrev Config := Site × Site
private abbrev grid := SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph 3

private def onsite (c : Config) : ℝ := if c.1 = c.2 then 4 else 0

/-- Internal Hamiltonian at unit hopping and on-site repulsion four. -/
noncomputable def internal := ham grid 1 onsite

/-- Spin-summed site occupation in a configuration. -/
def occupation (i : Fin 3) (c : Fin 3 × Fin 3) : ℝ :=
  (if i = c.1 then 1 else 0) + (if i = c.2 then 1 else 0)

private noncomputable abbrev target : Site → ℝ := ![1, 2 / 3, 1 / 3]
private abbrev potential : Site → ℝ := ![-2.180262, -0.215332, 0]
private noncomputable def shift := -1.677440 + potential ⬝ᵥ target

/-- Rational probabilities with exact one-particle marginals. -/
private noncomputable def prob (c : Config) : ℝ :=
  (!![500061, 1657057, 842882; 1657057, 195065, 147878; 842882, 147878, 9240] :
    Matrix Site Site ℝ) c.1 c.2 / 6000000

private noncomputable def trial (c : Config) := Real.sqrt (prob c)

/-- Rational lower bounds on the trial amplitudes, also used in the dual certificate. -/
private noncomputable def weight (c : Config) : ℝ :=
  (!![288692, 525524, 374807; 525524, 180307, 156991; 374807, 156991, 39242] :
    Matrix Site Site ℝ) c.1 c.2 / 1000000

private lemma trial_sq (c : Config) : trial c ^ 2 = prob c := by
  apply Real.sq_sqrt
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;> norm_num [prob]

private lemma trial_norm : trial ⬝ᵥ trial = 1 := by
  simp only [dotProduct, ← sq, trial_sq, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [prob]

private lemma trial_density : dens occupation trial = target := by
  funext i
  simp only [dens, trial_sq, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> norm_num [prob, occupation, target]

private lemma weight_pos (c : Config) : 0 < weight c := by
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;> norm_num [weight]

private lemma weight_le_trial (c : Config) : weight c ≤ trial c := by
  apply Real.le_sqrt_of_sq_le
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;> norm_num [weight, prob]

private lemma upper : lieb internal occupation target ≤ -1.677418 := by
  have kin : ∑ i, ∑ j, grid.adjMatrix ℝ i j * weight i * weight j ≤
      ∑ i, ∑ j, grid.adjMatrix ℝ i j * trial i * trial j := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply mul_le_mul _ (weight_le_trial j) (weight_pos j).le
      (mul_nonneg (adj_nonneg grid i j) (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left (weight_le_trial i) (adj_nonneg grid i j)
  have bound := HubbardDimer.lieb_le_qf (ham_isSymm grid 1 onsite) occupation trial_norm
  rw [trial_density, qf_ham] at bound
  change lieb internal occupation target ≤ _
  refine bound.trans ?_
  simp only [trial_sq, one_mul]
  apply le_trans (sub_le_sub_left kin _)
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, prob, weight, onsite,
    SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

private def diagV (c : Config) := potential c.1 + potential c.2 + onsite c

private lemma tilted : hamN internal occupation potential = ham grid 1 diagV := by
  have s (c : Config) : ∑ i, potential i * occupation i c = potential c.1 + potential c.2 := by
    simp [occupation, mul_add, Finset.sum_add_distrib, mul_ite]
  ext c d
  simp only [hamN, internal, ham, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, s]
  by_cases h : c = d <;> simp [h, diagV]
  ring

private lemma rows (c : Config) : shift * weight c ≤ (ham grid 1 diagV *ᵥ weight) c := by
  rw [ham_mulVec_apply]
  obtain ⟨i,j⟩ := c
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, shift, dotProduct, diagV, onsite,
      weight, potential, target, SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj,
      SimpleGraph.pathGraph_adj]

private lemma lower : -1.677440 ≤ lieb internal occupation target := by
  let H := ham grid 1 diagV
  have sym := ham_isSymm grid 1 diagV
  obtain ⟨ψ, hg, hn⟩ := exists_groundState sym
  let g := fun c => |ψ c|
  have ground : IsGroundState H g := abs_isGroundState grid (by norm_num) hg
  have norm : g ⬝ᵥ g = 1 := by simpa [g, dotProduct, abs_mul_abs_self] using hn
  have eigen := isGroundState_eigen sym ground
  rw [qf_groundState_eq sym ground norm, norm, div_one] at eigen
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := Function.ne_iff.mp ground.1
  have pairing : 0 < g ⬝ᵥ weight := Finset.sum_pos'
    (fun c _ => mul_nonneg (abs_nonneg _) (weight_pos c).le)
    ⟨i, Finset.mem_univ _, mul_pos ((abs_nonneg _).lt_of_ne' hi) (weight_pos i)⟩
  have h : g ⬝ᵥ (shift • weight) ≤ g ⬝ᵥ (H *ᵥ weight) :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (rows c) (abs_nonneg _)
  rw [dotProduct_mulVec, ← mulVec_transpose, sym.eq, eigen, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h
  have energy : shift ≤ Egs internal occupation potential := by
    rw [Egs, tilted]
    exact le_of_mul_le_mul_right h pairing
  have dom := trial_density ▸ dens_mem_domain occupation trial_norm
  have dual := le_lieb (ham_isSymm grid 1 onsite) occupation dom potential
  change Egs internal occupation potential - potential ⬝ᵥ target ≤
    lieb internal occupation target at dual
  dsimp only [shift] at energy
  exact (le_sub_iff_add_le.mpr energy).trans dual

/-- The Lieb functional for the open three-site chain with one electron of each spin.
The exact rational endpoints differ by 22 millionths in hopping-energy units. -/
theorem lieb_certificate :
    -1.677440 ≤ lieb internal occupation ![1, 2 / 3, 1 / 3] ∧
      lieb internal occupation ![1, 2 / 3, 1 / 3] ≤ -1.677418 := ⟨lower, upper⟩

end DFT.Lattice.Bridge.HubbardTrimer
