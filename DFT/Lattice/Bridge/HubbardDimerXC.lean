/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Bridge.HubbardDimerAsymmetric
import DFT.Lattice.Bridge.HubbardDimerCertificate
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exchange–correlation energy and potential of the half-filled Hubbard dimer

The independent density coordinate is the half-imbalance `x`, with site occupations
`(1 + x, 1 - x)`. Differentiation in this coordinate gives a site-potential difference.

## Main results

* `hasDerivAt_lieb_hubD` obtains the derivative from a supporting potential and a trial state.
* `dimerXCEnergy_eq` and `hasDerivAt_dimerXCEnergy` give the energy and its derivative
  with the spin-summed on-site Hartree convention.
-/

open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT
open QM.Finite Matrix Set Filter
open scoped Topology

namespace DFT.Lattice.Bridge.HubbardDimer

/-- Spin-summed on-site Hartree energy at occupations `(1 + x, 1 - x)`. -/
noncomputable def dimerHartree (U x : ℝ) : ℝ := U / 2 * ((1 + x) ^ 2 + (1 - x) ^ 2)

/-- The interacting Lieb functional minus its free kinetic and on-site Hartree terms. -/
noncomputable def dimerXCEnergy (t U x : ℝ) : ℝ :=
  lieb (hubD t U) occD ![1 + x, 1 - x] - lieb (hubD t 0) occD ![1 + x, 1 - x] -
    dimerHartree U x

/-- Exact XC energy at a physical root of the dimer equation. -/
theorem dimerXCEnergy_eq {t U x z : ℝ} (ht : 0 < t) (hz : z ∈ Ioc |x| 1)
    (he : dimerSlope U x z = 2 * t * (1 - z)) :
    dimerXCEnergy t U x = U / 2 * (z + x ^ 2 / z) - 2 * t * dimerS x z +
      2 * t * Real.sqrt (1 - x ^ 2) - U * (1 + x ^ 2) := by
  rw [dimerXCEnergy, (lieb_hubD_asymmetric ht hz he).1,
    (lieb_hubD_asymmetric_KS ht (hz.1.trans_le hz.2)).1, dimerHartree]
  ring

/-- At the root, the fixed-coordinate trial energy and the supporting affine functional
agree to first order. Their common slope is minus the representing potential difference. -/
theorem hasDerivAt_lieb_hubD {t U x z : ℝ} (ht : 0 < t) (hz : z ∈ Ioc |x| 1)
    (he : dimerSlope U x z = 2 * t * (1 - z)) :
    HasDerivAt (fun y => lieb (hubD t U) occD ![1 + y, 1 - y])
      (U * x / z + 2 * t * x / dimerS x z) x := by
  let f := fun y => U / 2 * (z + y ^ 2 / z) - 2 * t * dimerS y z
  let d := U * x / z + 2 * t * x / dimerS x z
  let v : Fin 2 → ℝ := ![-U * x / z - 2 * t * x / dimerS x z, 0]
  have hsq := (hasDerivAt_id x).pow 2
  have hs := ((hasDerivAt_const x (2 * z - z ^ 2)).sub hsq).sqrt (dimerS_pos hz).ne'
  have hf : HasDerivAt f d x := by
    convert (((hsq.div_const z).const_add z).const_mul (U / 2)).sub
      (hs.const_mul (2 * t)) using 1
    · funext y; rfl
    · dsimp [d, dimerS]; ring
  obtain ⟨eqx, ψ, hg, hn, hρ⟩ := lieb_hubD_asymmetric ht hz he
  have supporting := (lieb_duality (hubD_isSymm t U) occD v).2 ψ hg hn
  rw [hρ] at supporting
  change lieb (hubD t U) occD ![1 + x, 1 - x] = f x at eqx
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsBigO.trans_isLittleO _ hf.isLittleO
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz.1] with y hy
  obtain ⟨hn', hρ', hq⟩ := dimerTrial_spec t U (show z ∈ Ioc |y| 1 from ⟨hy, hz.2⟩)
  have upper := lieb_le_qf (hubD_isSymm t U) occD hn'
  rw [hρ', hq] at upper
  change _ ≤ f y at upper
  have lower := le_lieb (hubD_isSymm t U) occD (hρ' ▸ dens_mem_domain occD hn') v
  rw [supporting] at lower
  simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, add_zero, neg_mul, neg_div] at lower
  change |lieb (hubD t U) occD ![1 + y, 1 - y] - lieb (hubD t U) occD ![1 + x, 1 - x] -
    (y - x) * d| ≤ |f y - f x - (y - x) * d|
  have nonneg : 0 ≤ lieb (hubD t U) occD ![1 + y, 1 - y] -
      lieb (hubD t U) occD ![1 + x, 1 - x] - (y - x) * d := by dsimp [d]; linarith only [lower]
  rw [abs_of_nonneg nonneg, eqx]
  exact (by linarith only [upper] : _ ≤ f y - f x - (y - x) * d).trans (le_abs_self _)

/-- The XC potential difference is the derivative of the XC energy with respect to the
half-imbalance. In gauge `v₁ = 0` it equals the KS potential minus the external and Hartree
potential differences. -/
theorem hasDerivAt_dimerXCEnergy {t U x z : ℝ} (ht : 0 < t) (hz : z ∈ Ioc |x| 1)
    (he : dimerSlope U x z = 2 * t * (1 - z)) :
    HasDerivAt (dimerXCEnergy t U)
      (U * x / z + 2 * t * x / dimerS x z - 2 * t * x / Real.sqrt (1 - x ^ 2) - 2 * U * x) x := by
  have free := hasDerivAt_lieb_hubD (U := 0) ht (show (1 : ℝ) ∈ Ioc |x| 1 from
    ⟨hz.1.trans_le hz.2, le_rfl⟩) (by simp [dimerSlope])
  rw [show dimerS x 1 = Real.sqrt (1 - x ^ 2) by unfold dimerS; norm_num] at free
  have hartree : HasDerivAt (dimerHartree U) (2 * U * x) x := by
    have h := ((((hasDerivAt_id x).pow 2).const_add 1).const_mul U)
    convert h using 1
    · funext y; dsimp [dimerHartree]; ring
    · dsimp; ring
  simp only [zero_mul, zero_div, zero_add] at free
  exact ((hasDerivAt_lieb_hubD ht hz he).sub free).sub hartree

/-- The noninteracting dimer has zero XC energy at every physical density. -/
@[simp] theorem dimerXCEnergy_noninteracting (t x : ℝ) : dimerXCEnergy t 0 x = 0 := by
  simp [dimerXCEnergy, dimerHartree]

/-- At equal occupations the interacting and free symmetric energies give the XC energy. -/
theorem dimerXCEnergy_zero {t U : ℝ} (ht : 0 < t) :
    dimerXCEnergy t U 0 = (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 + 2 * t - U := by
  have hρ : (![1 + (0 : ℝ), 1 - 0] : Fin 2 → ℝ) = fun _ => 1 := by
    funext i; fin_cases i <;> simp
  rw [dimerXCEnergy, (lieb_hubD_asymmetric_KS ht (x := 0) (by norm_num)).1,
    hρ, lieb_hubD_symmetric ht.ne', dimerHartree]
  simp
  ring

/-- At equal occupations the potential difference vanishes, also for positive interaction. -/
theorem hasDerivAt_dimerXCEnergy_zero {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) :
    HasDerivAt (dimerXCEnergy t U) 0 0 := by
  let g := fun z : ℝ => U / 2 * dimerS 0 z - 2 * t * (1 - z)
  have hc : ContinuousOn g (Icc 0 1) := by dsimp [g, dimerS]; fun_prop
  have hl : g 0 < 0 := by simpa [g, dimerS] using (show 0 < 2 * t by positivity)
  have hr : 0 ≤ g 1 := by simpa [g, dimerS] using (show 0 ≤ U / 2 by positivity)
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc ⟨hl.le, hr⟩
  have hpos : 0 < z := hz.1.lt_of_ne (by rintro rfl; linarith)
  have root : dimerSlope U 0 z = 2 * t * (1 - z) := by simpa [g, dimerSlope] using sub_eq_zero.mp he
  have hz' : z ∈ Ioc |(0 : ℝ)| 1 := by simpa using And.intro hpos hz.2
  simpa using hasDerivAt_dimerXCEnergy ht hz' root

end DFT.Lattice.Bridge.HubbardDimer
