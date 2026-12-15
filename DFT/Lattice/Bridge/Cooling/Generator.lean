/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Normed.InjectiveLimit
import DFT.Lattice.Bridge.Cooling.Fields

/-!
# The one-body fields selected by cooling at fixed hopping

## Main results

* `generator_limit` proves convergence of the physical generator for every fitting path.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu Pairing QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {r q t : ℝ}

def limitGen (t r q : ℝ) : Doubled :=
  ((t / slope r q : ℝ) : ℂ) •
    (weight r - weight r * candidate q - candidate q * weight r)

lemma weight_formula (h : Root r q) :
    weight r = (52 : ℂ) • (1 : Doubled) -
      ((r * q / 260 : ℝ) : ℂ)⁻¹ • defect (candidate q) := by
  rw [defect, root_defect h, inv_smul_smul₀
    (Complex.ofReal_ne_zero.mpr (div_pos h.pos (by norm_num)).ne')]
  simp only [weight, Complex.ofReal_neg, neg_smul]
  module

lemma weight_commute (h : Root r q) : Commute (weight r) (candidate q) := by
  rw [weight_formula h]
  have hc := Commute.refl (candidate q)
  exact ((Commute.one_left _).smul_left _).sub_left
    ((hc.sub_left (hc.mul_left hc)).smul_left _)

private lemma limit_commute (h : Root r q) : Commute (limitGen t r q) (candidate q) :=
  let hc := Commute.refl (candidate q)
  let hw := weight_commute h
  ((hw.sub_left (hw.mul_left hc)).sub_left (hc.mul_left hw)).smul_left _

private lemma limit_defect (h : Root r q) : limitGen t r q * defect (candidate q) = 0 := by
  have he : weight r * defect (candidate q) = 0 := orthogonal h
  rw [limitGen, Matrix.smul_mul, (weight_commute h).eq, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc, he, Matrix.mul_zero, sub_zero, sub_zero, smul_zero]

private def turn (A : Doubled) := Aᵀ.submatrix Sum.swap Sum.swap

private lemma turn_mul (A B : Doubled) : turn (A * B) = turn B * turn A := by
  rw [turn, transpose_mul, submatrix_mul _ _ _ _ _ (Equiv.sumComm (Fin 4) (Fin 4)).bijective]
  rfl

private lemma turn_sub (A B : Doubled) : turn (A - B) = turn A - turn B := by
  ext i j; rfl

private lemma turn_smul (c : ℂ) (A : Doubled) : turn (c • A) = c • turn A := by
  ext i j; rfl

private lemma limit_odd (h : Root r q) : oddPart (limitGen t r q) = 0 := by
  have hg : turn (candidate q) = 1 - candidate q := (complement (candidate_compatible q)).symm
  have hd : turn (defect (candidate q)) = defect (candidate q) := by
    rw [defect, turn_sub, turn_mul, hg]; noncomm_ring
  have ho : turn 1 = 1 := by
    ext i j
    have he : i.swap = j.swap ↔ i = j :=
      ⟨fun h => by simpa using congrArg Sum.swap h, by rintro rfl; rfl⟩
    simp [turn, Matrix.one_apply, he]
  have hw : turn (weight r) = weight r := by
    rw [weight_formula h, turn_sub, turn_smul, turn_smul, hd, ho]
  have he : turn (limitGen t r q) = -limitGen t r q := by
    rw [limitGen, turn_smul, turn_sub, turn_sub, turn_mul, turn_mul, hw, hg, ← smul_neg]
    congr 1
    noncomm_ring
  change limitGen t r q + turn (limitGen t r q) = 0
  rw [he, add_neg_cancel]

private lemma site_residual (a b z : ℂ) :
    residual (siteScalar a b + z • swapSites) = z • swapSites := by
  unfold residual
  have h0 : (siteScalar a b + z • swapSites) 0 0 = a := by simp [siteScalar, swapSites]
  have h2 : (siteScalar a b + z • swapSites) 2 2 = b := by simp [siteScalar, swapSites]
  rw [h0, h2, add_sub_cancel_left]

lemma limit_normal (t r q : ℝ) :
    top (limitGen t r q) =
      ((t / slope r q : ℝ) : ℂ) •
      (siteScalar (-26/3 - 10*r*q) (-52/3 - 10*r*q) - (slope r q : ℂ) • swapSites) := by
  rw [← gradient, limitGen, weight, splitMatrix, ← fromBlocks_one, fromBlocks_smul,
    fromBlocks_smul, fromBlocks_add, smul_zero, zero_add, candidate, nambuMatrix,
    normal_transpose, pairs_adj, fromBlocks_multiply, fromBlocks_multiply]
  rfl

private lemma limit_residual (h : Root r q) (ht : 0 < t * r) :
    residual (top (limitGen t r q)) = -(t : ℂ) • swapSites := by
  let c : ℂ := ↑(t / slope r q)
  have he : c * (slope r q : ℂ) = t := by
    unfold c
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (right_ne_zero_of_mul (slope_pos h ht).ne')]
  have ha (a b : ℂ) : c • siteScalar a b = siteScalar (c * a) (c * b) := by
    ext i j
    fin_cases i <;> simp [siteScalar, diagonal]
  rw [limit_normal, smul_sub, smul_smul, he, ha, sub_eq_add_neg, ← neg_smul, site_residual]

private abbrev Target := Doubled × Doubled × Doubled × Block

private def equations (G : Doubled) : Doubled →L[ℂ] Target :=
  LinearMap.toContinuousLinearMap {
    toFun B := (B * defect G, B * G - G * B, oddPart B, residual (top B))
    map_add' B C := by
      simp only [Matrix.add_mul, Matrix.mul_add, Prod.mk_add_mk, Prod.mk.injEq,
        add_sub_add_comm, true_and]
      constructor
      · ext i j; simp [oddPart]; abel
      · ext i j
        fin_cases i <;> simp [top, residual, siteScalar, diagonal] <;> split <;> abel
    map_smul' c B := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Prod.smul_mk, Prod.mk.injEq,
        RingHom.id_apply, true_and]
      constructor
      · ext i j; simp [oddPart, mul_add]
      · ext i j
        fin_cases i <;> simp [top, residual, siteScalar, diagonal, mul_sub]
  }

private lemma continuous_equations : Continuous equations := by
  apply continuous_clm_apply.mpr
  intro B
  change Continuous (fun G => (B * defect G, B * G - G * B, oddPart B, residual (top B)))
  have h : Continuous (fun G : Doubled => G) := continuous_id'
  have k : Continuous (fun _ : Doubled => B) := continuous_const
  exact (k.mul (h.sub (h.mul h))).prodMk (((k.mul h).sub (h.mul k)).prodMk
    (continuous_const.prodMk continuous_const))

private lemma injective (h : Root r q) : Function.Injective (equations (candidate q)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro B he
  change (B * defect (candidate q), B * candidate q - candidate q * B,
    oddPart B, residual (top B)) = (0, 0, 0, 0) at he
  simp only [Prod.mk.injEq, sub_eq_zero] at he
  exact unique h he.1 he.2.1 he.2.2.1 he.2.2.2

private lemma system (h : Root r q) (ht : 0 < t * r) :
    equations (candidate q) (limitGen t r q) = (0, 0, 0, -(t : ℂ) • swapSites) := by
  let G := candidate q
  let B := limitGen t r q
  change (B * defect G, B * G - G * B, oddPart B, residual (top B)) = _
  exact Prod.ext (limit_defect h) (Prod.ext (sub_eq_zero.mpr (limit_commute h).eq)
    (Prod.ext (limit_odd h) (limit_residual h ht)))

private lemma thermal_system (t β : ℝ) (hb : 0 < β) (v : Source → ℝ) :
    let H := (fixedScope t).ham v
    let B := generator H
    let G := generalizedRDM (gibbs H β)
    equations G B = (B * defect G, 0, 0, -(t : ℂ) • swapSites) := by
  intro H B G
  have hh : H.IsHermitian := (fixedScope t).isHermitian_ham _
  have hq : QuadraticFermion H :=
    reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) v
  have ho : oddPart B = 0 := by
    ext i j
    exact add_eq_zero_iff_eq_neg.mpr (generator_odd hq i j)
  have he : top B = _ := fixed_normal t v
  change (B * defect G, B * G - G * B, oddPart B, residual (top B)) = _
  rw [sub_eq_zero.mpr (hermitian_commute hh hq hb).2.eq, ho, he, add_comm, site_residual]

/-- Every fitting path converges in physical field space, without a boundedness hypothesis. -/
theorem generator_limit (h : Root r q) (ht : 0 < t * r) (w : ℝ → Source → ℝ)
    (hw : ∀ β : ℝ, 0 < β → Matches (gibbs ((fixedScope t).ham (w β)) β)) :
    Tendsto (fun β => generator ((fixedScope t).ham (w β))) atTop (𝓝 (limitGen t r q)) := by
  let H := fun β => (fixedScope t).ham (w β)
  let G := fun β => generalizedRDM (gibbs (H β) β)
  have hg : Tendsto G atTop (𝓝 (candidate q)) := by
    rw [← selected_matrix h ht]
    exact continuous_generalized.continuousAt.tendsto.comp (cooling_limit t w hw)
  have hh (β) : (H β).IsHermitian := (fixedScope t).isHermitian_ham _
  have hq (β) : QuadraticFermion (H β) :=
    reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) (w β)
  apply ContinuousLinearMap.tendsto_of_injective_limit (injective h)
    (continuous_equations.continuousAt.tendsto.comp hg)
  rw [system h ht]
  apply Tendsto.congr' _ ((soft_limit hh hq).prodMk_nhds
    (tendsto_const_nhds (x := ((0 : Doubled), (0 : Doubled), -(t : ℂ) • swapSites))))
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact (thermal_system t β hb (w β)).symm

end
end DFT.Lattice.Bridge.PairedSites.Cooling
