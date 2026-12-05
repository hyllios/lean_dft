/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.FixedInteraction

/-!
# The Galitskii–Migdal energy formula

## Main results

* `galitskii_migdal`: for a finite fermion system with one- and two-body terms, the spectral
  weights below a chemical potential in the gap give the ground-state energy. Each occupied pole
  of frequency `ω` and weight `W` contributes `(ω tr W + tr (h W)) / 2`.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody

variable {M N : ℕ} {H : FockOp M} {Ψ : Fock M} {E μ : ℝ}

/-- The nonzero addition and removal transitions of a single state lie on the two
sides of the chemical potential. -/
abbrev IsActiveGapPure (hH : H.IsHermitian) (N : ℕ) (Ψ : Fock M) (E μ : ℝ) :=
  IsActiveGap hH N (fun _ : Fin 1 => 1) (fun _ => Ψ) (fun _ => E) μ

lemma activeGapPure_of_chemGap (hH : H.IsHermitian) (hc : IsNumConserving H)
    (hg : IsChemGap H N E μ) (Ψ : Fock M) : IsActiveGapPure hH N Ψ E μ :=
  activeGap_of_chemGap hc (fun _ => hg) _ _

/-- Integrating a function against the spectral weights below the chemical potential selects
exactly the removal part of the sector Lehmann representation. -/
private theorem occupied_sum (hH : H.IsHermitian) (hc : IsNumConserving H)
    (hN : IsNState N Ψ) (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hg : IsActiveGapPure hH N Ψ E μ)
    (f : ℝ → ℂ) :
    ∑ k, (if lehmannPole hH E k < μ then f (lehmannPole hH E k) else 0) • lehmannWeight hH Ψ k =
      ∑ b, f (E - sectorEnergy hH _ b) •
        vecMulVec (holeVec hH N Ψ b) (star (holeVec hH N Ψ b)) := by
  let ω := ensPole hH N (fun _ : Fin 1 => E)
  let W := ensWeight hH N (fun _ : Fin 1 => 1) (fun _ => Ψ)
  have heq (z : ℂ) (hz : 0 < z.im) :
      ∑ k, (z - lehmannPole hH E k)⁻¹ • lehmannWeight hH Ψ k = ∑ p, (z - ω p)⁻¹ • W p := by
    rw [← greenMat_eq_lehmann hH he hz, ← greenEns_eq_ensSector hc (fun _ => hN) (fun _ => he) hz]
    simp [greenEns]
  rw [sum_smul_eq_of_lehmann heq (fun x => if x < μ then f x else 0), sum_cut_activeGap hg]
  simp [ensWeight]

/-- The occupied zeroth moment of the full Lehmann expansion is the one-body density operator. -/
theorem sum_lt_lehmannWeight_of_activeGap (hH : H.IsHermitian) (hc : IsNumConserving H) (hN : IsNState N Ψ)
    (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hg : IsActiveGapPure hH N Ψ E μ) :
    ∑ k, (if lehmannPole hH E k < μ then (1 : ℂ) else 0) • lehmannWeight hH Ψ k = (rdm1 Ψ)ᵀ := by
  simpa only [one_smul, sum_hole_weight hN] using occupied_sum hH hc hN he hg (fun _ => 1)

/-- Occupied zeroth moment under a sector-wide chemical-potential gap. -/
theorem sum_lt_lehmannWeight (hH : H.IsHermitian) (hc : IsNumConserving H) (hN : IsNState N Ψ)
    (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hg : IsChemGap H N E μ) :
    ∑ k, (if lehmannPole hH E k < μ then (1 : ℂ) else 0) • lehmannWeight hH Ψ k = (rdm1 Ψ)ᵀ :=
  sum_lt_lehmannWeight_of_activeGap hH hc hN he (activeGapPure_of_chemGap hH hc hg Ψ)

/-- The diagonal first removal moment is the expectation of `cᵢ† [cᵢ,H]`. -/
private theorem hole_first_moment (hH : H.IsHermitian) (hc : IsNumConserving H)
    (hN : IsNState N Ψ) (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (i : Fin M) :
    ∑ b, ((E - sectorEnergy hH _ b : ℝ) : ℂ) *
        (holeVec hH N Ψ b i * star (holeVec hH N Ψ b i)) =
      expectL Ψ (cre i * (ann i * H - H * ann i)) := by
  let u := annOp i Ψ
  let T := (E : ℂ) • (1 : Fock M →L[ℂ] Fock M) - toFockCLM H
  have hexp := sum_sectorBasis hH (P := fun s => s.card + 1 = N)
    (u := u) (fun s hs => annOp_apply_eq_zero (fun t ht => isNState_apply_eq_zero hN ht) i hs)
  calc
    _ = inner ℂ u (T u) := by
      conv_rhs => rhs; rw [← hexp, map_sum]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_smul, inner_smul_right, T, _root_.sub_apply, _root_.smul_apply,
        _root_.one_apply_eq_self, toFockCLM_sectorBasis hH (blk_card_succ hc N),
        inner_sub_right, inner_smul_right, holeVec, Complex.star_def, inner_conj_symm, u,
        Complex.ofReal_sub]
      ring
    _ = _ := by
      simp only [T, u, _root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self,
        expectL_apply, map_mul, map_sub, mul_apply_eq_comp, ← creOp.eq_def, ← annOp.eq_def,
        inner_sub_right, inner_creOp, he, map_smul, inner_smul_right]

variable (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

/-- Summing the removal commutators counts each one-body term once and each two-body term twice. -/
private theorem sum_cre_comm_ham :
    ∑ i, cre i * (ann i * ham h V - ham h V * ann i) =
      oneBody h + (twoBody V + twoBody V) := by
  have hsplit (i : Fin M) : ann i * ham h V - ham h V * ann i =
      (ann i * oneBody h - oneBody h * ann i) + (ann i * twoBody V - twoBody V * ann i) := by
    simp only [ham, mul_add, add_mul]; abel
  simp only [hsplit, comm_ann_oneBody, comm_ann_twoBody, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_smul_comm]
  congr 1
  simp only [twoBody, ← Finset.smul_sum, ← smul_add]
  congr 1
  -- Contract the two Kronecker deltas with the creation operator.
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
    enter [2, c]
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, ← smul_add, ← Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← mul_assoc, cre_mul_cre_eq b a, neg_mul, sub_neg_eq_add]

/-- The first energy moment of the removal weights, summed over all orbitals. This
identity holds for every fixed-number eigenstate, including in the absence of a gap. -/
theorem removal_energy_sum (hH : (ham h V).IsHermitian) {Ψ : Fock M} {N : ℕ} {E : ℝ}
    (hN : IsNState N Ψ) (he : toFockCLM (ham h V) Ψ = (E : ℂ) • Ψ) :
    (∑ b, ((E - sectorEnergy hH (fun s => s.card + 1 = N) b : ℝ) : ℂ) *
    (vecMulVec (holeVec hH N Ψ b) (star (holeVec hH N Ψ b))).trace) =
    expectL Ψ (oneBody h + (twoBody V + twoBody V)) := by
  simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← sum_cre_comm_ham, map_sum]
  exact Finset.sum_congr rfl fun i _ => hole_first_moment hH (isNumConserving_ham h V) hN he i

/-- **Galitskii–Migdal formula** in the finite Lehmann representation. At a chemical potential
in the gap, the occupied spectral integral of `ω I + h` gives twice the ground-state energy. -/
theorem galitskii_migdal_of_activeGap (hH : (ham h V).IsHermitian) (hgs : IsNGround (ham h V) N Ψ E)
    (hg : IsActiveGapPure hH N Ψ E μ) :
    (E : ℂ) = (2 : ℂ)⁻¹ * ∑ k, if lehmannPole hH E k < μ then
      (lehmannPole hH E k : ℂ) * (lehmannWeight hH Ψ k).trace +
        (h * lehmannWeight hH Ψ k).trace else 0 := by
  obtain ⟨hN, he, _⟩ := hgs
  have hc := isNumConserving_ham h V
  have hzero := sum_lt_lehmannWeight_of_activeGap hH hc hN he hg
  have hone := congrArg Matrix.trace (occupied_sum hH hc hN he hg (fun x => (x : ℂ)))
  simp only [trace_sum, trace_smul, smul_eq_mul] at hone
  have hmoment := removal_energy_sum h V hH hN he
  have hh := congrArg (fun A => (h * A).trace) hzero
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul] at hh
  have htrace : (h * (rdm1 Ψ)ᵀ).trace = expectL Ψ (oneBody h) := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, oneBody, map_sum, map_smul,
      expectL_cre_ann, smul_eq_mul]
  have henergy : expectL Ψ (ham h V) = (E : ℂ) := by
    rw [expectL_apply, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hN.1]
    simp
  rw [hmoment, map_add, map_add] at hone
  rw [htrace] at hh
  calc
    _ = (2 : ℂ)⁻¹ * ((expectL Ψ (oneBody h) + (expectL Ψ (twoBody V) + expectL Ψ (twoBody V))) +
        expectL Ψ (oneBody h)) := by rw [← henergy, ham, map_add]; ring
    _ = _ := by
      rw [← hone, ← hh, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- Galitskii–Migdal under a sector-wide gap. -/
theorem galitskii_migdal (hH : (ham h V).IsHermitian) (hgs : IsNGround (ham h V) N Ψ E)
    (hg : IsChemGap (ham h V) N E μ) :
    (E : ℂ) = (2 : ℂ)⁻¹ * ∑ k, if lehmannPole hH E k < μ then
      (lehmannPole hH E k : ℂ) * (lehmannWeight hH Ψ k).trace +
        (h * lehmannWeight hH Ψ k).trace else 0 :=
  galitskii_migdal_of_activeGap h V hH hgs
    (activeGapPure_of_chemGap hH (isNumConserving_ham h V) hg Ψ)

end QM.Green
