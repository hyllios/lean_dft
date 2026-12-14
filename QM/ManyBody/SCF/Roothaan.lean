/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Analytic.GradientInequality
import ForMathlib.Topology.Instances.UnitaryGroup
import QM.ManyBody.SCF.OptimalDamping
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The undamped Roothaan iteration

## Main results

* `roothaan_descent` gives the pair-energy decrease in terms of the uniform gap
  and the squared Hilbert--Schmidt distance between two consecutive same-parity iterates.
* `roothaan_cluster_pair` identifies mutual Fock minimizers at every accumulation pair.
* `roothaan_parity_of_local_gradient_inequality` proves convergence of each parity
  subsequence under a local Łojasiewicz inequality at the mutual minimizers.
* `roothaan_parity_of_curve_selection` reduces that inequality to analytic arc selection
  in an ordinary matrix space.
-/

namespace QM.ManyBody

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {M : ℕ}
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- Squared Hilbert--Schmidt norm in the unnormalized trace convention. -/
noncomputable def hsSquare (X : Mat[M]) : ℝ := (Xᴴ * X).trace.re

open scoped Matrix.Norms.Frobenius in
lemma hsSquare_eq_norm_sq (X : Mat[M]) : hsSquare X = ‖X‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [hsSquare, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Real.rpow_two]
  exact Finset.sum_comm

private noncomputable def mask (S : Finset (Fin M)) : Mat[M] :=
  diagonal (fun i => if i ∈ S then 1 else 0)

private lemma diag_cost (e : Fin M → ℝ) (Q : Mat[M]) :
    ((diagonal fun i => (e i : ℂ)) * Q).trace.re = ∑ i, e i * (Q i i).re := by
  simp [trace, diag_apply, diagonal_mul, Complex.re_sum]

private lemma occupied_cost (e : Fin M → ℝ) (S : Finset (Fin M)) (Q : Mat[M])
    (hQ : Q.PosSemidef) (hc : (1 - Q).PosSemidef) (hi : Q * Q = Q)
    (ht : Q.trace = (mask S).trace) {μ γ : ℝ}
    (ho : ∀ i ∈ S, e i ≤ μ) (hu : ∀ i ∉ S, μ + γ ≤ e i) :
    γ / 2 * hsSquare (Q - mask S) ≤
      ((diagonal fun i => (e i : ℂ)) * (Q - mask S)).trace.re := by
  let p := fun i => if i ∈ S then (1 : ℝ) else 0
  let q := fun i => (Q i i).re
  have pm (i) : ((mask S) i i).re = p i := by by_cases h : i ∈ S <;> simp [mask, p, h]
  have qm (i) : 0 ≤ q i := (Complex.nonneg_iff.mp (hQ.diag_nonneg (i := i))).1
  have qt (i) : q i ≤ 1 := by
    have := (Complex.nonneg_iff.mp (hc.diag_nonneg (i := i))).1
    simpa [q] using this
  have eqtr : ∑ i, q i = ∑ i, p i := by
    simpa only [trace, diag_apply, Complex.re_sum, pm, q] using congrArg Complex.re ht
  have ph : (mask S).IsHermitian := by
    apply isHermitian_diagonal_iff.mpr; intro i; split <;> simp
  have pp : mask S * mask S = mask S := by
    unfold mask; rw [diagonal_mul_diagonal]; congr 1; funext i; split <;> simp
  have prod : ((mask S) * Q).trace.re = ∑ i, p i * q i := by
    have he : mask S = diagonal (fun i => (p i : ℂ)) := by
      unfold mask; congr 1; funext i; by_cases h : i ∈ S <;> simp [p, h]
    rw [he]; exact diag_cost p Q
  have hh : hsSquare (Q - mask S) = ∑ i, (q i + p i - 2 * (p i * q i)) := by
    simp only [hsSquare, conjTranspose_sub, hQ.isHermitian.eq, ph.eq, Matrix.sub_mul,
      Matrix.mul_sub, hi, pp, trace_sub, Complex.sub_re, trace_mul_comm Q (mask S), prod,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [trace, Complex.re_sum, diag_apply, pm, q]; ring
  rw [hh, diag_cost, Finset.mul_sum]
  have cen : ∑ i, (μ + γ/2) * (q i - p i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, eqtr, sub_self, mul_zero]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show γ/2 * (q i + p i - 2 * (p i * q i)) ≤
      e i * (q i - p i) - (μ + γ/2) * (q i - p i) by
      by_cases h : i ∈ S
      · simp only [p, ite_eq_left h, one_mul]
        nlinarith [mul_nonneg (sub_nonneg.mpr (ho i h)) (sub_nonneg.mpr (qt i))]
      · simp only [p, ite_eq_right h, zero_mul, mul_zero, sub_zero, add_zero]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hu i h)) (qm i)])
  simpa only [Finset.sum_sub_distrib, cen, sub_zero, Matrix.sub_apply, Complex.sub_re, pm, q]
    using hs

variable (h : Mat[M]) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

/-- In the density convention of `fockPairing` the trace-convention operator is
the transpose of `fockMat`. The spectral cutoff only separates occupied from
unoccupied levels, allowing degeneracy within either group. -/
def RoothaanStep (N : ℕ) (γ : ℝ) (D P : Mat[M]) : Prop :=
  ∃ (U : unitary Mat[M]) (e : Fin M → ℝ) (S : Finset (Fin M)) (μ : ℝ),
    S.card = N ∧ (∀ i ∈ S, e i ≤ μ) ∧ (∀ i ∉ S, μ + γ ≤ e i) ∧
    (fockMat h V D)ᵀ = Unitary.conjStarAlgAut ℂ Mat[M] U (diagonal fun i => (e i : ℂ)) ∧
    P = Unitary.conjStarAlgAut ℂ Mat[M] U (mask S)

/-- Symmetric polarization of twice the Hartree--Fock energy. -/
noncomputable def roothaanPairEnergy (D Q : Mat[M]) : ℝ :=
  (∑ a, ∑ b, h a b * D a b).re + fockPairing h V D Q

private lemma pair_swap (D Q : Mat[M]) :
    roothaanPairEnergy h V D Q = roothaanPairEnergy h V Q D := by
  simp only [roothaanPairEnergy, fockPairing, ← linear_eq_fockMat, Complex.add_re]; ring

private lemma trace_pairing (D Q : Mat[M]) :
    (((fockMat h V D)ᵀ) * Q).trace.re = fockPairing h V D Q := by
  simp only [fockPairing, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

private lemma rotated_trace (U : unitary Mat[M]) (X : Mat[M]) :
    (Unitary.conjStarAlgAut ℂ Mat[M] U X).trace = X.trace :=
  Matrix.trace_units_conj (Unitary.toUnits U) X

/-- Each spectral update produces an admissible projector of the prescribed trace. -/
theorem RoothaanStep.projector {N : ℕ} {γ : ℝ} {D P : Mat[M]}
    (step : RoothaanStep h V N γ D P) : P ∈ hfDensitySet M N ∧ P * P = P := by
  obtain ⟨U, _, S, _, hc, _, _, _, rfl⟩ := step
  let C := Unitary.conjStarAlgAut ℂ Mat[M] U
  have hm : (mask S).IsHermitian := by
    apply isHermitian_diagonal_iff.mpr; intro i; split <;> simp
  have hi : mask S * mask S = mask S := by
    unfold mask; rw [diagonal_mul_diagonal]; congr 1; funext i; split <;> simp
  have hh : (C (mask S))ᴴ = C (mask S) := by
    change star (C (mask S)) = C (mask S)
    rw [← map_star]; exact congrArg C hm
  have hid : C (mask S) * C (mask S) = C (mask S) := by rw [← map_mul, hi]
  obtain ⟨hch, hci⟩ := one_sub_proj hh hid
  refine ⟨⟨posSemidef_of_proj hh hid, posSemidef_of_proj hch hci,?_⟩, hid⟩
  rw [rotated_trace, ← hc]
  simp [mask, trace, diag_apply]

private lemma rotated_hs (U : unitary Mat[M]) (X : Mat[M]) :
    hsSquare (Unitary.conjStarAlgAut ℂ Mat[M] U X) = hsSquare X := by
  let C := Unitary.conjStarAlgAut ℂ Mat[M] U
  change (star (C X) * C X).trace.re = _
  rw [← map_star, ← map_mul, rotated_trace]; rfl

/-- The gap gives a quantitative variational inequality against any competing
rank-`N` projector in the same orbital space. -/
theorem roothaan_gap_bound {N : ℕ} {γ : ℝ} {D P Q : Mat[M]}
    (step : RoothaanStep h V N γ D P) (hQ : Q ∈ hfDensitySet M N) (hi : Q * Q = Q) :
    γ / 2 * hsSquare (Q - P) ≤ fockPairing h V D Q - fockPairing h V D P := by
  obtain ⟨U, e, S, μ, hn, ho, hu, hF, rfl⟩ := step
  let C := Unitary.conjStarAlgAut ℂ Mat[M] U
  let X := C.symm Q
  have hx : X.PosSemidef := hQ.1.conjTranspose_mul_mul_same (U : Mat[M])
  have hc : (1 - X).PosSemidef := by
    have hc' : (C.symm (1 - Q)).PosSemidef := hQ.2.1.conjTranspose_mul_mul_same (U : Mat[M])
    simpa only [map_sub, map_one] using hc'
  have hi' : X * X = X := by change C.symm Q * C.symm Q = _; rw [← map_mul, hi]
  have xtr : X.trace = Q.trace := Matrix.trace_units_conj' (Unitary.toUnits U) Q
  have ht : X.trace = (mask S).trace := by
    rw [xtr, hQ.2.2, ← hn]; simp [mask, trace, diag_apply]
  have b := occupied_cost e S X hx hc hi' ht ho hu
  have ident : Q - C (mask S) = C (X - mask S) := by rw [map_sub, C.apply_symm_apply]
  rw [← trace_pairing, ← trace_pairing, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, hF,
    ident, rotated_hs, ← map_mul, rotated_trace]
  exact b

/-- Along the undamped iteration the pair energy pays at least half the gap times
the squared Hilbert--Schmidt distance of each two-step displacement. -/
theorem roothaan_descent {N : ℕ} {γ : ℝ} (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N) (proj : ∀ k, D k * D k = D k)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) (k : ℕ) :
    γ / 2 * hsSquare (D k - D (k + 2)) ≤
      roothaanPairEnergy h V (D k) (D (k + 1)) -
        roothaanPairEnergy h V (D (k + 1)) (D (k + 2)) := by
  rw [pair_swap h V (D k)]
  simpa only [roothaanPairEnergy, add_sub_add_left_eq_sub] using
    roothaan_gap_bound h V (step (k + 1)) (adm k) (proj k)

/-- The pair energy is continuous in the two density matrices jointly. -/
lemma continuous_roothaanPairEnergy :
    Continuous (fun p : Mat[M] × Mat[M] => roothaanPairEnergy h V p.1 p.2) := by
  unfold roothaanPairEnergy
  exact Continuous.add (by fun_prop) (continuous_fockPairing h V)

private lemma compact_pair_bound {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (hn : K.Nonempty) (f : X × X → ℝ) (hf : Continuous f) :
    ∃ b, ∀ x ∈ K, ∀ y ∈ K, b ≤ f (x, y) := by
  obtain ⟨p, _, hp⟩ := (hk.prod hk).exists_isMinOn (hn.prod hn) hf.continuousOn
  exact ⟨f p, fun _ hx _ hy => isMinOn_iff.mp hp _ ⟨hx, hy⟩⟩

private lemma pair_lower_bound {N : ℕ} (D : ℕ → Mat[M]) (adm : ∀ k, D k ∈ hfDensitySet M N) :
    ∃ b : ℝ, ∀ k, b ≤ roothaanPairEnergy h V (D k) (D (k + 1)) := by
  obtain ⟨b, hb⟩ := compact_pair_bound (compact_hfDensitySet (M := M) N) ⟨D 0, adm 0⟩
    _ (continuous_roothaanPairEnergy h V)
  exact ⟨b, fun k => hb _ (adm k) _ (adm (k + 1))⟩

open scoped Matrix.Norms.Frobenius in
/-- The gap and compactness make the squared two-step distances summable. -/
theorem roothaan_summable_sq {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N) (proj : ∀ k, D k * D k = D k)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) :
    Summable fun k => ‖D k - D (k + 2)‖ ^ 2 := by
  let E := fun k => roothaanPairEnergy h V (D k) (D (k + 1))
  obtain ⟨b, hb⟩ := pair_lower_bound h V D adm
  apply summable_of_sum_range_le (fun _ => sq_nonneg _) (c := (E 0 - b)/(γ/2))
  intro k; apply (le_div_iff₀ (half_pos hγ)).mpr
  have telescope (m : ℕ) : (∑ i ∈ range m, ‖D i - D (i + 2)‖ ^ 2) * (γ/2) ≤ E 0 - E m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul]
      have hd := roothaan_descent h V D adm proj step m
      rw [hsSquare_eq_norm_sq] at hd
      change γ/2 * _ ≤ E m - E (m + 1) at hd
      linarith
  exact (telescope k).trans (sub_le_sub_left (hb k) _)

/-- The pair energy has a finite limit approached from above. -/
theorem roothaan_pair_energy_limit {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N) (proj : ∀ k, D k * D k = D k)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) :
    let E := fun k => roothaanPairEnergy h V (D k) (D (k + 1))
    (∀ k, (⨅ j, E j) ≤ E k) ∧ Tendsto E atTop (𝓝 (⨅ j, E j)) := by
  intro E
  obtain ⟨b, hb⟩ := pair_lower_bound h V D adm
  have bounded : BddBelow (Set.range E) := ⟨b, Set.forall_mem_range.mpr hb⟩
  have mono : Antitone E := antitone_nat_of_succ_le fun k => by
    have hd := roothaan_descent h V D adm proj step k
    rw [hsSquare_eq_norm_sq] at hd
    exact sub_nonneg.mp ((mul_nonneg (half_pos hγ).le (sq_nonneg _)).trans hd)
  exact ⟨fun k => ciInf_le bounded k, tendsto_atTop_ciInf mono bounded⟩

private lemma step_commutes {N : ℕ} {γ : ℝ} {D P : Mat[M]}
    (st : RoothaanStep h V N γ D P) : Commute (fockMat h V D)ᵀ P := by
  obtain ⟨U, e, S, _, _, _, _, hf, hp⟩ := st
  rw [hf, hp]
  apply Commute.map
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  simp [diagonal_mul_diagonal, mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- At each pair the next spectral projector commutes with the Fock operator.
This bounds the remaining commutator by the two-step displacement. -/
theorem roothaan_commutator_bound {N : ℕ} {γ : ℝ} (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, let F := (fockMat h V (D (k + 1)))ᵀ
      ‖F * D k - D k * F‖ ≤ C * ‖D k - D (k + 2)‖ := by
  let f := fun X : Mat[M] => ‖(fockMat h V X)ᵀ‖
  have cf : Continuous f := by unfold f fockMat; fun_prop
  obtain ⟨p, _, hm⟩ := (compact_hfDensitySet (M := M) N).exists_isMaxOn
    (show (hfDensitySet M N).Nonempty from ⟨D 0, adm 0⟩) cf.continuousOn
  have nn : 0 ≤ f p := norm_nonneg _
  refine ⟨2 * f p + 1, by linarith,?_⟩
  intro k F
  let Z := D k - D (k + 2)
  have he : F * D k - D k * F = F * Z - Z * F := by
    dsimp [Z]; rw [Matrix.mul_sub, Matrix.sub_mul, (step_commutes h V (step (k + 1))).eq]; abel
  have hf : ‖F‖ ≤ f p := isMaxOn_iff.mp hm _ (adm _)
  rw [he]
  calc
    ‖F * Z - Z * F‖ ≤ ‖F * Z‖ + ‖Z * F‖ := norm_sub_le _ _
    _ ≤ ‖F‖ * ‖Z‖ + ‖Z‖ * ‖F‖ := add_le_add (frobenius_norm_mul _ _) (frobenius_norm_mul _ _)
    _ ≤ (2 * f p + 1) * ‖Z‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hf (norm_nonneg Z), norm_nonneg Z]

/-- A rank-`N` projector minimizing the Fock energy at `D`, with the quadratic
separation furnished by the occupied--unoccupied spectral gap. -/
def RoothaanMinimum (N : ℕ) (γ : ℝ) (D P : Mat[M]) : Prop :=
  P ∈ hfDensitySet M N ∧ P * P = P ∧ ∀ T ∈ hfDensitySet M N, T * T = T →
    γ / 2 * hsSquare (T - P) ≤ fockPairing h V D T - fockPairing h V D P

open scoped Matrix.Norms.Frobenius in
/-- The gap makes the occupied projector the unique minimizer among the rank-`N` projectors. -/
theorem RoothaanMinimum.unique {N : ℕ} {γ : ℝ} (hγ : 0 < γ) {D P Q : Mat[M]}
    (hP : RoothaanMinimum h V N γ D P) (hQ : Q ∈ hfDensitySet M N) (proj : Q * Q = Q)
    (hcost : fockPairing h V D Q ≤ fockPairing h V D P) : Q = P := by
  have hh := hP.2.2 Q hQ proj
  rw [hsSquare_eq_norm_sq] at hh
  have hn := nonpos_of_mul_nonpos_right (hh.trans (sub_nonpos.mpr hcost)) (half_pos hγ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (Q - P)]))

private lemma exists_cutoff {e : Fin M → ℝ} {S : Finset (Fin M)} {γ : ℝ}
    (gap : ∀ i ∈ S, ∀ j ∉ S, e i + γ ≤ e j) :
    ∃ μ, (∀ i ∈ S, e i ≤ μ) ∧ (∀ j ∉ S, μ + γ ≤ e j) := by
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi, hm⟩ := S.exists_max_image e hs
    exact ⟨_, hm, gap i hi⟩
  · by_cases ht : (Finset.univ : Finset (Fin M)).Nonempty
    · obtain ⟨j, _, hm⟩ := Finset.univ.exists_min_image e ht
      refine ⟨e j - γ, fun i hi => (hs ⟨i, hi⟩).elim, fun k _ => ?_⟩
      simpa using hm k (Finset.mem_univ _)
    · exact ⟨0, fun i _ => (ht ⟨i, Finset.mem_univ _⟩).elim,
        fun i _ => (ht ⟨i, Finset.mem_univ _⟩).elim⟩

open Set in
/-- A uniform spectral cutoff persists in limits of consecutive densities. -/
theorem isClosed_roothaanStep (N : ℕ) (γ : ℝ) :
    IsClosed {z : Mat[M] × Mat[M] | RoothaanStep h V N γ z.1 z.2} := by
  classical
  let U := ↥(unitary Mat[M])
  let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_unitaryGroup
  let T := (Mat[M] × Mat[M]) × U
  let F (z : T) := (fockMat h V z.1.1)ᵀ
  let C (z : T) := Unitary.conjStarAlgAut ℂ Mat[M] z.2
  let e (z : T) (i : Fin M) := ((C z).symm (F z) i i).re
  let inc (S : Finset (Fin M)) : Set T := {z | S.card = N ∧
    F z = C z (diagonal fun i => (e z i : ℂ)) ∧
    z.1.2 = C z (diagonal fun i => if i ∈ S then 1 else 0) ∧
    ∀ i ∈ S, ∀ j ∉ S, e z i + γ ≤ e z j}
  have cf : Continuous F := by unfold F fockMat; fun_prop
  have cu : Continuous (fun z : T => (z.2 : Mat[M])) :=
    continuous_subtype_val.comp continuous_snd
  have ce (i : Fin M) : Continuous (fun z => e z i) := by
    simp only [e, C, Unitary.conjStarAlgAut_symm_apply]
    exact Complex.continuous_re.comp (((cu.star.mul cf).mul cu).matrix_elem i i)
  have cC (g : T → Mat[M]) (cg : Continuous g) : Continuous (fun z => C z (g z)) := by
    simp only [C, Unitary.conjStarAlgAut_apply]
    exact (cu.mul cg).mul cu.star
  have hd : Continuous (fun z => diagonal fun i => (e z i : ℂ)) := by
    apply continuous_matrix; intro i j
    by_cases hij : i = j
    · subst j; simpa [Function.comp_def] using Complex.continuous_ofReal.comp (ce i)
    · simpa [diagonal_apply_ne _ hij] using (continuous_const : Continuous (fun _ : T => (0 : ℂ)))
  have closed (S : Finset (Fin M)) : IsClosed (inc S) := by
    have gaps : IsClosed {z : T | ∀ i ∈ S, ∀ j ∉ S, e z i + γ ≤ e z j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_le ((ce i).add continuous_const) (ce j)
    exact isClosed_const.inter ((isClosed_eq cf (cC _ hd)).inter
      ((isClosed_eq (continuous_snd.comp continuous_fst) (cC _ continuous_const)).inter gaps))
  have eq : {z : Mat[M] × Mat[M] | RoothaanStep h V N γ z.1 z.2} =
      ⋃ S : Finset (Fin M), Prod.fst '' inc S := by
    ext z
    constructor
    · rintro ⟨u, v, S, μ, hn, ho, hu, hf, hp⟩
      let w : T := (z, u)
      have he (i) : e w i = v i := by
        change (((Unitary.conjStarAlgAut ℂ Mat[M] u).symm ((fockMat h V z.1)ᵀ)) i i).re = _
        rw [hf, StarAlgEquiv.symm_apply_apply]; simp
      apply Set.mem_iUnion.mpr
      refine ⟨S, w, ⟨hn, ?_, hp, ?_⟩, rfl⟩
      · simpa only [he] using hf
      · intro i hi j hj
        rw [he, he]; exact (add_le_add_left (ho i hi) γ).trans (hu j hj)
    · rintro hz
      obtain ⟨S, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hn, hf, hp, hgap⟩ := hw
      obtain ⟨μ, ho, hu⟩ := exists_cutoff hgap
      exact ⟨w.2, e w, S, μ, hn, ho, hu, hf, hp⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun S => isClosedMap_fst_of_compactSpace _ (closed S)
private lemma closed_relation_limit {E : Type*} [TopologicalSpace E] (R : E → E → Prop)
    (closed : IsClosed {z : E × E | R z.1 z.2}) {a b : ℕ → E} {P Q : E}
    (ha : Tendsto a atTop (𝓝 P)) (hb : Tendsto b atTop (𝓝 Q)) (hs : ∀ k, R (a k) (b k)) :
    R P Q := closed.mem_of_tendsto (ha.prodMk_nhds hb) (.of_forall hs)

private lemma limit_step {N : ℕ} {γ : ℝ} {a b : ℕ → Mat[M]} {P Q : Mat[M]}
    (ha : Tendsto a atTop (𝓝 P)) (hb : Tendsto b atTop (𝓝 Q))
    (hs : ∀ k, RoothaanStep h V N γ (a k) (b k)) : RoothaanStep h V N γ P Q :=
  closed_relation_limit (RoothaanStep h V N γ) (isClosed_roothaanStep h V N γ) ha hb hs

/-- Whenever the even and odd iterates converge, each limiting projector is the
spectral update of the other with the original gap. -/
theorem roothaan_steps_of_parity_limits {N : ℕ} {γ : ℝ} (D : ℕ → Mat[M])
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) {P Q : Mat[M]}
    (he : Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P))
    (ho : Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q)) :
    RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P := by
  have he' : Tendsto (fun k : ℕ => D (2 * k + 1 + 1)) atTop (𝓝 P) := by
    simpa only [Function.comp_def, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
      he.comp (tendsto_add_atTop_nat 1)
  exact ⟨limit_step h V he ho (fun k => step (2 * k)),
    limit_step h V ho he' (fun k => step (2 * k + 1))⟩

/-- The gap certificate implies the quantitative minimum property of a spectral update. -/
theorem RoothaanStep.minimum {N : ℕ} {γ : ℝ} {D P : Mat[M]}
    (st : RoothaanStep h V N γ D P) : RoothaanMinimum h V N γ D P := by
  obtain ⟨a, p⟩ := st.projector h V
  exact ⟨a, p, fun _ ht hi => roothaan_gap_bound h V st ht hi⟩

open scoped Matrix.Norms.Frobenius in
/-- Every accumulation pair obeys both spectral updates with the original gap. -/
theorem roothaan_cluster_steps {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N) (proj : ∀ k, D k * D k = D k)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) {P Q : Mat[M]}
    (hc : MapClusterPt (P, Q) atTop (fun k => (D k, D (k + 1)))) :
    RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P := by
  obtain ⟨u, hu, hl⟩ := hc.tendsto_subseq
  have hx : Tendsto (fun k => D (u k)) atTop (𝓝 P) := (continuous_fst.tendsto (P, Q)).comp hl
  have hy : Tendsto (fun k => D (u k + 1)) atTop (𝓝 Q) := (continuous_snd.tendsto (P, Q)).comp hl
  have hs := (roothaan_summable_sq h V hγ D adm proj step).tendsto_atTop_zero
  have hn : Tendsto (fun k => ‖D k - D (k + 2)‖) atTop (𝓝 0) := by
    simpa using hs.sqrt
  have hz : Tendsto (fun k => D k - D (k + 2)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hp : Tendsto (fun k => D (u k + 2)) atTop (𝓝 P) := by
    simpa [Function.comp_def] using hx.sub (hz.comp hu.tendsto_atTop)
  exact ⟨limit_step h V hx hy (fun k => step (u k)),
    limit_step h V hy hp (fun k => step (u k + 1))⟩

open scoped Matrix.Norms.Frobenius in
/-- Each accumulation pair consists of mutual Fock minimizers. A two-cycle may
consist of distinct projectors, each minimizing at the other density. -/
theorem roothaan_cluster_pair {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N) (proj : ∀ k, D k * D k = D k)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1))) {P Q : Mat[M]}
    (hc : MapClusterPt (P, Q) atTop (fun k => (D k, D (k + 1)))) :
    RoothaanMinimum h V N γ P Q ∧ RoothaanMinimum h V N γ Q P := by
  obtain ⟨pq, qp⟩ := roothaan_cluster_steps h V hγ D adm proj step hc
  exact ⟨pq.minimum h V, qp.minimum h V⟩

private lemma power_drop {x y θ : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (ht : 0 < θ) (ht' : θ ≤ 1) :
    θ * (x - y) ≤ x ^ (1 - θ) * (x ^ θ - y ^ θ) := by
  rcases eq_or_lt_of_le (hy.trans hyx) with he | hx
  · have := le_antisymm (hyx.trans he.ge) hy
    simp [← he, this, Real.zero_rpow ht.ne']
  have hb := rpow_one_add_le_one_add_mul_self
    (s := y/x - 1) (by linarith [div_nonneg hy hx.le]) ht.le ht'
  rw [show 1 + (y/x - 1) = y/x by ring, Real.div_rpow hy hx.le] at hb
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hx θ)).mp hb
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le (1 - θ))
  have hp : x ^ (1 - θ) * x ^ θ = x := by rw [← Real.rpow_add hx]; simp
  rw [show x ^ (1 - θ) * ((1 + θ * (y/x - 1)) * x ^ θ) =
      (1 + θ * (y/x - 1)) * (x ^ (1 - θ) * x ^ θ) by ring,
    hp] at hh
  field_simp [hx.ne'] at hh
  rw [mul_sub (x ^ (1 - θ)), hp]
  nlinarith

/-- Finite length from the orbitwise Łojasiewicz estimate. The residual energy `e`
is measured above its limiting value and `d` is the two-step displacement. -/
private lemma finite_length {e d : ℕ → ℝ} {a c θ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (ht : 0 < θ) (ht' : θ ≤ 1)
    (he : ∀ k, 0 ≤ e k) (hd : ∀ k, 0 ≤ d k)
    (drop : ∀ k, a * (d k) ^ 2 ≤ e k - e (k + 1))
    (grad : ∀ k, (e k) ^ (1 - θ) ≤ c * d k) : Summable d := by
  have bound (k) : d k * (a * θ) ≤ c * ((e k) ^ θ - (e (k + 1)) ^ θ) := by
    have hm : e (k + 1) ≤ e k := by linarith [drop k, mul_nonneg ha.le (sq_nonneg (d k))]
    have nn := sub_nonneg.mpr (Real.rpow_le_rpow (he _) hm ht.le)
    by_cases hz : d k = 0
    · simpa [hz] using mul_nonneg hc.le nn
    apply le_of_mul_le_mul_left (a := d k) _ (lt_of_le_of_ne (hd k) (Ne.symm hz))
    calc
      d k * (d k * (a * θ)) = θ * (a * (d k) ^ 2) := by ring
      _ ≤ θ * (e k - e (k + 1)) := mul_le_mul_of_nonneg_left (drop k) ht.le
      _ ≤ _ := power_drop (he _) hm ht ht'
      _ ≤ (c * d k) * ((e k) ^ θ - (e (k + 1)) ^ θ) := mul_le_mul_of_nonneg_right (grad k) nn
      _ = _ := by ring
  apply summable_of_sum_range_le hd (c := c * (e 0) ^ θ/(a * θ))
  intro k; apply (le_div_iff₀ (mul_pos ha ht)).mpr
  have hs (m : ℕ) : (∑ i ∈ range m, d i) * (a * θ) ≤ c * ((e 0) ^ θ - (e m) ^ θ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul]; linarith [bound m]
  linarith [hs k, mul_nonneg hc.le (Real.rpow_nonneg (he k) θ)]

open scoped Matrix.Norms.Frobenius in
/-- Given the orbitwise gradient estimate, both parity subsequences converge.
The gap alone already gives the descent estimate used in this implication. -/
theorem roothaan_parity_of_gradient_estimate {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (D : ℕ → Mat[M])
    (adm : ∀ k, D k ∈ hfDensitySet M N) (proj : ∀ k, D k * D k = D k)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))
    {b c θ : ℝ} (hc : 0 < c) (ht : 0 < θ) (ht' : θ < 1)
    (hb : ∀ k, b ≤ roothaanPairEnergy h V (D k) (D (k + 1)))
    (grad : ∀ᶠ k in atTop, (roothaanPairEnergy h V (D k) (D (k + 1)) - b) ^ (1 - θ) ≤
      c * ‖D k - D (k + 2)‖) :
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanMinimum h V N γ P Q ∧ RoothaanMinimum h V N γ Q P := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 grad
  let d := fun k => ‖D k - D (k + 2)‖
  let E := fun k => roothaanPairEnergy h V (D k) (D (k + 1))
  have drop (k) : γ/2 * (d k) ^ 2 ≤ (E k - b) - (E (k + 1) - b) := by
    simpa [d, E, hsSquare_eq_norm_sq] using roothaan_descent h V D adm proj step k
  have hs : Summable d := (summable_nat_add_iff K).mp <|
    finite_length (e := fun k => E (k + K) - b) (d := fun k => d (k + K)) (half_pos hγ) hc ht ht'.le
      (fun k => sub_nonneg.mpr (hb _)) (fun k => norm_nonneg _)
      (fun k => by simpa [Nat.add_right_comm] using drop (k + K))
      (fun k => hK (k + K) (by omega))
  have parity (r : ℕ) : ∃ P, Tendsto (fun k : ℕ => D (2 * k + r)) atTop (𝓝 P) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    have sub := hs.comp_injective (i := fun k : ℕ => 2 * k + r)
      (by intro i j he; dsimp at he; omega)
    simpa only [Function.comp_def, d, dist_eq_norm,
      show ∀ k, 2 * (k + 1) + r = 2 * k + r + 2 by omega] using sub
  obtain ⟨P, hP⟩ := parity 0
  simp only [Nat.add_zero] at hP
  obtain ⟨Q, hQ⟩ := parity 1
  have hpq : MapClusterPt (P, Q) atTop (fun k => (D k, D (k + 1))) :=
    (hP.prodMk_nhds hQ).mapClusterPt.of_comp (StrictMono.tendsto_atTop
      (show StrictMono (fun k : ℕ => 2 * k) by intro i j hij; change 2 * i < 2 * j; omega))
  exact ⟨P, Q, hP, hQ, roothaan_cluster_pair h V hγ D adm proj step hpq⟩

/-- Once both parity limits exist, the full sequence converges exactly when they coincide. -/
theorem roothaan_converges_iff_equal {D : ℕ → Mat[M]} {P Q : Mat[M]}
    (he : Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P))
    (ho : Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q)) :
    (∃ L, Tendsto D atTop (𝓝 L)) ↔ P = Q := by
  constructor
  · rintro ⟨L, hL⟩
    have hu (r : ℕ) : Tendsto (fun k : ℕ => 2 * k + r) atTop atTop :=
      StrictMono.tendsto_atTop (fun i j (hij : i < j) => by change 2 * i + r < 2 * j + r; omega)
    have hLe : Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, Nat.add_zero] using hL.comp (hu 0)
    exact (tendsto_nhds_unique he hLe).trans
      (tendsto_nhds_unique ho (hL.comp (hu 1))).symm
  · rintro rfl
    refine ⟨P, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := eventually_atTop.1 (he hs)
    obtain ⟨b, hb⟩ := eventually_atTop.1 (ho hs)
    apply eventually_atTop.2
    refine ⟨2 * (max a b), fun k hk => ?_⟩
    by_cases h : k%2 = 0
    · convert ha (k/2) (by omega) using 1; congr 2; omega
    · convert hb (k/2) (by omega) using 1; congr 2; omega

private lemma uniform_estimate {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (z : ℕ → X) (hz : ∀ k, z k ∈ K) {e r : ℕ → ℝ}
    (he : ∀ k, 0 ≤ e k) (hr : ∀ k, 0 ≤ r k) (hl : Tendsto e atTop (𝓝 0))
    (localBound : ∀ x, MapClusterPt x atTop z → ∃ U ∈ 𝓝 x,
      ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
        z k ∈ U → (e k) ^ (1 - θ) ≤ c * r k) :
    ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, (e k) ^ (1 - θ) ≤ c * r k := by
  let prop := fun U : Set X => ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
    z k ∈ U → (e k) ^ (1 - θ) ≤ c * r k
  have trivialBound (U : Set X) (hU : ∀ᶠ k in atTop, z k ∉ U) : prop U :=
    ⟨1, by norm_num, 1/2, by constructor <;> norm_num, hU.mono fun _ h h' => (h h').elim⟩
  have hK : prop K := by
    apply hk.induction_on (p := prop)
    · exact trivialBound _ (.of_forall fun _ => Set.notMem_empty _)
    · rintro S T h ⟨c, hc, θ, ht, hT⟩
      exact ⟨c, hc, θ, ht, hT.mono fun _ hT hS => hT (h hS)⟩
    · rintro S T ⟨c, hc, θ, ht, hs⟩ ⟨b, hb, η, hη, hT⟩
      refine ⟨max c b, hc.trans_le (le_max_left ..), min θ η,
        ⟨lt_min ht.1 hη.1, (min_le_left ..).trans_lt ht.2⟩,?_⟩
      filter_upwards [hs, hT, hl.eventually_le_const zero_lt_one] with k hs hT hk hmem
      rcases hmem with hmem | hmem
      · exact (Real.rpow_le_rpow_of_exponent_ge' (he _) hk (sub_nonneg.mpr ht.2.le)
          (sub_le_sub_left (min_le_left ..) _)).trans ((hs hmem).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (hr k)))
      · exact (Real.rpow_le_rpow_of_exponent_ge' (he _) hk (sub_nonneg.mpr hη.2.le)
          (sub_le_sub_left (min_le_right ..) _)).trans ((hT hmem).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) (hr k)))
    · intro x _
      by_cases h : MapClusterPt x atTop z
      · obtain ⟨U, hU, hp⟩ := localBound x h
        exact ⟨U, nhdsWithin_le_nhds hU, hp⟩
      · rw [mapClusterPt_iff_frequently] at h
        push Not at h
        obtain ⟨U, hU, hm⟩ := h
        exact ⟨U, nhdsWithin_le_nhds hU, trivialBound U hm⟩
  obtain ⟨c, hc, θ, ht, hU⟩ := hK
  exact ⟨c, hc, θ, ht, hU.mono fun k h => h (hz k)⟩

private lemma cluster_value {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (z : ℕ → X) (x : X) (f : X → ℝ) (hf : Continuous f) {b : ℝ}
    (hx : MapClusterPt x atTop z) (hl : Tendsto (f ∘ z) atTop (𝓝 b)) : f x = b := by
  obtain ⟨u, hu, hs⟩ := hx.tendsto_subseq
  exact tendsto_nhds_unique ((hf.tendsto x).comp hs) (hl.comp hu.tendsto_atTop)

open scoped Matrix.Norms.Frobenius in
/-- The remaining analytic input is local on the product of projector manifolds.
The constants and exponents can vary between accumulation pairs. -/
theorem roothaan_parity_of_local_gradient_inequality {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (D : ℕ → Mat[M]) (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))
    (localKL : ∀ P Q, RoothaanMinimum h V N γ P Q → RoothaanMinimum h V N γ Q P →
      ∃ U ∈ 𝓝 (P, Q), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ A B, (A, B) ∈ U → A ∈ hfDensitySet M N → B ∈ hfDensitySet M N →
        A * A = A → B * B = B →
        |roothaanPairEnergy h V A B - roothaanPairEnergy h V P Q| ^ (1 - θ) ≤
          c * (‖(fockMat h V A)ᵀ * B - B * (fockMat h V A)ᵀ‖ +
             ‖(fockMat h V B)ᵀ * A - A * (fockMat h V B)ᵀ‖)) :
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanMinimum h V N γ P Q ∧ RoothaanMinimum h V N γ Q P := by
  have valid (k : ℕ) : D k ∈ hfDensitySet M N ∧ D k * D k = D k := by
    cases k with
    | zero => exact ⟨initial, initial_proj⟩
    | succ k => exact (step k).projector h V
  have adm (k) := (valid k).1
  have proj (k) := (valid k).2
  let z := fun k => (D k, D (k + 1))
  let E := fun k => roothaanPairEnergy h V (D k) (D (k + 1))
  let b := ⨅ k, E k
  obtain ⟨hb, hl⟩ := roothaan_pair_energy_limit h V hγ D adm proj step
  change Tendsto E atTop (𝓝 b) at hl
  have he : Tendsto (fun k => E k - b) atTop (𝓝 0) := by simpa using hl.sub_const b
  obtain ⟨C, hC, hcomm⟩ := roothaan_commutator_bound h V D adm step
  let K := hfDensitySet M N
  have hK : IsCompact K := compact_hfDensitySet N
  let residual := fun k => ‖D k - D (k + 2)‖
  let Local := fun x : Mat[M] × Mat[M] =>
    ∃ U ∈ 𝓝 x, ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
      z k ∈ U → (E k - b) ^ (1 - θ) ≤ c * residual k
  have pointwise (x : Mat[M] × Mat[M]) (hcl : MapClusterPt x atTop z) : Local x := by
    obtain ⟨P, Q⟩ := x
    have ⟨hp, hq⟩ := roothaan_cluster_pair h V hγ D adm proj step hcl
    obtain ⟨U, hU, a, ha, η, hη, hineq⟩ := localKL P Q hp hq
    have hlim : roothaanPairEnergy h V P Q = b :=
      cluster_value z (P, Q) (fun x => roothaanPairEnergy h V x.1 x.2)
        (continuous_roothaanPairEnergy h V) hcl hl
    refine ⟨U, hU, a * C, mul_pos ha hC, η, hη, .of_forall fun k hm => ?_⟩
    have h := hineq (D k) (D (k + 1)) hm (adm _) (adm _) (proj _) (proj _)
    rw [hlim, abs_of_nonneg (sub_nonneg.mpr (hb k)), (step_commutes _ _ (step k)).eq,
      sub_self, norm_zero, zero_add] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hcomm k) ha.le)).trans_eq (mul_assoc ..).symm
  have hmem (k) : z k ∈ K ×ˢ K := ⟨adm k, adm (k + 1)⟩
  have nn (k) : 0 ≤ E k - b := sub_nonneg.mpr (hb k)
  have rr (k) : 0 ≤ residual k := norm_nonneg _
  obtain ⟨c, hc, θ, ht, grad⟩ := uniform_estimate (hK.prod hK) z hmem nn rr he pointwise
  exact roothaan_parity_of_gradient_estimate h V hγ D adm proj step hc ht.1 ht.2 hb grad

section PolynomialExtension

open scoped Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

/-- The cubic purification polynomial, equal to the identity on projectors. -/
private def cubic (X : Mat[M]) := X * X + X * X + X * X - X * X * X - X * X * X

private lemma cubic_fix (P : Mat[M]) (hp : P * P = P) : cubic P = P := by
  simp only [cubic, hp]; abel

/-- The off-diagonal part of the perturbation in the occupied–virtual splitting. -/
private def tangent (P X : Mat[M]) := P * X + X * P - P * X * P - P * X * P

private lemma cubic_deriv (P X : Mat[M]) (hp : P * P = P) :
    HasDerivAt (fun t : ℝ => cubic (P + t • X)) (tangent P X) 0 := by
  let f := fun t : ℝ => P + t • X
  have hf : HasDerivAt f X 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add P
  have h2 := hf.mul hf
  have h3 := h2.mul hf
  apply ((((h2.add h2).add h2).sub h3).sub h3).congr_deriv
  simp only [Pi.mul_apply, f, zero_smul, add_zero, hp, tangent, Matrix.add_mul]
  rw [Matrix.mul_assoc X P P, hp]
  noncomm_ring

private lemma tangent_trace (F P X : Mat[M]) :
    (F * tangent P X).trace = (tangent P F * X).trace := by
  simp only [tangent, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    trace_add, trace_sub]
  rw [← Matrix.mul_assoc F P X, trace_mul_cycle' F X P, ← Matrix.mul_assoc P F X,
    trace_mul_cycle' F (P * X) P, ← Matrix.mul_assoc P F (P * X),
    ← Matrix.mul_assoc (P * F) P X]
  abel

private lemma tangent_comm (F P : Mat[M]) (hp : P * P = P) :
    tangent P F = P * (P * F - F * P) - (P * F - F * P) * P := by
  simp only [tangent, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P P F, hp,
    Matrix.mul_assoc F P P]
  noncomm_ring

/-- The ambient polynomial obtained by evaluating the pair energy at
`3X² − 2X³` in each argument. It agrees with the pair energy on pairs of projectors. -/
noncomputable def roothaanPolynomialEnergy (z : Mat[M] × Mat[M]) :=
  roothaanPairEnergy h V (cubic z.1) (cubic z.2)

private lemma polynomial_mul {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A} {z : E}
    (hf : CPolynomialAt ℝ f z) (hg : CPolynomialAt ℝ g z) :
    CPolynomialAt ℝ (fun x => f x * g x) z := by
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ A).symm.toContinuousLinearMap
  have hp := L.comp_cpolynomialAt (hf.prodMk hg)
  have hc := (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 A).cpolynomialAt.comp hp
  convert hc using 1
  funext x
  simp [Function.comp_def, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, L,
    ContinuousLinearEquiv.finTwoArrow, LinearEquiv.finTwoArrow, finTwoArrowEquiv]
  rfl

private lemma polynomial_sum {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (s : Finset ι) {f : ι → E → A} {z : E}
    (h : ∀ i ∈ s, CPolynomialAt ℝ (f i) z) :
    CPolynomialAt ℝ (fun x => ∑ i ∈ s, f i x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CPolynomialAt_const (𝕜 := ℝ) (x := z) (v := (0 : A)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private lemma cubic_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat[M]} {z : E} (hf : CPolynomialAt ℝ f z) :
    CPolynomialAt ℝ (fun x => cubic (f x)) z := by
  have sq := polynomial_mul hf hf
  have cube := polynomial_mul sq hf
  exact ((((sq.add sq).add sq).sub cube).sub cube)

/-- The extension is locally a real polynomial at every pair of complex matrices. -/
theorem roothaanPolynomialEnergy_cpolynomialAt (z : Mat[M] × Mat[M]) :
    CPolynomialAt ℝ (roothaanPolynomialEnergy h V) z := by
  let entry (i j : Fin M) := (entryLinearMap ℝ ℂ i j :
    Mat[M] →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hc₁ : CPolynomialAt ℝ (fun x : Mat[M] × Mat[M] => cubic x.1) z :=
    cubic_polynomial (f := Prod.fst) ((ContinuousLinearMap.fst ℝ Mat[M] Mat[M]).cpolynomialAt z)
  have hc₂ : CPolynomialAt ℝ (fun x : Mat[M] × Mat[M] => cubic x.2) z :=
    cubic_polynomial (f := Prod.snd) ((ContinuousLinearMap.snd ℝ Mat[M] Mat[M]).cpolynomialAt z)
  have ha (i j : Fin M) := ((entry i j).cpolynomialAt _).comp hc₁
  have hb (i j : Fin M) := ((entry i j).cpolynomialAt _).comp hc₂
  have hf (a b : Fin M) : CPolynomialAt ℝ
      (fun x : Mat[M] × Mat[M] => fockMat h V (cubic x.1) a b) z := by
    unfold fockMat
    simp only [Matrix.of_apply]
    apply CPolynomialAt_const.add
    apply polynomial_mul CPolynomialAt_const
    apply polynomial_sum; intro i _
    apply polynomial_sum; intro k _
    exact polynomial_mul CPolynomialAt_const (ha i k)
  unfold roothaanPolynomialEnergy roothaanPairEnergy fockPairing
  apply CPolynomialAt.add
  · apply (Complex.reCLM.cpolynomialAt _).comp (f := fun x : Mat[M] × Mat[M] =>
      ∑ a, ∑ b, h a b * cubic x.1 a b)
    apply polynomial_sum; intro a _
    apply polynomial_sum; intro b _
    exact polynomial_mul CPolynomialAt_const (ha a b)
  · apply (Complex.reCLM.cpolynomialAt _).comp (f := fun x : Mat[M] × Mat[M] =>
      ∑ a, ∑ b, fockMat h V (cubic x.1) a b * cubic x.2 a b)
    apply polynomial_sum; intro a _
    apply polynomial_sum; intro b _
    exact polynomial_mul (hf a b) (hb a b)

private noncomputable def trL : Mat[M] →L[ℝ] ℂ :=
  (traceLinearMap (Fin M) ℝ ℂ).toContinuousLinearMap

private lemma trace_bound (F X : Mat[M]) :
    |(F * X).trace.re| ≤ ‖(trL (M := M))‖ * (‖F‖ * ‖X‖) :=
  (Complex.abs_re_le_norm _).trans (((trL (M := M)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) (norm_nonneg _)))

private lemma partial_deriv (F P X : Mat[M]) (hp : P * P = P) :
    HasDerivAt (fun t : ℝ => (F * cubic (P + t • X)).trace.re)
      ((tangent P F * X).trace.re) 0 := by
  let L := Complex.reCLM.comp ((trL (M := M)).comp (LinearMap.mulLeft ℝ F).toContinuousLinearMap)
  rw [← tangent_trace]
  exact L.hasFDerivAt.comp_hasDerivAt _ (cubic_deriv P X hp)

private lemma lifted_swap (z : Mat[M] × Mat[M]) :
    roothaanPolynomialEnergy h V z.swap = roothaanPolynomialEnergy h V z := pair_swap h V _ _

private lemma partial_snd (P Q Y : Mat[M]) (hp : P * P = P) (hq : Q * Q = Q) :
    HasDerivAt (fun t : ℝ => roothaanPolynomialEnergy h V (P, Q + t • Y))
      ((tangent Q (fockMat h V P)ᵀ * Y).trace.re) 0 := by
  unfold roothaanPolynomialEnergy roothaanPairEnergy
  simp only [cubic_fix P hp, ← trace_pairing]
  exact (partial_deriv _ _ _ hq).const_add _

private lemma derivative_apply (P Q X Y : Mat[M]) (hp : P * P = P) (hq : Q * Q = Q) :
    fderiv ℝ (roothaanPolynomialEnergy h V) (P, Q) (X, Y) =
      (tangent P (fockMat h V Q)ᵀ * X).trace.re + (tangent Q (fockMat h V P)ᵀ * Y).trace.re := by
  let L := fderiv ℝ (roothaanPolynomialEnergy h V) (P, Q)
  have hd : HasFDerivAt (roothaanPolynomialEnergy h V) L (P, Q) :=
    (roothaanPolynomialEnergy_cpolynomialAt h V _).analyticAt.differentiableAt.hasFDerivAt
  have line (A B : Mat[M]) : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
  have first := (line P X).prodMk (hasDerivAt_const (0 : ℝ) Q)
  have second := (hasDerivAt_const (0 : ℝ) P).prodMk (line Q Y)
  have fstVal : L (X, 0) = (tangent P (fockMat h V Q)ᵀ * X).trace.re := by
    have d := (partial_snd h V Q P X hq hp).congr_of_eventuallyEq
      (.of_forall fun t : ℝ => lifted_swap h V (Q, P + t • X))
    have chain := hd.comp_hasDerivAt_of_eq 0 first (by simp)
    exact chain.unique d
  have sndVal : L (0, Y) = (tangent Q (fockMat h V P)ᵀ * Y).trace.re := by
    have chain := hd.comp_hasDerivAt_of_eq 0 second (by simp)
    exact chain.unique (partial_snd h V P Q Y hp hq)
  change L (X, Y) = _
  rw [show (X, Y) = (X, 0) + (0, Y) by simp, map_add, fstVal, sndVal]

private lemma tangent_bound {N : ℕ} (F P : Mat[M])
    (adm : P ∈ hfDensitySet M N) (hp : P * P = P) :
    ‖tangent P F‖ ≤ (2 * (N + 1 : ℝ)) * ‖F * P - P * F‖ := by
  have sq : ‖P‖ ^ 2 = (N : ℝ) := by
    rw [← hsSquare_eq_norm_sq, hsSquare, adm.1.isHermitian.eq, hp, adm.2.2]
    simp
  have pbound : ‖P‖ ≤ (N + 1 : ℝ) := by nlinarith [sq_nonneg (‖P‖ - 1)]
  rw [tangent_comm F P hp, norm_sub_rev (F * P) (P * F)]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖P‖ * ‖P * F - F * P‖ + ‖P * F - F * P‖ * ‖P‖ :=
      add_le_add (frobenius_norm_mul _ _) (frobenius_norm_mul _ _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right pbound (norm_nonneg (P * F - F * P))]

private lemma derivative_bound {N : ℕ} (P Q : Mat[M]) (p : P ∈ hfDensitySet M N)
    (q : Q ∈ hfDensitySet M N) (hp : P * P = P) (hq : Q * Q = Q) :
    ‖fderiv ℝ (roothaanPolynomialEnergy h V) (P, Q)‖ ≤
      (‖(trL (M := M))‖ * (2 * (N + 1 : ℝ))) *
      (‖(fockMat h V P)ᵀ * Q - Q * (fockMat h V P)ᵀ‖ +
       ‖(fockMat h V Q)ᵀ * P - P * (fockMat h V Q)ᵀ‖) := by
  refine (fderiv ℝ (roothaanPolynomialEnergy h V) (P, Q)).opNorm_le_bound (by positivity) ?_
  intro w
  obtain ⟨X, Y⟩ := w
  let w := (X, Y)
  rw [derivative_apply h V _ _ _ _ hp hq, Real.norm_eq_abs]
  have block (F A X : Mat[M]) (a : A ∈ hfDensitySet M N) (hi : A * A = A) (hx : ‖X‖ ≤ ‖w‖) :
      |(tangent A F * X).trace.re| ≤ ‖(trL (M := M))‖ *
        ((2 * (N + 1 : ℝ)) * ‖F * A - A * F‖ * ‖w‖) := by
    exact (trace_bound _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (tangent_bound F A a hi) hx (norm_nonneg _) (by positivity)) (norm_nonneg _))
  exact (abs_add_le ..).trans ((add_le_add (block _ P w.1 p hp (norm_fst_le w))
    (block _ Q w.2 q hq (norm_snd_le w))).trans_eq (by ring))

/-- The Euclidean polynomial gradient inequality suffices for undamped Roothaan convergence.
The function to which it is applied is the pair energy composed in each input with
the cubic matrix polynomial that fixes projectors and removes normal directions. -/
theorem roothaan_parity_of_polynomial_gradient_inequality {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (D : ℕ → Mat[M]) (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))
    (gradient : let f := roothaanPolynomialEnergy h V
      ∀ P Q, RoothaanMinimum h V N γ P Q → RoothaanMinimum h V N γ Q P →
      let x := (P, Q)
      ∃ U ∈ 𝓝 x, ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ y ∈ U, |f y - f x| ^ (1 - θ) ≤ c * ‖fderiv ℝ f y‖) :
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanMinimum h V N γ P Q ∧ RoothaanMinimum h V N γ Q P := by
  apply roothaan_parity_of_local_gradient_inequality h V hγ D initial initial_proj step
  intro P Q pq qp
  obtain ⟨U, hU, c, hc, θ, hθ, grad⟩ := gradient P Q pq qp
  let K := ‖(trL (M := M))‖ * (2 * (N + 1 : ℝ))
  have kn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨U, hU, c * (K + 1), mul_pos hc (by linarith), θ, hθ, ?_⟩
  intro A B hab a b ha hb
  have g := grad (A, B) hab
  simp only [roothaanPolynomialEnergy, cubic_fix _ ha, cubic_fix _ hb,
    cubic_fix _ qp.2.1, cubic_fix _ pq.2.1] at g
  apply g.trans
  have bound := derivative_bound h V A B a b ha hb
  change _ ≤ K * _ at bound
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left bound hc.le
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith

/-- Parity convergence follows from analytic curve selection for the levelwise minima
of the polynomial gradient norm on a closed ball of ambient matrix pairs. -/
theorem roothaan_parity_of_curve_selection {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (D : ℕ → Mat[M]) (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))
    (select : let f := roothaanPolynomialEnergy h V
      ∀ P Q, RoothaanMinimum h V N γ P Q → RoothaanMinimum h V N γ Q P →
      let x := (P, Q)
      let S := gradientLevelMinimizers f x (Metric.closedBall x 1)
      ∀ z ∈ closure S, f z = f x → ∃ arc : ℝ → Mat[M] × Mat[M],
        AnalyticAt ℝ arc 0 ∧ arc 0 = z ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), arc t ∈ S) :
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P := by
  suffices gradient : _ by
    obtain ⟨P, Q, he, ho, _⟩ := roothaan_parity_of_polynomial_gradient_inequality
      h V hγ D initial initial_proj step gradient
    exact ⟨P, Q, he, ho, roothaan_steps_of_parity_limits h V D step he ho⟩
  dsimp only
  intro P Q pq qp
  let x := (P, Q)
  obtain ⟨c, hc, θ, ht, bound⟩ := exists_gradient_inequality_of_curve_selection
    (fun z => (roothaanPolynomialEnergy_cpolynomialAt h V z).analyticAt) x _
    (isCompact_closedBall x 1)
    (Metric.closedBall_mem_nhds x zero_lt_one) (select P Q pq qp)
  exact ⟨_, bound, c, hc, θ, ht, fun _ hy => hy⟩

end PolynomialExtension

end QM.ManyBody
