/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Topology.ClusterSequence
import QM.ManyBody.SCF.Roothaan
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Convergence criteria for undamped Roothaan iteration

## Main results

* `roothaan_parity_cluster_connected` places the connected set of accumulation
  pairs in the mutual spectral updates at the limiting pair energy.
* `roothaan_parity_of_countable` gives parity convergence when this energy
  level contains at most countably many mutually updating pairs.
* `roothaan_parity_of_local_fock_bound` checks the two Fock variations
  near just one accumulation pair.
* `roothaan_parity_of_fock_bound` covers a global Lipschitz bound equal to the gap.
* `roothaan_converges_of_strict_fock_bound` gives a fixed point, a geometric
  rate and an error bound from the last update below that threshold.
-/

namespace QM.ManyBody

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {M N : ℕ} {γ : ℝ}
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ
variable (h : Mat[M]) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

private lemma even_tendsto (r : ℕ) : Tendsto (fun k : ℕ => 2 * k + r) atTop atTop :=
  StrictMono.tendsto_atTop (fun i j (hij : i < j) => by change 2 * i + r < 2 * j + r; omega)

section Iteration

variable (hγ : 0 < γ) (D : ℕ → Mat[M])
  (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
  (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))

include initial initial_proj step in
private lemma valid (k : ℕ) : D k ∈ hfDensitySet M N ∧ D k * D k = D k := by
  cases k with
  | zero => exact ⟨initial, initial_proj⟩
  | succ k => exact (step k).projector h V

include hγ initial initial_proj step

open scoped Matrix.Norms.Frobenius in
private lemma two_step_zero : Tendsto (fun k => D k - D (k + 2)) atTop (𝓝 0) := by
  have ok := valid h V D initial initial_proj step
  have hs := (roothaan_summable_sq h V hγ D (fun k => (ok k).1) (fun k => (ok k).2)
    step).tendsto_atTop_zero
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hs.sqrt)

/-- All even-odd accumulation pairs form a connected set of mutual spectral
updates at the same pair energy. -/
theorem roothaan_parity_cluster_connected :
    let C := {z : Mat[M] × Mat[M] | MapClusterPt z atTop (fun k : ℕ => (D (2 * k), D (2 * k + 1)))}
    IsConnected C ∧ ∀ z ∈ C, RoothaanStep h V N γ z.1 z.2 ∧ RoothaanStep h V N γ z.2 z.1 ∧
      roothaanPairEnergy h V z.1 z.2 = ⨅ k, roothaanPairEnergy h V (D k) (D (k + 1)) := by
  intro C
  have ok := valid h V D initial initial_proj step
  have adm (k) := (ok k).1
  have proj (k) := (ok k).2
  have te : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by simpa using even_tendsto 0
  constructor
  · have hd : Tendsto (fun k => dist (D k) (D (k + 2))) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using (two_step_zero h V hγ D initial initial_proj step).norm
    have hc : IsCompact (hfDensitySet M N) := compact_hfDensitySet N
    apply (hc.prod hc).isConnected_mapClusterPt_of_dist_tendsto_zero
      (fun k => ⟨adm (2 * k), adm (2 * k + 1)⟩)
    simpa only [Prod.dist_eq, Function.comp_def, max_self, Nat.mul_add, Nat.mul_one,
      Nat.add_assoc, show 2 + 1 = (1 + 2 : ℕ) from rfl] using
      (hd.comp te).max (hd.comp (even_tendsto 1))
  · intro z hz
    have hm : MapClusterPt z atTop (fun k => (D k, D (k + 1))) :=
      MapClusterPt.of_comp te hz
    obtain ⟨hp, hq⟩ := roothaan_cluster_steps h V hγ D adm proj step hm
    obtain ⟨u, hu, hl⟩ := hm.tendsto_subseq
    have ht := (roothaan_pair_energy_limit h V hγ D adm proj step).2
    exact ⟨hp, hq, tendsto_nhds_unique (((continuous_roothaanPairEnergy h V).tendsto z).comp hl)
      (ht.comp hu.tendsto_atTop)⟩

/-- Countability is needed only for mutual updates at the limiting energy.
The two projectors may coincide. -/
theorem roothaan_parity_of_countable
    (hc : {z : Mat[M] × Mat[M] | RoothaanStep h V N γ z.1 z.2 ∧ RoothaanStep h V N γ z.2 z.1 ∧
      roothaanPairEnergy h V z.1 z.2 = ⨅ k, roothaanPairEnergy h V (D k) (D (k + 1))}.Countable) :
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P := by
  obtain ⟨hconn, hs⟩ := roothaan_parity_cluster_connected h V hγ D initial initial_proj step
  obtain ⟨z, hz⟩ := hconn.nonempty
  have hsub := hc.isTotallyDisconnected _ (fun x hx => hs x hx) hconn.isPreconnected
  have hk : IsCompact (hfDensitySet M N) := compact_hfDensitySet N
  have adm (k) := (valid h V D initial initial_proj step k).1
  have hl : Tendsto (fun k : ℕ => (D (2 * k), D (2 * k + 1))) atTop (𝓝 z) :=
    (hk.prod hk).tendsto_nhds_of_unique_mapClusterPt
      (.of_forall fun k => ⟨adm _, adm _⟩) (fun _ _ hx => hsub hx hz)
  exact ⟨z.1, z.2, (continuous_fst.tendsto z).comp hl, (continuous_snd.tendsto z).comp hl,
    (hs z hz).1, (hs z hz).2.1⟩

end Iteration

open scoped Matrix.Norms.Frobenius

-- Cauchy–Schwarz in the entrywise pairing used by fockPairing.
private lemma pairing_le (A B : Mat[M]) :
    (∑ i, ∑ j, A i j * B i j).re ≤ ‖A‖ * ‖B‖ := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Fin M × Fin M => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at cs
  rw [frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Complex.re_sum]
  refine le_trans ?_ cs
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (Complex.re_le_norm _).trans_eq (norm_mul _ _)

/-- The change of occupied projector costs at least the spectral gap times
its Hilbert–Schmidt distance in Fock variation. -/
theorem RoothaanStep.gap_mul_norm_sub_le {A B P Q : Mat[M]}
    (hp : RoothaanStep h V N γ A P) (hq : RoothaanStep h V N γ B Q) :
    γ * ‖P - Q‖ ≤ ‖fockMat h V A - fockMat h V B‖ := by
  obtain ⟨ap, ip⟩ := hp.projector h V
  obtain ⟨aq, iq⟩ := hq.projector h V
  have a := roothaan_gap_bound h V hp aq iq
  have b := roothaan_gap_bound h V hq ap ip
  rw [hsSquare_eq_norm_sq, norm_sub_rev] at a
  rw [hsSquare_eq_norm_sq] at b
  have c := pairing_le (fockMat h V A - fockMat h V B) (Q - P)
  rw [norm_sub_rev Q P] at c
  simp only [Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, Complex.sub_re] at c
  by_cases he : P = Q
  · rw [he, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_sub_pos_iff.mpr he)
  unfold fockPairing at a b
  linarith only [a, b, c]

-- A return close enough to the cluster point traps the rest of the sequence.
private lemma tendsto_zero_of_returns {x : ℕ → ℝ} (hn : ∀ k, 0 ≤ x k)
    {r : ℝ} (hr : 0 < r) (hs : ∀ k, x k < r → x (k + 1) ≤ x k)
    {u : ℕ → ℕ} (ht : Tendsto (x ∘ u) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (lt_min hr hε))).exists
  have stay (k : ℕ) (hk : u i ≤ k) : x k < min r ε := by
    induction k, hk using Nat.le_induction with
    | base => exact hi
    | succ k _ ih => exact (hs k (lt_min_iff.mp ih).1).trans_lt ih
  filter_upwards [eventually_ge_atTop (u i)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn k)]
  exact (lt_min_iff.mp (stay k hk)).2

section Iteration

variable (hγ : 0 < γ) (D : ℕ → Mat[M])
  (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
  (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))

include hγ initial initial_proj step

/-- Around one accumulation pair the two local Fock bounds can differ.
Only their product, measured in units of the gap, needs to be at most one. -/
theorem roothaan_parity_of_local_fock_bound {P Q : Mat[M]}
    (hc : MapClusterPt (P, Q) atTop (fun k : ℕ => (D (2 * k), D (2 * k + 1))))
    {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b * a ≤ 1)
    (hp : ∀ A ∈ hfDensitySet M N, A * A = A → ‖A - P‖ < r →
      ‖fockMat h V A - fockMat h V P‖ ≤ γ * a * ‖A - P‖)
    (hq : ∀ A ∈ hfDensitySet M N, A * A = A → ‖A - Q‖ < r →
      ‖fockMat h V A - fockMat h V Q‖ ≤ γ * b * ‖A - Q‖) :
    Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
    Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) := by
  obtain ⟨pq, qp, _⟩ :=
    (roothaan_parity_cluster_connected h V hγ D initial initial_proj step).2 (P, Q) hc
  have ok := valid h V D initial initial_proj step
  let x := fun k => ‖D (2 * k) - P‖
  let y := fun k => ‖D (2 * k + 1) - Q‖
  have xy (k : ℕ) (hx : x k < r) : y k ≤ a * x k := by
    apply le_of_mul_le_mul_left _ hγ
    rw [← mul_assoc]
    exact ((step (2 * k)).gap_mul_norm_sub_le h V pq).trans
      (hp _ (ok _).1 (ok _).2 hx)
  have yx (k : ℕ) (hy : y k < r) : x (k + 1) ≤ b * y k := by
    apply le_of_mul_le_mul_left _ hγ
    rw [← mul_assoc]
    unfold x
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact ((step (2 * k + 1)).gap_mul_norm_sub_le h V qp).trans
      (hq _ (ok _).1 (ok _).2 hy)
  have hsmall (k : ℕ) (hk : x k < r / (a + 1)) : x k < r ∧ a * x k < r := by
    have hh := (lt_div_iff₀ (by positivity : 0 < a + 1)).mp hk
    have hx : 0 ≤ x k := norm_nonneg _
    constructor <;> nlinarith [mul_nonneg ha hx]
  obtain ⟨u, _, ht⟩ := hc.tendsto_subseq
  have he : Tendsto x atTop (𝓝 0) := by
    apply tendsto_zero_of_returns (x := x) (fun k => norm_nonneg _)
      (div_pos hr (by positivity : 0 < a + 1)) (u := u) _
      (tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_fst.tendsto (P, Q)).comp ht))
    intro k hk
    obtain ⟨hx, hax⟩ := hsmall k hk
    calc
      _ ≤ b * y k := yx k ((xy k hx).trans_lt hax)
      _ ≤ b * (a * x k) := mul_le_mul_of_nonneg_left (xy k hx) hb
      _ ≤ x k := by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) hab
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr he, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((he.eventually (gt_mem_nhds hr)).mono xy) (by simpa using he.const_mul a)

/-- A Fock Lipschitz bound equal to the uniform gap suffices for convergence
of both parity subsequences. No strict contraction is required. -/
theorem roothaan_parity_of_fock_bound
    (hf : ∀ A ∈ hfDensitySet M N, A * A = A → ∀ B ∈ hfDensitySet M N, B * B = B →
      ‖fockMat h V A - fockMat h V B‖ ≤ γ * ‖A - B‖) :
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P := by
  obtain ⟨hconn, hs⟩ := roothaan_parity_cluster_connected h V hγ D initial initial_proj step
  obtain ⟨⟨P, Q⟩, hc⟩ := hconn.nonempty
  obtain ⟨pq, qp, _⟩ := hs (P, Q) hc
  obtain ⟨ap, ip⟩ := qp.projector h V
  obtain ⟨aq, iq⟩ := pq.projector h V
  obtain ⟨he, ho⟩ := roothaan_parity_of_local_fock_bound h V hγ D initial initial_proj step hc
    zero_lt_one zero_le_one zero_le_one (by norm_num)
    (fun A hA iA _ => by simpa using hf A hA iA P ap ip)
    (fun A hA iA _ => by simpa using hf A hA iA Q aq iq)
  exact ⟨P, Q, he, ho, pq, qp⟩

/-- Below the gap the two limits coincide. The next update gives a computable
bound on the current error in addition to the geometric rate. -/
theorem roothaan_converges_of_strict_fock_bound {L : ℝ} (hL : 0 ≤ L) (hl : L < γ)
    (hf : ∀ A ∈ hfDensitySet M N, A * A = A → ∀ B ∈ hfDensitySet M N, B * B = B →
      ‖fockMat h V A - fockMat h V B‖ ≤ L * ‖A - B‖) :
    ∃ P, RoothaanStep h V N γ P P ∧ Tendsto D atTop (𝓝 P) ∧
      ∀ k, ‖D k - P‖ ≤ (L / γ) ^ k * ‖D 0 - P‖ ∧
        ‖D k - P‖ ≤ γ / (γ - L) * ‖D k - D (k + 1)‖ := by
  obtain ⟨P, Q, he, ho, pq, qp⟩ := roothaan_parity_of_fock_bound h V hγ D initial initial_proj step
    (fun A hA iA B hB iB => (hf A hA iA B hB iB).trans
      (mul_le_mul_of_nonneg_right hl.le (norm_nonneg _)))
  obtain ⟨ap, ip⟩ := qp.projector h V
  obtain ⟨aq, iq⟩ := pq.projector h V
  have heq : P = Q := by
    by_contra hn
    have hu := (pq.gap_mul_norm_sub_le h V qp).trans (hf P ap ip Q aq iq)
    rw [norm_sub_rev Q P] at hu
    exact (mul_lt_mul_of_pos_right hl (norm_sub_pos_iff.mpr hn)).not_ge hu
  subst Q
  obtain ⟨R, hr⟩ := (roothaan_converges_iff_equal he ho).mpr rfl
  have te : Tendsto (fun k : ℕ => 2 * k) atTop atTop := by simpa using even_tendsto 0
  have eq := tendsto_nhds_unique (hr.comp te) he
  subst R
  have shrink (k) : γ * ‖D (k + 1) - P‖ ≤ L * ‖D k - P‖ := by
    obtain ⟨ak, ik⟩ := valid h V D initial initial_proj step k
    exact ((step k).gap_mul_norm_sub_le h V pq).trans (hf _ ak ik P ap ip)
  refine ⟨P, pq, hr, ?_⟩
  intro k
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (div_nonneg hL hγ.le))
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]
      exact shrink k
  · have tri : ‖D k - P‖ ≤ ‖D k - D (k + 1)‖ + ‖D (k + 1) - P‖ := by
      simpa using norm_add_le (D k - D (k + 1)) (D (k + 1) - P)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hl)]
    linarith only [mul_le_mul_of_nonneg_left tri hγ.le, shrink k]

end Iteration

end QM.ManyBody
