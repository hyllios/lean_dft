/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.EasyAxis

/-!
# Spontaneous magnetization of the free-boundary XXZ ferromagnet

## Main results

* A field pays for the removal of the pins with an explicit surface correction.
* The thermodynamic lower limit followed by the positive-field lower limit
  retains the pinned low-temperature moment bound.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.Ising Finset Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology
noncomputable section

variable {N : ℕ} {β Δ h : ℝ}

/-- Eigenvalue of the total longitudinal spin in the down-spin basis. -/
def totalZ (a : Basis N) : ℝ :=
  ∑ p ∈ box N, ((1 / 2 : ℝ) - if p ∈ a.val then 1 else 0)

/-- Only internal broken bonds contribute. Hopping already acts within the
box since both indices must be configurations there. The zero of exchange
energy is the all-plus configuration. -/
def freeHamiltonian (N : ℕ) (Δ h : ℝ) : Matrix (Basis N) (Basis N) ℝ :=
  diagonal (fun a => (1 + Δ) / 2 * (walls a.val \ walls (box N)).card - h * totalZ a)
    - (1 / 2 : ℝ) • hopping N

/-- Average longitudinal spin per site with free boundaries in field h. -/
def freeMoment (N : ℕ) (β Δ h : ℝ) :=
  let E := exp ((-β) • freeHamiltonian N Δ h)
  (trace (diagonal totalZ * E) / trace E) / (box N).card

private lemma total_eq (E : Matrix (Basis N) (Basis N) ℝ) :
    trace (diagonal totalZ * E) / trace E =
      ∑ p ∈ box N, trace (longitudinalSpin N p * E) / trace E := by
  simp only [← Finset.sum_div, Matrix.trace, diag_apply, diagonal_mul, longitudinalSpin,
    totalZ, Finset.sum_mul]
  rw [sum_comm]

/-- The measured moment is the spatial average of the local Gibbs traces. -/
theorem freeMoment_eq (N : ℕ) (β Δ h : ℝ) :
    freeMoment N β Δ h =
      (∑ p ∈ box N, trace (longitudinalSpin N p * exp ((-β) • freeHamiltonian N Δ h)) /
        trace (exp ((-β) • freeHamiltonian N Δ h))) / (box N).card := by
  simp only [freeMoment, total_eq]

private lemma volume_pos (N : ℕ) : 0 < ((box N).card : ℝ) := by
  rw [sites]
  positivity

lemma free_symm (N : ℕ) (Δ h : ℝ) : (freeHamiltonian N Δ h).IsSymm := by
  unfold freeHamiltonian
  exact (isSymm_diagonal _).sub ((show (hopping N).IsSymm from
    Matrix.ext fun i j => hop_symm j i).smul _)

private lemma tangent (A B : Matrix (Basis N) (Basis N) ℝ)
    (ha : A.IsSymm) (hb : B.IsSymm) (t c : ℝ)
    (hoff : ∀ i j, i ≠ j → B i j = A i j)
    (hd : ∀ i, B i i - A i i ≤ t * totalZ i + c) :
    Real.log (trace (exp B)) - Real.log (trace (exp A)) ≤
      t * (trace (diagonal totalZ * exp B) / trace (exp B)) + c := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  have hp : positiveOff (B - A) := by
    intro i j hij
    simp [hoff i j hij]
  have hr (i : Basis N) : ∑ j, (B - A) i j ≤ t * totalZ i + c := by
    rw [sum_eq_single i]
    · exact hd i
    · intro j _ hj
      simp [hoff i j (Ne.symm hj)]
    · simp
  have ht := log_rows A (B - A) ha (hb.sub ha) hp _ hr
  rw [add_sub_cancel] at ht
  have he : (∑ i, (t * totalZ i + c) * exp B i i) / trace (exp B) =
      t * (trace (diagonal totalZ * exp B) / trace (exp B)) + c := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum, add_div,
      Matrix.trace, diag_apply, diagonal_mul, mul_div_assoc]
    rw [div_self (show (∑ i, exp B i i) ≠ 0 from (trace_positive B hb).ne'), mul_one]
  rw [he] at ht
  linarith

private lemma free_diff (β Δ h : ℝ) (a : Basis N) :
    ((-β) • freeHamiltonian N Δ h) a a - generator N β Δ a a =
      β * h * totalZ a + β * ((1 + Δ) / 2) * (walls a.val ∩ walls (box N)).card := by
  have hc : ((walls a.val \ walls (box N)).card : ℝ) +
      (walls a.val ∩ walls (box N)).card = (walls a.val).card := by
    exact_mod_cast card_sdiff_add_card_inter (walls a.val) (walls (box N))
  simp only [freeHamiltonian, generator, pinned, Matrix.smul_apply, Matrix.sub_apply,
    diagonal_apply_eq, smul_eq_mul]
  rw [← hc]
  ring

private lemma same_off (β Δ h : ℝ) (i j : Basis N) (hij : i ≠ j) :
    ((-β) • freeHamiltonian N Δ h) i j = generator N β Δ i j := by
  simp [freeHamiltonian, generator, pinned, hij]

lemma free_upper (N : ℕ) (hb : 0 < β) (Δ h : ℝ) :
    freeMoment N β Δ h ≤ 1 / 2 := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let B := (-β) • freeHamiltonian N Δ h
  have hp : positiveOff B := by
    intro i j hij
    rw [show B i j = _ from same_off β Δ h i j hij]
    exact gen_off hb.le N Δ i j hij
  have ht := trace_positive B ((free_symm N Δ h).smul _)
  apply (div_le_iff₀ (volume_pos N)).mpr
  apply (div_le_iff₀ ht).mpr
  simp only [Matrix.trace, diag_apply, diagonal_mul, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hn : 0 ≤ exp B i i := by
    simpa using heat_nonneg B hp (t := 1) zero_le_one i i
  apply mul_le_mul_of_nonneg_right _ hn
  calc
    totalZ i ≤ ∑ _ ∈ box N, (1 / 2 : ℝ) := by
      exact sum_le_sum fun p _ => sub_le_self _ (by split <;> norm_num)
    _ = _ := by simp [mul_comm]

/-- Comparison with an averaged pinned lower bound. The surface term loses
one power of the side length after dividing by the volume. -/
theorem free_comparison_mean (N : ℕ) (hd : 0 < Δ) (hb : 0 < β) (hh : 0 < h)
    {m : ℝ} (hm : ((box N).card : ℝ) * m ≤ ∑ p ∈ box N, pinnedMoment N p β Δ) :
    m - (2 * (1 + Δ) / h) / (2 * (N : ℝ) + 1) ≤ freeMoment N β Δ h := by
  let A := generator N β Δ
  let B := (-β) • freeHamiltonian N Δ h
  let L : ℝ := 2 * (N : ℝ) + 1
  let c := β * ((1 + Δ) / 2) * (4 * L)
  have ha := gen_symm N β Δ
  have hs : B.IsSymm := (free_symm N Δ h).smul _
  have h₁ := tangent A B ha hs (β * h) c (same_off β Δ h) (by
    intro i
    rw [show B i i - A i i = _ from free_diff β Δ h i]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu := (card_le_card
      (inter_subset_right : walls i.val ∩ walls (box N) ⊆ walls (box N))).trans
      (square_surface (0, 0) N)
    unfold L
    exact_mod_cast hu)
  have h₂ := tangent B A hs ha (-(β * h)) 0
    (fun i j hij => (same_off β Δ h i j hij).symm) (by
      intro i
      rw [← neg_sub, show B i i - A i i = _ from free_diff β Δ h i, neg_mul, add_zero]
      exact neg_le_neg (le_add_of_nonneg_right (by positivity)))
  have hp : ((box N).card : ℝ) * m ≤ trace (diagonal totalZ * exp A) / trace (exp A) := by
    rw [total_eq]
    simpa only [pinnedMoment_eq_trace, A, generator] using hm
  have hu : β * h * (((box N).card : ℝ) * m) ≤
      β * h * (trace (diagonal totalZ * exp B) / trace (exp B)) + c := by
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hp (mul_pos hb hh).le]
  apply (le_div_iff₀ (volume_pos N)).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hb hh)
  have hv : ((box N).card : ℝ) = L^2 := by rw [sites]; push_cast; rfl
  change β * h * ((m - (2 * (1 + Δ) / h) / L) * _) ≤
    β * h * (trace (diagonal totalZ * exp B) / trace (exp B))
  have hl : 0 < L := by unfold L; positivity
  rw [hv] at hu ⊢
  rw [show β * h * ((m - (2 * (1 + Δ) / h) / L) * L^2) = β * h * (L^2 * m) - c by
    unfold c
    field_simp
    ring]
  exact sub_le_iff_le_add.mpr hu

/-- Comparison with any uniform pinned lower bound. The surface term loses
one power of the side length after dividing by the volume. -/
theorem free_comparison (N : ℕ) (hd : 0 < Δ) (hb : 0 < β) (hh : 0 < h)
    {m : ℝ} (hm : ∀ p ∈ box N, m ≤ pinnedMoment N p β Δ) :
    m - (2 * (1 + Δ) / h) / (2 * (N : ℝ) + 1) ≤ freeMoment N β Δ h := by
  apply free_comparison_mean N hd hb hh
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hm

/-- The order of limits is essential. Take larger boxes at fixed positive
field before letting the field approach zero from above. -/
theorem remove_pins_mean (hd : 0 < Δ) (hb : 0 < β) {m : ℝ}
    (hm : ∀ᶠ N in atTop, ((box N).card : ℝ) * m ≤ ∑ p ∈ box N, pinnedMoment N p β Δ) :
    m ≤ liminf (fun h => liminf (fun N => freeMoment N β Δ h) atTop) (𝓝[>] 0) := by
  have bounds (h : ℝ) (hh : 0 < h) :
      m ≤ liminf (fun N => freeMoment N β Δ h) atTop ∧
      liminf (fun N => freeMoment N β Δ h) atTop ≤ 1 / 2 := by
    let u (N : ℕ) := m - (2 * (1 + Δ) / h) / (2 * (N : ℝ) + 1)
    have ht : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [(Nat.cast_nonneg (α := ℝ) n)])
        tendsto_natCast_atTop_atTop
    have hu : Tendsto u atTop (𝓝 m) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := m)).sub ((tendsto_const_nhds (x := 2 * (1 + Δ) / h)).div_atTop ht)
    have hl : ∀ᶠ N in atTop, u N ≤ freeMoment N β Δ h :=
      hm.mono fun N hN => free_comparison_mean N hd hb hh hN
    have he := Eventually.of_forall (f := atTop) fun N => free_upper N hb Δ h
    have hi := isBoundedUnder_of_eventually_le he
    have lo := hu.isBoundedUnder_ge.mono_ge hl
    exact ⟨hu.liminf_eq.ge.trans (liminf_le_liminf hl hu.isBoundedUnder_ge hi.isCoboundedUnder_ge),
      (liminf_le_limsup hi lo).trans (limsup_le_of_le lo.isCoboundedUnder_le he)⟩
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le
    (hp.mono fun h hh => (bounds h hh).2)).isCoboundedUnder_ge
    (hp.mono fun h hh => (bounds h hh).1)

theorem remove_pins (hd : 0 < Δ) (hb : 0 < β) {m : ℝ}
    (hm : ∀ N p, m ≤ pinnedMoment N p β Δ) :
    m ≤ liminf (fun h => liminf (fun N => freeMoment N β Δ h) atTop) (𝓝[>] 0) := by
  apply remove_pins_mean hd hb
  exact Eventually.of_forall fun N => by
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := box N) (fun p _ => hm N p)

/-- Free-boundary spontaneous magnetization approaches saturation at the
same sufficient inverse temperatures as the pinned local moment. -/
theorem free_saturation {ε : ℝ} (hd : 0 < Δ) (he : 0 < ε)
    (hb : orderingThreshold Δ ε ≤ β) :
    1 / 2 - ε ≤ liminf (fun h => liminf (fun N => freeMoment N β Δ h) atTop) (𝓝[>] 0) :=
  remove_pins hd ((orderingThreshold_pos _ _).trans_le hb)
    fun N p => (uniform_saturation hd he hb N p).1

/-- Spontaneous magnetization for every positive easy-axis anisotropy. -/
theorem free_order (hd : 0 < Δ) (hb : orderingThreshold Δ (1 / 4) ≤ β) :
    1 / 4 ≤ liminf (fun h => liminf (fun N => freeMoment N β Δ h) atTop) (𝓝[>] 0) := by
  convert free_saturation hd (by norm_num : (0 : ℝ) < 1 / 4) hb using 1
  norm_num

/-- The sharper strong-anisotropy temperature bound also survives removal
of the exterior spins. -/
theorem free_strong_order (hd : 100000 ≤ 1 + Δ) (hl : lowerScale ≤ β * (1 + Δ)) :
    1 / 4 ≤ liminf (fun h => liminf (fun N => freeMoment N β Δ h) atTop) (𝓝[>] 0) := by
  have hb : 0 < β := by
    have hp : 0 < lowerScale := by
      unfold lowerScale
      positivity
    exact pos_of_mul_pos_left (hp.trans_le hl) (by linarith)
  exact remove_pins (by linarith) hb fun N p => (low_temperature hd hl p).1 N

end
end QM.ManyBody.XXZ
