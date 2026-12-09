/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.KohnSham.Duality
import DFT.Lattice.TDDFT.Frozen

/-!
# The asymmetric Hubbard dimer at prescribed density

For density `(1+x,1-x)`, the root coordinate is `z = (a+d)²`, where `a,d` are the
two double-occupation amplitudes. We identify the representing potential by constructing
a normalized ground state at the prescribed density.

## Main results

* `existsUnique_dimerRoot`: the stationarity equation has one physical root.
* `lieb_hubD_asymmetric`: the root evaluates Lieb's functional and gives a representing potential.
* `lieb_hubD_asymmetric_benchmark`: the formula encloses the N4 energy to width one millionth.
-/

open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT
open QM.Finite Matrix Set

namespace DFT.Lattice.Bridge.HubbardDimer

/-- Kinetic factor at half-imbalance `x` and root coordinate `z`. -/
noncomputable def dimerS (x z : ℝ) : ℝ := Real.sqrt (2 * z - z ^ 2 - x ^ 2)

/-- The left side of the scalar stationarity equation. -/
noncomputable def dimerSlope (U x z : ℝ) : ℝ := U / 2 * (1 - x ^ 2 / z ^ 2) * dimerS x z

private lemma dimerSlope_mono {U x : ℝ} (hU : 0 ≤ U) (hx : 0 < |x|) :
    MonotoneOn (dimerSlope U x) (Icc |x| 1) := by
  intro a ha b hb hab
  have ha0 := hx.trans_le ha.1
  have hax : x ^ 2 ≤ a ^ 2 := by nlinarith [sq_abs x, mul_self_le_mul_self (abs_nonneg x) ha.1]
  have hfrac : x ^ 2 / b ^ 2 ≤ x ^ 2 / a ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha0)
      (by nlinarith [mul_self_le_mul_self ha0.le hab])
  have hs : dimerS x a ≤ dimerS x b := Real.sqrt_le_sqrt (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2 - a - b by linarith [hb.2])])
  unfold dimerSlope
  apply mul_le_mul _ hs (Real.sqrt_nonneg _) _
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply mul_nonneg (by positivity)
    have := (div_le_one (sq_pos_of_pos ha0)).2 hax
    linarith

private lemma dimerSlope_left {x U : ℝ} (hx : 0 < |x|) : dimerSlope U x |x| = 0 := by
  have hx0 : x ≠ 0 := abs_pos.mp hx
  simp [dimerSlope, sq_abs, hx0]

/-- At each asymmetric interior density the scalar equation selects exactly one root. -/
theorem existsUnique_dimerRoot {t U x : ℝ} (ht : 0 < t) (hU : 0 ≤ U)
    (hx : 0 < |x|) (hx1 : |x| < 1) :
    ∃! z : ℝ, z ∈ Ioc |x| 1 ∧ dimerSlope U x z = 2 * t * (1 - z) := by
  let g := fun z => dimerSlope U x z - 2 * t * (1 - z)
  have hc : ContinuousOn g (Icc |x| 1) := by
    intro z hz
    have hz0 : z ≠ 0 := (hx.trans_le hz.1).ne'
    dsimp [g, dimerSlope, dimerS]
    fun_prop (disch := positivity)
  have hm := dimerSlope_mono hU hx
  have hleft := dimerSlope_left (U := U) hx
  have hright := hm (left_mem_Icc.mpr hx1.le) (right_mem_Icc.mpr hx1.le) hx1.le
  have hl : g |x| < 0 := by dsimp [g]; rw [hleft]; nlinarith [mul_pos ht (sub_pos.mpr hx1)]
  have hr : 0 ≤ g 1 := by dsimp [g]; simpa [hleft] using hright
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hx1.le hc ⟨hl.le, hr⟩
  have hzl : |x| < z := hz.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨z, ⟨⟨hzl, hz.2⟩, sub_eq_zero.mp he⟩, ?_⟩
  rintro y ⟨hy, ey⟩
  have ez := sub_eq_zero.mp he
  rcases lt_trichotomy y z with h | h | h
  · have := hm ⟨hy.1.le, hy.2⟩ hz h.le
    nlinarith [mul_pos ht (sub_pos.mpr h)]
  · exact h
  · have := hm hz ⟨hy.1.le, hy.2⟩ h.le
    nlinarith [mul_pos ht (sub_pos.mpr h)]

private lemma dimer_ground_of_rows {t U v e a b d : ℝ} (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h₀ : (U + 2 * v - e) * a = 2 * t * b) (h₁ : (v - e) * b = t * (a + d))
    (h₃ : (U - e) * d = 2 * t * b) :
    IsGroundState (hamN (hubD t U) occD ![v, 0]) ![a, b, b, d] := by
  let H := hamN (hubD t U) occD ![v, 0]
  -- Use coordinates relative to the positive eigenvector on each hopping edge.
  have form (i j k l : ℝ) :
      let φ : Fin 4 → ℝ := ![a * i, b * j, b * k, d * l]
      qf H φ - e * (φ ⬝ᵥ φ) =
        t * a * b * ((i - j) ^ 2 + (i - k) ^ 2) + t * d * b * ((l - j) ^ 2 + (l - k) ^ 2) := by
    dsimp only
    rw [show H = hamN (hubD t U) occD ![v, 0] from rfl, qf_hamN]
    simp [qf, hubD, occD, dens, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
    linear_combination a * i ^ 2 * h₀ + b * (j ^ 2 + k ^ 2) * h₁ + d * l ^ 2 * h₃
  have he : qf H ![a, b, b, d] = e * (![a, b, b, d] ⬝ᵥ ![a, b, b, d]) := by
    apply sub_eq_zero.mp
    simpa using form 1 1 1 1
  refine ⟨fun h => ha.ne' (congrFun h 0), fun φ => ?_⟩
  have hφ : (![a * (φ 0 / a), b * (φ 1 / b), b * (φ 2 / b), d * (φ 3 / d)] : Fin 4 → ℝ) = φ := by
    funext i
    fin_cases i <;> simp <;> field_simp
  have hf := form (φ 0 / a) (φ 1 / b) (φ 2 / b) (φ 3 / d)
  dsimp only at hf
  rw [hφ] at hf
  have hlow : e * (φ ⬝ᵥ φ) ≤ qf H φ := by linarith [show 0 ≤
      t * a * b * ((φ 0 / a - φ 1 / b) ^ 2 + (φ 0 / a - φ 2 / b) ^ 2) +
      t * d * b * ((φ 3 / d - φ 1 / b) ^ 2 + (φ 3 / d - φ 2 / b) ^ 2) by positivity]
  change qf H _ * _ ≤ qf H _ * _
  rw [he, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hlow (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- The trial-state kinetic radicand is strictly positive in the physical root interval. -/
lemma dimerS_pos {x z : ℝ} (hz : z ∈ Ioc |x| 1) :
    0 < 2 * z - z ^ 2 - x ^ 2 := by
  have h := abs_lt.mp hz.1
  nlinarith [mul_pos (show 0 < z - x by linarith [h.2]) (show 0 < z + x by linarith [h.1]),
    mul_nonneg (show 0 ≤ z from (abs_nonneg x).trans hz.1.le) (sub_nonneg.mpr hz.2)]

/-- The normalized fixed-coordinate trial state, also away from a stationary root. -/
noncomputable def dimerTrial (x z : ℝ) : Fin 4 → ℝ :=
  let k := 2 * Real.sqrt z
  ![(z + x) / k, dimerS x z / k, dimerS x z / k, (z - x) / k]

/-- Norm, density and internal energy of the fixed-coordinate trial state. -/
lemma dimerTrial_spec (t U : ℝ) {x z : ℝ} (hz : z ∈ Ioc |x| 1) :
    let ψ := dimerTrial x z
    ψ ⬝ᵥ ψ = 1 ∧ dens occD ψ = ![1 + x, 1 - x] ∧
      qf (hubD t U) ψ = U / 2 * (z + x ^ 2 / z) - 2 * t * dimerS x z := by
  let s := dimerS x z
  let k := 2 * Real.sqrt z
  let a := (z + x) / k
  let b := s / k
  let d := (z - x) / k
  let ψ : Fin 4 → ℝ := ![a, b, b, d]
  have hz0 := (abs_nonneg x).trans_lt hz.1
  have hs2 : s ^ 2 = 2 * z - z ^ 2 - x ^ 2 := Real.sq_sqrt (dimerS_pos hz).le
  have hk : 0 < k := by dsimp [k]; positivity
  have hk2 : k ^ 2 = 4 * z := by dsimp [k]; nlinarith [Real.sq_sqrt hz0.le]
  have norm : ψ ⬝ᵥ ψ = 1 := by
    simp [ψ, a, b, d, dotProduct, Fin.sum_univ_four]
    field_simp [hk.ne']
    nlinarith only [hs2, hk2]
  have density : dens occD ψ = ![1 + x, 1 - x] := by
    funext i
    fin_cases i <;> simp [dens, occD, ψ, a, b, d, Fin.sum_univ_four] <;> field_simp [hk.ne']
    · linear_combination 2 * hs2 - (1 + x) * hk2
    · linear_combination 2 * hs2 - (1 - x) * hk2
  refine ⟨norm, density, ?_⟩
  change qf (hubD t U) ψ = U / 2 * (z + x ^ 2 / z) - 2 * t * s
  simp [qf, hubD, ψ, a, b, d, mulVec, dotProduct, Fin.sum_univ_four]
  field_simp [hz0.ne', hk.ne']
  linear_combination -(U * (z ^ 2 + x ^ 2) - 4 * t * s * z) * hk2

/-- The unique physical root evaluates the functional and represents its density in gauge
`v₁ = 0`. The two middle components of the constructed ground state coincide. -/
theorem lieb_hubD_asymmetric {t U x z : ℝ} (ht : 0 < t) (hz : z ∈ Ioc |x| 1)
    (hroot : dimerSlope U x z = 2 * t * (1 - z)) :
    let s := dimerS x z
    let v := ![-U * x / z - 2 * t * x / s, 0]
    lieb (hubD t U) occD ![1 + x, 1 - x] = U / 2 * (z + x ^ 2 / z) - 2 * t * s ∧
      ∃ ψ, IsGroundState (hamN (hubD t U) occD v) ψ ∧ ψ ⬝ᵥ ψ = 1 ∧
        dens occD ψ = ![1 + x, 1 - x] := by
  let s := dimerS x z
  let v := -U * x / z - 2 * t * x / s
  let k := 2 * Real.sqrt z
  let a := (z + x) / k
  let b := s / k
  let d := (z - x) / k
  let ψ : Fin 4 → ℝ := ![a, b, b, d]
  have hz0 := (abs_nonneg x).trans_lt hz.1
  have hs : 0 < s := Real.sqrt_pos.mpr (dimerS_pos hz)
  have hs2 : s ^ 2 = 2 * z - z ^ 2 - x ^ 2 := Real.sq_sqrt (dimerS_pos hz).le
  have hk : 0 < k := by dsimp [k]; positivity
  have hpoly : U * (z ^ 2 - x ^ 2) * s = 4 * t * (1 - z) * z ^ 2 := by
    change U / 2 * (1 - x ^ 2 / z ^ 2) * s = _ at hroot
    field_simp at hroot
    linarith only [hroot]
  let e := v - 2 * t * z / s
  have ha : 0 < a := div_pos (by linarith [(abs_lt.mp hz.1).1]) hk
  have hb : 0 < b := div_pos hs hk
  have hd : 0 < d := div_pos (sub_pos.mpr (abs_lt.mp hz.1).2) hk
  have ground : IsGroundState (hamN (hubD t U) occD ![v, 0]) ψ := by
    apply dimer_ground_of_rows (e := e) ht ha hb hd
    · dsimp only [e, v, a, b]
      field_simp [hz0.ne', hs.ne', hk.ne']
      linear_combination hpoly - 2 * t * z * hs2
    · dsimp only [e, a, b, d]
      field_simp [hs.ne', hk.ne']
      ring
    · dsimp only [e, v, b, d]
      field_simp [hz0.ne', hs.ne', hk.ne']
      linear_combination hpoly - 2 * t * z * hs2
  obtain ⟨norm, density, hq⟩ := dimerTrial_spec t U hz
  change ψ ⬝ᵥ ψ = 1 at norm
  change dens occD ψ = _ at density
  refine ⟨?_, ψ, ground, norm, density⟩
  have dual := (lieb_duality (hubD_isSymm t U) occD ![v, 0]).2 ψ ground norm
  rw [Egs, ← qf_groundState_eq (hamN_isSymm (hubD_isSymm t U) occD _) ground norm,
    qf_hamN, density] at dual
  have energy : lieb (hubD t U) occD ![1 + x, 1 - x] = qf (hubD t U) ψ := by
    simpa [dotProduct, Fin.sum_univ_two, eq_comm] using dual
  exact energy.trans hq

/-- For the noninteracting reference the physical root is one. -/
theorem lieb_hubD_asymmetric_KS {t x : ℝ} (ht : 0 < t) (hx : |x| < 1) :
    let s := Real.sqrt (1 - x ^ 2)
    lieb (hubD t 0) occD ![1 + x, 1 - x] = -2 * t * s ∧
      ∃ ψ, IsGroundState (hamN (hubD t 0) occD ![-2 * t * x / s, 0]) ψ ∧
        ψ ⬝ᵥ ψ = 1 ∧ dens occD ψ = ![1 + x, 1 - x] := by
  have h := lieb_hubD_asymmetric ht (U := 0) (z := 1) ⟨hx, le_rfl⟩ (by simp [dimerSlope])
  dsimp only at h ⊢
  rw [show dimerS x 1 = Real.sqrt (1 - x ^ 2) by unfold dimerS; norm_num] at h
  simpa [neg_mul, neg_div] using h

/-- At the N4 density the exact physical root gives a one-millionth-wide energy interval. -/
theorem lieb_hubD_asymmetric_benchmark :
    -0.415961 < lieb (hubD 1 4) occD ![5 / 4, 3 / 4] ∧
      lieb (hubD 1 4) occD ![5 / 4, 3 / 4] < -0.415960 := by
  let x : ℝ := 1 / 4
  let l : ℝ := 0.44964157
  let r : ℝ := 0.44964158
  obtain ⟨z, ⟨hz, he⟩, _⟩ := existsUnique_dimerRoot (t := 1) (U := 4) (x := x)
    (by norm_num) (by norm_num) (by norm_num [x]) (by norm_num [x])
  have hm := dimerSlope_mono (U := 4) (x := x) (by norm_num) (by norm_num [x])
  have leftSign : dimerSlope 4 x l < 2 * (1 - l) := by
    have hs : dimerS x l < 0.796621365 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num [x, l])
    unfold dimerSlope
    norm_num [x, l] at hs ⊢
    linarith
  have rightSign : 2 * (1 - r) < dimerSlope 4 x r := by
    have hs : 0.796621371 < dimerS x r := Real.lt_sqrt_of_sq_lt (by norm_num [x, r])
    unfold dimerSlope
    norm_num [x, r] at hs ⊢
    linarith
  -- Monotonicity transfers the two rational endpoint signs to the exact root.
  have hlz : l < z := by
    by_contra! h
    have := hm ⟨hz.1.le, hz.2⟩ (show l ∈ Icc |x| 1 by norm_num [l, x]) h
    linarith
  have hzr : z < r := by
    by_contra! h
    have := hm (show r ∈ Icc |x| 1 by norm_num [r, x]) ⟨hz.1.le, hz.2⟩ h
    linarith
  -- Bound the kinetic radical and the reciprocal in the interaction term separately.
  have hslo : 0.79662136 < dimerS x z := by
    apply Real.lt_sqrt_of_sq_lt
    have := mul_pos (sub_pos.mpr hlz)
      (show 0 < 2 - z - l by linarith [hz.2, show l < 1 by norm_num [l]])
    norm_num [x, l] at this ⊢
    linarith
  have hshi : dimerS x z < 0.79662138 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    have := mul_pos (sub_pos.mpr hzr)
      (show 0 < 2 - z - r by linarith [hz.2, show r < 1 by norm_num [r]])
    norm_num [x, r] at this ⊢
    linarith
  have hz0 : 0 < z := (abs_nonneg x).trans_lt hz.1
  have hlo := div_le_div_of_nonneg_left (sq_nonneg x) hz0 hzr.le
  have hhi := div_le_div_of_nonneg_left (sq_nonneg x) (show 0 < l by norm_num [l]) hlz.le
  have hf := (lieb_hubD_asymmetric (by norm_num : (0 : ℝ) < 1) hz he).1
  norm_num [x, l, r] at hf hlo hhi hlz hzr
  constructor <;> linarith

end DFT.Lattice.Bridge.HubbardDimer
