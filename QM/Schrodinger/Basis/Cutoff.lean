/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Basis.WeakCusp

/-!
# Kinetic cost of a cubic plane-wave cutoff

## Main results

* `shell_card` counts reciprocal vectors at each positive maximum norm.
* `kinetic_cutoff` bounds the discarded Fourier kinetic energy from above
  and below by positive multiples of the inverse cube of the cutoff.
-/

namespace QM.Schrodinger.Basis

open QM.Schrodinger.Kato Filter Topology
noncomputable section

/-- Reciprocal indices kept at cubic cutoff `K`. -/
def box (K : ℕ) : Finset Index :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(K : ℤ)) K

/-- The layer with maximum component magnitude `m+1`. -/
def shell (m : ℕ) := box (m + 1) \ box m

/-- Kinetic contribution of one plane wave, in atomic units. -/
def term (f : R3 → ℝ) (n : Index) :=
  ‖wave n‖ ^ 2 * ‖coefficient f n‖ ^ 2 / 2

def layer (f : R3 → ℝ) (m : ℕ) := ∑ n ∈ shell m, term f n

/-- Sum of the omitted kinetic contributions. -/
def tail (f : R3 → ℝ) (K : ℕ) := ∑' j : ℕ, layer f (K + j)

variable {m K : ℕ} {n : Index} {Z : ℝ}

lemma mem_box : n ∈ box m ↔ ∀ i, |n i| ≤ (m : ℤ) := by
  simp [box, Fintype.mem_piFinset, abs_le]

private lemma box_card (m : ℕ) : (box m).card = (2 * m + 1) ^ 3 := by
  simp only [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

lemma shell_card (m : ℕ) : ((shell m).card : ℝ) = 24 * (m + 1 : ℝ) ^ 2 + 2 := by
  have hs : box m ⊆ box (m + 1) := by
    intro n hn
    exact mem_box.mpr fun i => (mem_box.mp hn i).trans (by omega)
  rw [shell, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs),
    box_card, box_card]
  push_cast
  ring

private def scale : ℝ := (2 * Real.pi) ^ 2

private lemma scale_pos : 0 < scale := by unfold scale; positivity

private lemma wave_sq (n : Index) :
    ‖wave n‖ ^ 2 = scale * ∑ i, (n i : ℝ) ^ 2 := by
  rw [wave, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
  simp [scale, frequency, Real.norm_eq_abs]

private lemma bounds (hn : n ∈ shell m) :
    scale * (m + 1 : ℝ) ^ 2 ≤ ‖wave n‖ ^ 2 ∧
    ‖wave n‖ ^ 2 ≤ 3 * scale * (m + 1 : ℝ) ^ 2 := by
  obtain ⟨hl, hh⟩ := Finset.mem_sdiff.mp hn
  rw [mem_box] at hl hh
  push Not at hh
  obtain ⟨i, hi⟩ := hh
  rw [wave_sq]
  constructor
  · have hm : (m + 1 : ℝ) ≤ |(n i : ℝ)| := by
      exact_mod_cast (show (m : ℤ) + 1 ≤ |n i| by omega)
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    apply le_trans _ (Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    simpa using pow_le_pow_left₀ (by positivity) hm 2
  · have hu (j : Fin 3) : (n j : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := by
      have hh : |(n j : ℝ)| ≤ (m + 1 : ℝ) := by exact_mod_cast hl j
      simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hu j)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs
    exact (mul_le_mul_of_nonneg_left hs scale_pos.le).trans_eq (by ring)

private def low (Z : ℝ) := (8 * Real.pi * Z) ^ 2 / 2 * scale / (Z ^ 2 + 3 * scale) ^ 4

private def high (Z : ℝ) := (8 * Real.pi * Z) ^ 2 / 2 * (3 * scale) / scale ^ 4

private lemma low_pos (hZ : 0 < Z) : 0 < low Z := by
  have := scale_pos
  unfold low
  positivity

private lemma high_pos (hZ : 0 < Z) : 0 < high Z := by
  have := scale_pos
  unfold high
  positivity

private lemma term_bounds (hZ : 0 < Z) (hn : n ∈ shell m) :
    low Z / (m + 1 : ℝ) ^ 6 ≤ term (periodize (hydrogen Z)) n ∧
      term (periodize (hydrogen Z)) n ≤ high Z / (m + 1 : ℝ) ^ 6 := by
  let r := (m : ℝ) + 1
  let a := (8 * Real.pi * Z) ^ 2 / 2
  let w := ‖wave n‖ ^ 2
  have h₁ : 1 ≤ r := by unfold r; simp
  have hr : 0 < r := zero_lt_one.trans_le h₁
  have ha : 0 < a := by unfold a; positivity
  have hs := scale_pos
  have hl : scale * r ^ 2 ≤ w := (bounds hn).1
  have hu : w ≤ 3 * scale * r ^ 2 := (bounds hn).2
  have hp : 0 < w := lt_of_lt_of_le (by positivity) hl
  have hl' : scale * r ^ 2 ≤ Z ^ 2 + w := hl.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hu' : Z ^ 2 + w ≤ (Z ^ 2 + 3 * scale) * r ^ 2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h₁)) hu
  have he : term (periodize (hydrogen Z)) n = a * w / (Z ^ 2 + w) ^ 4 := by
    rw [term, hydrogen_coefficient hZ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold a w
    rw [div_pow, ← pow_mul]
    ring
  rw [he]
  constructor
  · change a * scale / (Z ^ 2 + 3 * scale) ^ 4 / r ^ 6 ≤ _
    calc
      _ = a * (scale * r ^ 2) / ((Z ^ 2 + 3 * scale) * r ^ 2) ^ 4 := by field_simp
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hl ha.le)
        (by positivity) (pow_le_pow_left₀ (by positivity) hu' _)
  · change _ ≤ a * (3 * scale) / scale ^ 4 / r ^ 6
    calc
      _ ≤ a * (3 * scale * r ^ 2) / (scale * r ^ 2) ^ 4 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu ha.le)
          (by positivity) (pow_le_pow_left₀ (by positivity) hl' _)
      _ = _ := by field_simp

variable {f : R3 → ℝ} {a b : ℝ}

private def Controlled (f : R3 → ℝ) (a b : ℝ) (m : ℕ) :=
  ∀ n ∈ shell m, a / (m + 1 : ℝ) ^ 6 ≤ term f n ∧ term f n ≤ b / (m + 1 : ℝ) ^ 6

private lemma layer_bounds (hp : 0 < a) (hq : 0 < b) (h : Controlled f a b m) :
    24 * a / (m + 1 : ℝ) ^ 4 ≤ layer f m ∧
    layer f m ≤ 26 * b / (m + 1 : ℝ) ^ 4 := by
  have hl := Finset.card_nsmul_le_sum (shell m) (term f) _ fun _ hn => (h _ hn).1
  have hu := Finset.sum_le_card_nsmul (shell m) (term f) _ fun _ hn => (h _ hn).2
  rw [nsmul_eq_mul, shell_card] at hl hu
  constructor
  · apply le_trans _ hl
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · apply le_trans hu
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

private def diff (x : ℝ) := 1 / x ^ 3 - 1 / (x + 1) ^ 3

private lemma diff_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 / (x + 1) ^ 4 ≤ diff x ∧ diff x ≤ 24 / (x + 1) ^ 4 := by
  have hp := zero_lt_one.trans_le hx
  have h₁ : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have h₂ : x ≤ x ^ 3 := by
    exact le_self_pow₀ hx (by decide)
  have h₃ : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by decide)
  unfold diff
  constructor <;> field_simp <;> linarith [sq_nonneg x]

private lemma series (hK : 0 < K) :
    HasSum (fun j : ℕ => diff ((K + j : ℕ) : ℝ)) (1 / (K : ℝ) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j =>
    le_trans (by positivity : 0 ≤ 1 / ((↑(K + j) : ℝ) + 1) ^ 4)
      (diff_bounds (by exact_mod_cast (show 1 ≤ K + j by omega))).1)]
  let F (i : ℕ) := 1 / ((K + i : ℕ) : ℝ) ^ 3
  have h (i : ℕ) : diff ((K + i : ℕ) : ℝ) = F i - F (i + 1) := by
    simp [F, diff, add_assoc]
  simp_rw [h, Finset.sum_range_sub']
  have ht : Tendsto (fun i : ℕ => ((K + i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (by simpa [add_comm] using tendsto_add_atTop_nat K)
  have hh : Tendsto F atTop (𝓝 0) := by
    simpa [F, one_div] using ht.inv_tendsto_atTop.pow 3
  simpa [F] using (tendsto_const_nhds (x := F 0)).sub hh

private lemma comparison (hp : 0 < a) (hq : 0 < b) (h : Controlled f a b m) (hm : 0 < m) :
    a * diff m ≤ layer f m ∧ layer f m ≤ (26 * b) * diff m := by
  obtain ⟨hl, hu⟩ := diff_bounds (x := (m : ℝ)) (by exact_mod_cast hm)
  obtain ⟨ha, hb⟩ := layer_bounds hp hq h
  constructor
  · apply le_trans _ ha
    apply (mul_le_mul_of_nonneg_left hu hp.le).trans_eq
    ring
  · apply hb.trans
    have := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hq.le)
    simpa [div_eq_mul_inv] using this

private theorem estimates (hp : 0 < a) (hq : 0 < b) (hK : 0 < K)
    (h : ∀ m ≥ K, Controlled f a b m) :
    Summable (fun j => layer f (K + j)) ∧ a / K ^ 3 ≤ tail f K ∧
      tail f K ≤ 26 * b / K ^ 3 := by
  have ha := (series hK).mul_left a
  have hb := (series hK).mul_left (26 * b)
  have hs : Summable (fun j => layer f (K + j)) := by
    apply Summable.of_nonneg_of_le _ (fun j =>
      (comparison hp hq (h (K + j) (by omega)) (by omega)).2) hb.summable
    intro j
    apply Finset.sum_nonneg
    intro n _
    unfold term
    positivity
  refine ⟨hs, ?_, ?_⟩
  · have hh := ha.summable.tsum_le_tsum (fun j =>
      (comparison hp hq (h (K + j) (by omega)) (by omega)).1) hs
    rwa [ha.tsum_eq, ← mul_div_assoc, mul_one] at hh
  · have hh := hs.tsum_le_tsum (fun j =>
      (comparison hp hq (h (K + j) (by omega)) (by omega)).2) hb.summable
    rwa [hb.tsum_eq, ← mul_div_assoc, mul_one] at hh

/-- Sharp power law for the kinetic energy lost by Fourier truncation of
the periodized hydrogenic orbital on the unit cubic cell. -/
theorem kinetic_cutoff (hZ : 0 < Z) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ K : ℕ, 0 < K →
      Summable (fun j => layer (periodize (hydrogen Z)) (K + j)) ∧
      a / K ^ 3 ≤ tail (periodize (hydrogen Z)) K ∧
      tail (periodize (hydrogen Z)) K ≤ b / K ^ 3 := by
  have hb (m : ℕ) : Controlled (periodize (hydrogen Z)) (low Z) (high Z) m :=
    fun _ hn => term_bounds hZ hn
  refine ⟨low Z, 26 * high Z, low_pos hZ, ?_,
    fun _ hk => estimates (low_pos hZ) (high_pos hZ) hk (fun m _ => hb m)⟩
  obtain ⟨_, hl, hu⟩ := estimates (low_pos hZ) (high_pos hZ) (show 0 < 1 by decide)
    (fun m _ => hb m)
  simpa using hl.trans hu

private lemma frequency_lower (hn : n ∈ shell m) : (m : ℝ) + 1 ≤ ‖frequency n‖ := by
  have ha := (bounds hn).1
  rw [wave, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at ha
  exact le_of_sq_le_sq (le_of_mul_le_mul_left ha scale_pos) (norm_nonneg _)

private lemma uniform_tail {g : R3 → ℝ} {c : ℝ} (h : WeakCusp f g c) (hc : c ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ n ∈ shell m,
      |c| / 2 ≤ ‖wave n‖ ^ 4 * ‖coefficient f n‖ ∧
        ‖wave n‖ ^ 4 * ‖coefficient f n‖ ≤ 2 * |c| := by
  let l := comap (fun n => ‖frequency n‖) atTop
  have ht := (h.tail (n := id) (l := l) tendsto_comap).norm
  rw [Complex.norm_real, Real.norm_eq_abs] at ht
  have hd := ht.eventually (Icc_mem_nhds (half_lt_self (abs_pos.mpr hc))
    (by linarith [abs_pos.mpr hc] : |c| < 2 * |c|))
  obtain ⟨s, hs, he⟩ := hd
  obtain ⟨r, hr⟩ := mem_atTop_sets.mp hs
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with m hm
  intro n hn
  have hb : r ≤ ‖frequency n‖ :=
    hm.trans ((le_add_of_nonneg_right zero_le_one).trans (frequency_lower hn))
  have hh := he (show n ∈ _ from hr _ hb)
  simpa [Set.mem_Icc, norm_smul, Real.norm_eq_abs] using hh

private lemma cusp_control {c : ℝ} (hc : c ≠ 0)
    (hh : ∀ n ∈ shell m, |c| / 2 ≤ ‖wave n‖ ^ 4 * ‖coefficient f n‖ ∧
      ‖wave n‖ ^ 4 * ‖coefficient f n‖ ≤ 2 * |c|) :
    Controlled f ((|c| / 2) ^ 2 / (2 * (3 * scale) ^ 3))
      ((2 * |c|) ^ 2 / (2 * scale ^ 3)) m := by
  intro n hn
  have hs := scale_pos
  have hu := abs_pos.mpr hc
  obtain ⟨hl, hr⟩ := bounds hn
  have hw : 0 < ‖wave n‖ ^ 2 := lt_of_lt_of_le (by positivity) hl
  have hv : 0 < ‖wave n‖ :=
    lt_of_le_of_ne (norm_nonneg _) (by intro h; rw [← h] at hw; norm_num at hw)
  obtain ⟨ha, hb⟩ := hh n hn
  let A := ‖wave n‖ ^ 4 * ‖coefficient f n‖
  have he : term f n = A ^ 2 / (2 * (‖wave n‖ ^ 2) ^ 3) := by
    unfold A term
    field_simp
  rw [he]
  constructor
  · rw [div_div]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha _) (by positivity)
    have h := pow_le_pow_left₀ hw.le hr 3
    convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring
  · rw [div_div]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    have h := pow_le_pow_left₀ (by positivity) hl 3
    convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring

/-- Two-sided kinetic cutoff rate for any nonzero distributional cusp source. -/
theorem WeakCusp.kinetic_cutoff {g : R3 → ℝ} {c : ℝ} (h : WeakCusp f g c) (hc : c ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ K : ℕ in atTop,
      Summable (fun j => layer f (K + j)) ∧
        a / K ^ 3 ≤ Basis.tail f K ∧ Basis.tail f K ≤ b / K ^ 3 := by
  have hs := scale_pos
  have hp := abs_pos.mpr hc
  let a := (|c| / 2) ^ 2 / (2 * (3 * scale) ^ 3)
  let b := (2 * |c|) ^ 2 / (2 * scale ^ 3)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a, 26 * b, ha, by positivity, ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (uniform_tail h hc)
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with K hK h₀
  exact estimates ha hb h₀ (fun m hm => cusp_control hc (hk m (hK.trans hm)))

end

end QM.Schrodinger.Basis
