/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingDrive

/-!
# Dependence of the drive on a varying prescribed density

Subtracting two quotient equations expresses the difference using the inverse
at the first density, the difference of numerators, and the density difference
times the second force. The one-dimensional H¹ multiplication estimate supplies
both the strong continuity required in temporal gauge and L² stability.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set Filter Topology

private theorem product_conv (n f : Fn 1) : product n f = keConv n f := by
  funext k
  rw [product, keConv, ← (Equiv.subLeft k).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- The algebra estimate for H¹ on the ring, obtained by taking one spatial argument in
the one-body product bound. -/
theorem product_bound :
    ∃ C ≥ 0, ∀ n g : Fn 1, MemHs 1 n → MemHs 1 g → MemHs 1 (product n g) ∧
      normHsSq 1 (product n g) ≤ C * normHsSq 1 n * normHsSq 1 g := by
  obtain ⟨C, hC, prod⟩ := mulOne_bound (N := 1) (D := 1) (s := 1) (s₁ := 1) (s₂ := 0)
    (by norm_num) le_rfl (by norm_num)
  refine ⟨C, hC, fun n g hn hg => ?_⟩
  let e := Equiv.funUnique (Fin 1) (Mom 1)
  let y : Wf 1 1 := fun p => g (e p)
  have eqs (p : Fin 1 → Mom 1) : kSqN p = kSq (e p) := Fin.sum_univ_one _
  have eqm (p : Fin 1 → Mom 1) : mulOne n y p = keConv n g (e p) := by
    unfold mulOne keConv
    apply tsum_congr
    intro q
    change n q * g (Function.update p 0 (p 0 - q) 0) = n q * g (p 0 - q)
    rw [Function.update_self]
  have hY : Summable (fun p => (1 + kSqN p ^ 1) * totWeight 0 p * ‖y p‖ ^ 2) := by
    exact (e.summable_iff.mpr hg).congr fun p => by
      simp only [Function.comp_apply, y, eqs, totWeight, Real.rpow_zero, mul_one]
  obtain ⟨_, hm, hb⟩ := prod n y (by simpa [MemHs] using hn) hY
  rw [product_conv]
  have hz : (∑' p : Fin 1 → Mom 1, (1 + kSq (e p) ^ 1) * ‖keConv n g (e p)‖ ^ 2)
      = normHsSq 1 (keConv n g) := e.tsum_eq (fun k => (1+kSq k^1) * ‖keConv n g k‖^2)
  have hy : (∑' p : Fin 1 → Mom 1, (1 + kSq (e p) ^ 1) * ‖g (e p)‖ ^ 2)
      = normHsSq 1 g := e.tsum_eq (fun k => (1+kSq k^1) * ‖g k‖^2)
  have membership : Summable ((fun k => (1 + kSq k ^ 1) * ‖keConv n g k‖^2) ∘ e) := by
    change Summable fun p => (1 + kSq (e p)^1) * ‖keConv n g (e p)‖^2
    exact hm.congr fun p => by simp only [eqm, eqs]
  refine ⟨(e.summable_iff (f := fun k => (1 + kSq k^1) * ‖keConv n g k‖^2)).mp membership, ?_⟩
  simp only [normHsSqN, eqs, eqm, y, totWeight, Real.rpow_zero, mul_one, hz, hy,
    Real.rpow_one] at hb
  simpa only [normHsSq, pow_one] using hb

/-- Subtracting two multipliers subtracts the corresponding products. -/
theorem product_sub_left {n m g : Fn 1} (hn : Summable n) (hm : Summable m)
    (hg : MemL2 g) : product (n - m) g = product n g - product m g := by
  simp only [product_conv]
  funext k
  simp only [keConv, Pi.sub_apply, sub_mul, (summable_mul_sub hn hg k).tsum_sub
    (summable_mul_sub hm hg k)]

/-- Resolvent identity for division with two different positive prescribed densities. -/
theorem divideForce_difference {n m F H : Fn 1} {c : ℝ} (hc : 0 < c) (hn : MemHs 4 n)
    (hm : MemHs 4 m) (np : ∀ x, c ≤ (pointValue n x).re) (mp : ∀ x, c ≤ (pointValue m x).re)
    (hF : MemHs 1 F) (hH : MemHs 1 H) :
    divideForce n F - divideForce m H =
      divideForce n (F - H - product (n - m) (divideForce m H)) := by
  have ns := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hn)
  have ms := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hm)
  have fs := divideForce_spec ns hF hc np
  have hs := divideForce_spec ms hH hc mp
  obtain ⟨_, _, db⟩ := drive_bound hc (nx_normHsSq_nonneg 4 m)
  have gh := (db m H hm le_rfl mp hH).1
  have ph := (product_bound.choose_spec.2 (n-m) _ (memHs_mono (by decide) (hn.sub hm)) gh).1
  have ds := divideForce_spec ns ((hF.sub hH).sub ph) hc np
  apply product_injective ns hc np (qb_memL2_sub fs.1 hs.1) ds.1
  rw [product_sub ns fs.1 hs.1, fs.2.1, ds.2.1, product_sub_left ns ms hs.1, hs.2.1]
  abel

/-- Control of changes in both the numerator and the density in the weak spatial metric
used by the finite-dimensional evolution. -/
theorem divideForce_L2_difference {n m F H : Fn 1} {c : ℝ} (hc : 0 < c) (hn : MemHs 4 n)
    (hm : MemHs 4 m) (np : ∀ x, c ≤ (pointValue n x).re) (mp : ∀ x, c ≤ (pointValue m x).re)
    (hF : MemHs 1 F) (hH : MemHs 1 H) :
    normL2Sq (divideForce n F - divideForce m H) ≤
      2*c⁻¹^2 * (normL2Sq (F-H) + (∑' k, ‖(n-m) k‖)^2 * normL2Sq (divideForce m H)) := by
  have ns := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hn)
  have ms := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hm)
  have hs := divideForce_spec ms hH hc mp
  obtain ⟨_, _, db⟩ := drive_bound hc (nx_normHsSq_nonneg 4 m)
  have gh := (db m H hm le_rfl mp hH).1
  have ph := (product_bound.choose_spec.2 (n-m) _ (memHs_mono (by decide) (hn.sub hm)) gh).1
  have ds := (divideForce_spec ns ((hF.sub hH).sub ph) hc np).2.2.1
  rw [divideForce_difference hc hn hm np mp hF hH]
  apply ds.trans
  have hy := (ke_young (ns.sub ms) hs.1).2
  rw [← product_conv] at hy
  change normL2Sq (product (n-m) (divideForce m H)) ≤
    (∑' k, ‖(n-m) k‖)^2 * normL2Sq (divideForce m H) at hy
  have hh := nx_normL2Sq_sub_le2 (hF.sub hH).memL2 ph.memL2
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c⁻¹),
    mul_le_mul_of_nonneg_left hy (sq_nonneg c⁻¹)]

/-- Quantitative H¹ stability for a simultaneous change of density and force numerator. -/
theorem divideForce_H1_difference {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ n m F H : Fn 1, MemHs 4 n → MemHs 4 m → normHsSq 4 n ≤ B →
      (∀ x, c ≤ (pointValue n x).re) → (∀ x, c ≤ (pointValue m x).re) →
      MemHs 1 F → MemHs 1 H →
        normHsSq 1 (divideForce n F - divideForce m H) ≤
        C * (normHsSq 1 (F-H) + normHsSq 1 (n-m) * normHsSq 1 (divideForce m H)) := by
  obtain ⟨D, hD, div⟩ := drive_bound hc hB
  obtain ⟨P, hP, mult⟩ := product_bound
  refine ⟨2*D*(1+P), by positivity, ?_⟩
  intro n m F H hn hm hbn hp mp hF hH
  obtain ⟨_, _, zb⟩ := drive_bound hc (nx_normHsSq_nonneg 4 m)
  have gh := (zb m H hm le_rfl mp hH).1
  have prod := mult (n-m) _ (memHs_mono (by decide) (hn.sub hm)) gh
  let R := F-H-product (n-m) (divideForce m H)
  have hR : MemHs 1 R := (hF.sub hH).sub prod.1
  have q := (div n R hn hbn hp hR).2.2.2
  have diff := du_normHsSq_sub_le (hF.sub hH) prod.1
  have hle : normHsSq 1 R ≤ 2*normHsSq 1 (F-H) +
      2*(P * normHsSq 1 (n-m) * normHsSq 1 (divideForce m H)) := by linarith [prod.2]
  rw [divideForce_difference hc hn hm hp mp hF hH]
  change normHsSq 1 (divideForce n R) ≤ _
  nlinarith only [q, mul_le_mul_of_nonneg_left hle hD,
    sq_nonneg ‖divideForce n R 0‖, nx_normHsSq_nonneg 2 (primitive (divideForce n R)),
    mul_nonneg (mul_nonneg hD hP) (nx_normHsSq_nonneg 1 (F-H)),
    mul_nonneg (mul_nonneg hD (nx_normHsSq_nonneg 1 (n-m)))
      (nx_normHsSq_nonneg 1 (divideForce m H))]

/-- A continuous H⁴ density bounded below and a continuous H¹ numerator give a
continuous H¹ force, hence a continuous H² scalar drive. -/
theorem divideForce_cont {c T : ℝ} (hc : 0 < c) {n F : ℝ → Fn 1} (hn : ContHs 4 n T)
    (hF : ContHs 1 F T) (hp : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (n t) x).re) :
    ContHs 1 (fun t => divideForce (n t) (F t)) T := by
  obtain ⟨B, bound⟩ := hn.bdd
  obtain ⟨D, _, div⟩ := drive_bound hc (le_max_left 0 B)
  obtain ⟨C, _, cmp⟩ := divideForce_H1_difference hc (le_max_left 0 B)
  have hb t (ht : t ∈ Icc 0 T) := (bound t ht).2.trans (le_max_right 0 B)
  refine ⟨fun t ht => (div _ _ (hn.1 t ht) (hb t ht) (hp t ht) (hF.1 t ht)).1, ?_⟩
  intro t ht
  have nl : Tendsto (fun s => normHsSq 1 (n s - n t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun s => nx_normHsSq_nonneg _ _) _
      (by simpa using (hn.2 t ht).const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact du_normHsSq_le_of_le (by decide) ((hn.1 s hs).sub (hn.1 t ht))
  have hl := ((hF.2 t ht).add (nl.mul_const (normHsSq 1 (divideForce (n t) (F t))))).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun s => nx_normHsSq_nonneg _ _) _ (by simpa using hl)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact cmp _ _ _ _ (hn.1 s hs) (hn.1 t ht) (hb s hs) (hp s hs) (hp t ht) (hF.1 s hs) (hF.1 t ht)

end DFT.Continuum.Torus.TDDFT.RingCurrent
