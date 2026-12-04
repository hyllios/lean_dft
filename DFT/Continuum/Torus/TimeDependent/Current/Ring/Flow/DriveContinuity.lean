/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Drive

/-!
# Dependence of the drive on a varying prescribed density

Subtracting two quotient equations expresses the difference using the inverse
at the first density, the difference of numerators, and the density difference
times the second force. The one-dimensional H¹ multiplication estimate supplies
both the strong continuity required in temporal gauge and L² stability.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Filter Topology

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

end DFT.Continuum.Torus.TimeDependent.Current.Ring
