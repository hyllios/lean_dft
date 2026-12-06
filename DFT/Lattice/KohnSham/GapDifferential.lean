/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.KohnSham.GrandEnsemble
import DFT.Lattice.KohnSham.Janak
import ForMathlib.Analysis.Convex.SupportTransfer

/-!
# One-sided density derivatives in the lattice gap formula

## Main results

* `densityDifferential_jump` identifies the spatially constant jump.
* `adjacent_slope_eq` identifies the slopes of two grand-canonical constrained searches
  from their first-order difference on one side of an integer.
-/

noncomputable section

namespace DFT.Lattice.KohnSham

open Filter Set Matrix QM.ManyBody
open scoped Topology

variable {M : ℕ}

lemma sitePotentialPairing_eq_dot (w d : Fin M → ℝ) : sitePotentialPairing w d = w ⬝ᵥ d := by
  simp [sitePotentialPairing, dotProduct]

/-- Domain on which the density derivative is taken. -/
def densitySide (J : Set ℝ) : Set (Fin M → ℝ) :=
  Icc 0 1 ∩ {r | (∑ i, r i) ∈ J}

private lemma convex_side {J : Set ℝ} (hJ : Convex ℝ J) : Convex ℝ (densitySide (M := M) J) := by
  let L := sitePotentialPairing (fun _ : Fin M => (1 : ℝ))
  have he (r : Fin M → ℝ) : L r = ∑ i, r i := by simp [L, sitePotentialPairing_eq_dot, dotProduct]
  exact (convex_Icc _ _).inter (by simpa [he, Set.preimage] using hJ.linear_preimage L.toLinearMap)

/-- Components of the differential of the quadratic Hartree functional in the site basis. -/
def latticeHartreePotential (U : PairInteraction (Fin M)) (r : Fin M → ℝ) (i : Fin M) : ℝ :=
  fderiv ℝ (hartreeEnergy U) r (Pi.single i 1)

lemma hasFDerivAt_latticeHartree (U : PairInteraction (Fin M)) (r : Fin M → ℝ) :
    HasFDerivAt (hartreeEnergy U) (sitePotentialPairing (latticeHartreePotential U r)) r := by
  have hd : Differentiable ℝ (hartreeEnergy U) := by unfold hartreeEnergy; fun_prop
  apply (hd r).hasFDerivAt.congr_fderiv
  ext d
  rw [sitePotentialPairing_eq_dot]
  let L := fderiv ℝ (hartreeEnergy U) r
  have he : d = ∑ i, d i • (Pi.single i 1 : Fin M → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change L d = ∑ i, L (Pi.single i 1) * d i
  conv_lhs => rw [he]
  simp [mul_comm]

/-- At an interior density the two differentials agree on all zero-mass changes. -/
theorem densityDifferential_jump {r wm wp : Fin M → ℝ} {F : (Fin M → ℝ) → ℝ}
    (hi : ∀ i, 0 < r i ∧ r i < 1)
    (hm : HasFDerivWithinAt F (sitePotentialPairing wm) (densitySide (Iic (∑ i, r i))) r)
    (hp : HasFDerivWithinAt F (sitePotentialPairing wp) (densitySide (Ici (∑ i, r i))) r) :
    ∃ c : ℝ, ∀ i, wp i = wm i + c := by
  classical
  by_cases hn : Nonempty (Fin M)
  · let j := hn.some
    refine ⟨wp j - wm j, fun i => ?_⟩
    let d : Fin M → ℝ := Pi.single i 1 - Pi.single j 1
    let p (t : ℝ) := r + t • d
    have d0 : ∑ x, d x = 0 := by simp [d, Finset.sum_sub_distrib, Pi.single_apply, eq_comm]
    have mass (t : ℝ) : ∑ x, p t x = ∑ x, r x := by
      simp [p, Finset.sum_add_distrib, ← Finset.mul_sum, d0]
    have dp : HasDerivAt p d 0 := by
      simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add r
    have hl : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ Icc 0 1 := by
      have hh (i : Fin M) : ∀ᶠ t in 𝓝 (0 : ℝ), p t i ∈ Ioo 0 1 := by
        have hcont : Continuous (fun t => p t i) := by dsimp [p]; fun_prop
        exact hcont.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simpa [p] using hi i))
      filter_upwards [Filter.eventually_all.mpr hh] with t ht
      exact ⟨fun i => (ht i).1.le, fun i => (ht i).2.le⟩
    have a := hm.comp_hasDerivAt_of_eq 0 dp
      (hl.mono fun t ht => ⟨ht, (mass t).le⟩) (by simp [p])
    have b := hp.comp_hasDerivAt_of_eq 0 dp
      (hl.mono fun t ht => ⟨ht, (mass t).ge⟩) (by simp [p])
    have he := a.unique b
    simp only [d, sitePotentialPairing_eq_dot, dotProduct_sub, dotProduct_single_one] at he
    linarith
  · exact ⟨0, fun i => (hn ⟨i⟩).elim⟩

private lemma transfer_sector_bound {H K : SectorFamily M}
    {r v w : Fin M → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (hr : r ∈ densitySide J) {a : ℝ}
    (hd : HasFDerivWithinAt (fun z => grandSearch H z - grandSearch K z)
      (sitePotentialPairing (w - v)) (densitySide J) r)
    (h : ∀ z ∈ densitySide J, grandSearch H r + v ⬝ᵥ r + a * ((∑ i, z i) - ∑ i, r i)
      ≤ grandSearch H z + v ⬝ᵥ z) {y : Fin M → ℝ} (hy : y ∈ densitySide J) :
    grandSearch K r + w ⬝ᵥ r + a * ((∑ i, y i) - ∑ i, r i) ≤ grandSearch K y + w ⬝ᵥ y := by
  let L := sitePotentialPairing (fun i => a - v i)
  have he (z : Fin M → ℝ) : L (z - r) = a * ((∑ i, z i) - ∑ i, r i) - (v ⬝ᵥ z - v ⬝ᵥ r) := by
    simp only [L, sitePotentialPairing_eq_dot, dotProduct, Pi.sub_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hk := (grandSearch_convex K).subset (s := densitySide J)
    (fun _ hh => hh.1) (convex_side hJ)
  have hh := hk.support_of_differentiable_sub (L := L) hr hd (fun z hz => by
    rw [he]; linarith [h z hz]) hy
  rw [he, sitePotentialPairing_eq_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hh
  linarith

/-- Two supported adjacent sector chords have the same slope when their constrained
searches differ to first order by the difference of the external potentials on that side. -/
theorem adjacent_slope_eq (H K : SectorFamily M) (hH : ∀ k, (H k).IsSymm)
    (hK : ∀ k, (K k).IsSymm) (v w r : Fin M → ℝ) (n l : Fin (M + 1)) (hne : l ≠ n)
    (J : Set ℝ) (hJ : Convex ℝ J) (hnJ : (n.val : ℝ) ∈ J) (hlJ : (l.val : ℝ) ∈ J)
    (hr : r ∈ Icc 0 1) (hm : ∑ i, r i = (n.val : ℝ))
    (hbase : grandSearch H r + v ⬝ᵥ r = sectorLevels H v n)
    (hd : HasFDerivWithinAt (fun z => grandSearch H z - grandSearch K z)
      (sitePotentialPairing (w - v)) (densitySide J) r)
    (a b : ℝ) (ha : ∀ k, sectorLevels H v n + a * ((k.val : ℝ) - n.val) ≤ sectorLevels H v k)
    (hb : ∀ k, sectorLevels K w n + b * ((k.val : ℝ) - n.val) ≤ sectorLevels K w k)
    (hal : sectorLevels H v l = sectorLevels H v n + a * ((l.val : ℝ) - n.val))
    (hbl : sectorLevels K w l = sectorLevels K w n + b * ((l.val : ℝ) - n.val)) : a = b := by
  have bound (T : SectorFamily M) (hT : ∀ k, (T k).IsSymm) (u : Fin M → ℝ) (s : ℝ)
      (hs : ∀ k, sectorLevels T u n + s * ((k.val : ℝ) - n.val) ≤ sectorLevels T u k)
      {z : Fin M → ℝ} (hz : z ∈ Icc 0 1) :
      sectorLevels T u n + s * ((∑ i, z i) - n.val) ≤ grandSearch T z + u ⬝ᵥ z := by
    have e := grandSearch_support T hT u (sectorLevels T u n - s * n.val) s
      (fun k => by linarith [hs k]) hz
    linarith
  have hrJ : r ∈ densitySide J := ⟨hr, (show (∑ i, r i) ∈ J by rwa [hm])⟩
  have forward := fun {y : Fin M → ℝ} (hy : y ∈ densitySide J) =>
    transfer_sector_bound hJ hrJ hd (a := a)
      (fun z hz => by rw [hbase, hm]; exact bound H hH v a ha hz.1) hy
  obtain ⟨z, hz, hzn, hze⟩ := exists_sector_trial K hK w n
  have h := forward (y := z) ⟨hz, (show (∑ i, z i) ∈ J by rwa [hzn])⟩
  have lo := bound K hK w b hb hr
  rw [hm, hzn] at h
  rw [hm] at lo
  have hkb : grandSearch K r + w ⬝ᵥ r = sectorLevels K w n := by linarith
  obtain ⟨y, hy, hym, hye⟩ := exists_sector_trial K hK w l
  have h1 := forward (y := y) ⟨hy, (show (∑ i, y i) ∈ J by rwa [hym])⟩
  rw [hm, hym, hkb] at h1
  obtain ⟨x, hx, hxm, hxe⟩ := exists_sector_trial H hH v l
  have hd' : HasFDerivWithinAt (fun z => grandSearch K z - grandSearch H z)
      (sitePotentialPairing (v - w)) (densitySide J) r := by
    convert hd.neg using 1
    · ext z; simp
    · ext d; simp [sitePotentialPairing_eq_dot, sub_dotProduct]
  have h2 := transfer_sector_bound hJ hrJ hd' (a := b)
    (fun z hz => by rw [hkb, hm]; exact bound K hK w b hb hz.1)
    (y := x) ⟨hx, (show (∑ i, x i) ∈ J by rwa [hxm])⟩
  rw [hm, hxm, hbase] at h2
  have he : (a - b) * ((l.val : ℝ) - n.val) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (by exact_mod_cast
    (show l.val ≠ n.val from fun e => hne (Fin.ext e)))))

end DFT.Lattice.KohnSham
