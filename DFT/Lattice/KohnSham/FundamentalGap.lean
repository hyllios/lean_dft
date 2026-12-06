/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.KohnSham.FractionalNumber
import DFT.Lattice.KohnSham.GapDifferential
import DFT.Lattice.KohnSham.FrontierLevels

/-!
# The fundamental gap and the lattice exchange–correlation discontinuity

## Main results

* `fundamentalGap` identifies both one-sided chemical potentials and the gap with
  the ordered frontier levels and the constant jump in the density differential of XC.
* `sectorLevels_gauge` gives the response of every sector energy to a constant potential.
-/

noncomputable section

namespace DFT.Lattice.KohnSham

open Filter Set Matrix QM.ManyBody QM.Finite Fermions DFT.Lattice.HK
open scoped Topology

variable {M : ℕ}

def kineticSectors (T : Matrix (Fin M) (Fin M) ℝ) : SectorFamily M := fun _ => Γ T

def interactingSectors (T : Matrix (Fin M) (Fin M) ℝ) (U : PairInteraction (Fin M)) :
    SectorFamily M := fun k => kineticSectors T k + pairHamiltonian U occF

/-- Exact exchange–correlation energy for ensembles of variable particle number. -/
def grandXC (T : Matrix (Fin M) (Fin M) ℝ) (U : PairInteraction (Fin M)) (r : Fin M → ℝ) :=
  grandSearch (interactingSectors T U) r - grandSearch (kineticSectors T) r - hartreeEnergy U r

/-- A line between two neighboring sector energies lies below the entire sector table. -/
def SupportsAdjacent (E : Fin (M + 1) → ℝ) (j : Fin M) : Prop :=
  ∀ k, E j.castSucc + (E j.succ - E j.castSucc) * ((k.val : ℝ) - j.val) ≤ E k

private lemma number_derivatives (E : Fin (M + 1) → ℝ) (j : Fin M) (hs : SupportsAdjacent E j) :
    let a := E j.succ - E j.castSucc
    HasDerivWithinAt (numberEnsembleEnergy E) a (Ici j.val) j.val ∧
    HasDerivWithinAt (numberEnsembleEnergy E) a (Iic (j.val + 1)) (j.val + 1) := by
  let a := E j.succ - E j.castSucc
  let F (t : ℝ) := E j.castSucc + (t - j.val) * a
  have hd (t : ℝ) : HasDerivAt F a t := by
    simpa [F] using (((hasDerivAt_id t).sub_const (j.val : ℝ)).mul_const a).const_add (E j.castSucc)
  have he {t : ℝ} (ht : t ∈ Icc (j.val : ℝ) (j.val + 1)) : numberEnsembleEnergy E t = F t := by
    have h := numberEnsembleEnergy_adjacent E j hs (θ := t - j.val)
      (show t - j.val ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [show (j.val : ℝ) + (t - j.val) = t by ring] at h
    dsimp [F, a]
    linarith
  exact ⟨(hd _).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (Filter.Eventually.mono (Icc_mem_nhdsGE (lt_add_one (j.val : ℝ))) fun _ ht => he ht)
    self_mem_Ici,
    (hd _).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (Filter.Eventually.mono (Icc_mem_nhdsLE (lt_add_one (j.val : ℝ))) fun _ ht => he ht)
    self_mem_Iic⟩

private lemma free_levels (T : Matrix (Fin M) (Fin M) ℝ) (hT : T.IsSymm) (u : Fin M → ℝ)
    (b : OrderedOrbitals (T + diagonal u)) (k : Fin (M + 1)) :
    sectorLevels (kineticSectors T) u k = filledEnergy b.levels k := by
  simpa only [sectorLevels, Egs, kineticSectors, hamN, gamma_add, gamma_diagonal] using!
    filledEnergy_ground (hT.add (isSymm_diagonal u)) b k

/-- Adding a constant to all sites shifts the ordered levels and preserves their orbitals. -/
def shiftOrbitals {T : Matrix (Fin M) (Fin M) ℝ} {u : Fin M → ℝ}
    (b : OrderedOrbitals (T + diagonal u)) (c : ℝ) :
    OrderedOrbitals (T + diagonal (fun i => u i + c)) where
  levels i := b.levels i + c
  orbitals := b.orbitals
  sorted := fun _ _ h => by simpa using b.sorted h
  eigen i := by
    have he : diagonal (fun i => u i + c) = diagonal u + diagonal (fun _ => c) :=
      (diagonal_add _ _).symm
    rw [he, ← add_assoc, add_mulVec, b.eigen, add_smul]
    funext x
    simp
  orth := b.orth

private lemma hasFDerivWithinAt_search_sub {T : Matrix (Fin M) (Fin M) ℝ}
    {U : PairInteraction (Fin M)} {r w v u : Fin M → ℝ} {S : Set (Fin M → ℝ)}
    (hd : HasFDerivWithinAt (grandXC T U) (sitePotentialPairing w) S r)
    (hu : ∀ i, u i = v i + latticeHartreePotential U r i + w i) :
    HasFDerivWithinAt (fun z => grandSearch (interactingSectors T U) z -
      grandSearch (kineticSectors T) z) (sitePotentialPairing (u-v)) S r := by
  have h := hd.add (hasFDerivAt_latticeHartree U r).hasFDerivWithinAt
  convert h using 1
  · ext z; simp [grandXC]
  · ext d
    have he : u - v = w + latticeHartreePotential U r := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, hu]
      ring
    simp [he, sitePotentialPairing_eq_dot, add_dotProduct]

/-- A common potential shift adds its value once per particle to every sector energy. -/
theorem sectorLevels_gauge (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm) (v : Fin M → ℝ)
    (c : ℝ) (k : Fin (M + 1)) :
    sectorLevels H (fun i => v i + c) k = sectorLevels H v k + c * k.val := by
  have : Nonempty (Conf M k.val) := conf_nonempty (by omega)
  let A (w : Fin M → ℝ) := hamN (H k) occF w
  have sym (w) : (A w).IsSymm := hamN_isSymm (hH k) occF w
  let w := fun i => v i + c
  have shift (ψ : Conf M k.val → ℝ) (hn : ψ ⬝ᵥ ψ = 1) :
      qf (A w) ψ = qf (A v) ψ + c * k.val := by
    have hu := Scope.pure_mem_densMats (mem_unitVecs_iff.mpr hn)
    have hm := sector_mass (k := k) hu
    simp only [star_trivial, ensDens_vecMulVec] at hm
    simp only [A, qf_hamN, w, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hm, add_assoc]
  obtain ⟨ψ, hg, hn⟩ := exists_groundState (sym v)
  obtain ⟨φ, hg', hn'⟩ := exists_groundState (sym w)
  change gsEnergy (A w) = gsEnergy (A v) + c * k.val
  have eqv := qf_groundState_eq (sym v) hg hn
  have eqw := qf_groundState_eq (sym w) hg' hn'
  linarith only [gsEnergy_le (sym w) hn, gsEnergy_le (sym v) hn', shift ψ hn, shift φ hn', eqv, eqw]

/-- At three consecutive sectors the fundamental gap is independent of the external
potential gauge. The two ordered orbitals also shift together. -/
theorem fundamentalGap_gauge (H : SectorFamily M) (hH : ∀ k, (H k).IsSymm) (v : Fin M → ℝ)
    (c : ℝ) (j l : Fin M) (hjl : j.val + 1 = l.val)
    {T : Matrix (Fin M) (Fin M) ℝ} {u : Fin M → ℝ} (b : OrderedOrbitals (T + diagonal u)) :
    let gap := fun w => (sectorLevels H w j.castSucc - sectorLevels H w l.castSucc) -
      (sectorLevels H w l.castSucc - sectorLevels H w l.succ)
    gap (fun i => v i + c) = gap v ∧
      (shiftOrbitals b c).levels l - (shiftOrbitals b c).levels j = b.levels l - b.levels j := by
  constructor
  · simp only [sectorLevels_gauge H hH, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have he : (j.val : ℝ) + 1 = l.val := by exact_mod_cast hjl
    nlinarith only [congrArg (fun z => c * z) he]
  · change (b.levels l + c) - (b.levels j + c) = _
    ring

/-- With both frontier eigenvalues evaluated on the lower side, the fundamental gap is
the orbital gap plus the jump of the XC potential. Adjacent sector supports and one-sided
density differentiability are the assumptions on the interacting system. -/
theorem fundamentalGap (T : Matrix (Fin M) (Fin M) ℝ) (hT : T.IsSymm)
    (U : PairInteraction (Fin M)) (v wm wp : Fin M → ℝ) (j l : Fin M) (hjl : j.val + 1 = l.val)
    (G : Matrix (Conf M l.val) (Conf M l.val) ℝ) (hG : G ∈ Scope.densMats)
    (hground : Scope.trv (hamN (interactingSectors T U l.castSucc) occF v) G =
      sectorLevels (interactingSectors T U) v l.castSucc)
    (hi : ∀ i, 0 < ensDens occF G i ∧ ensDens occF G i < 1)
    (hm : HasFDerivWithinAt (grandXC T U) (sitePotentialPairing wm)
      (densitySide (Iic (l.val : ℝ))) (ensDens occF G))
    (hp : HasFDerivWithinAt (grandXC T U) (sitePotentialPairing wp)
      (densitySide (Ici (l.val : ℝ))) (ensDens occF G))
    (hleft : SupportsAdjacent (sectorLevels (interactingSectors T U) v) j)
    (hright : SupportsAdjacent (sectorLevels (interactingSectors T U) v) l)
    (b : OrderedOrbitals (T + diagonal (fun i =>
      v i + latticeHartreePotential U (ensDens occF G) i + wm i)) :=
      orderedOrbitals _ (hT.add (isSymm_diagonal _))) :
    let E := sectorLevels (interactingSectors T U) v
    let I := E j.castSucc - E l.castSucc
    let A := E l.castSucc - E l.succ
    ∃ Δ : ℝ, (∀ i, wp i = wm i + Δ) ∧ -I = b.levels j ∧ -A = b.levels l + Δ ∧
      HasDerivWithinAt (numberEnsembleEnergy E) (b.levels j) (Iic (l.val : ℝ)) l.val ∧
      HasDerivWithinAt (numberEnsembleEnergy E) (b.levels l + Δ) (Ici (l.val : ℝ)) l.val ∧
      I - A = (b.levels l - b.levels j) + Δ := by
  let H := interactingSectors T U
  let K := kineticSectors T
  let r := ensDens occF G
  let E := sectorLevels H v
  let u := fun i => v i + latticeHartreePotential U r i + wm i
  have hH (k) : (H k).IsSymm := (gamma_isSymm hT).add (isSymm_pairHamiltonian U occF)
  have hK (k) : (K k).IsSymm := gamma_isSymm hT
  have hr : r ∈ Icc 0 1 := sector_box (k := l.castSucc) hG
  have hmass : ∑ i, r i = (l.val : ℝ) := sector_mass (k := l.castSucc) hG
  obtain ⟨Δ, hΔ⟩ := densityDifferential_jump hi (hm := hmass ▸ hm) (hp := hmass ▸ hp)
  have hj : j.succ = l.castSucc := Fin.ext hjl
  have hjr : (j.val : ℝ) + 1 = l.val := by exact_mod_cast hjl
  have hl (k) : E l.castSucc + (E l.castSucc - E j.castSucc) * ((k.val : ℝ) - l.val) ≤ E k := by
    have h := hleft k
    change E j.castSucc + (E j.succ - E j.castSucc) * _ ≤ E k at h
    rw [hj] at h
    nlinarith only [h, congrArg (fun z => (E l.castSucc - E j.castSucc) * z) hjr]
  have hbase : grandSearch H r + v ⬝ᵥ r = E l.castSucc := by
    have lo := grandSearch_support H hH v (E l.castSucc - (E l.succ - E l.castSucc)*l.val)
      (E l.succ - E l.castSucc) (fun k => by linarith [hright k]) hr
    rw [hmass] at lo
    exact le_antisymm ((grandSearch_trial H hH v l.castSucc hG).trans_eq hground) (by linarith)
  have he (k) : sectorLevels K u k = filledEnergy b.levels k := free_levels T hT u b k
  have hjump := filledEnergy_step b.levels j
  rw [hj] at hjump
  have hprev : (j.castSucc.val : ℝ) - l.castSucc.val = -1 := by
    simp only [Fin.val_castSucc]; linarith
  have hnext : (l.succ.val : ℝ) - l.castSucc.val = 1 := by simp
  have hm' := hasFDerivWithinAt_search_sub (v := v) (u := u) hm (fun _ => rfl)
  have left := adjacent_slope_eq H K hH hK v u r l.castSucc j.castSucc
    (by intro h; have := congrArg Fin.val h; simp at this; omega)
    _ (convex_Iic _) (by simp) (by change (j.val : ℝ) ≤ l.val; linarith) hr hmass hbase hm'
    (E l.castSucc - E j.castSucc) (b.levels j) hl (fun k => by
      rw [he, he]
      have h := frontier_support b.sorted j k
      simp only [Fin.val_castSucc]
      nlinarith only [h, hjump, congrArg (fun z => b.levels j * z) hjr])
    (by rw [hprev]; change E j.castSucc = _; ring)
    (by rw [he, he, hprev]; linarith only [hjump])
  let up := fun i => u i + Δ
  let bp := shiftOrbitals b Δ
  have hep (k) : sectorLevels K up k = filledEnergy bp.levels k := free_levels T hT up bp k
  have hp' := hasFDerivWithinAt_search_sub (v := v) (u := up) hp
    (fun i => by simp [up, u, r, hΔ, add_assoc])
  have right := adjacent_slope_eq H K hH hK v up r l.castSucc l.succ
    (by intro h; have := congrArg Fin.val h; simp at this)
    _ (convex_Ici _) (by simp) (by simp)
    hr hmass hbase hp' (E l.succ - E l.castSucc) (bp.levels l) hright
    (fun k => by rw [hep, hep]; exact frontier_support bp.sorted l k)
    (by rw [hnext]; change E l.succ = _; ring) (by rw [hep, hep, hnext, filledEnergy_step]; ring)
  change E l.succ - E l.castSucc = b.levels l + Δ at right
  have dm := (number_derivatives E j hleft).2
  rw [hj, hjr, left] at dm
  have dp := (number_derivatives E l hright).1
  rw [right] at dp
  refine ⟨Δ, hΔ, ?_, ?_, dm, dp, ?_⟩
  · change -(E j.castSucc - E l.castSucc) = _
    linarith only [left]
  · change -(E l.castSucc - E l.succ) = _
    linarith only [right]
  · change (E j.castSucc - E l.castSucc) - (E l.castSucc - E l.succ) = _
    linarith only [left, right]

end DFT.Lattice.KohnSham
