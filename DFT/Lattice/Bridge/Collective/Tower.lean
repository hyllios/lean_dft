/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Spectrum

/-!
# The staggered source on the fermionic eta tower

The paired-subspace embedding contributes a number-dependent
sign. The staggered signs depend on the sites, and conjugate the
ordinary hard-core source to the eta source.

## Main results

* `number_columns` identifies the existing eta states up to sign.
* `tower_spectrum` diagonalizes the physical source on their span.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

abbrev Tower (L : ℕ) := Matrix (Config (L+L)) (Level L) ℂ

def sign (i : Fin L) : ℂ := (-1)^i.val
def pattern (s : Config L) := ∏ i ∈ s, sign i
def twist (L : ℕ) : FockOp L := diagonal pattern
def numberBasis (L : ℕ) : Tower L := embed L * (twist L * dicke L)
def modes (L : ℕ) : Tower L := numberBasis L * small L

def etaSource (L : ℕ) : FockOp (L+L) :=
  ∑ i : Fin L, sign i • (pair i + (pair i)ᴴ)

lemma twist_iso (L : ℕ) : (twist L)ᴴ * twist L = 1 := by
  ext s t
  by_cases h : s = t
  · subst t
    simp [twist,pattern,sign,star_prod,← prod_mul_distrib,← mul_pow]
  simp [twist,Matrix.one_apply_ne h,h]

theorem number_iso (L : ℕ) : (numberBasis L)ᴴ * numberBasis L = 1 := by
  rw [numberBasis,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (embed L)ᴴ,
    isometry,Matrix.one_mul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (twist L)ᴴ,
    twist_iso,Matrix.one_mul,dicke_iso]

theorem modes_iso (L : ℕ) : (modes L)ᴴ * modes L = 1 := by
  rw [modes,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (numberBasis L)ᴴ,
    number_iso,Matrix.one_mul,small_iso]

theorem number_columns (k : Level L) :
    (numberBasis L).col k = phase k.val • (etaPairState L k.val).ofLp := by
  funext w
  rw [← spinConf_parts w]
  generalize upPart w = u
  generalize dnPart w = v
  change (numberBasis L) (spinConf u v) k =
    phase k.val * (if upPart (spinConf u v) = dnPart (spinConf u v) ∧
      (upPart (spinConf u v)).card = k.val then pattern (upPart (spinConf u v)) *
      factor L k else 0)
  rw [numberBasis, Matrix.mul_apply]
  simp only [embed,Matrix.of_apply,spinConf_inj,twist,diagonal_mul,dicke,
    upPart_spinConf,dnPart_spinConf]
  rw [sum_eq_single u]
  · by_cases huv : u = v
    · subst v
      by_cases hk : u.card = k.val <;> simp [hk]
    simp [huv,Ne.symm huv]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

private lemma conjugate (i : Fin L) :
    sign i • (flip i * twist L) = twist L * flip i := by
  apply Matrix.ext_of_mulVec_single
  intro s
  rw [smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,flip_single]
  have hs (t : Config L) : twist L *ᵥ Pi.single t 1 = pattern t • Pi.single t 1 := by
    funext j
    rw [twist,mulVec_diagonal]
    by_cases h : j = t <;> simp [h]
  rw [hs,mulVec_smul,flip_single,hs,smul_smul]
  congr 1
  by_cases h : i ∈ s
  · have he : pattern s = sign i * pattern (s.erase i) :=
      (mul_prod_erase _ sign h).symm
    rw [ite_eq_left h,he,← mul_assoc,sign,← mul_pow]
    simp
  rw [ite_eq_right h,pattern,pattern,prod_insert h]

lemma source_embed (L : ℕ) : etaSource L * (embed L * twist L) =
    (embed L * twist L) * source L := by
  rw [etaSource,source,Matrix.sum_mul,Matrix.mul_sum]
  apply sum_congr rfl
  intro i _
  have ha : (pair i)ᴴ * embed L = embed L * (lower i)ᴴ := by
    rw [pair,conjTranspose_mul,ann,ann,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
    exact create i
  rw [Matrix.smul_mul,← Matrix.mul_assoc,Matrix.add_mul,destroy,ha,← Matrix.mul_add,
    ← show flip i = lower i + (lower i)ᴴ from rfl,Matrix.mul_assoc,← Matrix.mul_smul,conjugate,
    Matrix.mul_assoc]

theorem tower_spectrum (L : ℕ) :
    etaSource L * modes L = modes L * levels L := by
  rw [modes,numberBasis,← Matrix.mul_assoc (embed L),Matrix.mul_assoc (embed L * twist L),
    ← Matrix.mul_assoc,source_embed,Matrix.mul_assoc,source_spectrum]
  simp only [Matrix.mul_assoc]

end

end DFT.Lattice.Bridge.Collective
