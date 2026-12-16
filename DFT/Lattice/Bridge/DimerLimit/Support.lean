/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Ground
import DFT.Lattice.Bridge.DimerLimit.Coverage

/-!
# Uniqueness of the field even for ensemble supports

A supporting field is an affine minorant touching the search.
Its slope at an interior charge is forced by differentiability.
The argument only uses dual contact, hence allows ground mixtures.

## Main results

* `support_iff` gives the only potential difference supporting the charge.
* `inverse` specializes the result to any interior density.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

def Contact (t U x v : ℝ) :=
  Egs (hubD t U) occD (field v) = search t U x + v * (1 + x)

lemma gradient (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    HasDerivAt (search t U) (-potential t U r) (charge t U r) := by
  rw [← bias_eq ht hu hr,neg_sub,neg_mul,neg_div,sub_neg_eq_add,add_comm]
  exact hasDerivAt_lieb_hubD ht (physical ht hu hr) (stationary ht hu hr)

theorem support_iff (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) (v : ℝ) :
    Contact t U (charge t U r) v ↔ v = potential t U r := by
  constructor
  · intro hc
    let x := charge t U r
    have hh := physical ht hu hr
    have hl : IsLocalMin (fun y => search t U y + v * (1 + y)) x := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hh.1] with y hy
      obtain ⟨hn,hp,_⟩ := dimerTrial_spec t U (show root t U r ∈ Set.Ioc |y| 1 from
        ⟨hy,hh.2⟩)
      change search t U (charge t U r) + v * (1 + charge t U r) ≤ _
      rw [← (show Egs (hubD t U) occD (field v) = _ from hc)]
      have he := (lieb_duality (hubD_isSymm t U) occD (field v)).1 _ (dens_mem_domain occD hn)
      rw [hp] at he
      simpa [field,search,charges,dotProduct,Fin.sum_univ_two] using he
    have hd := (gradient ht hu hr).add (((hasDerivAt_id' x).const_add 1).const_mul v)
    have he := hl.hasDerivAt_eq_zero hd
    linarith
  rintro rfl
  obtain ⟨hg,hn,hp,_⟩ := ground ht hu hr
  have he := (lieb_duality (hubD_isSymm t U) occD _).2 _ hg hn
  rw [hp] at he
  simpa [Contact,search,field,charges,dotProduct,Fin.sum_univ_two] using he

def ratio (t U x : ℝ) := if h : 0 < t ∧ 0 ≤ U ∧ |x| < 1 then
  (all_charges h.1 h.2.1 h.2.2).choose else 0

def fit (t U x : ℝ) := potential t U (ratio t U x)

lemma spec (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    |ratio t U x| < 1 ∧ charge t U (ratio t U x) = x := by
  rw [ratio,dite_eq_left (show 0 < t ∧ 0 ≤ U ∧ |x| < 1 from ⟨ht,hu,hx⟩)]
  exact (all_charges ht hu hx).choose_spec.1

theorem inverse (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) (v : ℝ) :
    Contact t U x v ↔ v = fit t U x := by
  obtain ⟨hl,he⟩ := spec ht hu hx
  have hh := support_iff ht hu hl v
  rwa [he] at hh

end

end DFT.Lattice.Bridge.DimerLimit
