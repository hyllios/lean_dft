/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Pairs
import DFT.Lattice.Bridge.Onsite.Unrestricted

/-!
# A quadratic onsite fit for every pure state of definite parity

For even parity the same table describes both sites. For odd
parity the tables have total mass one. These are precisely the
two alternatives in the unrestricted completion criterion.

## Main results

* `even_fit` gives the equal-radius branch.
* `odd_fit` gives the sum bound.
* `parity_vacuum` constructs a vacuum matching all four local data.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody PairedSites

def parity : FockOp 4 := diagonal fun s => (-1 : ℂ)^s.card

variable {Ψ : Fock 4}

theorem even_fit (hu : ‖Ψ‖ = 1) (h : parity *ᵥ Ψ.ofLp = Ψ.ofLp) :
    ∃ (p q : ℝ) (a b : ℂ), SiteData (rdm1 Ψ) (pairingMatrix (fockDensity Ψ)) p q a b ∧
      radius p a = radius q b ∧ radius p a ≤ 1 / 2 := by
  have hz (s : Config) (hs : (-1 : ℂ)^s.card = -1) : Ψ.ofLp s = 0 := by
    have he := congrFun h s
    rw [parity,mulVec_diagonal,hs] at he
    linear_combination -he / 2
  have ha : evenOdd Ψ = Table.empty := by
    unfold evenOdd Table.empty
    congr 1 <;> apply hz <;> norm_num
  have hb : oddEven Ψ = Table.empty := by
    unfold oddEven Table.empty
    congr 1 <;> apply hz <;> norm_num
  let c := evenEven Ψ
  refine ⟨c.mean,c.flip.mean,c.pair,c.flip.pair,⟨?_,?_,?_,?_⟩,c.transpose_radius,?_⟩
  · change siteA Ψ = _
    rw [charge_A Ψ hu, ha]
    simp [Table.empty,Table.delta,c,Table.mean]
    ring
  · change siteB Ψ = _
    rw [charge_B Ψ hu, hb]
    simp [Table.empty,Table.delta,c,Table.mean]
    ring
  · simp [pair_A,ha,Table.empty,Table.pair,c]
  · simp [pair_B,hb,Table.empty,Table.pair,c]
  apply c.bound.trans
  unfold c
  linarith [total_mass Ψ hu,(evenOdd Ψ).mass_nonneg,(oddEven Ψ).mass_nonneg,
    (oddOdd Ψ).mass_nonneg]

theorem odd_fit (hu : ‖Ψ‖ = 1) (h : parity *ᵥ Ψ.ofLp = -Ψ.ofLp) :
    ∃ (p q : ℝ) (a b : ℂ), SiteData (rdm1 Ψ) (pairingMatrix (fockDensity Ψ)) p q a b ∧
      radius p a + radius q b ≤ 1 / 2 := by
  have hz (s : Config) (hs : (-1 : ℂ)^s.card = 1) : Ψ.ofLp s = 0 := by
    have he := congrFun h s
    rw [parity,mulVec_diagonal,hs,Pi.neg_apply] at he
    linear_combination he / 2
  have he : evenEven Ψ = Table.empty := by
    unfold evenEven Table.empty
    congr 1 <;> apply hz <;> norm_num
  let a := evenOdd Ψ
  let b := oddEven Ψ
  refine ⟨a.mean,b.mean,a.pair,b.pair,⟨?_,?_,?_,?_⟩,?_⟩
  · change siteA Ψ = _
    rw [charge_A Ψ hu, he]
    simp [Table.empty,Table.delta,a,Table.mean]
    ring
  · change siteB Ψ = _
    rw [charge_B Ψ hu, he]
    simp [Table.empty,Table.flip,Table.delta,b,Table.mean]
    ring
  · simp [pair_A,he,Table.empty,Table.pair,a]
  · simp [pair_B,he,Table.empty,Table.flip,Table.pair,b]
  apply (add_le_add a.bound b.bound).trans
  unfold a b
  linarith [total_mass Ψ hu,(evenEven Ψ).mass_nonneg,(oddOdd Ψ).mass_nonneg]

def Matches (Φ Ψ : Fock 4) : Prop :=
  siteA Φ = siteA Ψ ∧ siteB Φ = siteB Ψ ∧
    pairingMatrix (fockDensity Φ) 1 0 = pairingMatrix (fockDensity Ψ) 1 0 ∧
    pairingMatrix (fockDensity Φ) 3 2 = pairingMatrix (fockDensity Ψ) 3 2

theorem parity_vacuum (hu : ‖Ψ‖ = 1)
    (h : parity *ᵥ Ψ.ofLp = Ψ.ofLp ∨ parity *ᵥ Ψ.ofLp = -Ψ.ofLp) :
    ∃ (Φ : Fock 4) (U : Doubled), IsBogoliubovVacuum Φ U ∧ Matches Φ Ψ := by
  have hf : ∃ (p q : ℝ) (a b : ℂ),
      SiteData (rdm1 Ψ) (pairingMatrix (fockDensity Ψ)) p q a b ∧ Region p q a b := by
    rcases h with h | h
    · obtain ⟨p,q,a,b,d,r⟩ := even_fit hu h
      exact ⟨p,q,a,b,d,.inl r⟩
    obtain ⟨p,q,a,b,d,r⟩ := odd_fit hu h
    exact ⟨p,q,a,b,d,.inr r⟩
  obtain ⟨p,q,a,b,d,r⟩ := hf
  obtain ⟨Φ,U,hv,f⟩ := site_vacuum.mpr r
  exact ⟨Φ,U,hv,f.leftCharge.trans d.leftCharge.symm,f.rightCharge.trans d.rightCharge.symm,
    f.leftPair.trans d.leftPair.symm,f.rightPair.trans d.rightPair.symm⟩

end

end DFT.Lattice.Bridge.Onsite
