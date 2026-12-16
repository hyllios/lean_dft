/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Search

/-!
# Differentiable Kohn–Sham searches at fixed imbalance

The explicit radical is smooth in both weight variables while the
chosen density lies in the open interval of representability.

## Main results

* `Dimer.kinetic_deriv` differentiates along an arbitrary weight path.
* `Dimer.free_fixed` realizes the exact fixed-search hypotheses.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Filter Topology
open scoped ComplexOrder

variable {p q x : ℝ}

def ks (x p q : ℝ) := kinetic (capacity p q) x

theorem kinetic_deriv {P Q : ℝ → ℝ} {a u v : ℝ} (hp : HasDerivAt P u a)
    (hq : HasDerivAt Q v a) (hx : |x| < capacity (P a) (Q a)) :
    HasDerivAt (fun z => ks x (P z) (Q z))
      (gap (field (capacity (P a) (Q a)) x) * (u + 2*v)) a := by
  have hc : HasDerivAt (fun z => capacity (P z) (Q z)) (-u - 2*v) a :=
    (hp.const_sub 1).sub (hq.const_mul 2)
  have he := ((hc.pow 2).sub_const (x^2)).sqrt (radicand hx).ne'
  apply (he.const_mul (-√2)).congr_deriv
  simp only [Pi.pow_apply, gap_at_field hx, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem ks_eq (h : Allowed p q) (hx : |x| < capacity p q) :
    searchReal hopping x p q = ks x p q := by
  rw [searchReal, dite_eq_left h]
  exact (kinetic_minimum h hx).csInf_eq

theorem free_fixed (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q)
    (hx : |x| < capacity p q) :
    FixedSearch free (constant (field (capacity p q) x)) (constant x) (ks x) p q := by
  constructor
  · have hc : Continuous (fun z : ℝ × ℝ => capacity z.1 z.2) := by unfold capacity; fun_prop
    have hg : Continuous (fun z : ℝ × ℝ => 1 - z.1 - z.2) := by fun_prop
    have hu : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), z.1 < 1 - z.1 - z.2 :=
      continuous_fst.continuousAt.eventually_lt hg.continuousAt h₁
    have hv : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), z.2 < z.1 :=
      continuous_snd.continuousAt.eventually_lt continuous_fst.continuousAt h₂
    have hw : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), 0 < z.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds h₃)
    have ht : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), |x| < capacity z.1 z.2 :=
      hc.continuousAt.eventually (lt_mem_nhds hx)
    filter_upwards [hu,hv,hw,ht] with z hz hz' hz'' ha
    have h : Allowed z.1 z.2 := ⟨hz.le,hz'.le,hz''.le⟩
    obtain ⟨φ,hm,hφ⟩ := (represents_iff h).mpr
      ((inverse_iff ((abs_nonneg x).trans_lt ha)).mpr ⟨ha,rfl⟩)
    rw [← ks_eq h ha]
    refine certificate (S := free) rfl h ⟨φ,hφ⟩ _ _ ?_
    intro he
    subst z
    rw [free_ham]
    exact ⟨φ,hφ, fun ψ => hm.le.trans ((ref_minimum h _).2 ⟨ψ,rfl⟩)⟩
  · exact (kinetic_deriv (hasDerivAt_id' p) (hasDerivAt_const p q) hx).differentiableAt
  · exact (kinetic_deriv (hasDerivAt_const q p) (hasDerivAt_id' q) hx).differentiableAt

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
