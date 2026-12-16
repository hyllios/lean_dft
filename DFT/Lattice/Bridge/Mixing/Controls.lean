/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Threshold

/-!
# Quadratic regularization and thermal stabilization

Only the Hartree term per spin is regularized. Its envelope
changes the feedback strength. The temperature bound instead
changes the population difference.

## Main results

* `envelope` computes the modified coupling by minimization.
* `regular_threshold` and `heat_threshold` give sharp control parameters.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}
variable {ε c : ℝ}

def coupling (K ε : ℝ) := K / (1 + ε * K)
def prox (K ε x : ℝ) := x / (1 + ε * K)
def penalty (K ε x y : ℝ) := K * y ^ 2 / 2 + (x - y) ^ 2 / (2 * ε)

lemma coupling_pos (hk : 0 < K) (he : 0 ≤ ε) : 0 < coupling K ε := by
  unfold coupling
  positivity

lemma coupling_le (hk : 0 < K) (he : 0 ≤ ε) : coupling K ε ≤ K :=
  div_le_self hk.le (by nlinarith)

theorem envelope (hk : 0 < K) (he : 0 < ε) (x y : ℝ) :
    penalty K ε x y = coupling K ε * x ^ 2 / 2 +
      (1 + ε * K) / (2 * ε) * (y - prox K ε x) ^ 2 := by
  unfold penalty coupling prox
  field_simp
  ring

theorem optimum (hk : 0 < K) (he : 0 < ε) (x : ℝ) :
    IsLeast (Set.range (penalty K ε x)) (coupling K ε * x ^ 2 / 2) ∧
    HasDerivAt (fun y => coupling K ε * y ^ 2 / 2) (coupling K ε * x) x := by
  refine ⟨⟨⟨prox K ε x,by simp [envelope hk he]⟩,?_⟩,?_⟩
  · rintro _ ⟨y,rfl⟩
    rw [envelope hk he]
    exact le_add_of_nonneg_right (by positivity)
  have hh := (((hasDerivAt_id' x).pow 2).const_mul (coupling K ε)).div_const 2
  convert hh using 1
  ring

def Converges (t K a : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ x, |x| ≤ 1 → Tendsto (orbit (ratio t K p) a x) atTop (𝓝 0)

lemma scale (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hp : Population p) :
    Converges t K a p ↔ K * p t ≤ (2 / a - 1) * t := by
  rw [Converges,all_converge ht hk hp ha,mul_comm a,← le_div_iff₀ ha.1,
    add_comm,← le_sub_iff_add_le,div_le_iff₀ ht]

theorem regular_threshold (ht : 0 < t) (hk : 0 < K) (he : 0 ≤ ε)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hc : c = 2 / a - 1) :
    Converges t (coupling K ε) a (fun _ => 1) ↔ 1 / (c * t) - 1 / K ≤ ε := by
  have hp : 0 < c := by rw [hc,sub_pos,lt_div_iff₀ ha.1]; linarith [ha.2]
  rw [scale ht (coupling_pos hk he) ha cold,← hc,mul_one,coupling]
  field_simp
  constructor <;> intro hh <;> linarith

def critical (t K c : ℝ) := log ((K + c * t) / (K - c * t)) / (2 * t)

lemma tanh_form (x : ℝ) : tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  rw [tanh_eq,two_mul,exp_add,exp_neg]
  field_simp

theorem heat_threshold (ht : 0 < t) (hk : 0 < K) (hb : 0 < b)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hc : c = 2 / a - 1) (hh : c * t < K) :
    Converges t K a (fun x => tanh (b * x)) ↔ b ≤ critical t K c := by
  have hp : 0 < c := by rw [hc,sub_pos,lt_div_iff₀ ha.1]; linarith [ha.2]
  have hd := sub_pos.mpr hh
  rw [scale ht hk ha (thermal hb),← hc,critical,le_div_iff₀ (by positivity),
    Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hd,
    show b * (2 * t) = 2 * (b * t) by ring,tanh_form,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end

end DFT.Lattice.Bridge.Mixing
