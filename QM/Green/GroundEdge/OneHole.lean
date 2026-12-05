/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GroundEdge.OneParticle
import QM.Green.GroundEdge.HoleInteraction
import QM.Green.GroundEdge.HoleGreen

/-!
# Equal-weight ground ensembles with one hole

## Main results

* `IsVRepGreenEqBy.unique_one_hole` transfers one-particle uniqueness to the one-hole sector.
-/

namespace QM.Green
open Matrix Complex QM.ManyBody
variable {M : ℕ}

namespace HoleTransform

private lemma ground_shift (K : FockOp M) (c e : ℝ) (ψ : Fock M) (n : ℕ) :
    IsNGround (K + (c : ℂ) • 1) n ψ e ↔ IsNGround K n ψ (e - c) := by
  have act (φ : Fock M) : toFockCLM (K + (c : ℂ) • 1) φ = toFockCLM K φ + (c : ℂ) • φ := by
    rw [map_add, map_smul, map_one, _root_.add_apply, _root_.smul_apply, _root_.one_apply_eq_self]
  have val (φ : Fock M) (hn : IsNState n φ) :
      (inner ℂ φ (toFockCLM (K + (c : ℂ) • 1) φ)).re = (inner ℂ φ (toFockCLM K φ)).re + c := by
    rw [act, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn.1]
    simp
  constructor
  · rintro ⟨hn, he, hm⟩
    rw [act] at he
    refine ⟨hn, ?_, fun φ hφ => ?_⟩
    · rw [Complex.ofReal_sub, sub_smul]
      exact eq_sub_of_add_eq he
    · have h := hm φ hφ
      rw [val φ hφ] at h
      linarith
  · rintro ⟨hn, he, hm⟩
    refine ⟨hn, ?_, fun φ hφ => ?_⟩
    · rw [act, he, ← add_smul, ← Complex.ofReal_add, sub_add_cancel]
    · rw [val φ hφ]
      linarith [hm φ hφ]

private lemma ground_swap (H : FockOp M) {n : ℕ} (hn : n ≤ M) (ψ : Fock M) (e : ℝ) :
    IsNGround H n ψ e ↔ IsNGround (transform H) (M - n) (U ψ) e := by
  have invn (φ : Fock M) (hφ : IsNState (M - n) φ) : IsNState n (Uinv φ) := by
    simpa [Nat.sub_sub_self hn] using inv_nstate hφ
  constructor
  · rintro ⟨hψ, he, hm⟩
    refine ⟨U_nstate hψ, by rw [intertwine, he, map_smul], fun φ hφ => ?_⟩
    have hv := hm _ (invn φ hφ)
    conv_rhs => rw [← apply_inv φ, intertwine, inner_U]
    exact hv
  · rintro ⟨hψ, he, hm⟩
    refine ⟨by simpa only [inv_apply] using invn _ hψ, ?_, fun φ hφ => ?_⟩
    · rw [intertwine, ← map_smul] at he
      simpa only [inv_apply] using congrArg Uinv he
    · simpa only [intertwine, inner_U] using hm _ (U_nstate hφ)

private lemma transform_ham {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {b h : Matrix (Fin M) (Fin M) ℂ} {c : ℝ} (hh : h.IsHermitian)
    (ht : transform (twoBody V) = (c : ℂ) • 1 + oneBody b + twoBody Vᵀ) :
    transform (ham h V) = ham (b - hᵀ) Vᵀ + ((h.trace.re + c : ℝ) : ℂ) • 1 := by
  have tr : (h.trace.re : ℂ) = h.trace := Complex.conj_eq_iff_re.mp (by
    change star h.trace = h.trace
    rw [← trace_conjTranspose, hh.eq])
  rw [ham, map_add, transform_oneBody, ht, ham, sub_eq_add_neg b, oneBody_add', oneBody_neg',
    Complex.ofReal_add, tr, add_smul]
  abel

private def reflect (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : ℂ → Matrix (Fin M) (Fin M) ℂ :=
  fun z i j => -star (G (-star z) i j)

private lemma rep_hole {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {b h : Matrix (Fin M) (Fin M) ℂ} {c : ℝ} {G : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hM : 1 ≤ M) (hb : b.IsHermitian) (hV : (twoBody V).IsHermitian)
    (ht : transform (twoBody V) = (c : ℂ) • 1 + oneBody b + twoBody Vᵀ)
    (H : IsVRepGreenEqBy V (M - 1) h G) : IsVRepGreenEqBy Vᵀ 1 (b - hᵀ) (reflect G) := by
  obtain ⟨hh, n, ψ, e, hn, ho, hg, ha, hG⟩ := H
  let d := h.trace.re + c
  let K := ham (b - hᵀ) Vᵀ
  have eqK : transform (ham h V) = K + (d : ℂ) • 1 := transform_ham hh ht
  have hK : K.IsHermitian := (oneBody_isHermitian (hb.sub hh.transpose)).add
    (by rw [twoBody_transpose]; exact hV.transpose)
  have gs (φ : Fock M) : IsNGround (ham h V) (M - 1) φ e ↔ IsNGround K 1 (U φ) (e - d) := by
    rw [ground_swap _ (Nat.sub_le _ _), Nat.sub_sub_self hM, eqK, ground_shift]
  refine ⟨hb.sub hh.transpose, n, fun k => U (ψ k), e - d, hn, ?_, fun k => (gs _).mp (hg k),
    ?_, fun z hz => ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [inner_U]
    exact orthonormal_iff_ite.mp ho i j
  · intro φ hφ
    have hφ' := ha _ ((gs (Uinv φ)).mpr (by simpa only [apply_inv] using hφ))
    have hm := Submodule.mem_map_of_mem (f := U.toLinearMap) hφ'
    rw [Submodule.map_span, ← Set.range_comp] at hm
    simpa only [ContinuousLinearMap.coe_coe, Function.comp_def, apply_inv] using hm
  · ext i j
    change -star (G (-star z) i j) = _
    rw [hG _ (by simpa using hz),
      ← greenEns_transform (H := ham h V) ((oneBody_isHermitian hh).add hV)
      (fun k => (hg k).2.1) (fun _ => (n : ℝ)⁻¹) hz i j, eqK]
    simp only [greenEns, greenMat_add_const hK, K]

end HoleTransform

/-- At fixed interaction positive on antisymmetric pairs, the full equal-weight ensemble
with one hole determines the one-body Hamiltonian throughout the gapless and gapped regimes. -/
theorem IsVRepGreenEqBy.unique_one_hole {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} {G : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hV : (twoBody V).IsHermitian) (hp : PositiveOnPairs V)
    (H : IsVRepGreenEqBy V (M - 1) h G) (H' : IsVRepGreenEqBy V (M - 1) h' G) : h = h' := by
  cases M with
  | zero => exact Subsingleton.elim _ _
  | succ M =>
    obtain ⟨c, b, hb,ht⟩ := HoleTransform.normal_order hV
    have H₁ := HoleTransform.rep_hole (by omega) hb hV ht H
    have H₂ := HoleTransform.rep_hole (by omega) hb hV ht H'
    have hv : (twoBody Vᵀ).IsHermitian := by
      rw [HoleTransform.twoBody_transpose]; exact hV.transpose
    have he := IsVRepGreenEqBy.unique_one hv
      (positiveOnPairs_of_transpose (HoleTransform.twoBody_transpose _) hp) H₁ H₂
    exact Matrix.transpose_injective (sub_right_inj.mp he)

end QM.Green
