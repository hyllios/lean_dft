/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.Neumann.Dens

/-!
# The chain rule with Neumann walls

For `Φ ∈ H¹` of the cube (no boundary condition) the cosine truncations `P_M = truncC M Φ` are `C²`
with `∂ₖ P_M ⇀ ∂ₖ Φ` weakly in `L²` (**`tendsto_truncC_dk`**). As in `Line/GroundState/UCP/Chain` this gives the
chain rule `∂ₖ (G ∘ Φ) = G'(Φ) ∂ₖ Φ` for `G ∈ C¹` with bounded derivative (**`isWDN_comp`**, from
`WApprox.isWDT_comp` and `wApprox_truncC`; as a property of the test class:
`TestFam.hasChain_face`). The
weak convergence is tested on the sine basis: sines vanish on all faces, so they are admissible
Neumann test functions.

* `IsWDN.mul_C1`: the product rule with a `C¹` function.
* **`isWDN_abs`**, `abs_mem_DomN`, `kinN_abs_le` (Kato's inequality with Neumann walls).
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set Box SturmLiouville Real Filter Topology Sine

variable {n : ℕ} {τ : Stat}

/-! ### Weak convergence of the derivatives of the cosine truncations -/

lemma testN_smd (k : Fin (n + 1)) (m : Fin (n + 1) → ℕ) : TestN k (smd m) :=
  ⟨(contDiff_smd m).of_le (by norm_num), fun x hx => smd_face m x k hx⟩

/-- `⟨s_m, ∂ₖ Ψ⟩ = -π(m_k+1) ⟨c^k_m, Ψ⟩` for Neumann weak derivatives. -/
lemma integral_smd_dkN (k : Fin (n + 1)) (m : Fin (n + 1) → ℕ) {Ψ G : Cfg n → ℝ}
    (hG : IsWDN k Ψ G) :
    ∫ x, smd m x * G x ∂μN n = -(π * (m k + 1)) * ∫ x, Ψ x * cmd k m x ∂μN n := by
  have h := hG.2 (smd m) (testN_smd k m)
  have e1 : ∫ x, Ψ x * dk k (smd m) x ∂μN n = π * (m k + 1) * ∫ x, Ψ x * cmd k m x ∂μN n := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [dk_smd]; ring)
  have e2 : ∫ x, smd m x * G x ∂μN n = ∫ x, G x * smd m x ∂μN n :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [e2]
  linarith

/-- The trivial symmetry type: no constraint. -/
def symT1 (n : ℕ) : Sine.SymT n := ⟨fun σ => σ = 1, fun _ => 1⟩

/-- Every Neumann `H¹` function is a state of the trivial symmetry type. -/
lemma mem_symT1 {Φ : Cfg n → ℝ} (h : H1NW Φ) : Φ ∈ DomNS (symT1 n) :=
  ⟨h.1, h.2, fun σ hσ => by
    subst hσ
    exact ae_of_all _ fun x => by
      change Φ (pm 1 x) = 1 * Φ x
      rw [one_mul]; rfl⟩

section truncC

variable {s : Sine.SymT n} {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomNS s)
include hΦ

/-- The cosine truncations have kinetic energy at most that of `Φ`, in each direction. -/
lemma norm_dk_truncC_sq_le (k : Fin (n + 1)) (M : ℕ) :
    ∫ x, dk k (truncC M Φ) x ^ 2 ∂μN n ≤ kinN Φ := by
  have hc : ∀ k, Continuous (dk k (truncC M Φ)) := fun k =>
    continuous_dk_of_C1 ((contDiff_truncC M Φ).of_le (by norm_num)) k
  have h := kin_truncC_le hΦ M
  rw [integral_finsetSum (f := fun k x => dk k (truncC M Φ) x * dk k (truncC M Φ) x) _
    fun k _ => integrableN ((hc k).mul (hc k))] at h
  refine le_trans ?_ h
  have := Finset.single_le_sum
    (f := fun k => ∫ x, dk k (truncC M Φ) x * dk k (truncC M Φ) x ∂μN n)
    (fun k _ => integral_nonneg fun x => mul_self_nonneg _) (Finset.mem_univ k)
  refine le_trans (le_of_eq ?_) this
  exact integral_congr_ae (ae_of_all _ fun x => sq _)

/-- **Weak convergence of the derivatives of the cosine truncations.** -/
theorem tendsto_truncC_dk (k : Fin (n + 1)) {g : Cfg n → ℝ} (hg : MemLp g 2 (μN n)) :
    Tendsto (fun M => ∫ x, g x * dk k (truncC M Φ) x ∂μN n) atTop
      (𝓝 (∫ x, g x * dWN k Φ x ∂μN n)) := by
  have hPm : ∀ M, MemLp (dk k (truncC M Φ)) 2 (μN n) := fun M =>
    memLp_cont (continuous_dk_of_C1 ((contDiff_truncC M Φ).of_le (by norm_num)) k)
  have hW := dWN_spec (hΦ.2.1 k)
  set x : ℕ → HN n := fun M => (hPm M).toLp _
  set x0 : HN n := hW.1.toLp _
  have hC : ∀ M, ‖x M‖ ≤ √(kinN Φ) := fun M => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_toLp]
    exact norm_dk_truncC_sq_le hΦ k M
  have hb : ∀ m, Tendsto (fun M => inner ℝ (bN m) (x M)) atTop (𝓝 (inner ℝ (bN m) x0)) := by
    intro m
    simp only [bN_apply, x, x0, eN, inner_toLp_toLp]
    rw [integral_smd_dkN k m hW]
    simp only [fun M => integral_smd_dkN k m
      (isWDN_of_C1 ((contDiff_truncC M Φ).of_le (by norm_num)) k)]
    refine Tendsto.const_mul _ ?_
    exact tendsto_integral_mul_of_L2 (fun M => memLp_cont (continuous_truncC M Φ)) hΦ.1
      (memLp_cont (contDiff_cmd k m).continuous) (tendsto_truncC hΦ.1)
  have h := tendsto_inner_of_basis bN hC hb (hg.toLp g)
  simp only [x, x0, inner_toLp_toLp] at h
  exact h

/-- The cosine truncations approximate `Φ` in the sense of `WApprox`. -/
lemma wApprox_truncC (k : Fin (n + 1)) :
    WApprox (TestFam.face n) k Φ (dWN k Φ) (fun M => truncC M Φ) where
  c2 M := contDiff_truncC M Φ
  l2 := tendsto_truncC hΦ.1
  bdd := ⟨kinN Φ, norm_dk_truncC_sq_le hΦ k⟩
  weak _ hg := tendsto_truncC_dk hΦ k hg

/-- **The chain rule with Neumann walls**: `∂ₖ (G ∘ Φ) = G'(Φ) ∂ₖ Φ` for `G ∈ C¹`, `|G'| ≤ L`,
`G(0) = 0`. -/
theorem isWDN_comp {G G' : ℝ → ℝ}
    (hG : ∀ t, HasDerivAt G (G' t) t) (hG'c : Continuous G') {L : ℝ} (hL : ∀ t, |G' t| ≤ L)
    (hG0 : G 0 = 0) (k : Fin (n + 1)) :
    IsWDN k (fun x => G (Φ x)) (fun x => G' (Φ x) * dWN k Φ x) := by
  have hGC1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.2
    ⟨fun t => (hG t).differentiableAt, (funext fun t => (hG t).deriv : deriv G = G') ▸ hG'c⟩
  refine (wApprox_truncC hΦ k).isWDT_comp hΦ.1 (dWN_spec (hΦ.2.1 k)).1 hG hG'c hL hG0
    fun M => ?_
  have hP1 : ContDiff ℝ 1 (truncC M Φ) := (contDiff_truncC M Φ).of_le (by norm_num)
  refine (isWDN_iff_isWDT.1 (isWDN_of_C1 (hGC1.comp hP1) k)).congr_right
    (ae_of_all _ fun x => ?_)
  have h2 := ((hG (truncC M Φ x)).comp_hasFDerivAt x
    ((hP1.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  change dk k (G ∘ truncC M Φ) x = _
  simp only [dk]
  rw [h2]
  simp

end truncC

/-- The chain rule holds for the Neumann test class. -/
theorem TestFam.hasChain_face : (TestFam.face n).HasChain :=
  fun _ hΦ _ _ hG hG'c _ hL hG0 k => isWDN_comp (mem_symT1 hΦ) hG hG'c hL hG0 k

/-- **`|Φ|` has Neumann weak derivatives `Real.sign(Φ) ∂ₖΦ`.** -/
theorem isWDN_abs {s : Sine.SymT n} {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomNS s) (k : Fin (n + 1)) :
    IsWDN k (fun x => |Φ x|) (fun x => Real.sign (Φ x) * dWN k Φ x) :=
  TestFam.hasChain_face.abs (h1T_of_mem hΦ) k

/-- `|Φ|` is a bosonic Neumann state, for either statistics of `Φ`. -/
theorem abs_mem_DomN {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomN τ n) : (fun x => |Φ x|) ∈ DomN .bos n :=
  ⟨hΦ.1.abs, fun k => ⟨_, isWDN_abs hΦ k⟩, fun σ _ => by
    filter_upwards [hΦ.2.2 σ trivial] with x hx
    rw [hx, abs_mul, abs_ch, ch_bos]⟩

/-- **Kato's inequality with Neumann walls**: `T(|Φ|) ≤ T(Φ)`. -/
theorem kinN_abs_le {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomN τ n) : kinN (fun x => |Φ x|) ≤ kinN Φ := by
  simp only [kinN, kinT, ← dWN.eq_1]
  refine Finset.sum_le_sum fun k _ => ?_
  have hd := dWN_ae_eq (isWDN_abs hΦ k)
  have hm := memLp_dWN (h1NW_of_mem hΦ) k
  have e : ∫ x, dWN k (fun x => |Φ x|) x * dWN k (fun x => |Φ x|) x ∂μN n =
      ∫ x, (Real.sign (Φ x) * dWN k Φ x) * (Real.sign (Φ x) * dWN k Φ x) ∂μN n :=
    integral_congr_ae (by filter_upwards [hd] with x hx; rw [hx])
  rw [e]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_self_nonneg _) (int_mul_L2 hm hm)
    (ae_of_all _ fun x => ?_)
  have h1 : Real.sign (Φ x) * Real.sign (Φ x) ≤ 1 := by
    have := Real.abs_sign_le_one (Φ x)
    nlinarith [abs_mul_abs_self (Real.sign (Φ x)), abs_nonneg (Real.sign (Φ x))]
  have h2 := mul_self_nonneg (dWN k Φ x)
  calc Real.sign (Φ x) * dWN k Φ x * (Real.sign (Φ x) * dWN k Φ x) =
      (Real.sign (Φ x) * Real.sign (Φ x)) * (dWN k Φ x * dWN k Φ x) := by ring
    _ ≤ 1 * (dWN k Φ x * dWN k Φ x) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

/-- **The product rule** with a `C¹` function, Neumann walls. -/
lemma IsWDN.mul_C1 {k : Fin (n + 1)} {f G : Cfg n → ℝ} (h : IsWDN k f G)
    (hf : MemLp f 2 (μN n)) {ζ : Cfg n → ℝ} (hζ : ContDiff ℝ 1 ζ) :
    IsWDN k (fun x => ζ x * f x) (fun x => ζ x * G x + dk k ζ x * f x) :=
  (isWDN_iff_isWDT.1 h).mul_C1 hf hζ

end DFT.Continuum.Line.GroundState
