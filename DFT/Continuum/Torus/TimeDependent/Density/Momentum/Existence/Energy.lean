/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Galerkin
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Energy

/-!
# Time derivatives of the energies along the truncated equations (for Lemma 3.7)

Along a solution of the truncated equation `x' = -i P_S H_{W(t)} x` on `ℂ^S` we compute the
derivatives of
* `E(t) = Re ⟨Φ, (H₀ + K)Φ⟩ + Re ⟨bΦ, (H₀ + K)bΦ⟩` (`rgEM`, `b = b_M(𝒫)`, `Φ = ext x`):
  `E' = D - err` with `D = rgD` the quantity of Lemma 3.8 and
  `err = 2 Im ⟨(1 - P)V_eeΦ, ∑ⱼW(x_j)Φ⟩ + 2 Im ⟨(1 - P)V_ee bΦ, b∑ⱼW(x_j)Φ⟩` the error made by
  the momentum cutoff (`nx_E_deriv`);
* `G(t) = ‖P(H₀ + K)Φ‖²` (`nx_G_deriv`).

All sums over `S` are finite, so the derivatives are those of quadratic forms on `ℂ^S`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Quadratic forms on `ℂ^S` -/

section Quad

variable {S : Finset (Fin N → Mom D)}

/-- The derivative of `Re ⟨Bψ, A Bψ⟩` for linear `A, B` with `A` symmetric. -/
theorem nx_hasDeriv_quad (A B : NxE S →ₗ[ℂ] NxE S)
    (hA : ∀ x y, inner ℂ x (A y) = inner ℂ (A x) y) {ψ : ℝ → NxE S} {ψ' : NxE S}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt ψ ψ' s t) :
    HasDerivWithinAt (fun u => (inner ℂ (B (ψ u)) (A (B (ψ u)))).re)
      (2 * (inner ℂ (A (B (ψ t))) (B ψ')).re) s t := by
  have hB : HasDerivWithinAt (fun u => B (ψ u)) (B ψ') s t :=
    ((LinearMap.toContinuousLinearMap B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  have hAB : HasDerivWithinAt (fun u => A (B (ψ u))) (A (B ψ')) s t :=
    ((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hB
  have hi := hB.inner ℂ hAB
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hi
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re]
  rw [hA, ← inner_conj_symm (B ψ') (A (B (ψ t))), Complex.conj_re]
  ring

end Quad

section NeZero

variable [NeZero N] {Vee : Fn D} (hVee : VeeAssumption Vee)
include hVee

omit [NeZero N] in
theorem nx_hamK_add (K : ℝ) {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemHsN 2 b) :
    hamK Vee K (a + b) = hamK Vee K a + hamK Vee K b := by
  have hab : MemHsN 2 (a + b) := summable_weighted_add (w := fun p => 1 + kSqN p ^ 2)
    (fun p => by have := pow_nonneg (kSqN_nonneg p) 2; linarith) ha hb
  have h := rg_hamK_sub hVee K hab hb
  rw [add_sub_cancel_right] at h
  rw [h]; abel

omit hVee in
omit [NeZero N] in
theorem nx_hamK_smul (K : ℝ) (c : ℂ) (a : Wf N D) :
    hamK Vee K (c • a) = c • hamK Vee K a := by
  rw [hamK, hamK, hamAct_smul, smul_add, smul_comm]

/-- `x ↦ P_S (H₀ + K) x` on `ℂ^S`. -/
noncomputable def nxHK (S : Finset (Fin N → Mom D)) (K : ℝ) : NxE S →ₗ[ℂ] NxE S where
  toFun x := nxRes S (hamK Vee K (nxExt S x))
  map_add' x y := by
    rw [nxExt_add, nx_hamK_add hVee K ((nx_supp_ext x).memHsN 2) ((nx_supp_ext y).memHsN 2),
      nxRes_add]
  map_smul' c x := by
    rw [nxExt_smul, nx_hamK_smul, nxRes_smul]; rfl

omit hVee in
/-- Multiplication by `b(P)` on `ℂ^S`. -/
noncomputable def nxBM (S : Finset (Fin N → Mom D)) (g : Mom D → ℝ) : NxE S →ₗ[ℂ] NxE S where
  toFun x := nxRes S (rgMul g (nxExt S x))
  map_add' x y := by ext i; simp [nxExt_add, rgMul, mul_add]
  map_smul' c x := by ext i; simp [nxExt_smul, rgMul]; ring

omit hVee [NeZero N] in
theorem nx_supp_rgMul {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ)
    (g : Mom D → ℝ) : NxSupp S (rgMul g Φ) := fun p hp => by simp [rgMul, hΦ p hp]

omit hVee [NeZero N] in
theorem nx_ext_BM {S : Finset (Fin N → Mom D)} (g : Mom D → ℝ) (x : NxE S) :
    nxExt S (nxBM S g x) = rgMul g (nxExt S x) :=
  nxExt_res_of_supp (nx_supp_rgMul (nx_supp_ext x) g)

theorem nx_HK_sym {S : Finset (Fin N → Mom D)} (K : ℝ) (x y : NxE S) :
    inner ℂ x (nxHK hVee S K y) = inner ℂ (nxHK hVee S K x) y := by
  change inner ℂ x (nxRes S _) = inner ℂ (nxRes S _) y
  rw [nx_inner_res, ← inner_conj_symm, nx_inner_res, rg_hamK_sym hVee K
    ((nx_supp_ext x).memHsN 2) ((nx_supp_ext y).memHsN 2), ne_inner_conj]

theorem nx_inner_HK (S : Finset (Fin N → Mom D)) (K : ℝ) (x : NxE S) :
    inner ℂ x (nxHK hVee S K x) = innerN (nxExt S x) (hamK Vee K (nxExt S x)) :=
  nx_inner_res x _

/-- `E = rgEM` on `ℂ^S`. -/
theorem nx_rgEM_eq (S : Finset (Fin N → Mom D)) (K M : ℝ) (x : NxE S) :
    rgEM Vee K M (nxExt S x) = (inner ℂ x (nxHK hVee S K x)).re
      + (inner ℂ (nxBM S (rgB M) x) (nxHK hVee S K (nxBM S (rgB M) x))).re := by
  rw [rgEM, nx_inner_HK, nx_inner_HK, nx_ext_BM]

/-! ## The key identity -/

/-- **The cutoff identity**: for `Φ` supported in `S` and `Z ∈ L²`,
`Re ⟨P(H₀+K)Φ, -i((H₀+K)Φ - KΦ + Z)⟩ = Im ⟨(H₀+K)Φ, Z⟩ - Im ⟨(1-P)V_eeΦ, Z⟩`. -/
theorem nx_cutoff_identity (K : ℝ) {S : Finset (Fin N → Mom D)} {Φ : Wf N D}
    (hΦ : NxSupp S Φ) {Z : Wf N D} (hZ : MemL2N Z) :
    (innerN (nxProj S (hamK Vee K Φ)) (-I • (hamK Vee K Φ - (K : ℂ) • Φ + Z))).re
      = (innerN (hamK Vee K Φ) Z).im
        - (innerN (veeAct Vee Φ - nxProj S (veeAct Vee Φ)) Z).im := by
  obtain ⟨CH, -, hH⟩ := rg_hamK_bound (N := N) hVee K
  set X := hamK Vee K Φ with hX
  have hXL : MemL2N X := (hH Φ (hΦ.memHsN 2)).1
  have hPX : NxSupp S (nxProj S X) := nx_supp_proj S X
  have hsplit : X - nxProj S X = veeAct Vee Φ - nxProj S (veeAct Vee Φ) := by
    funext p
    by_cases hp : p ∈ S
    · simp [nxProj, hp]
    · simp only [hX, rg_hamK_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nxProj, hp,
        ite_false, sub_zero, kinAct, hΦ p hp, mul_zero, smul_zero, zero_add, add_zero,
        smul_eq_mul]
  rw [ne_inner_smul_right, hPX.innerN_eq]
  have e1 : ∑ p ∈ S, conj (nxProj S X p) * (X - (K : ℂ) • Φ + Z) p
      = ∑ p ∈ S, conj (X p) * X p - (K : ℂ) * ∑ p ∈ S, conj (X p) * Φ p
        + ∑ p ∈ S, conj (X p) * Z p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [nxProj, hp, ite_true, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1]
  have r1 : (∑ p ∈ S, conj (X p) * X p).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun p _ => by
      rw [mul_comm, Complex.mul_conj]; exact Complex.ofReal_im _
  have r2 : (∑ p ∈ S, conj (X p) * Φ p).im = 0 := by
    have : ∑ p ∈ S, conj (X p) * Φ p = innerN X Φ :=
      (tsum_eq_sum fun p hp => by simp [hΦ p hp]).symm
    rw [this, ne_inner_conj, Complex.conj_im, rg_im_inner_hamK hVee K (hΦ.memHsN 2), neg_zero]
  have r3 : ∑ p ∈ S, conj (X p) * Z p
      = innerN X Z - innerN (veeAct Vee Φ - nxProj S (veeAct Vee Φ)) Z := by
    rw [← hsplit]
    have hs1 := ne_summable_inner hXL hZ
    have hs2 := ne_summable_inner (hXL.sub hPX.memL2N) hZ
    rw [innerN, innerN, ← hs1.tsum_sub hs2, tsum_eq_sum (s := S) fun p hp => by
      simp [nxProj, hp]]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [nxProj, hp, ite_true, Pi.sub_apply, map_sub, sub_self, map_zero, zero_mul,
      sub_zero]
  rw [r3]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, r1, r2]
  ring

/-! ## The derivative of `E` -/

omit hVee in
/-- The error of the momentum cutoff in `E'`. -/
noncomputable def nxErr (Vee : Fn D) (S : Finset (Fin N → Mom D)) (M : ℝ) (W : Fn D)
    (Φ : Wf N D) : ℝ :=
  2 * (innerN (veeAct Vee Φ - nxProj S (veeAct Vee Φ)) (potAct W Φ)).im
    + 2 * (innerN (veeAct Vee (rgMul (rgB M) Φ) - nxProj S (veeAct Vee (rgMul (rgB M) Φ)))
      (rgMul (rgB M) (potAct W Φ))).im

omit hVee [NeZero N] in
theorem nx_BM_lin (S : Finset (Fin N → Mom D)) (g : Mom D → ℝ) (W : Fn D) (x : NxE S) :
    nxBM S g (nxLin Vee S W x) = nxRes S (-I • rgMul g (hamAct Vee W (nxExt S x))) := by
  ext i
  change nxRes S (rgMul g (nxExt S (nxRes S _))) i = _
  rw [nxExt_res]
  simp [rgMul, nxProj, i.2]
  ring

/-- **`E' = D - err`** along a solution of the truncated equation with potential `W(t) ∈ H²`. -/
theorem nx_E_deriv (hD : D ≤ 3) (S : Finset (Fin N → Mom D)) (K M : ℝ) {W : ℝ → Fn D}
    (hW : ∀ t, MemHs 2 (W t)) {T : ℝ} {ψ : ℝ → NxE S}
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (nxLin Vee S (W t) (ψ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => rgEM Vee K M (nxExt S (ψ u)))
      (rgD Vee K M (W t) (nxExt S (ψ t)) - nxErr Vee S M (W t) (nxExt S (ψ t))) (Icc 0 T) t := by
  intro t ht
  set x := ψ t
  set Φ := nxExt S x
  have hΦ : NxSupp S Φ := nx_supp_ext x
  set b := rgB (D := D) M
  have hbΦ : NxSupp S (rgMul b Φ) := nx_supp_rgMul hΦ b
  have h1 := nx_hasDeriv_quad (nxHK hVee S K) LinearMap.id (nx_HK_sym hVee K) (hψ t ht)
  have h2 := nx_hasDeriv_quad (nxHK hVee S K) (nxBM S b) (nx_HK_sym hVee K) (hψ t ht)
  have hsum := h1.add h2
  simp only [LinearMap.id_apply] at hsum
  have hfun : ((fun u => (inner ℂ (ψ u) (nxHK hVee S K (ψ u))).re)
      + fun u => (inner ℂ (nxBM S b (ψ u)) (nxHK hVee S K (nxBM S b (ψ u)))).re)
      = fun u => rgEM Vee K M (nxExt S (ψ u)) := by
    funext u; rw [nx_rgEM_eq]; rfl
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hpot : MemL2N (potAct (W t) Φ) := rg_potAct_memL2N hD (hW t) (hΦ.memHsN 2)
  have hbpot : MemL2N (rgMul b (potAct (W t) Φ)) := rg_memL2N_rgMul_b M hpot
  -- first term
  have e1 : inner ℂ (nxHK hVee S K x) (nxLin Vee S (W t) x)
      = innerN (nxProj S (hamK Vee K Φ))
          (-I • (hamK Vee K Φ - (K : ℂ) • Φ + potAct (W t) Φ)) := by
    change inner ℂ (nxRes S (hamK Vee K Φ)) (nxRes S (-I • hamAct Vee (W t) Φ)) = _
    rw [nx_inner_res, nxExt_res, rg_hamAct_eq _ _ K]
  -- second term
  have e2 : inner ℂ (nxHK hVee S K (nxBM S b x)) (nxBM S b (nxLin Vee S (W t) x))
      = innerN (nxProj S (hamK Vee K (rgMul b Φ)))
          (-I • (hamK Vee K (rgMul b Φ) - (K : ℂ) • rgMul b Φ
            + rgMul b (potAct (W t) Φ))) := by
    rw [nx_BM_lin]
    change inner ℂ (nxRes S (hamK Vee K (nxExt S (nxBM S b x)))) _ = _
    rw [nx_ext_BM, nx_inner_res, nxExt_res, rg_hamAct_eq _ _ K, rg_hamK_rgMul]
    congr 2
    funext p
    simp only [rgMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2, nx_cutoff_identity hVee K hΦ hpot, nx_cutoff_identity hVee K hbΦ hbpot, rgD, nxErr]
  ring

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
