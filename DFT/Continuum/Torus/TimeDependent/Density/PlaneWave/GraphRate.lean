/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Uniform
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication

/-!
# The graph and projection-error rates for a single cutoff orbital

Neither bound requires a spatial exchange condition on the orbital.

## Main results

* `plane_graph_deriv` differentiates the compressed Hamiltonian graph energy.
* `plane_projection_rates` is uniform in the plane-wave and momentum cutoffs.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set
open scoped InnerProductSpace

variable {N D : ℕ} [NeZero N]

/-- The potential contribution after the free compressed graph cancels. -/
noncomputable def planeGraphRate (v : Fn D) (K : ℝ) (S : Finset (Fin N → Mom D))
    (W : Fn D) (x : Wf N D) : ℝ :=
  2 * (innerN (nxProj S (hamK v K x)) (hamK v K (nxProj S (potAct W x)))).im

/-- Differentiation at the given time, without an orbital symmetry assumption. -/
theorem plane_graph_deriv {v : Fn D} (hv : VeeAssumption v) {K : ℝ}
    {S : Finset (Fin N → Mom D)} {U : Set ℝ} {t : ℝ} {W : Fn D} {ψ : ℝ → NxE S}
    (hψ : HasDerivWithinAt ψ (nxLin v S W (ψ t)) U t) :
    HasDerivWithinAt (fun u => ‖nxHK hv S K (ψ u)‖^2)
      (planeGraphRate v K S W (nxExt S (ψ t))) U t := by
  have h := nx_hasDeriv_quad LinearMap.id (nxHK hv S K) (fun x y => rfl) hψ
  simp only [LinearMap.id_apply] at h
  have hfun : (fun u => (inner ℂ (nxHK hv S K (ψ u)) (nxHK hv S K (ψ u))).re)
      = fun u => ‖nxHK hv S K (ψ u)‖ ^ 2 := by
    funext u; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hfun] at h
  refine h.congr_deriv ?_
  congr 1
  set x := ψ t
  set Φ := nxExt S x
  have hΦ : NxSupp S Φ := nx_supp_ext x
  set Y := nxProj S (hamK v K Φ) with hYd
  have hY : NxSupp S Y := nx_supp_proj S _
  set pot := potAct W Φ
  have hPpot : NxSupp S (nxProj S pot) := nx_supp_proj S pot
  -- `⟪HK x, HK x'⟫ = -i ⟨Y, (H₀+K)(P H_W Φ)⟩`
  have hext : nxExt S (nxLin v S W x) = -I • (Y - (K : ℂ) • Φ + nxProj S pot) := by
    rw [nxLin, nxExt_res]
    funext p
    by_cases hp : p ∈ S
    · simp only [nxProj, hp, ite_true, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        hYd]
      rw [rg_hamAct_eq _ _ K]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rfl
    · simp [nxProj, hp, hΦ p hp, hY p hp]
  have hHK : nxHK hv S K (nxLin v S W x)
      = nxRes S (-I • (hamK v K Y - (K : ℂ) • hamK v K Φ + hamK v K (nxProj S pot))) := by
    change nxRes S (hamK v K (nxExt S _)) = _
    rw [hext, nx_hamK_smul, nx_hamK_add hv K ((hY.sub (hΦ.smul _)).memHsN 2)
      (hPpot.memHsN 2), rg_hamK_sub hv K (hY.memHsN 2) ((hΦ.smul _).memHsN 2), nx_hamK_smul]
  have hinner : inner ℂ (nxHK hv S K x) (nxHK hv S K (nxLin v S W x))
      = -I * (innerN Y (hamK v K Y) - (K : ℂ) * innerN Y Y
        + innerN Y (hamK v K (nxProj S pot))) := by
    rw [hHK, nx_inner_res]
    change innerN (nxExt S (nxRes S (hamK v K Φ))) _ = _
    rw [nxExt_res, ← hYd, nx_innerF_smul hY, nx_innerF_add hY, nx_innerF_sub hY,
      nx_innerF_smul hY]
    congr 3
    rw [hYd, nx_innerF_proj hY]
  -- the real parts
  have r1 : (innerN Y (hamK v K Y)).im = 0 := rg_im_inner_hamK hv K (hY.memHsN 2)
  have r2 : (innerN Y Y).im = 0 := by rw [ne_inner_self]; exact Complex.ofReal_im _
  rw [hinner]
  simp only [mul_re, neg_re, I_re, neg_im, I_im, add_im, sub_im, mul_im, ofReal_re,
    ofReal_im, r1, r2, zero_mul, mul_zero, add_zero, sub_zero, zero_sub, neg_zero, zero_add,
    neg_one_mul, neg_neg]

omit [NeZero N] in
private theorem clipL2 (M : ℝ) {x : Wf N D} (hx : MemHsN 2 x) :
    normL2SqN (rgMul (rgB M) x) ≤ (N : ℝ)^2 * normHsSqN 2 x := by
  have h := (rg_P2_L2 hx).1
  refine le_trans (Summable.tsum_le_tsum (g := fun p => ‖rgMul rgP2 x p‖^2) (fun p => ?_)
    (rg_memL2N_rgMul_b M hx.memL2N) h) (rg_P2_L2 hx).2
  simp only [rgMul, rgP2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rgB_nonneg _ _) (rgB_le _ _) 2) (sq_nonneg _)

private theorem cross {a b A B w : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (_hw : 0 ≤ w)
    (ha : a ≤ A) (hb : b ≤ B * w) : √a * √b ≤ (√A*√B)*√w := by
  rw [mul_assoc, ← Real.sqrt_mul hB]
  exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- On any bounded set in H² and cutoff H¹₂, both the omitted high-mode
interaction pairing and the graph rate are at most a constant times ‖W‖_H². -/
theorem plane_projection_rates (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v) (K : ℝ) {B : ℝ}
    (hB : 0 ≤ B) : ∃ C ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (M : ℝ) (W : Fn D) (x : Wf N D),
    MemHs 2 W → MemHsN 2 x → normHsSqN 2 x ≤ B → rgEbar M x ≤ B →
    normL2SqN (nxProj S (hamK v K x)) ≤ B →
    |nxErr v S M W x| + |planeGraphRate v K S W x| ≤ C * √(normHsSq 2 W) := by
  obtain ⟨P,hP,hp⟩ := spectral_potAct_h2 (N := N) hD
  obtain ⟨V,hV,hv'⟩ := ne_veeAct_bound (N := N) hv
  obtain ⟨H,hH,hh⟩ := rg_hamK_bound (N := N) hv K
  let A := V*B
  let L := P*B
  have hA : 0 ≤ A := mul_nonneg hV hB
  have hL : 0 ≤ L := mul_nonneg hP hB
  refine ⟨2*(√A*√L + √A*√((N : ℝ)^2*L) + √B*√(H*L)), by positivity, ?_⟩
  intro S M W x hw hx hxB hE hG
  let w := normHsSq 2 W
  have hw0 : 0 ≤ w := nx_normHsSq_nonneg _ _
  let y := potAct W x
  have hy := hp W x hw hx
  have hyB : normHsSqN 2 y ≤ L*w := by
    refine hy.2.trans ((mul_le_mul_of_nonneg_left hxB (mul_nonneg hP hw0)).trans_eq ?_)
    dsimp [L,w]; ring
  let b := rgB (D := D) M
  have hb := rg_memHsN_rgMul_b 2 M hx
  have hbound (z : Wf N D) (hz : MemHsN 1 z) (h : normHsSqN 1 z ≤ B) :
      MemL2N (veeAct v z - nxProj S (veeAct v z)) ∧
      normL2SqN (veeAct v z - nxProj S (veeAct v z)) ≤ A := by
    have h' := hv' z hz
    have h'' := nx_normL2SqN_sub_proj_le S h'.1
    exact ⟨h''.1, h''.2.trans (h'.2.trans (mul_le_mul_of_nonneg_left h hV))⟩
  have h1 := hbound x (ne_memHsN_one hx).1 (le_trans
    (le_add_of_nonneg_right (ne_normHsSqN_nonneg 1 (rgMul b x))) hE)
  have h2 := hbound (rgMul b x) (ne_memHsN_one hb).1 (le_trans
    (le_add_of_nonneg_left (ne_normHsSqN_nonneg 1 x)) hE)
  have hinner {a z : Wf N D} {A' L' : ℝ} (ha : MemL2N a) (hz : MemL2N z)
      (hA' : 0 ≤ A') (hL' : 0 ≤ L') (ha' : normL2SqN a ≤ A')
      (hz' : normL2SqN z ≤ L'*w) :
      |(innerN a z).im| ≤ (√A'*√L')*√w :=
    (Complex.abs_im_le_norm _).trans ((ne_norm_inner_le ha hz).trans (cross hA' hL' hw0 ha' hz'))
  have h3 := hinner h1.1 hy.1.memL2N hA hL h1.2 ((ne_normL2SqN_le_H2 hy.1).trans hyB)
  have hclip := (clipL2 M hy.1).trans (mul_le_mul_of_nonneg_left hyB (sq_nonneg _))
  rw [← mul_assoc] at hclip
  have h4 := hinner h2.1 (rg_memL2N_rgMul_b M hy.1.memL2N) hA
    (mul_nonneg (sq_nonneg _) hL) h2.2 hclip
  have hpY := hh (nxProj S y) ((nx_supp_proj S y).memHsN 2)
  have hp' : normHsSqN 2 (nxProj S y) ≤ normHsSqN 2 y :=
    nx_weighted_proj_le S (fun p => by have := kSqN_nonneg p; positivity) hy.1
  have h5 := hinner (nx_supp_proj S (hamK v K x)).memL2N hpY.1 hB (mul_nonneg hH hL) hG
    ((hpY.2.trans (mul_le_mul_of_nonneg_left (hp'.trans hyB) hH)).trans_eq (mul_assoc _ _ _).symm)
  unfold nxErr planeGraphRate
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  simp only [abs_mul, abs_two]
  dsimp only [b,y,w] at h3 h4 h5
  linarith

end DFT.Continuum.Torus.TimeDependent.Density
