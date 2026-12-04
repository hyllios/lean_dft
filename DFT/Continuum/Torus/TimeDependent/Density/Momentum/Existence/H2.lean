/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.EnergyBound
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Mul
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# The `H²` energy along the truncated equations (for Lemma 3.7, (3.10))

For the truncated equation `x' = -i P H_W x` on `ℂ^S` we consider `G = ‖P(H₀ + K)Φ‖²`
(`Φ = ext x`), the `H²` energy of the paper's proof of (3.10) with `H₀` compressed by the cutoff.
With `Y = P(H₀ + K)Φ` and `pot = ∑ⱼ W(x_j)Φ`,
`G' = 2 Im ⟨Y, (H₀+K)(P pot) - ∑ⱼ W(x_j) Y⟩` (`nx_G_deriv`, stated as `2 Im nxGR`), and, for
(anti)symmetric `Φ`,
`⟨Y, (H₀+K)(P pot) - ∑ⱼ W(x_j) Y⟩ = N ⟨Y, [-Δ, W(x₁)]Φ⟩ + N ⟨Y, W(x₁)(1-P)V_eeΦ⟩
  - ⟨Y, V_ee (1-P) pot⟩` (`nx_G_split`), since `V_ee` commutes with `W(x_j)` (`nx_vee_pot_comm`).
Hence `|G'| ≤ 2C ‖W‖_{H²} √G (‖Φ‖_{H²} + ‖Φ‖_{H¹})` (`nx_GR_bound` bounds `|Im nxGR|`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-! ## `V_ee` commutes with `W(x_j)` on finitely supported functions -/

/-- The translation form of `W(x_l)`. -/
noncomputable def nxT (l : Fin N) (W : Fn D) (Φ : Wf N D) : Wf N D := fun p =>
  ∑' r, W r * Φ (p - Pi.single l r)

/-- The translation form of `V(x_j - x_k)`. -/
noncomputable def nxP (j k : Fin N) (V : Fn D) (Φ : Wf N D) : Wf N D := fun p =>
  ∑' q, V q * Φ (p - (Pi.single j q - Pi.single k q))

omit [NeZero N] in
theorem nx_T_add {l : Fin N} {W : Fn D} (hW : Summable fun q => ‖W q‖ ^ 2) {ι : Type*}
    (s : Finset ι) {X : ι → Wf N D} (hX : ∀ i ∈ s, MemL2N (X i)) :
    nxT l W (∑ i ∈ s, X i) = ∑ i ∈ s, nxT l W (X i) := by
  funext p
  simp only [nxT, Finset.sum_apply, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i hi => fb_summable_slice hW (hX i hi) (nx_T_inj l p)

omit [NeZero N] in
theorem nx_P_add {j k : Fin N} (hjk : j ≠ k) {V : Fn D} (hV : Summable fun q => ‖V q‖ ^ 2)
    {ι : Type*} (s : Finset ι) {X : ι → Wf N D} (hX : ∀ i ∈ s, MemL2N (X i)) :
    nxP j k V (∑ i ∈ s, X i) = ∑ i ∈ s, nxP j k V (X i) := by
  funext p
  simp only [nxP, Finset.sum_apply, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun i hi => fb_summable_slice hV (hX i hi) (nx_P_inj hjk p)

omit [NeZero N] in
/-- `V(x_j - x_k)` and `W(x_l)` commute on finitely supported functions. -/
theorem nx_P_T_comm {j k : Fin N} (hjk : j ≠ k) (l : Fin N) (V W : Fn D)
    {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) :
    nxP j k V (nxT l W Φ) = nxT l W (nxP j k V Φ) := by
  funext p
  have hfin : Summable fun x : Mom D × Mom D => V x.1 * (W x.2
      * Φ (p - (Pi.single j x.1 - Pi.single k x.1) - Pi.single l x.2)) := by
    refine summable_of_ne_finset_zero
      (s := S.preimage _ (nx_shift_injective hjk l p).injOn) fun x hx => ?_
    rw [Finset.mem_preimage] at hx
    rw [hΦ _ hx, mul_zero, mul_zero]
  have h' : Summable (Function.uncurry fun (q r : Mom D) => V q * (W r
      * Φ (p - (Pi.single j q - Pi.single k q) - Pi.single l r))) := hfin
  unfold nxP nxT
  have e1 : ∀ q, V q * ∑' r, W r * Φ (p - (Pi.single j q - Pi.single k q) - Pi.single l r)
      = ∑' r, V q * (W r * Φ (p - (Pi.single j q - Pi.single k q) - Pi.single l r)) :=
    fun q => (tsum_mul_left (a := V q)).symm
  rw [tsum_congr e1, ← h'.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [show p - (Pi.single j q - Pi.single k q) - Pi.single l r
    = p - Pi.single l r - (Pi.single j q - Pi.single k q) from sub_right_comm _ _ _]
  exact mul_left_comm _ _ _

/-- **`V_ee` commutes with the external potential** on finitely supported functions. -/
theorem nx_vee_pot_comm (hD : D ≤ 3) {Vee W : Fn D} (hVee : VeeAssumption Vee) (hW : MemHs 2 W)
    {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) :
    veeAct Vee (potAct W Φ) = potAct W (veeAct Vee Φ) := by
  have hV := hVee.summable_sq
  have hW2 : Summable fun q => ‖W q‖ ^ 2 := hW.memL2
  obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
  obtain ⟨CL, -, hL⟩ := nx_mulJ_L2 (N := N) hD
  have hTL : ∀ l, MemL2N (nxT l W Φ) := fun l => by
    have h := (hL l W Φ hW hΦ.memL2N).1
    refine h.congr fun p => ?_
    simp only [neMj, nxT, update_sub_eq]
  have hPL : ∀ j k : Fin N, j < k → MemL2N (nxP j k Vee Φ) := fun j k hjk => by
    have h := (ne_pair_bound hVee.real hVee.even hV hCf0 hCf hjk (hΦ.memHsN 1)).1
    refine h.congr fun p => ?_
    simp only [nePair, nxP, update_update_eq p (ne_of_lt hjk)]
  have hT0 : ∀ l, nxT l W (0 : Wf N D) = 0 := fun l => by funext p; simp [nxT]
  have hpot : ∀ X : Wf N D, potAct W X = ∑ l, nxT l W X := by
    intro X; rw [potAct_eq_sum]; rfl
  have hvee : ∀ X : Wf N D, veeAct Vee X = ∑ j, ∑ k, if j < k then nxP j k Vee X else 0 := by
    intro X; rw [veeAct_eq_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> rfl
  rw [hvee (potAct W Φ), hvee Φ, hpot Φ, hpot (∑ j, ∑ k, if j < k then nxP j k Vee Φ else 0)]
  have lhs : ∀ j k, (if j < k then nxP j k Vee (∑ l, nxT l W Φ) else 0)
      = ∑ l, if j < k then nxT l W (nxP j k Vee Φ) else 0 := by
    intro j k
    split_ifs with hjk
    · rw [nx_P_add (ne_of_lt hjk) hV _ fun l _ => hTL l]
      exact Finset.sum_congr rfl fun l _ => nx_P_T_comm (ne_of_lt hjk) l Vee W hΦ
    · simp
  have rhs : ∀ l, nxT l W (∑ j, ∑ k, if j < k then nxP j k Vee Φ else 0)
      = ∑ j, ∑ k, if j < k then nxT l W (nxP j k Vee Φ) else 0 := by
    intro l
    have hmem : ∀ j k, MemL2N (if j < k then nxP j k Vee Φ else 0) := fun j k => by
      split_ifs with h
      · exact hPL j k h
      · exact (show MemL2N (0 : Wf N D) by simp [MemL2N])
    rw [nx_T_add hW2 _ fun j _ => (ne_memL2N_sum _ fun k _ => hmem j k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nx_T_add hW2 _ fun k _ => hmem j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rfl
    · exact hT0 l
  simp only [lhs, rhs]
  calc (∑ j, ∑ k, ∑ l, if j < k then nxT l W (nxP j k Vee Φ) else 0)
      = ∑ j, ∑ l, ∑ k, if j < k then nxT l W (nxP j k Vee Φ) else 0 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ k, if j < k then nxT l W (nxP j k Vee Φ) else 0 := Finset.sum_comm

/-! ## Inner products with finitely supported vectors -/

section Finite

variable {S : Finset (Fin N → Mom D)} {Y : Wf N D}

omit [NeZero N] in
theorem nx_innerF_add (hY : NxSupp S Y) (a b : Wf N D) :
    innerN Y (a + b) = innerN Y a + innerN Y b := by
  rw [hY.innerN_eq, hY.innerN_eq, hY.innerN_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_add]

omit [NeZero N] in
theorem nx_innerF_sub (hY : NxSupp S Y) (a b : Wf N D) :
    innerN Y (a - b) = innerN Y a - innerN Y b := by
  rw [hY.innerN_eq, hY.innerN_eq, hY.innerN_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_sub]

omit [NeZero N] in
theorem nx_innerF_smul (hY : NxSupp S Y) (c : ℂ) (a : Wf N D) :
    innerN Y (c • a) = c * innerN Y a := by
  rw [hY.innerN_eq, hY.innerN_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [NeZero N] in
theorem nx_innerF_proj (hY : NxSupp S Y) (a : Wf N D) : innerN Y (nxProj S a) = innerN Y a := by
  rw [hY.innerN_eq, hY.innerN_eq]
  exact Finset.sum_congr rfl fun p hp => by simp [nxProj, hp]

omit [NeZero N] in
theorem nx_innerF_kin (hY : NxSupp S Y) (a : Wf N D) :
    innerN Y (kinAct a) = innerN (kinAct Y) a := by
  have hkY : NxSupp S (kinAct Y) := fun p hp => by simp [kinAct, hY p hp]
  rw [hY.innerN_eq, hkY.innerN_eq]
  exact Finset.sum_congr rfl fun p _ => by
    simp only [kinAct, map_mul, Complex.conj_ofReal]; ring

end Finite

omit [NeZero N] in
theorem nx_potAct_smul (W : Fn D) (c : ℂ) (Φ : Wf N D) : potAct W (c • Φ) = c • potAct W Φ := by
  funext p
  simp only [potAct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← tsum_mul_left]; exact tsum_congr fun q => by ring

omit [NeZero N] in
theorem nx_potAct_add {W : Fn D} (hW : Summable fun q => ‖W q‖ ^ 2) {a b : Wf N D}
    (ha : MemL2N a) (hb : MemL2N b) : potAct W (a + b) = potAct W a + potAct W b := by
  have h := potAct_sub hW (ha.add hb) hb
  rw [add_sub_cancel_right] at h
  rw [h]; abel

/-! ## The `H²` energy -/

variable {Vee : Fn D} {fermionic : Bool}

/-- **The splitting of `G'`**: with `Y = P(H₀+K)Φ` and `pot = ∑ⱼ W(x_j)Φ`, for (anti)symmetric
`Φ` supported in a permutation invariant `S`,
`⟨Y, (H₀+K)(P pot)⟩ - ⟨Y, ∑ⱼ W(x_j) Y⟩ = N ⟨Y, [-Δ, W(x₁)]Φ⟩ + N ⟨Y, W(x₁)(1-P)V_eeΦ⟩
  - ⟨Y, V_ee (1-P) pot⟩`. -/
theorem nx_G_split (hD : D ≤ 3) (hVee : VeeAssumption Vee) (K : ℝ) {S : Finset (Fin N → Mom D)}
    (hS : NxPermInv S) {Φ : Wf N D} (hΦ : NxSupp S Φ) (hsym : IsSymm fermionic Φ) {W : Fn D}
    (hW : MemHs 2 W) :
    innerN (nxProj S (hamK Vee K Φ)) (hamK Vee K (nxProj S (potAct W Φ)))
      - innerN (nxProj S (hamK Vee K Φ)) (potAct W (nxProj S (hamK Vee K Φ)))
      = N * innerN (nxProj S (hamK Vee K Φ)) (nxKinComm W Φ)
        + N * innerN (nxProj S (hamK Vee K Φ))
          (mulOne W (veeAct Vee Φ - nxProj S (veeAct Vee Φ)))
        - innerN (nxProj S (hamK Vee K Φ))
          (veeAct Vee (potAct W Φ - nxProj S (potAct W Φ))) := by
  have hV := hVee.summable_sq
  have hW2 : Summable fun q => ‖W q‖ ^ 2 := hW.memL2
  obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
  set Y := nxProj S (hamK Vee K Φ) with hYd
  set pot := potAct W Φ with hpot
  have hY : NxSupp S Y := nx_supp_proj S _
  have hpotL : MemL2N pot := rg_potAct_memL2N hD hW (hΦ.memHsN 2)
  have hveeL : MemL2N (veeAct Vee Φ) := (hv Φ (hΦ.memHsN 1)).1
  have hkΦ : NxSupp S (kinAct Φ) := fun p hp => by simp [kinAct, hΦ p hp]
  have hPpot : NxSupp S (nxProj S pot) := nx_supp_proj S pot
  have hPvee : NxSupp S (nxProj S (veeAct Vee Φ)) := nx_supp_proj S _
  -- symmetry
  have hYs : IsSymm fermionic Y := nx_isSymm_proj hS (rg_isSymm_hamK hVee K hsym)
  have hkYs : IsSymm fermionic (kinAct Y) := by
    intro σ p; simp only [kinAct, kSqN_comp_perm, hYs σ p]; ring
  have hkΦs : IsSymm fermionic (kinAct Φ) := by
    intro σ p; simp only [kinAct, kSqN_comp_perm, hsym σ p]; ring
  have hZs : IsSymm fermionic (veeAct Vee Φ - nxProj S (veeAct Vee Φ)) :=
    nx_isSymm_sub (nx_isSymm_veeAct hVee hsym) (nx_isSymm_proj hS (nx_isSymm_veeAct hVee hsym))
  have red : ∀ X Z : Wf N D, IsSymm fermionic X → IsSymm fermionic Z → NxSupp S X →
      innerN X (potAct W Z) = N * innerN X (mulOne W Z) := by
    intro X Z hX hZ hXS
    have := rg_inner_potAct_symm hX hZ (fun _ => 1) W
      (by rw [rgMul_one]; exact hXS.summable_inner _)
    rwa [rgMul_one, rgMul_one] at this
  -- the decompositions
  have e1 : hamK Vee K (nxProj S pot)
      = kinAct (nxProj S pot) + (veeAct Vee pot - veeAct Vee (pot - nxProj S pot))
        + (K : ℂ) • nxProj S pot := by
    rw [rg_hamK_eq, ← veeAct_sub hV hpotL (hpotL.sub hPpot.memL2N), sub_sub_cancel]
  have e2 : veeAct Vee pot = potAct W (veeAct Vee Φ) := nx_vee_pot_comm hD hVee hW hΦ
  have e3 : Y = kinAct Φ + (K : ℂ) • Φ + nxProj S (veeAct Vee Φ) := by
    funext p
    by_cases hp : p ∈ S
    · simp [hYd, nxProj, hp, rg_hamK_eq]; ring
    · simp [hYd, nxProj, hp, kinAct, hΦ p hp]
  have e4 : potAct W Y = potAct W (kinAct Φ) + (K : ℂ) • pot
      + potAct W (nxProj S (veeAct Vee Φ)) := by
    rw [e3, nx_potAct_add hW2 (hkΦ.memL2N.add ((hΦ.smul _).memL2N)) hPvee.memL2N,
      nx_potAct_add hW2 hkΦ.memL2N (hΦ.smul _).memL2N, nx_potAct_smul]
  have e5 : potAct W (veeAct Vee Φ) - potAct W (nxProj S (veeAct Vee Φ))
      = potAct W (veeAct Vee Φ - nxProj S (veeAct Vee Φ)) :=
    (potAct_sub hW2 hveeL hPvee.memL2N).symm
  rw [e1, e4, nx_innerF_add hY, nx_innerF_add hY, nx_innerF_sub hY, nx_innerF_smul hY,
    nx_innerF_proj hY, nx_innerF_add hY, nx_innerF_add hY, nx_innerF_smul hY, e2,
    nx_innerF_kin hY]
  have e6 : innerN Y (potAct W (veeAct Vee Φ)) - innerN Y (potAct W (nxProj S (veeAct Vee Φ)))
      = N * innerN Y (mulOne W (veeAct Vee Φ - nxProj S (veeAct Vee Φ))) := by
    rw [← nx_innerF_sub hY, e5, red _ _ hYs hZs hY]
  have e7 : innerN (kinAct Y) pot - innerN Y (potAct W (kinAct Φ))
      = N * innerN Y (nxKinComm W Φ) := by
    have hkY : NxSupp S (kinAct Y) := fun p hp => by simp [kinAct, hY p hp]
    rw [hpot, red _ _ hkYs hsym hkY, red _ _ hYs hkΦs hY, ← nx_innerF_kin hY, ← mul_sub,
      ← nx_innerF_sub hY]
    rfl
  have e8 : innerN (kinAct Y) (nxProj S pot) = innerN (kinAct Y) pot :=
    nx_innerF_proj (fun p hp => by simp [kinAct, hY p hp]) pot
  linear_combination e6 + e7 + e8

/-- The right side of `nx_G_split`. -/
noncomputable def nxGR (Vee : Fn D) (S : Finset (Fin N → Mom D)) (K : ℝ) (W : Fn D)
    (Φ : Wf N D) : ℂ :=
  N * innerN (nxProj S (hamK Vee K Φ)) (nxKinComm W Φ)
    + N * innerN (nxProj S (hamK Vee K Φ)) (mulOne W (veeAct Vee Φ - nxProj S (veeAct Vee Φ)))
    - innerN (nxProj S (hamK Vee K Φ)) (veeAct Vee (potAct W Φ - nxProj S (potAct W Φ)))

/-- **The derivative of `G = ‖P(H₀+K)Φ‖²`** along a symmetric solution of the truncated
equation. -/
theorem nx_G_deriv (hD : D ≤ 3) (hVee : VeeAssumption Vee) (K : ℝ) {S : Finset (Fin N → Mom D)}
    (hS : NxPermInv S) {W : ℝ → Fn D} (hW : ∀ t, MemHs 2 (W t)) (hWr : ∀ t, IsReal (W t))
    {T : ℝ} {ψ : ℝ → NxE S}
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (nxLin Vee S (W t) (ψ t)) (Icc 0 T) t)
    (hsym : ∀ t ∈ Icc 0 T, IsSymm fermionic (nxExt S (ψ t))) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => ‖nxHK hVee S K (ψ u)‖ ^ 2)
      (2 * (nxGR Vee S K (W t) (nxExt S (ψ t))).im) (Icc 0 T) t := by
  intro t ht
  have h := nx_hasDeriv_quad LinearMap.id (nxHK hVee S K) (fun x y => rfl) (hψ t ht)
  simp only [LinearMap.id_apply] at h
  have hfun : (fun u => (inner ℂ (nxHK hVee S K (ψ u)) (nxHK hVee S K (ψ u))).re)
      = fun u => ‖nxHK hVee S K (ψ u)‖ ^ 2 := by
    funext u; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hfun] at h
  refine h.congr_deriv ?_
  congr 1
  set x := ψ t
  set Φ := nxExt S x
  have hΦ : NxSupp S Φ := nx_supp_ext x
  set Y := nxProj S (hamK Vee K Φ) with hYd
  have hY : NxSupp S Y := nx_supp_proj S _
  set pot := potAct (W t) Φ
  have hPpot : NxSupp S (nxProj S pot) := nx_supp_proj S pot
  -- `⟪HK x, HK x'⟫ = -i ⟨Y, (H₀+K)(P H_W Φ)⟩`
  have hext : nxExt S (nxLin Vee S (W t) x) = -I • (Y - (K : ℂ) • Φ + nxProj S pot) := by
    rw [nxLin, nxExt_res]
    funext p
    by_cases hp : p ∈ S
    · simp only [nxProj, hp, ite_true, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        hYd]
      rw [rg_hamAct_eq _ _ K]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rfl
    · simp [nxProj, hp, hΦ p hp, hY p hp]
  have hHK : nxHK hVee S K (nxLin Vee S (W t) x)
      = nxRes S (-I • (hamK Vee K Y - (K : ℂ) • hamK Vee K Φ + hamK Vee K (nxProj S pot))) := by
    change nxRes S (hamK Vee K (nxExt S _)) = _
    rw [hext, nx_hamK_smul, nx_hamK_add hVee K ((hY.sub (hΦ.smul _)).memHsN 2)
      (hPpot.memHsN 2), rg_hamK_sub hVee K (hY.memHsN 2) ((hΦ.smul _).memHsN 2), nx_hamK_smul]
  have hinner : inner ℂ (nxHK hVee S K x) (nxHK hVee S K (nxLin Vee S (W t) x))
      = -I * (innerN Y (hamK Vee K Y) - (K : ℂ) * innerN Y Y
        + innerN Y (hamK Vee K (nxProj S pot))) := by
    rw [hHK, nx_inner_res]
    change innerN (nxExt S (nxRes S (hamK Vee K Φ))) _ = _
    rw [nxExt_res, ← hYd, nx_innerF_smul hY, nx_innerF_add hY, nx_innerF_sub hY,
      nx_innerF_smul hY]
    congr 3
    rw [hYd, nx_innerF_proj hY]
  -- the real parts
  have r1 : (innerN Y (hamK Vee K Y)).im = 0 := rg_im_inner_hamK hVee K (hY.memHsN 2)
  have r2 : (innerN Y Y).im = 0 := by rw [ne_inner_self]; exact Complex.ofReal_im _
  have r3 : (innerN Y (potAct (W t) Y)).im = 0 := by
    have h0 := nx_re_inner_lin hD hVee (hWr t) (hW t) (nxRes S Y)
    rw [nxLin, nx_inner_res, nxExt_res_of_supp hY, nx_innerF_smul hY, rg_hamAct_eq _ _ K,
      nx_innerF_add hY, nx_innerF_sub hY, nx_innerF_smul hY] at h0
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, r1,
      r2] at h0
    linarith
  have hsplit := nx_G_split hD hVee K hS hΦ (hsym t ht) (hW t)
  rw [hinner]
  have : innerN Y (hamK Vee K (nxProj S pot)) = nxGR Vee S K (W t) Φ
      + innerN Y (potAct (W t) Y) := by
    rw [nxGR, ← hsplit]; ring
  rw [this]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, r1, r2,
    r3, Complex.add_re, Complex.sub_re]
  ring

/-! ## The bound for `G'` -/

omit [NeZero N] in
theorem nx_H1_sub_proj_le (S : Finset (Fin N → Mom D)) {X : Wf N D} (hX : MemHsN 1 X) :
    MemHsN 1 (X - nxProj S X) ∧ normHsSqN 1 (X - nxProj S X) ≤ normHsSqN 1 X := by
  have hle : ∀ p, (1 + kSqN p ^ 1) * ‖(X - nxProj S X) p‖ ^ 2 ≤ (1 + kSqN p ^ 1) * ‖X p‖ ^ 2 :=
    fun p => by
      refine mul_le_mul_of_nonneg_left ?_ (by have := kSqN_nonneg p; positivity)
      by_cases hp : p ∈ S <;> simp [nxProj, hp]
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (by
    have := kSqN_nonneg p; positivity) (sq_nonneg _)) hle hX
  exact ⟨hs, Summable.tsum_le_tsum hle hs hX⟩

/-- `‖∑ⱼ W(x_j)Φ‖²_{H¹} ≤ C ‖W‖²_{H²} ‖Φ‖²_{H¹}`. -/
theorem nx_potAct_H1 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (Φ : Wf N D), MemHs 2 W → MemHsN 1 Φ →
      MemHsN 1 (potAct W Φ) ∧ normHsSqN 1 (potAct W Φ) ≤ C * normHsSq 2 W * normHsSqN 1 Φ := by
  obtain ⟨C₁, hC₁, h₁⟩ := nx_mulJ_H1 (N := N) hD
  refine ⟨N * (N * C₁), by positivity, fun W Φ hW hΦ => ?_⟩
  have hle : ∀ p, (1 + kSqN p ^ 1) * ‖potAct W Φ p‖ ^ 2
      ≤ (N : ℝ) * ∑ j, (1 + kSqN p ^ 1) * ‖neMj j W Φ p‖ ^ 2 := fun p => by
    rw [ne_potAct_eq_sum, Finset.sum_apply, ← Finset.mul_sum]
    have := ke_norm_sum_sq_le (D := N) (fun j => neMj j W Φ p)
    have h0 : 0 ≤ 1 + kSqN p ^ 1 := by have := kSqN_nonneg p; positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have hsj : ∀ j, Summable fun p => (1 + kSqN p ^ 1) * ‖neMj j W Φ p‖ ^ 2 :=
    fun j => (h₁ j W Φ hW hΦ).1
  have hS : Summable fun p => (N : ℝ) * ∑ j, (1 + kSqN p ^ 1) * ‖neMj j W Φ p‖ ^ 2 :=
    (summable_sum fun j _ => hsj j).mul_left _
  have hm := Summable.of_nonneg_of_le (fun p => mul_nonneg (by
    have := kSqN_nonneg p; positivity) (sq_nonneg _)) hle hS
  refine ⟨hm, (Summable.tsum_le_tsum hle hm hS).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => hsj j]
  have : ∑ j : Fin N, normHsSqN 1 (neMj j W Φ)
      ≤ ∑ _j : Fin N, C₁ * normHsSq 2 W * normHsSqN 1 Φ :=
    Finset.sum_le_sum fun j _ => (h₁ j W Φ hW hΦ).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * ∑ j, ∑' p, (1 + kSqN p ^ 1) * ‖neMj j W Φ p‖ ^ 2
      ≤ N * (N * (C₁ * normHsSq 2 W * normHsSqN 1 Φ)) := mul_le_mul_of_nonneg_left this hN0
    _ = _ := by ring

/-- **The bound for `G'`**: `|Im R| ≤ C ‖W‖_{H²} ‖Y‖ (‖Φ‖_{H²} + ‖Φ‖_{H¹})` with
`Y = P(H₀+K)Φ`, uniformly in the cutoff. -/
theorem nx_GR_bound (hD : D ≤ 3) (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (W : Fn D) (Φ : Wf N D), NxSupp S Φ → MemHs 2 W →
      |(nxGR Vee S K W Φ).im| ≤ C * √(normHsSq 2 W)
        * √(normL2SqN (nxProj S (hamK Vee K Φ))) * (√(normHsSqN 2 Φ) + √(normHsSqN 1 Φ)) := by
  obtain ⟨Ck, hCk, hk⟩ := nx_kin_comm (N := N) hD
  obtain ⟨CL, hCL, hL⟩ := nx_mulJ_L2 (N := N) hD
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cp, hCp, hp⟩ := nx_potAct_H1 (N := N) hD
  refine ⟨N * √Ck + N * √CL * √Cv + √Cv * √Cp, by positivity, fun S W Φ hΦ hW => ?_⟩
  set Y := nxProj S (hamK Vee K Φ)
  have hY : NxSupp S Y := nx_supp_proj S _
  set nW := normHsSq 2 W
  have hnW : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)
  set h2 := normHsSqN 2 Φ
  set h1 := normHsSqN 1 Φ
  have h20 : 0 ≤ h2 := ne_normHsSqN_nonneg 2 Φ
  have h10 : 0 ≤ h1 := ne_normHsSqN_nonneg 1 Φ
  obtain ⟨hkm, hkb⟩ := hk W Φ hW (hΦ.memHsN 2)
  obtain ⟨hvm, hvb⟩ := hv Φ (hΦ.memHsN 1)
  obtain ⟨hZm, hZb⟩ := nx_normL2SqN_sub_proj_le S hvm
  obtain ⟨hmm, hmb⟩ := hL 0 W _ hW hZm
  obtain ⟨hpm, hpb⟩ := hp W Φ hW (hΦ.memHsN 1)
  obtain ⟨hXm, hXb⟩ := nx_H1_sub_proj_le S hpm
  obtain ⟨hvXm, hvXb⟩ := hv _ hXm
  set y := √(normL2SqN Y)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have i1 : ‖innerN Y (nxKinComm W Φ)‖ ≤ y * (√Ck * √nW * √h2) := by
    refine (ne_norm_inner_le hY.memL2N hkm).trans (mul_le_mul_of_nonneg_left ?_ hy)
    rw [← Real.sqrt_mul hCk, ← Real.sqrt_mul (mul_nonneg hCk hnW)]
    exact Real.sqrt_le_sqrt hkb
  have i2 : ‖innerN Y (mulOne W (veeAct Vee Φ - nxProj S (veeAct Vee Φ)))‖
      ≤ y * (√CL * √nW * (√Cv * √h1)) := by
    refine (ne_norm_inner_le hY.memL2N hmm).trans (mul_le_mul_of_nonneg_left ?_ hy)
    have hle : √(normL2SqN (mulOne W (veeAct Vee Φ - nxProj S (veeAct Vee Φ))))
        ≤ √(CL * nW * (Cv * h1)) :=
      Real.sqrt_le_sqrt (hmb.trans ((mul_le_mul_of_nonneg_left (hZb.trans hvb)
        (mul_nonneg hCL hnW))))
    refine hle.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (mul_nonneg hCL hnW), Real.sqrt_mul hCL, Real.sqrt_mul hCv]
  have i3 : ‖innerN Y (veeAct Vee (potAct W Φ - nxProj S (potAct W Φ)))‖
      ≤ y * (√Cv * (√Cp * √nW * √h1)) := by
    refine (ne_norm_inner_le hY.memL2N hvXm).trans (mul_le_mul_of_nonneg_left ?_ hy)
    rw [← Real.sqrt_mul hCp, ← Real.sqrt_mul (mul_nonneg hCp hnW), ← Real.sqrt_mul hCv]
    refine Real.sqrt_le_sqrt (hvXb.trans ?_)
    exact mul_le_mul_of_nonneg_left (hXb.trans hpb) hCv
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [nxGR]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have := mul_le_mul_of_nonneg_left i1 hN0
  have := mul_le_mul_of_nonneg_left i2 hN0
  have hs1 := Real.sqrt_nonneg h1
  have hs2 := Real.sqrt_nonneg h2
  have hsW := Real.sqrt_nonneg nW
  have : 0 ≤ y * √nW * (N * √CL * √Cv + √Cv * √Cp) * √h2 := by positivity
  have : 0 ≤ y * √nW * (N * √Ck) * √h1 := by positivity
  nlinarith [i3]

end DFT.Continuum.Torus.TimeDependent.Density
