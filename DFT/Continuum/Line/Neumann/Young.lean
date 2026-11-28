/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.Neumann.EL
import DFT.Continuum.Line.Neumann.Half

/-!
# The fermionic chamber state with Neumann walls

The chamber construction of `Line/YoungGS` for fermions (`a = N`, the whole symmetric group) with
Neumann walls. For a fermionic Neumann state `Ψ` let `u = 1_R |Ψ|`, `Φ = Σ_σ sgn σ · u ∘ σ`
(`PhiY`) and `B = Σ_σ u ∘ σ` (`PhiBY`, `= |Ψ|` a.e.). The pointwise definitions are those of
`Line/YoungGS`; the derivatives are now Neumann weak derivatives (`DuYN`, `DPhiYN`, `DPhiBYN`,
`DphiYN`: the instances of `DuYT`, ... for `TestFam.face`), and the statements about the
pointwise bounds and the test functions are instances of the generic ones of `Line/YoungGS`.

* `isWDN_sumY`;
* `PhiY_memN`, `abs_DPhiYN_le`, `kinN_PhiY_le`, **`isGSNH_PhiY`**: `Φ` is again a ground state;
* `phiY_memN`, `dWN_phiY_ae`: test functions of fermionic symmetry from symmetric `φ` vanishing
  linearly on the diagonals;
* **`eq_PhiBY_H`**: `B` satisfies the weak equation against such `φ`, with potential term `v(e)`
  for an `e ∈ H1E` having the integrals of `B φ`.
-/

namespace DFT.Continuum.Line

open MeasureTheory Set Box SturmLiouville Real Filter Topology

variable {n : ℕ}

/-- Weak derivatives of Young sums, Neumann walls. -/
lemma isWDN_sumY {a : ℕ} (c : Equiv.Perm (Fin (n + 1)) → ℝ)
    {F G : Equiv.Perm (Fin (n + 1)) → Cfg n → ℝ} {k : Fin (n + 1)}
    (hF : ∀ σ, YG a σ → MemLp (F σ) 2 (μN n))
    (hG : ∀ σ, YG a σ → IsWDN (σ⁻¹ k) (F σ) (G σ)) :
    MemLp (sumY a c F) 2 (μN n) ∧ IsWDN k (sumY a c F) (sumY a c G) :=
  isWDT_sumY (𝒯 := TestFam.face n) c hF hG

/-! ### Neumann derivatives of the chamber states -/

/-- The Neumann weak derivatives of `u = 1_R |Ψ|`. -/
noncomputable def DuYN (Ψ : Cfg n → ℝ) (l : Fin (n + 1)) (x : Cfg n) : ℝ :=
  DuYT (TestFam.face n) (n + 1) Ψ l x

noncomputable def DPhiYN (Ψ : Cfg n → ℝ) (k : Fin (n + 1)) : Cfg n → ℝ :=
  DPhiYT (TestFam.face n) (n + 1) Ψ k

noncomputable def DPhiBYN (Ψ : Cfg n → ℝ) (k : Fin (n + 1)) : Cfg n → ℝ :=
  DPhiBYT (TestFam.face n) (n + 1) Ψ k

private lemma mem_ymix {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomN .fer n) : Ψ ∈ DomNS (ymix (n + 1)) :=
  ⟨hΨ.1, hΨ.2.1, fun σ _ => hΨ.2.2 σ trivial⟩

private lemma of_mem_ymix {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomNS (ymix (n + 1))) : Ψ ∈ DomN .fer n :=
  ⟨hΨ.1, hΨ.2.1, fun σ _ => hΨ.2.2 σ (YG_all σ)⟩

section state

variable {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomN .fer n)
include hΨ

lemma h1NW_RY : H1NW ((RY (n + 1) n).indicator Ψ) :=
  ⟨hΨ.1.indicator measurableSet_RY.nullMeasurableSet, fun k => ⟨_, isWDN_RY hΨ k⟩⟩

lemma memLp_uYN : MemLp (uY (n + 1) Ψ) 2 (μN n) := (h1NW_RY hΨ).1.abs

lemma isWDN_uY (l : Fin (n + 1)) : IsWDN l (uY (n + 1) Ψ) (DuYN Ψ l) :=
  TestFam.hasChain_face.abs (h1NW_RY hΨ) l

lemma sum_PhiYN (k : Fin (n + 1)) :
    MemLp (PhiY (n + 1) Ψ) 2 (μN n) ∧ IsWDN k (PhiY (n + 1) Ψ) (DPhiYN Ψ k) :=
  isWDN_sumY sgn (fun _ _ => memLp_uYN hΨ) (fun σ _ => isWDN_uY hΨ (σ⁻¹ k))

lemma sum_PhiBYN (k : Fin (n + 1)) :
    MemLp (PhiBY (n + 1) Ψ) 2 (μN n) ∧ IsWDN k (PhiBY (n + 1) Ψ) (DPhiBYN Ψ k) :=
  ⟨(h1T_PhiBY (mem_ymix hΨ) (isWDN_RY hΨ) TestFam.hasChain_face).1,
    isWDT_PhiBY (mem_ymix hΨ) (isWDN_RY hΨ) TestFam.hasChain_face k⟩

/-- **`Φ` is a fermionic Neumann state.** -/
theorem PhiY_memN : PhiY (n + 1) Ψ ∈ DomN .fer n :=
  of_mem_ymix (PhiY_memT (mem_ymix hΨ) (isWDN_RY hΨ) TestFam.hasChain_face)

/-- **`B` is a bosonic Neumann state.** -/
theorem PhiBY_memN : PhiBY (n + 1) Ψ ∈ DomN .bos n :=
  ⟨(sum_PhiBYN hΨ 0).1, fun k => ⟨_, (sum_PhiBYN hΨ k).2⟩,
    fun σ _ => ae_of_all _ fun x => by
      change _ = 1 * _
      rw [one_mul]; exact sumY_one_pm _ (YG_all σ) x⟩

/-- **`B = |Ψ|` a.e.** -/
theorem PhiBY_ae_eq_absN : ∀ᵐ x ∂μN n, PhiBY (n + 1) Ψ x = |Ψ x| :=
  PhiBY_ae_eq_abs (mem_ymix hΨ)

/-- **`|∂ₖΦ| ≤ |∂ₖΨ|` a.e.** -/
theorem abs_DPhiYN_le (k : Fin (n + 1)) : ∀ᵐ x ∂μN n, |DPhiYN Ψ k x| ≤ |dWN k Ψ x| :=
  abs_DPhiYT_le (mem_ymix hΨ) (isWDN_RY hΨ) k

/-- **`T(Φ) ≤ T(Ψ)`.** -/
theorem kinN_PhiY_le : kinN (PhiY (n + 1) Ψ) ≤ kinN Ψ :=
  kinT_PhiY_le (mem_ymix hΨ) (isWDN_RY hΨ) TestFam.hasChain_face

end state

/-- **The chamber state of a fermionic Neumann ground state is a ground state.** -/
theorem isGSNH_PhiY {w : Cfg n → ℝ} {v : PotH} {Ψ : Cfg n → ℝ} (hΨ : IsGSNH .fer w v Ψ) :
    IsGSNH .fer w v (PhiY (n + 1) Ψ) := by
  have hD := PhiY_memN hΨ.1
  have hsq : ∀ᵐ x ∂μN n, PhiY (n + 1) Ψ x * PhiY (n + 1) Ψ x = Ψ x * Ψ x := by
    filter_upwards [abs_PhiY (mem_ymix hΨ.1)] with x hx
    rw [← abs_mul_abs_self, hx, abs_mul_abs_self]
  have hn : ∫ x, PhiY (n + 1) Ψ x ^ 2 ∂μN n = 1 := by
    rw [← hΨ.2.1]; exact integral_congr_ae (by filter_upwards [hsq] with x hx; rw [sq, sq, hx])
  have hρ : rhoE .fer (PhiY (n + 1) Ψ) = rhoE .fer Ψ := eq_of_int fun u => by
    rw [int_rhoE hD, int_rhoE hΨ.1]
    exact integral_congr_ae (by filter_upwards [hsq] with x hx; rw [hx])
  have hQ : QNH .fer w v (PhiY (n + 1) Ψ) ≤ QNH .fer w v Ψ := by
    simp only [QNH, hρ]
    have e : ∫ x, w x * (PhiY (n + 1) Ψ x * PhiY (n + 1) Ψ x) ∂μN n =
        ∫ x, w x * (Ψ x * Ψ x) ∂μN n :=
      integral_congr_ae (by filter_upwards [hsq] with x hx; rw [hx])
    rw [e]; linarith [kinN_PhiY_le hΨ.1]
  exact ⟨hD, hn, fun Φ hΦ hΦn => hQ.trans (hΨ.2.2 Φ hΦ hΦn)⟩

/-! ### Test functions of fermionic symmetry -/

noncomputable def DphiYN (φ : Cfg n → ℝ) (k : Fin (n + 1)) : Cfg n → ℝ :=
  DphiYT (TestFam.face n) (n + 1) φ k

section test

variable {φ : Cfg n → ℝ} (hφ : H1NW φ) (hφs : ∀ σ x, φ (pm σ x) = φ x)
  (hL : ∀ p ∈ pY (n + 1) n, ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |φ x| ≤ L * |x p.2 - x p.1|)

include hφ hL in
/-- **`phiY φ` is a fermionic Neumann state.** -/
theorem phiY_memN : phiY (n + 1) φ ∈ DomN .fer n := of_mem_ymix (phiY_memT hφ hL)

include hφ hφs hL in
lemma dWN_phiY_ae (k : Fin (n + 1)) :
    ∀ᵐ x ∂μN n, dWN k (phiY (n + 1) φ) x = sgnY (n + 1) x * dWN k φ x :=
  dWT_phiY_ae hφ (fun σ _ => hφs σ) hL k

end test

lemma PhiY_sgnYN {Ψ : Cfg n → ℝ} {x : Cfg n} (hx : x ∈ Cube n) (hinj : Function.Injective x)
    (k : Fin (n + 1)) :
    PhiY (n + 1) Ψ x = sgnY (n + 1) x * PhiBY (n + 1) Ψ x ∧
      DPhiYN Ψ k x = sgnY (n + 1) x * DPhiBYN Ψ k x := by
  obtain ⟨σ, hσ, hσR⟩ := exists_YG_sort (a := n + 1) hx hinj
  obtain ⟨h1, -, h3, -, h5⟩ := sorted_Y (Ψ := Ψ) hx hinj hσ hσR k
  have hd : ∀ (ρ : Equiv.Perm (Fin (n + 1))) y, y ∉ RY (n + 1) n → DuYN Ψ (ρ⁻¹ k) y = 0 :=
    fun _ _ hy => by simp [DuYN, DuYT, indicator_of_notMem hy, Real.sign]
  have h2 : DPhiYN Ψ k x = sgn σ * DuYN Ψ (σ⁻¹ k) (pm σ x) := sumY_sort hd hx hinj hσ hσR
  have h4 : DPhiBYN Ψ k x = DuYN Ψ (σ⁻¹ k) (pm σ x) :=
    (sumY_sort hd hx hinj hσ hσR).trans (one_mul _)
  rw [h1, h2, h3, h4, h5]
  exact ⟨rfl, rfl⟩

/-- **The companion satisfies the weak equation** against symmetric test functions vanishing
linearly on the diagonals, with the energy of the chamber ground state and a potential term
`v(e)`, `e ∈ H1E` having the integrals of `B φ`. -/
theorem eq_PhiBY_H {w : Cfg n → ℝ} (hw : Continuous w) {v : PotH} {Ψ : Cfg n → ℝ}
    (hΨ : IsGSNH .fer w v Ψ) {φ : Cfg n → ℝ} (hφ : H1NW φ) (hφs : ∀ σ x, φ (pm σ x) = φ x)
    (hL : ∀ p ∈ pY (n + 1) n, ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |φ x| ≤ L * |x p.2 - x p.1|) :
    ∃ e : H1E, (∀ u' : C01, ∫ t, iccExt u' t * iccExt (evE e) t ∂vol01 =
        ∫ x, (∑ k, iccExt u' (x k)) * (PhiBY (n + 1) Ψ x * φ x) ∂μN n) ∧
      kinN2 (PhiBY (n + 1) Ψ) φ + ∫ x, w x * (PhiBY (n + 1) Ψ x * φ x) ∂μN n + v e =
        QNH .fer w v (PhiY (n + 1) Ψ) * ∫ x, PhiBY (n + 1) Ψ x * φ x ∂μN n := by
  have hG := isGSNH_PhiY hΨ
  have hφD : phiY (n + 1) φ ∈ DomN .fer n := phiY_memN hφ hL
  have hel := euler_lagrangeNH hw hG hφD
  have hp : ∀ᵐ x ∂μN n, PhiY (n + 1) Ψ x * phiY (n + 1) φ x = PhiBY (n + 1) Ψ x * φ x := by
    filter_upwards [ae_cube, ae_injective] with x hx hinj
    rw [(PhiY_sgnYN (Ψ := Ψ) hx hinj 0).1, phiY_sgnY (fun σ _ x => hφs σ x) hx hinj]
    linear_combination (PhiBY (n + 1) Ψ x * φ x) * sgnY_mul_self hx hinj
  have hd : ∀ k, ∀ᵐ x ∂μN n, dWN k (PhiY (n + 1) Ψ) x * dWN k (phiY (n + 1) φ) x =
      dWN k (PhiBY (n + 1) Ψ) x * dWN k φ x := fun k => by
    filter_upwards [ae_cube, ae_injective, dWN_ae_eq (sum_PhiYN hΨ.1 k).2,
      dWN_ae_eq (sum_PhiBYN hΨ.1 k).2, dWN_phiY_ae hφ hφs hL k] with x hx hinj h1 h2 h3
    rw [h1, h2, h3, (PhiY_sgnYN (Ψ := Ψ) hx hinj k).2]
    linear_combination (DPhiBYN Ψ k x * dWN k φ x) * sgnY_mul_self hx hinj
  have e1 : ∫ x, PhiY (n + 1) Ψ x * phiY (n + 1) φ x ∂μN n =
      ∫ x, PhiBY (n + 1) Ψ x * φ x ∂μN n := integral_congr_ae hp
  have e2 : ∫ x, w x * (PhiY (n + 1) Ψ x * phiY (n + 1) φ x) ∂μN n =
      ∫ x, w x * (PhiBY (n + 1) Ψ x * φ x) ∂μN n :=
    integral_congr_ae (by filter_upwards [hp] with x hx; rw [hx])
  have e3 : kinN2 (PhiY (n + 1) Ψ) (phiY (n + 1) φ) = kinN2 (PhiBY (n + 1) Ψ) φ :=
    Finset.sum_congr rfl fun k _ => integral_congr_ae (hd k)
  refine ⟨rhoE2 .fer (PhiY (n + 1) Ψ) (phiY (n + 1) φ), fun u' => ?_, ?_⟩
  · rw [int_rhoE2 hG.1 hφD, pfN]
    exact integral_congr_ae (by filter_upwards [hp] with x hx; rw [hx])
  · rw [e1, e2, e3] at hel; exact hel

end DFT.Continuum.Line
