/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.HubbardParticleHole
import QM.ManyBody.Lattice.LiebAttractive
import QM.ManyBody.Lattice.LiebSpin

/-!
# Lieb's theorem for the half-filled Hubbard model

Let `G` be a connected bipartite graph on `M` sites with sublattices `A` and `Aᶜ`, let the real
symmetric hopping `t` be nonzero exactly on the edges of `G`, and let `U_x > 0` at every site. Then
the ground states of the particle–hole symmetric Hubbard Hamiltonian
`Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)` with `M` electrons form one spin
multiplet: they have total spin `S = ½ ||A| - |Aᶜ||` and the ground space has dimension `2S + 1`
(E. H. Lieb, PRL 62, 1201 (1989), theorem 2; site-dependent `U`, any `|Λ|`, see `SPEC.md` D1, D2).

The proof follows the comparison argument of Lieb's footnote 6, made in every `S^z` sector, and
avoids his `U → ∞` limit.

1. *Uniqueness in each sector.* The partial particle–hole map `phDn A` sends the sector
   `N↑ = a, N↓ = M - a` to `N↑ = N↓ = a` and the repulsive Hamiltonian to an attractive one, plus a
   constant. Lieb's attractive theorem gives a unique ground state `ψ_a` with positive definite
   coefficient matrix after the map (`repulsive_sector`).
2. *Reference states.* With `|A| ≤ |Aᶜ|`, pair `A` injectively with sites of `Aᶜ`. Lieb's reference
   states of `QM.ManyBody.Lattice.LiebSpin` have spin `S₀ = (|Aᶜ| - |A|)/2` and, after the map, are
   supported on the diagonal of the coefficient matrix with one sign. So their overlap with `ψ_a`
   is nonzero for `|A| ≤ a ≤ |Aᶜ|`, and `ψ_a` has spin `S₀` (`spinSq_sector`).
3. *Energies.* The spin ladders give equal energies for `|A| ≤ a ≤ |Aᶜ|` and strictly larger ones
   outside, and the ground space of the `M`-electron sector is the span of these `ψ_a`
   (`lieb_assemble`).

## Main results

* `QM.ManyBody.lieb_hubbard`: Lieb's theorem with site-dependent `U` in the particle–hole symmetric
  form.
* `QM.ManyBody.lieb_hubbard_const`: Lieb's own statement, constant `U` in the `U n↑ n↓` form.
* `QM.ManyBody.hubbardDimer_lieb`, `QM.ManyBody.hubbardPath3_lieb`: the dimer (a singlet) and the
  3-site path with site-dependent `U` (a doublet).
-/

namespace QM.ManyBody

open Matrix Finset
open scoped ComplexOrder

variable {M : ℕ}

/-! ### Spin algebra -/

lemma spinZ_mul_spinMinus :
    (spinZ : FockOp (M + M)) * spinMinus = spinMinus * spinZ - spinMinus := by
  have h1 := numUp_mul_spinMinus_add (M := M)
  have h2 := numDn_mul_spinMinus (M := M)
  rw [spinZ, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    eq_sub_of_add_eq h1, h2]
  have h : (2⁻¹ : ℂ) • (spinMinus * numUp - spinMinus - spinMinus * (numDn + 1) :
      FockOp (M + M)) = (2⁻¹ : ℂ) • (spinMinus * numUp - spinMinus * numDn) - spinMinus := by
    rw [mul_add, mul_one]
    have : (spinMinus * numUp - spinMinus - (spinMinus * numDn + spinMinus) : FockOp (M + M)) =
        (spinMinus * numUp - spinMinus * numDn) - (2 : ℂ) • spinMinus := by
      rw [two_smul]; abel
    rw [this, smul_sub, smul_smul]
    norm_num
  exact h

/-- `S⁻` commutes with `S²`. -/
lemma commute_spinMinus_spinSq : Commute (spinMinus : FockOp (M + M)) spinSq := by
  have h1 : (spinPlus : FockOp (M + M)) * spinMinus = spinMinus * spinPlus + (spinZ + spinZ) := by
    rw [← two_smul ℂ (spinZ : FockOp (M + M)), ← spinPlus_mul_spinMinus_sub]; abel
  have h2 := spinZ_mul_spinMinus (M := M)
  change spinMinus * spinSq = spinSq * spinMinus
  rw [spinSq_eq]
  symm
  calc (spinMinus * spinPlus + spinZ * spinZ + spinZ) * spinMinus
      = spinMinus * (spinPlus * spinMinus) + spinZ * (spinZ * spinMinus) + spinZ * spinMinus := by
        noncomm_ring
    _ = spinMinus * (spinMinus * spinPlus + (spinZ + spinZ)) +
          spinZ * (spinMinus * spinZ - spinMinus) + (spinMinus * spinZ - spinMinus) := by
        rw [h1, h2]
    _ = spinMinus * (spinMinus * spinPlus + (spinZ + spinZ)) + (spinZ * spinMinus) * spinZ -
          spinZ * spinMinus + (spinMinus * spinZ - spinMinus) := by noncomm_ring
    _ = spinMinus * (spinMinus * spinPlus + (spinZ + spinZ)) +
          (spinMinus * spinZ - spinMinus) * spinZ - (spinMinus * spinZ - spinMinus) +
          (spinMinus * spinZ - spinMinus) := by rw [h2]
    _ = spinMinus * (spinMinus * spinPlus + spinZ * spinZ + spinZ) := by noncomm_ring

/-- `S^z = (a - b)/2` on the sector `(a, b)`. -/
lemma spinZ_of_mem_upDnSector {a b : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M a b) :
    toFockCLM spinZ Φ = ((((a : ℝ) - b) / 2 : ℝ) : ℂ) • Φ := by
  rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff] at hΦ
  have hu : toFockCLM numUp Φ = (a : ℂ) • Φ := hΦ.1
  have hd : toFockCLM numDn Φ = (b : ℂ) • Φ := hΦ.2
  rw [spinZ, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, hu,
    hd, ← sub_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- A state of the sector `(a, b)` has `a + b` electrons. -/
lemma mem_numSector_of_mem_upDnSector {a b N : ℕ} (hN : a + b = N) {Φ : Fock (M + M)}
    (hΦ : Φ ∈ upDnSector M a b) : Φ ∈ numSector (M + M) N := by
  rw [mem_numSector_iff]
  intro w hw
  obtain ⟨hu, hd⟩ := mem_upDnSector_iff.mp hΦ w hw
  rw [← spinConf_parts w, card_spinConf, hu, hd, hN]

private lemma toFockCLM_mul_apply {K : ℕ} (X Y : FockOp K) (Φ : Fock K) :
    toFockCLM X (toFockCLM Y Φ) = toFockCLM (X * Y) Φ := by
  rw [map_mul]; rfl

private lemma commute_apply {K : ℕ} {X Y : FockOp K} (h : Commute X Y) (Φ : Fock K) :
    toFockCLM X (toFockCLM Y Φ) = toFockCLM Y (toFockCLM X Φ) := by
  rw [toFockCLM_mul_apply, toFockCLM_mul_apply, h.eq]

/-- The particle–hole symmetric Hamiltonian inherits the conservation laws of `hubbardHam`. -/
private lemma commute_hubbardHamPH (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ)
    {X : FockOp (M + M)} (hX : ∀ t' : Matrix (Fin M) (Fin M) ℝ, Commute (hubbardHam t' U) X) :
    Commute (hubbardHamPH t U) X := by
  rw [hubbardHamPH_eq]
  exact (hX _).add_left ((Commute.one_left X).smul_left _)

/-! ### Transfer of ground states -/

private lemma re_inner_shift {H₁ H₂ : FockOp (M + M)} {c : ℝ} {Φ : Fock (M + M)}
    (h : toFockCLM H₂ Φ = toFockCLM H₁ Φ + (c : ℂ) • Φ) :
    (inner ℂ Φ (toFockCLM H₂ Φ)).re = (inner ℂ Φ (toFockCLM H₁ Φ)).re + c * ‖Φ‖ ^ 2 := by
  rw [h, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    inner_self_re_eq_norm_sq]

/-- A Hamiltonian shifted by a constant on `S` has the shifted ground energy. -/
lemma isGroundEnergyOn_shift {H₁ H₂ : FockOp (M + M)} {S : Submodule ℂ (Fock (M + M))} {c E : ℝ}
    (h : ∀ Φ ∈ S, toFockCLM H₂ Φ = toFockCLM H₁ Φ + (c : ℂ) • Φ)
    (hE : IsGroundEnergyOn H₁ S E) : IsGroundEnergyOn H₂ S (E + c) := by
  refine ⟨fun Φ hΦ => ?_, ?_⟩
  · rw [re_inner_shift (h Φ hΦ)]
    have := hE.1 Φ hΦ
    linarith
  · obtain ⟨Ψ, hΨ, hΨ0, hΨE⟩ := hE.2
    refine ⟨Ψ, hΨ, hΨ0, ?_⟩
    rw [h Ψ hΨ, hΨE, Complex.ofReal_add, add_smul]

/-- A Hamiltonian shifted by a constant on `S` has the same eigenspaces, at shifted energies. -/
lemma eigenspaceOn_shift {H₁ H₂ : FockOp (M + M)} {S : Submodule ℂ (Fock (M + M))} {c E : ℝ}
    (h : ∀ Φ ∈ S, toFockCLM H₂ Φ = toFockCLM H₁ Φ + (c : ℂ) • Φ) :
    eigenspaceOn H₂ S (E + c) = eigenspaceOn H₁ S E := by
  ext Φ
  simp only [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨hΦ, hE⟩
    refine ⟨hΦ, ?_⟩
    rw [h Φ hΦ, Complex.ofReal_add, add_smul] at hE
    exact add_right_cancel hE
  · rintro ⟨hΦ, hE⟩
    refine ⟨hΦ, ?_⟩
    rw [h Φ hΦ, hE, Complex.ofReal_add, add_smul]

private lemma inner_unitary {P : FockOp (M + M)} (hP : Pᴴ * P = 1) (Φ Ψ : Fock (M + M)) :
    inner ℂ (toFockCLM P Φ) (toFockCLM P Ψ) = inner ℂ Φ Ψ := by
  rw [inner_toFockCLM_conjTranspose, toFockCLM_mul_apply, hP, map_one]
  rfl

/-- Ground energies and ground spaces transfer along a unitary intertwiner `P H = H' P` that maps
`S` onto `S'`. -/
private lemma ground_transfer {H H' P : FockOp (M + M)} (hPP : Pᴴ * P = 1) (hPP' : P * Pᴴ = 1)
    (hH : P * H = H' * P) {S S' : Submodule ℂ (Fock (M + M))}
    (hS : ∀ Φ, Φ ∈ S ↔ toFockCLM P Φ ∈ S') {E : ℝ} {Ψ' : Fock (M + M)}
    (hGE : IsGroundEnergyOn H' S' E) (hspan : eigenspaceOn H' S' E = Submodule.span ℂ {Ψ'}) :
    IsGroundEnergyOn H S E ∧ eigenspaceOn H S E = Submodule.span ℂ {toFockCLM Pᴴ Ψ'} := by
  have hHP : ∀ Φ, toFockCLM P (toFockCLM H Φ) = toFockCLM H' (toFockCLM P Φ) := fun Φ => by
    rw [toFockCLM_mul_apply, toFockCLM_mul_apply, hH]
  have hback : ∀ Φ, toFockCLM Pᴴ (toFockCLM P Φ) = Φ := fun Φ => by
    rw [toFockCLM_mul_apply, hPP, map_one]; rfl
  have hfwd : ∀ Φ, toFockCLM P (toFockCLM Pᴴ Φ) = Φ := fun Φ => by
    rw [toFockCLM_mul_apply, hPP', map_one]; rfl
  have hnorm : ∀ Φ, ‖toFockCLM P Φ‖ ^ 2 = ‖Φ‖ ^ 2 := fun Φ => by
    rw [← inner_self_re_eq_norm_sq, ← inner_self_re_eq_norm_sq, inner_unitary hPP]
  have hΨ'mem : Ψ' ∈ eigenspaceOn H' S' E := by
    rw [hspan]; exact Submodule.mem_span_singleton_self _
  have hΨ'0 : Ψ' ≠ 0 := by
    intro h0
    obtain ⟨Ψ, hΨ, hΨ0, hΨE⟩ := hGE.2
    have hm : Ψ ∈ eigenspaceOn H' S' E := ⟨hΨ, Module.End.mem_eigenspace_iff.mpr hΨE⟩
    rw [hspan, h0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hm
    exact hΨ0 hm
  set ψ := toFockCLM Pᴴ Ψ'
  have hψS : ψ ∈ S := (hS ψ).mpr (by rw [hfwd]; exact hΨ'mem.1)
  have hψE : toFockCLM H ψ = (E : ℂ) • ψ := by
    have h1 : toFockCLM P (toFockCLM H ψ) = toFockCLM P ((E : ℂ) • ψ) := by
      rw [hHP, hfwd, map_smul, hfwd]
      exact Module.End.mem_eigenspace_iff.mp hΨ'mem.2
    rw [← hback (toFockCLM H ψ), h1, hback]
  refine ⟨⟨fun Φ hΦ => ?_, ψ, hψS, fun h0 => hΨ'0 ?_, hψE⟩, ?_⟩
  · have h1 := hGE.1 _ ((hS Φ).mp hΦ)
    rw [hnorm, ← hHP, inner_unitary hPP] at h1
    exact h1
  · have := congrArg (toFockCLM P) h0
    rwa [hfwd, map_zero] at this
  · apply le_antisymm
    · rintro Φ ⟨hΦ, hΦE⟩
      have hΦE' : toFockCLM H Φ = (E : ℂ) • Φ := Module.End.mem_eigenspace_iff.mp hΦE
      have hm : toFockCLM P Φ ∈ eigenspaceOn H' S' E := by
        refine ⟨(hS Φ).mp hΦ, Module.End.mem_eigenspace_iff.mpr ?_⟩
        change toFockCLM H' (toFockCLM P Φ) = _
        rw [← hHP, hΦE', map_smul]
      rw [hspan, Submodule.mem_span_singleton] at hm
      obtain ⟨c, hc⟩ := hm
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [← map_smul, hc, hback]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hψS, Module.End.mem_eigenspace_iff.mpr hψE⟩

/-! ### Step 1: unique ground state in each half-filled sector -/

/-- **Uniqueness in the sector `N↑ = a, N↓ = M - a`.** The ground space is spanned by a state
whose coefficient matrix after the partial particle–hole map is positive definite. -/
theorem repulsive_sector {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    {U : Fin M → ℝ} (hU : ∀ x, 0 < U x) {a : ℕ} (ha : a ≤ M) :
    ∃ (E : ℝ) (ψ : Fock (M + M)),
      IsGroundEnergyOn (hubbardHamPH t U) (upDnSector M a (M - a)) E ∧
      eigenspaceOn (hubbardHamPH t U) (upDnSector M a (M - a)) E = Submodule.span ℂ {ψ} ∧
      (coeffMat a (toFockCLM (phDn A) ψ)).PosDef := by
  set t' : Matrix (Fin M) (Fin M) ℝ := t - diagonal fun x => (-U) x / 2
  have ht' : t'.IsSymm := ht.sub (isSymm_diagonal _)
  have hGt' : ∀ x y, G.Adj x y → t' x y ≠ 0 := by
    intro x y hxy
    have hne : x ≠ y := G.ne_of_adj hxy
    simp only [t', Matrix.sub_apply, diagonal_apply_ne _ hne, sub_zero]
    exact (htG x y).mpr hxy
  have hU' : ∀ x, (-U) x < 0 := fun x => by simp [hU x]
  obtain ⟨E', Ψ', hGE', hspan', hPD'⟩ := hubbard_attractive_posDef ht' hG hGt' hU' ha
  set c : ℝ := (∑ x, (-U) x) / 4
  set P := phDn A
  have hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A) := fun x y h => hA x y ((htG x y).mp h)
  have hconj : P * hubbardHamPH t U * Pᴴ = hubbardHam t' (-U) + (c : ℂ) • 1 := by
    rw [phDn_hubbardHamPH A ht hbip, hubbardHamPH_eq]
  have hPP : Pᴴ * P = 1 := phDn_conjTranspose_mul A
  have hPP' : P * Pᴴ = 1 := phDn_mul_conjTranspose A
  have hH : P * hubbardHamPH t U = (hubbardHam t' (-U) + (c : ℂ) • 1) * P := by
    rw [← hconj, mul_assoc _ Pᴴ P, hPP, mul_one]
  have hshift : ∀ Φ ∈ upDnSector M a a, toFockCLM (hubbardHam t' (-U) + (c : ℂ) • 1) Φ =
      toFockCLM (hubbardHam t' (-U)) Φ + (c : ℂ) • Φ := fun Φ _ => by
    rw [map_add, map_smul, map_one]; rfl
  have hS : ∀ Φ, Φ ∈ upDnSector M a (M - a) ↔ toFockCLM P Φ ∈ upDnSector M a a := by
    intro Φ
    have h := phDn_mem_upDnSector_iff A (a := a) (Nat.sub_le M a) (Ψ := Φ)
    rw [Nat.sub_sub_self ha] at h
    exact h.symm
  obtain ⟨hGE, hspan⟩ := ground_transfer hPP hPP' hH hS (isGroundEnergyOn_shift hshift hGE')
    (by rw [eigenspaceOn_shift hshift, hspan'])
  refine ⟨E' + c, toFockCLM Pᴴ Ψ', hGE, hspan, ?_⟩
  rw [toFockCLM_mul_apply, hPP', map_one]
  exact hPD'

/-! ### Step 2: the spin of the sector ground states -/

/-- Configurations as pairs (up sites, down sites). -/
private def spinPairEquiv : Finset (Fin M) × Finset (Fin M) ≃ Finset (Fin (M + M)) where
  toFun p := spinConf p.1 p.2
  invFun w := (upPart w, dnPart w)
  left_inv p := by simp
  right_inv w := spinConf_parts w

/-- After the particle–hole map a singly occupied state lives on the diagonal `u↑ ∪ u↓`. -/
private lemma phDn_soEmb_spinConf (A : Finset (Fin M)) (g : Finset (Fin M) → ℂ)
    (u v : Finset (Fin M)) :
    toFockCLM (phDn A) (soEmb g) (spinConf u v) =
      if v = u then dnPhase A u * (soSign u * g u) else 0 := by
  change (phDn A *ᵥ (soEmb g).ofLp) (spinConf u v) = _
  rw [phDn_mulVec, soEmb_spinConf]
  by_cases h : v = u
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (compl_injective h')), ite_eq_right h, mul_zero]

private lemma dnPhase_mul_soSign (A : Finset (Fin M)) (u : Finset (Fin M)) :
    dnPhase A u * soSign u = (-1) ^ (u \ A).card * (-1) ^ u.card.choose 2 := by
  unfold dnPhase soSign sublatticeSign
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_ite, Finset.prod_const_one,
    one_mul, Finset.prod_const, ← Finset.sdiff_eq_filter, pow_add]
  have h : ((-1 : ℂ) ^ (∑ x ∈ u, (x : ℕ))) * (-1) ^ (∑ x ∈ u, (x : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination ((-1 : ℂ) ^ (u \ A).card * (-1) ^ u.card.choose 2) * h

/-- **The reference states overlap every positive state.** After the particle–hole map, the
reference state `refVec A π k` is supported on the diagonal with one sign, so its overlap with a
state of positive definite coefficient matrix does not vanish. -/
private lemma inner_phDn_refVec_ne_zero {A : Finset (Fin M)} {π : Fin M → Fin M}
    (hπA : ∀ x ∈ A, π x ∉ A) (hπinj : ∀ x ∈ A, ∀ y ∈ A, π x = π y → x = y)
    {k a : ℕ} (hk : k + 2 * A.card ≤ M) (hak : a + k = M - A.card)
    {Ψ : Fock (M + M)} (hPD : (coeffMat a Ψ).PosDef) :
    inner ℂ (toFockCLM (phDn A) (soEmb (refVec A π k))) Ψ ≠ 0 := by
  set S := univ.filter fun u : Finset (Fin M) => refVec A π k u ≠ 0
  have hsupp : ∀ u ∈ S, u.card = a := fun u hu => by
    have := card_add_of_refVec_ne_zero hπA hπinj (mem_filter.mp hu).2
    omega
  have hval : ∀ u, dnPhase A u * (soSign u * refVec A π k u) =
      if u ∈ S then (-1) ^ a.choose 2 else 0 := by
    intro u
    by_cases hu : u ∈ S
    · rw [ite_eq_left hu, ← mul_assoc, dnPhase_mul_soSign, refVec_of_cond
        (cond_of_refVec_ne_zero (mem_filter.mp hu).2), hsupp u hu]
      have h : ((-1 : ℂ) ^ (u \ A).card) * (-1) ^ (u \ A).card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination ((-1 : ℂ) ^ a.choose 2) * h
    · have h0 : refVec A π k u = 0 := by
        by_contra h0; exact hu (mem_filter.mpr ⟨mem_univ _, h0⟩)
      rw [ite_eq_right hu, h0, mul_zero, mul_zero]
  have hinner : inner ℂ (toFockCLM (phDn A) (soEmb (refVec A π k))) Ψ =
      (-1) ^ a.choose 2 * ∑ u ∈ S, Ψ (spinConf u u) := by
    rw [PiLp.inner_apply, ← (spinPairEquiv (M := M)).sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ u v : Finset (Fin M),
        inner ℂ ((toFockCLM (phDn A) (soEmb (refVec A π k))) (spinPairEquiv (u, v)))
          (Ψ (spinPairEquiv (u, v))) =
        (starRingEnd ℂ) (if v = u then dnPhase A u * (soSign u * refVec A π k u) else 0) *
          Ψ (spinConf u v) := by
      intro u v
      change inner ℂ ((toFockCLM (phDn A) (soEmb (refVec A π k))) (spinConf u v))
        (Ψ (spinConf u v)) = _
      rw [phDn_soEmb_spinConf, RCLike.inner_apply']
    simp only [hterm]
    have hrow : ∀ u : Finset (Fin M), ∑ v : Finset (Fin M),
        (starRingEnd ℂ) (if v = u then dnPhase A u * (soSign u * refVec A π k u) else 0) *
          Ψ (spinConf u v) =
        if u ∈ S then (-1) ^ a.choose 2 * Ψ (spinConf u u) else 0 := by
      intro u
      rw [Finset.sum_eq_single u (fun v _ hv => by rw [ite_eq_right hv, map_zero, zero_mul])
        (fun h => absurd (mem_univ u) h), ite_eq_left rfl, hval]
      split_ifs <;> simp
    simp only [hrow]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  have hre : 0 < (∑ u ∈ S, Ψ (spinConf u u)).re := by
    rw [Complex.re_sum]
    obtain ⟨u₀, hu₀⟩ := exists_refVec_ne_zero hπA hπinj (π := π) (A := A) (by omega)
    refine Finset.sum_pos (fun u hu => ?_) ⟨u₀, mem_filter.mpr ⟨mem_univ _, hu₀⟩⟩
    have hd := hPD.diag_pos (i := ⟨u, hsupp u hu⟩)
    exact (Complex.pos_iff.mp hd).1
  rw [hinner]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h0 => ?_
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl _ hre

/-- **The sector ground states have spin `S₀ = (|Aᶜ| - |A|)/2`** when `|A| ≤ a ≤ |Aᶜ|`. -/
theorem spinSq_sector {H : FockOp (M + M)} (hcs : Commute H spinSq) {A : Finset (Fin M)}
    (hAc : A.card ≤ Aᶜ.card) {a : ℕ}
    (ha1 : A.card ≤ a) (ha2 : a ≤ Aᶜ.card) {E : ℝ} {ψ : Fock (M + M)}
    (hspan : eigenspaceOn H (upDnSector M a (M - a)) E = Submodule.span ℂ {ψ})
    (hPD : (coeffMat a (toFockCLM (phDn A) ψ)).PosDef) :
    toFockCLM spinSq ψ = ((((Aᶜ.card - A.card : ℕ) : ℝ) *
      (((Aᶜ.card - A.card : ℕ) : ℝ) + 2) / 4 : ℝ) : ℂ) • ψ := by
  -- an injective pairing `π : A → Aᶜ`
  obtain ⟨e⟩ : Nonempty (A ↪ (Aᶜ : Finset (Fin M))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact hAc)
  let π : Fin M → Fin M := fun x => if h : x ∈ A then (e ⟨x, h⟩ : Fin M) else x
  have hπA : ∀ x ∈ A, π x ∉ A := by
    intro x hx
    simp only [π, dite_eq_left hx]
    exact Finset.mem_compl.mp (e ⟨x, hx⟩).2
  have hπinj : ∀ x ∈ A, ∀ y ∈ A, π x = π y → x = y := by
    intro x hx y hy h
    simp only [π, dite_eq_left hx, dite_eq_left hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  have hcardA : Aᶜ.card = M - A.card := by rw [card_compl, Fintype.card_fin]
  have hAM : A.card ≤ M := by simpa using card_le_univ A
  set d : ℕ := Aᶜ.card - A.card
  set μ : ℝ := (d : ℝ) * ((d : ℝ) + 2) / 4
  -- the reference states and their spin
  set Φ : ℕ → Fock (M + M) := fun j => soEmb (refVec A π j)
  have hΦsec : ∀ j, j ≤ Aᶜ.card → Φ j ∈ upDnSector M (Aᶜ.card - j) (M - (Aᶜ.card - j)) :=
    fun j _ => soEmb_mem_upDnSector fun u hu => by
      have := card_add_of_refVec_ne_zero hπA hπinj hu
      omega
  have hS2 : ∀ j, toFockCLM spinSq (Φ j) = (μ : ℂ) • Φ j := by
    intro j
    induction j with
    | zero =>
      have hP : toFockCLM spinPlus (Φ 0) = 0 := by
        simp only [Φ]; rw [spinPlus_soEmb, raiseOp_refVec_zero hπA hπinj, soEmb_zero]
      have hZ := spinZ_of_mem_upDnSector (hΦsec 0 (Nat.zero_le _))
      rw [spinSq_eq, map_add, map_add, _root_.add_apply,
        _root_.add_apply, ← toFockCLM_mul_apply, ← toFockCLM_mul_apply, hP, map_zero,
        zero_add, hZ, map_smul, hZ, smul_smul, ← add_smul]
      congr 1
      have h1 : ((Aᶜ.card - 0 : ℕ) : ℝ) = A.card + d := by
        simp only [Nat.sub_zero, d]; push_cast [Nat.cast_sub hAc]; ring
      have h2 : ((M - (Aᶜ.card - 0) : ℕ) : ℝ) = A.card := by
        congr 1; omega
      rw [h1, h2]
      push_cast [μ]
      ring
    | succ j ih =>
      have hl : toFockCLM spinMinus (Φ j) = (-((j : ℂ) + 1)) • Φ (j + 1) := by
        simp only [Φ]; rw [spinMinus_soEmb, lowerOp_refVec hπA hπinj, soEmb_smul]
      have hc := commute_apply (commute_spinMinus_spinSq (M := M)) (Φ j)
      rw [ih, map_smul, hl, map_smul, smul_comm] at hc
      have hne : (-((j : ℂ) + 1)) ≠ 0 := by
        rw [neg_ne_zero]; exact_mod_cast Nat.succ_ne_zero j
      exact (smul_right_injective _ hne hc).symm
  -- the ground state is an eigenvector of `S²`
  have hψmem : ψ ∈ eigenspaceOn H (upDnSector M a (M - a)) E := by
    rw [hspan]; exact Submodule.mem_span_singleton_self _
  have hψE : toFockCLM H ψ = (E : ℂ) • ψ := Module.End.mem_eigenspace_iff.mp hψmem.2
  have hS2mem : toFockCLM spinSq ψ ∈ eigenspaceOn H (upDnSector M a (M - a)) E := by
    refine ⟨mem_upDnSector_of_commute (commute_numUp_spinSq.symm) (commute_numDn_spinSq.symm)
      hψmem.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    change toFockCLM H (toFockCLM spinSq ψ) = _
    rw [commute_apply hcs, hψE, map_smul]
  rw [hspan, Submodule.mem_span_singleton] at hS2mem
  obtain ⟨c, hc⟩ := hS2mem
  -- the overlap with the reference state of the same sector
  set k := Aᶜ.card - a
  have hka : Aᶜ.card - k = a := by omega
  have hov : inner ℂ (Φ k) ψ ≠ 0 := by
    rw [← inner_unitary (phDn_conjTranspose_mul A)]
    exact inner_phDn_refVec_ne_zero hπA hπinj (by omega) (by omega) hPD
  have hinner : (c : ℂ) * inner ℂ (Φ k) ψ = (μ : ℂ) * inner ℂ (Φ k) ψ := by
    rw [← inner_smul_right, hc, inner_toFockCLM_conjTranspose, spinSq_isHermitian.eq, hS2 k,
      inner_smul_left, Complex.conj_ofReal]
  rw [← hc, mul_right_cancel₀ hov hinner]

/-! ### Step 3: energies of the sectors and the ground space -/

/-- The sector components of an eigenvector are eigenvectors. -/
private lemma projUp_eigen {H : FockOp (M + M)} (hcu : Commute H numUp) (hcd : Commute H numDn)
    {N : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ numSector (M + M) N) {E : ℂ}
    (hE : toFockCLM H Φ = E • Φ) {a : ℕ} (ha : a ∈ Finset.range (N + 1)) :
    toFockCLM H (projUp a Φ) = E • projUp a Φ := by
  apply PiLp.ext; intro w
  have hcomp : toFockCLM H (projUp a Φ) ∈ upDnSector M a (N - a) :=
    mem_upDnSector_of_commute hcu hcd (projUp_mem_upDnSector hΦ)
  by_cases hw : (upPart w).card = a
  · have htot := congrArg (fun v : Fock (M + M) => v w) hE
    have hsumH : toFockCLM H Φ = ∑ b ∈ Finset.range (N + 1), toFockCLM H (projUp b Φ) := by
      conv_lhs => rw [← sum_projUp hΦ]
      exact map_sum _ _ _
    rw [hsumH, fock_sum_apply, Finset.sum_eq_single a] at htot
    · simpa [projUp, hw] using htot
    · intro b _ hba
      by_contra h0
      have hcard := (mem_upDnSector_iff.mp
        (mem_upDnSector_of_commute hcu hcd (projUp_mem_upDnSector hΦ)) w h0).1
      exact hba (hcard.symm.trans hw)
    · intro hnot; exact absurd ha hnot
  · have h0 : toFockCLM H (projUp a Φ) w = 0 := by
      by_contra hne
      exact hw (mem_upDnSector_iff.mp hcomp w hne).1
    rw [h0]
    simp [projUp, hw]

/-- Norm and energy split over the sectors `N↑ = a`. -/
private lemma numSector_split {H : FockOp (M + M)} (hcu : Commute H numUp)
    (hcd : Commute H numDn) {N : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ numSector (M + M) N) :
    ‖Φ‖ ^ 2 = ∑ a ∈ Finset.range (N + 1), ‖projUp a Φ‖ ^ 2 ∧
      (inner ℂ Φ (toFockCLM H Φ)).re =
        ∑ a ∈ Finset.range (N + 1), (inner ℂ (projUp a Φ) (toFockCLM H (projUp a Φ))).re := by
  have hsum : ∑ a ∈ Finset.range (N + 1), projUp a Φ = Φ := sum_projUp hΦ
  constructor
  · have hinner : inner ℂ Φ Φ =
        ∑ a ∈ Finset.range (N + 1), inner ℂ (projUp a Φ) (projUp a Φ) := by
      conv_lhs => rw [← hsum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · intro b _ hba
        exact inner_upDnSector_eq_zero_of_ne (Ne.symm hba)
          (projUp_mem_upDnSector hΦ) (projUp_mem_upDnSector hΦ)
      · intro hnot; exact absurd ha hnot
    have hre := congrArg Complex.re hinner
    rw [inner_self_re_eq_norm_sq, Complex.re_sum] at hre
    rw [hre]
    exact Finset.sum_congr rfl fun a _ => inner_self_re_eq_norm_sq _
  · have hinner : inner ℂ Φ (toFockCLM H Φ) =
        ∑ a ∈ Finset.range (N + 1), inner ℂ (projUp a Φ) (toFockCLM H (projUp a Φ)) := by
      conv_lhs => rw [← hsum]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · intro b _ hba
        exact inner_upDnSector_eq_zero_of_ne (Ne.symm hba)
          (projUp_mem_upDnSector hΦ)
          (mem_upDnSector_of_commute hcu hcd (projUp_mem_upDnSector hΦ))
      · intro hnot; exact absurd ha hnot
    rw [hinner, Complex.re_sum]

/-- **Assembly.** Suppose that every sector `N↑ = a, N↓ = M - a` has a unique ground state `ψ a`,
of energy `E a`, and that `ψ a` has spin `S₀ = (q - p)/2` for `p ≤ a ≤ q`, where `p + q = M`. Then
the `M`-electron ground space is spanned by the `ψ a` with `p ≤ a ≤ q`: it has dimension
`q - p + 1` and total spin `S₀`. -/
theorem lieb_assemble {H : FockOp (M + M)} (hcu : Commute H numUp) (hcd : Commute H numDn)
    (hcp : Commute H spinPlus) (hcm : Commute H spinMinus)
    {p q : ℕ} (hpq : p ≤ q) (hM : p + q = M) (E : ℕ → ℝ) (ψ : ℕ → Fock (M + M))
    (hGE : ∀ a ≤ M, IsGroundEnergyOn H (upDnSector M a (M - a)) (E a))
    (hspan : ∀ a ≤ M, eigenspaceOn H (upDnSector M a (M - a)) (E a) = Submodule.span ℂ {ψ a})
    (hspin : ∀ a, p ≤ a → a ≤ q → toFockCLM spinSq (ψ a) =
      ((((q - p : ℕ) : ℝ) * (((q - p : ℕ) : ℝ) + 2) / 4 : ℝ) : ℂ) • ψ a) :
    ∃ E₀ : ℝ, IsGroundEnergyOn H (numSector (M + M) M) E₀ ∧
      Module.finrank ℂ (eigenspaceOn H (numSector (M + M) M) E₀) = q - p + 1 ∧
      ∀ Ψ ∈ eigenspaceOn H (numSector (M + M) M) E₀, toFockCLM spinSq Ψ =
        ((((q - p : ℕ) : ℝ) * (((q - p : ℕ) : ℝ) + 2) / 4 : ℝ) : ℂ) • Ψ := by
  set μ : ℝ := ((q - p : ℕ) : ℝ) * (((q - p : ℕ) : ℝ) + 2) / 4 with hμ
  -- basic facts on the sector ground states
  have hψ : ∀ a ≤ M, ψ a ∈ upDnSector M a (M - a) ∧ ψ a ≠ 0 ∧
      toFockCLM H (ψ a) = (E a : ℂ) • ψ a := by
    intro a ha
    have hmem : ψ a ∈ eigenspaceOn H (upDnSector M a (M - a)) (E a) := by
      rw [hspan a ha]; exact Submodule.mem_span_singleton_self _
    refine ⟨hmem.1, ?_, Module.End.mem_eigenspace_iff.mp hmem.2⟩
    intro h0
    obtain ⟨Ψ, hΨ, hΨ0, hΨE⟩ := (hGE a ha).2
    have hm : Ψ ∈ eigenspaceOn H (upDnSector M a (M - a)) (E a) :=
      ⟨hΨ, Module.End.mem_eigenspace_iff.mpr hΨE⟩
    rw [hspan a ha, h0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hm
    exact hΨ0 hm
  -- a nonzero eigenvector in a sector lies above the sector ground energy
  have hle : ∀ b ≤ M, ∀ φ ∈ upDnSector M b (M - b), φ ≠ 0 → ∀ E' : ℝ,
      toFockCLM H φ = (E' : ℂ) • φ → E b ≤ E' := by
    intro b hb φ hφ hφ0 E' hE'
    have h := (hGE b hb).1 φ hφ
    rw [hE', inner_smul_right, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hφ0))
  -- the norms of `S^± ψ a` for `p ≤ a ≤ q`
  have hMa : ∀ a ≤ M, ((M - a : ℕ) : ℝ) = p + q - a := fun a ha => by
    rw [Nat.cast_sub ha, ← hM]; push_cast; ring
  have hqp : ((q - p : ℕ) : ℝ) = q - p := Nat.cast_sub hpq
  have hplus : ∀ a, p ≤ a → a ≤ q →
      ‖toFockCLM spinPlus (ψ a)‖ ^ 2 = ((q : ℝ) - a) * ((a : ℝ) - p + 1) * ‖ψ a‖ ^ 2 := by
    intro a h1 h2
    have ha : a ≤ M := by omega
    have hZ := spinZ_of_mem_upDnSector (hψ a ha).1
    have hsub : (spinMinus * spinPlus : FockOp (M + M)) = spinSq - spinZ * spinZ - spinZ := by
      rw [spinSq_eq]; abel
    have hvec : toFockCLM (spinMinus * spinPlus) (ψ a) =
        ((((q : ℝ) - a) * ((a : ℝ) - p + 1) : ℝ) : ℂ) • ψ a := by
      rw [hsub, map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, hspin a h1 h2,
        ← toFockCLM_mul_apply, hZ, map_smul, hZ, smul_smul, ← sub_smul, ← sub_smul]
      congr 1
      rw [hMa a ha, hμ, hqp]
      push_cast
      ring
    have h := congrArg Complex.re (inner_spinMinus_spinPlus_self (ψ a))
    rw [hvec, inner_smul_right, Complex.re_ofReal_mul, inner_self_re_eq_norm_sq,
      Complex.ofReal_re] at h
    exact h.symm
  have hminus : ∀ a, p ≤ a → a ≤ q →
      ‖toFockCLM spinMinus (ψ a)‖ ^ 2 = ((a : ℝ) - p) * ((q : ℝ) - a + 1) * ‖ψ a‖ ^ 2 := by
    intro a h1 h2
    have ha : a ≤ M := by omega
    have hl := spin_ladder_norm_sq (hψ a ha).1
    rw [hplus a h1 h2, hMa a ha] at hl
    linarith
  -- the ladder images
  have hup_mem : ∀ a < M, toFockCLM spinPlus (ψ a) ∈ upDnSector M (a + 1) (M - (a + 1)) := by
    intro a ha
    have h := (hψ a ha.le).1
    rw [show M - a = (M - (a + 1)) + 1 by omega] at h
    exact spinPlus_mem_upDnSector h
  have hdn_mem : ∀ a, 0 < a → a ≤ M →
      toFockCLM spinMinus (ψ a) ∈ upDnSector M (a - 1) (M - (a - 1)) := by
    intro a ha0 ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h := (hψ (b + 1) ha).1
    rw [Nat.add_sub_cancel, show M - b = (M - (b + 1)) + 1 by omega]
    exact spinMinus_mem_upDnSector h
  have hHp : ∀ a ≤ M, toFockCLM H (toFockCLM spinPlus (ψ a)) =
      (E a : ℂ) • toFockCLM spinPlus (ψ a) := fun a ha => by
    rw [commute_apply hcp, (hψ a ha).2.2, map_smul]
  have hHm : ∀ a ≤ M, toFockCLM H (toFockCLM spinMinus (ψ a)) =
      (E a : ℂ) • toFockCLM spinMinus (ψ a) := fun a ha => by
    rw [commute_apply hcm, (hψ a ha).2.2, map_smul]
  have hne_of_sq : ∀ {v : Fock (M + M)} {c : ℝ}, 0 < c → ∀ {w : Fock (M + M)}, w ≠ 0 →
      ‖v‖ ^ 2 = c * ‖w‖ ^ 2 → v ≠ 0 := by
    intro v c hc w hw h hv0
    rw [hv0, norm_zero, zero_pow two_ne_zero] at h
    linarith [mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hw))]
  -- equal energies on `[p, q]`
  have hstep : ∀ a, p ≤ a → a < q → E a = E (a + 1) := by
    intro a h1 h2
    have ha : a < M := by omega
    have h1' : (p : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) + 1 ≤ q := by exact_mod_cast h2
    apply le_antisymm
    · have hm := hdn_mem (a + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hm
      refine hle a ha.le _ hm (hne_of_sq ?_ (hψ (a + 1) (by omega)).2.1
        (hminus (a + 1) (by omega) (by omega))) _ (hHm (a + 1) (by omega))
      push_cast
      nlinarith
    · exact hle (a + 1) (by omega) _ (hup_mem a ha) (hne_of_sq (by nlinarith)
        (hψ a ha.le).2.1 (hplus a h1 h2.le)) _ (hHp a ha.le)
  have hEq' : ∀ n a, a + n = q → p ≤ a → E a = E q := by
    intro n
    induction n with
    | zero => intro a h _; rw [show a = q by omega]
    | succ n ih =>
      intro a h h1
      rw [hstep a h1 (by omega)]
      exact ih (a + 1) (by omega) (by omega)
  have hEq : ∀ a, p ≤ a → a ≤ q → E a = E q := fun a h1 h2 => hEq' (q - a) a (by omega) h1
  -- `S⁺ ψ q = 0` and `S⁻ ψ p = 0`
  have hSp0 : toFockCLM spinPlus (ψ q) = 0 := by
    have h := hplus q hpq le_rfl
    rw [sub_self, zero_mul, zero_mul] at h
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have hSm0 : toFockCLM spinMinus (ψ p) = 0 := by
    have h := hminus p le_rfl hpq
    rw [sub_self, zero_mul, zero_mul] at h
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  -- strictly higher energies outside `[p, q]`
  have hEgt : ∀ a ≤ M, (a < p ∨ q < a) → E q < E a := by
    intro a ha hout
    rcases hout with hlt | hgt
    · have hgap := eigen_gt_of_dn_gt hcp (n₁ := p) (n₂ := M - p) (by omega) (hGE p (by omega))
        (hspan p (by omega)) hSm0
      have := hgap (p - a) (by omega) (a := a) (b := M - a) (by omega) (by omega) (hψ a ha).1
        (hψ a ha).2.1 (hψ a ha).2.2
      rwa [hEq p le_rfl hpq] at this
    · have hgap := eigen_gt_of_up_gt hcm (n₁ := q) (n₂ := M - q) (by omega) (hGE q (by omega))
        (hspan q (by omega)) hSp0
      exact hgap (a - q) (by omega) (a := a) (b := M - a) (by omega) (by omega) (hψ a ha).1
        (hψ a ha).2.1 (hψ a ha).2.2
  have hEge : ∀ a ≤ M, E q ≤ E a := by
    intro a ha
    by_cases h : p ≤ a ∧ a ≤ q
    · rw [hEq a h.1 h.2]
    · exact (hEgt a ha (by omega)).le
  -- the ground energy of the `M`-electron sector
  have hq : q ≤ M := by omega
  have hground : IsGroundEnergyOn H (numSector (M + M) M) (E q) := by
    refine ⟨fun Φ hΦ => ?_, ⟨ψ q, mem_numSector_of_mem_upDnSector (by omega) (hψ q hq).1,
      (hψ q hq).2.1, (hψ q hq).2.2⟩⟩
    obtain ⟨hnorm, henergy⟩ := numSector_split (H := H) hcu hcd hΦ
    rw [hnorm, henergy, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 := (hGE a ha').1 _ (projUp_mem_upDnSector hΦ)
    have h2 := hEge a ha'
    nlinarith [sq_nonneg ‖projUp a Φ‖]
  -- the ground space is spanned by the `ψ a`, `p ≤ a ≤ q`
  set v : Finset.Icc p q → Fock (M + M) := fun i => ψ i
  have hspanAll : eigenspaceOn H (numSector (M + M) M) (E q) =
      Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rintro Φ ⟨hΦnum, hΦE⟩
      have hΦE' : toFockCLM H Φ = ((E q : ℝ) : ℂ) • Φ := Module.End.mem_eigenspace_iff.mp hΦE
      rw [← sum_projUp hΦnum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have ha' : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsec : projUp a Φ ∈ upDnSector M a (M - a) := projUp_mem_upDnSector hΦnum
      have heig := projUp_eigen hcu hcd hΦnum hΦE' ha
      by_cases hpq' : p ≤ a ∧ a ≤ q
      · have hmem : projUp a Φ ∈ eigenspaceOn H (upDnSector M a (M - a)) (E a) := by
          refine ⟨hsec, Module.End.mem_eigenspace_iff.mpr ?_⟩
          rw [hEq a hpq'.1 hpq'.2]
          exact heig
        rw [hspan a ha', Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        rw [← hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨a, Finset.mem_Icc.mpr hpq'⟩, rfl⟩)
      · have h0 : projUp a Φ = 0 := by
          by_contra h0
          have h1 := hle a ha' _ hsec h0 (E q) heig
          have h2 := hEgt a ha' (by omega)
          linarith
        rw [h0]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
      have hψa := hψ a (by omega)
      refine ⟨mem_numSector_of_mem_upDnSector (by omega) hψa.1,
        Module.End.mem_eigenspace_iff.mpr ?_⟩
      change toFockCLM H (ψ a) = _
      rw [hψa.2.2, hEq a h1 h2]
  have hli : LinearIndependent ℂ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i => (hψ i (by have := (Finset.mem_Icc.mp i.2).2; omega)).2.1) ?_
    intro i j hij
    have hi := (Finset.mem_Icc.mp i.2).2
    have hj := (Finset.mem_Icc.mp j.2).2
    exact inner_upDnSector_eq_zero_of_ne (fun h => hij (Subtype.ext h)) (hψ i (by omega)).1
      (hψ j (by omega)).1
  refine ⟨E q, hground, ?_, ?_⟩
  · rw [hspanAll, finrank_span_eq_card hli, Fintype.card_coe, Nat.card_Icc]
    omega
  · intro Ψ hΨ
    rw [hspanAll] at hΨ
    have hle' : Submodule.span ℂ (Set.range v) ≤
        Module.End.eigenspace (toFockCLM spinSq).toLinearMap (μ : ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
      exact Module.End.mem_eigenspace_iff.mpr (hspin a h1 h2)
    exact Module.End.mem_eigenspace_iff.mp (hle' hΨ)

/-! ### Lieb's theorem -/

/-- Lieb's theorem when `A` is the smaller sublattice. -/
private theorem lieb_hubbard_of_card_le {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    {U : Fin M → ℝ} (hU : ∀ x, 0 < U x) (hAc : A.card ≤ Aᶜ.card) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH t U) (numSector (M + M) M) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E) =
        Aᶜ.card - A.card + 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E,
        toFockCLM spinSq Ψ = ((((Aᶜ.card - A.card : ℕ) : ℝ) *
          (((Aᶜ.card - A.card : ℕ) : ℝ) + 2) / 4 : ℝ) : ℂ) • Ψ := by
  set H := hubbardHamPH t U
  have hcu : Commute H numUp := commute_hubbardHamPH t U fun t' => hubbardHam_commute_numUp t' U
  have hcd : Commute H numDn := commute_hubbardHamPH t U fun t' => hubbardHam_commute_numDn t' U
  have hcp : Commute H spinPlus :=
    commute_hubbardHamPH t U fun t' => hubbardHam_commute_spinPlus t' U
  have hcm : Commute H spinMinus :=
    commute_hubbardHamPH t U fun t' => hubbardHam_commute_spinMinus t' U
  have hcs : Commute H spinSq := commute_hubbardHamPH t U fun t' => hubbardHam_commute_spinSq t' U
  have hsec : ∀ a : ℕ, ∃ (E : ℝ) (ψ : Fock (M + M)), a ≤ M →
      IsGroundEnergyOn H (upDnSector M a (M - a)) E ∧
        eigenspaceOn H (upDnSector M a (M - a)) E = Submodule.span ℂ {ψ} ∧
        (coeffMat a (toFockCLM (phDn A) ψ)).PosDef := by
    intro a
    by_cases ha : a ≤ M
    · obtain ⟨E, ψ, h⟩ := repulsive_sector ht hG htG A hA hU ha
      exact ⟨E, ψ, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose E ψ hEψ using hsec
  have hM : A.card + Aᶜ.card = M := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ A
    rw [Fintype.card_fin] at this
    omega
  have hAM : Aᶜ.card ≤ M := by omega
  exact lieb_assemble hcu hcd hcp hcm hAc hM E ψ (fun a ha => (hEψ a ha).1)
    (fun a ha => (hEψ a ha).2.1) fun a h1 h2 =>
      spinSq_sector hcs hAc h1 h2 (hEψ a (h2.trans hAM)).2.1 (hEψ a (h2.trans hAM)).2.2

/-- **Lieb's theorem for the half-filled Hubbard model** (E. H. Lieb, PRL 62, 1201 (1989),
theorem 2, with site-dependent `U` in the particle–hole symmetric form). On a connected bipartite
graph `G` with sublattices `A` and `Aᶜ`, with real symmetric hopping nonzero exactly on the edges
and `U_x > 0`, the ground space of `M` electrons on `M` sites has dimension `2S + 1` and total
spin `S`, where `2S = ||A| - |Aᶜ||`. -/
theorem lieb_hubbard {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    {U : Fin M → ℝ} (hU : ∀ x, 0 < U x) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH t U) (numSector (M + M) M) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E) =
        ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E,
        toFockCLM spinSq Ψ =
          ((((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs *
            (((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 2) / 4 : ℝ) : ℂ) • Ψ := by
  by_cases hAc : A.card ≤ Aᶜ.card
  · have hn : ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs = Aᶜ.card - A.card := by omega
    rw [hn]
    exact lieb_hubbard_of_card_le ht hG htG A hA hU hAc
  · have hA' : ∀ x y, G.Adj x y → (x ∈ Aᶜ ↔ y ∉ Aᶜ) := by
      intro x y h
      have := hA x y h
      simp only [mem_compl]
      tauto
    have hAc' : Aᶜ.card ≤ Aᶜᶜ.card := by rw [compl_compl]; omega
    have hn : ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs = Aᶜᶜ.card - Aᶜ.card := by
      rw [compl_compl]; omega
    rw [hn]
    exact lieb_hubbard_of_card_le ht hG htG Aᶜ hA' hU hAc'

/-- `U Σ_x n_{x↑} n_{x↓} = U Σ_x (n_{x↑} - ½)(n_{x↓} - ½) + (U/2) N̂ - MU/4` for constant `U`. -/
private lemma hubbardHam_const_eq_PH (t : Matrix (Fin M) (Fin M) ℝ) (U : ℝ) :
    hubbardHam t (fun _ => U) = hubbardHamPH t (fun _ => U) + ((U / 2 : ℝ) : ℂ) • numTot -
      (((M : ℝ) * U / 4 : ℝ) : ℂ) • 1 := by
  have hexp : ∀ x : Fin M, (U : ℂ) • ((num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) *
      (num (dnM x) - (2⁻¹ : ℂ) • 1)) =
      (U : ℂ) • (num (upM x) * num (dnM x)) - ((U / 2 : ℝ) : ℂ) • (num (upM x) + num (dnM x)) +
        ((U / 4 : ℝ) : ℂ) • 1 := by
    intro x
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul,
      mul_one, one_mul]
    push_cast
    module
  rw [hubbardHam, hubbardHamPH, numTot_eq_numUp_add_numDn, numUp, numDn]
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
    card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

/-- **Lieb's theorem, constant `U`** (Lieb's own statement): the same conclusion for
`Σ t c†c + U Σ_x n_{x↑} n_{x↓}` with `U > 0`. -/
theorem lieb_hubbard_const {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {U : ℝ} (hU : 0 < U) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t fun _ => U) (numSector (M + M) M) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t fun _ => U) (numSector (M + M) M) E) =
        ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam t fun _ => U) (numSector (M + M) M) E,
        toFockCLM spinSq Ψ =
          ((((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs *
            (((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 2) / 4 : ℝ) : ℂ) • Ψ := by
  obtain ⟨E, h1, h2, h3⟩ := lieb_hubbard ht hG htG A hA (U := fun _ => U) fun _ => hU
  have hshift : ∀ Φ ∈ numSector (M + M) M, toFockCLM (hubbardHam t fun _ => U) Φ =
      toFockCLM (hubbardHamPH t fun _ => U) Φ + (((M : ℝ) * U / 4 : ℝ) : ℂ) • Φ := by
    intro Φ hΦ
    have hN : toFockCLM numTot Φ = (M : ℂ) • Φ := Module.End.mem_eigenspace_iff.mp hΦ
    rw [hubbardHam_const_eq_PH, map_sub, map_add, map_smul, map_smul, map_one, _root_.sub_apply,
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hN, smul_smul,
      _root_.one_apply_eq_self]
    push_cast
    module
  refine ⟨E + M * U / 4, isGroundEnergyOn_shift hshift h1, ?_, ?_⟩
  · rw [eigenspaceOn_shift hshift]; exact h2
  · rw [eigenspaceOn_shift hshift]; exact h3

/-! ### Instances -/

/-- **The repulsive Hubbard dimer** (`t = -1`, `U = 4`, two electrons): a unique ground state, a
singlet. -/
theorem hubbardDimer_lieb :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH !![0, -1; -1, 0] fun _ => 4)
        (numSector (2 + 2) 2) E ∧
      Module.finrank ℂ
        (eigenspaceOn (hubbardHamPH !![0, -1; -1, 0] fun _ => 4) (numSector (2 + 2) 2) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH !![0, -1; -1, 0] fun _ => 4) (numSector (2 + 2) 2) E,
        toFockCLM spinSq Ψ = 0 := by
  have ht : (!![(0 : ℝ), -1; -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have htG : ∀ x y : Fin 2,
      (!![(0 : ℝ), -1; -1, 0]) x y ≠ 0 ↔ (SimpleGraph.pathGraph 2).Adj x y := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]
  have hA : ∀ x y : Fin 2, (SimpleGraph.pathGraph 2).Adj x y →
      (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by
    intro x y h; fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]
  obtain ⟨E, h1, h2, h3⟩ := lieb_hubbard (M := 2) ht (SimpleGraph.connected_pathGraph_add_one 1)
    htG {0} hA (U := fun _ => 4) fun _ => by norm_num
  have hc : ({0} : Finset (Fin 2))ᶜ.card = 1 := by decide
  refine ⟨E, h1, ?_, fun Ψ hΨ => ?_⟩
  · rw [h2, hc]; rfl
  · rw [h3 Ψ hΨ, hc]; simp

/-- **The 3-site path** with site-dependent `U = (1, 2, 3)` and three electrons: the ground states
form a doublet, `S = ½`. -/
theorem hubbardPath3_lieb :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3])
        (numSector (3 + 3) 3) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3])
        (numSector (3 + 3) 3) E) = 2 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3])
        (numSector (3 + 3) 3) E, toFockCLM spinSq Ψ = ((3 / 4 : ℝ) : ℂ) • Ψ := by
  have ht : (!![(0 : ℝ), -1, 0; -1, 0, -1; 0, -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have htG : ∀ x y : Fin 3, (!![(0 : ℝ), -1, 0; -1, 0, -1; 0, -1, 0]) x y ≠ 0 ↔
      (SimpleGraph.pathGraph 3).Adj x y := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]
  have hA : ∀ x y : Fin 3, (SimpleGraph.pathGraph 3).Adj x y →
      (x ∈ ({1} : Finset (Fin 3)) ↔ y ∉ ({1} : Finset (Fin 3))) := by
    intro x y h; fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]
  have hU : ∀ x : Fin 3, 0 < (![(1 : ℝ), 2, 3]) x := by
    intro x; fin_cases x <;> norm_num
  obtain ⟨E, h1, h2, h3⟩ := lieb_hubbard (M := 3) ht (SimpleGraph.connected_pathGraph_add_one 2)
    htG {1} hA hU
  have hc : ({1} : Finset (Fin 3))ᶜ.card = 2 := by decide
  refine ⟨E, h1, ?_, fun Ψ hΨ => ?_⟩
  · rw [h2, hc]; rfl
  · rw [h3 Ψ hΨ, hc]; norm_num

end QM.ManyBody
