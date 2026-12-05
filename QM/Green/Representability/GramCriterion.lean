/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Representability.SectorFrame

/-!
# A joint Gram criterion for finite-mode Green's functions

## Main results

* `isNRepGreen_iff_sectorGram` characterizes arbitrary finite stationary ensembles.
* `isNRepGreenPure_iff_sectorGram` specializes the test to a single state.
-/

namespace QM.Green

open Complex Matrix QM.ManyBody

variable {M : ℕ}

/-- The Lehmann sum in prescribed spectral coordinates. The two kinds of transition
amplitude have opposite conjugation conventions, and share the same final row energies. -/
noncomputable def greenFromRows (ε : Finset (Fin M) → ℝ) (E : ℝ)
    (p d : Fin M → Fock M) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ := fun i j =>
  (∑ s, star (p i s) * p j s / (z - (ε s - E : ℝ))) +
    ∑ s, d i s * star (d j s) / (z - (E - ε s : ℝ))

private theorem inner_evol_rows {H : FockOp M}
    (b : OrthonormalBasis (Finset (Fin M)) ℂ (Fock M)) {ε : Finset (Fin M) → ℝ}
    (hb : ∀ s, toFockCLM H (b s) = (ε s : ℂ) • b s) (t : ℝ) (u v : Fock M) :
    inner ℂ u (evol H t v) =
      ∑ s, star (b.repr u s) * b.repr v s * Complex.exp (-(t : ℂ) * I * ε s) := by
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, evol_apply_of_eigen (hb s), smul_smul, inner_smul_right,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    Complex.star_def, inner_conj_symm]
  ring

private theorem greenMat_eq_rows {H : FockOp M} (hH : H.IsHermitian)
    (b : OrthonormalBasis (Finset (Fin M)) ℂ (Fock M)) {ε : Finset (Fin M) → ℝ}
    (hb : ∀ s, toFockCLM H (b s) = (ε s : ℂ) • b s)
    {Ψ : Fock M} {E : ℝ} (hΨ : toFockCLM H Ψ = (E : ℂ) • Ψ) {z : ℂ} (hz : 0 < z.im) :
    greenMat H Ψ z = greenFromRows ε E (fun i => b.repr (creOp i Ψ))
      (fun i => b.repr (annOp i Ψ)) z := by
  ext i j
  let w : Finset (Fin M) ⊕ Finset (Fin M) → ℂ := Sum.elim
    (fun s => star (b.repr (creOp i Ψ) s) * b.repr (creOp j Ψ) s)
    (fun s => b.repr (annOp i Ψ) s * star (b.repr (annOp j Ψ) s))
  let ω : Finset (Fin M) ⊕ Finset (Fin M) → ℝ :=
    Sum.elim (fun s => ε s - E) (fun s => E - ε s)
  change greenZ H Ψ i j z = _
  rw [greenZ_eq_sum_of_greenRet w ω _ hz, Fintype.sum_sum_type]
  · rfl
  · intro t ht
    rw [greenRet, ite_eq_left ht, _root_.add_apply, inner_add_right, Fintype.sum_sum_type]
    congr 1
    apply congrArg₂ (· + ·)
    · change inner ℂ Ψ (evol H (-t) (annOp i (evol H t (creOp j Ψ)))) = _
      rw [inner_evol_of_eigen hH hΨ, inner_annOp, inner_evol_rows b hb, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [w, ω]
      rw [show ∀ a x y : ℂ, Complex.exp x * (a * Complex.exp y) = a * Complex.exp (x + y)
        from fun a x y => by rw [Complex.exp_add]; ring]
      congr 2
      push_cast
      ring
    · change inner ℂ Ψ (creOp j (evol H (-t) (annOp i (evol H t Ψ)))) = _
      rw [inner_creOp, evol_apply_of_eigen hΨ, map_smul, map_smul, inner_smul_right,
        inner_evol_rows b hb, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [w, ω]
      rw [show ∀ a b x y : ℂ, Complex.exp x * (a * b * Complex.exp y) =
          b * a * Complex.exp (x + y) from fun a b x y => by rw [Complex.exp_add]; ring]
      congr 2
      push_cast
      ring

private theorem eigen_iff_rows {H : FockOp M} (hH : H.IsHermitian)
    (b : OrthonormalBasis (Finset (Fin M)) ℂ (Fock M)) {ε : Finset (Fin M) → ℝ}
    (hb : ∀ s, toFockCLM H (b s) = (ε s : ℂ) • b s) (v : Fock M) (E : ℝ) :
    toFockCLM H v = (E : ℂ) • v ↔ ∀ s, (ε s : ℂ) * b.repr v s = E * b.repr v s := by
  have act (s : Finset (Fin M)) : b.repr (toFockCLM H v) s = (ε s : ℂ) * b.repr v s := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left, (toFockCLM_isSelfAdjoint hH).adjoint_eq,
      hb, inner_smul_left, Complex.conj_ofReal]
  constructor
  · intro h s
    rw [← act, h, map_smul]; rfl
  · intro h
    apply b.repr.injective
    ext s
    rw [act, h, map_smul]; rfl

/-- Columns of a joint transition Gram matrix. Each ensemble member contributes its
initial vector and both kinds of single-particle excitations. -/
inductive GreenColumn (M : ℕ)
  | initial
  | particle (i : Fin M)
  | hole (i : Fin M)
  deriving DecidableEq, Fintype

/-- The physical vectors whose inner products constrain the spectral amplitudes. -/
noncomputable def GreenColumn.vector (Ψ : Fock M) : GreenColumn M → Fock M
  | .initial => Ψ
  | .particle i => creOp i Ψ
  | .hole i => annOp i Ψ

/-- Finite spectral certificate on a prescribed family. All columns in a particle-number
sector use the same coordinate system, including columns from different initial states. -/
def HasSectorGram {κ : Type*} (Ψ : κ → Fock M) (E : κ → ℝ)
    (ε : Finset (Fin M) → ℝ) (A : κ × GreenColumn M → Fock M) : Prop :=
  (∀ q, gram ℂ (fun c : κ × GreenColumn M => sectorRestrict q (c.2.vector (Ψ c.1))) =
    gram ℂ (fun c => sectorRestrict q (A c))) ∧
  ∀ k s, (ε s : ℂ) * A (k, .initial) s = E k * A (k, .initial) s

private theorem hasSectorGram_of_eigen {κ : Type*} {H : FockOp M} (hH : H.IsHermitian)
    (B : SectorFrame M) {ε : Finset (Fin M) → ℝ}
    (hb : ∀ s, toFockCLM H (B.basis s) = (ε s : ℂ) • B.basis s)
    (Ψ : κ → Fock M) (E : κ → ℝ) (he : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k) :
    HasSectorGram Ψ E ε (fun c => B.basis.repr (c.2.vector (Ψ c.1))) := by
  refine ⟨fun q => ?_, fun k => (eigen_iff_rows hH B.basis hb _ _).mp (he k)⟩
  ext i j
  simp [B.repr_local]

private theorem realize_sectorGram {κ : Type*} [Finite κ] {Ψ : κ → Fock M} {E : κ → ℝ}
    {ε : Finset (Fin M) → ℝ} {A : κ × GreenColumn M → Fock M} (h : HasSectorGram Ψ E ε A) :
    ∃ H : FockOp M, H.IsHermitian ∧ IsNumConserving H ∧
      (∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k) ∧ ∀ k z, 0 < z.im →
        greenMat H (Ψ k) z = greenFromRows ε (E k)
          (fun i => A (k, .particle i)) (fun i => A (k, .hole i)) z := by
  obtain ⟨B, hB⟩ := exists_sectorFrame_of_gram _ _ h.1
  obtain ⟨hH, hc, hb⟩ := B.hamiltonian_spec ε
  have initial (k : κ) : B.basis.repr (Ψ k) = A (k, .initial) := hB (k, .initial)
  have he (k : κ) := (eigen_iff_rows hH B.basis hb (Ψ k) (E k)).mpr (by
    rw [initial]; exact h.2 k)
  refine ⟨_, hH, hc, he, fun k z hz => ?_⟩
  rw [greenMat_eq_rows hH B.basis hb (he k) hz]
  have p (i : Fin M) : B.basis.repr (creOp i (Ψ k)) = A (k, .particle i) := hB (k, .particle i)
  have d (i : Fin M) : B.basis.repr (annOp i (Ψ k)) = A (k, .hole i) := hB (k, .hole i)
  simp_rw [p, d]

/-- Joint finite spectral data are necessary and sufficient for ensemble N-representability
at any filling. The certificate contains no Hamiltonian or eigenbasis. -/
theorem isNRepGreen_iff_sectorGram (N : ℕ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) :
    IsNRepGreen N G ↔ ∃ (n : ℕ) (w : Fin n → ℝ) (Ψ : Fin n → Fock M) (E : Fin n → ℝ)
      (ε : Finset (Fin M) → ℝ) (A : Fin n × GreenColumn M → Fock M),
      IsNEnsemble N w Ψ ∧ HasSectorGram Ψ E ε A ∧ ∀ z, 0 < z.im →
        G z = ∑ k, (w k : ℂ) • greenFromRows ε (E k)
          (fun i => A (k, .particle i)) (fun i => A (k, .hole i)) z := by
  constructor
  · rintro ⟨H, hH, hc, n, w, Ψ, E, hens, he, hG⟩
    obtain ⟨B, ε, hb⟩ := exists_sectorFrame_eigen hH hc
    refine ⟨n, w, Ψ, E, ε, _, hens, hasSectorGram_of_eigen hH B hb Ψ E he, fun z hz => ?_⟩
    rw [hG z hz, greenEns]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (greenMat_eq_rows hH B.basis hb (he k) hz)
  · rintro ⟨n, w, Ψ, E, ε, A, hens, h, hG⟩
    obtain ⟨H, hH, hc, he, hm⟩ := realize_sectorGram h
    exact ⟨H, hH, hc, n, w, Ψ, E, hens, he, fun z hz => by simp_rw [hG z hz, greenEns, hm _ z hz]⟩

/-- The one-state spectral criterion. All admissible real poles and dependent transition
columns are allowed. -/
theorem isNRepGreenPure_iff_sectorGram (N : ℕ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) :
    IsNRepGreenPure N G ↔ ∃ (Ψ : Fock M) (E : ℝ) (ε : Finset (Fin M) → ℝ)
      (A : Unit × GreenColumn M → Fock M), IsNState N Ψ ∧
      HasSectorGram (fun _ : Unit => Ψ) (fun _ => E) ε A ∧ ∀ z, 0 < z.im →
        G z = greenFromRows ε E (fun i => A ((), .particle i)) (fun i => A ((), .hole i)) z := by
  constructor
  · rintro ⟨H, hH, hc, Ψ, E, hN, he, hG⟩
    obtain ⟨B, ε, hb⟩ := exists_sectorFrame_eigen hH hc
    refine ⟨Ψ, E, ε, _, hN, hasSectorGram_of_eigen hH B hb _ _ (fun _ => he), fun z hz => ?_⟩
    exact (hG z hz).trans (greenMat_eq_rows hH B.basis hb he hz)
  · rintro ⟨Ψ, E, ε, A, hN, h, hG⟩
    obtain ⟨H, hH, hc, he, hm⟩ := realize_sectorGram h
    exact ⟨H, hH, hc, Ψ, E, hN, he (), fun z hz => (hG z hz).trans (hm () z hz).symm⟩

end QM.Green
