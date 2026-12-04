/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Scope.HK

/-!
# Pure-state representability in a degenerate ground space

## Main results

* `isGS_of_same_ensemble_density` transfers a pure ground state to a potential with an
  ensemble ground state of the same density.
* `centralDensity_not_isPureVRep` excludes pure-state representability at and around the
  equal-weight density when the compressed observables distinguish Hermitian matrices.
* `centralDensity_not_isPureVRep_of_real` gives the real-symmetric criterion for
  complex states and degeneracy at least three.
-/

namespace DFT.Scope

open Matrix Set RCLike
open scoped ComplexOrder

variable {𝕜 d m : Type*} [RCLike 𝕜] [Fintype d] [Fintype m] (S : Scope 𝕜 d m)

/-- The density of a pure ground state at some potential. -/
def IsPureVRep (ρ : m → ℝ) : Prop := ∃ v ψ, S.IsGS v ψ ∧ S.densPure ψ = ρ

/-- The density of an ensemble ground state at some potential. -/
def IsEnsVRep (ρ : m → ℝ) : Prop := ∃ v Γ, S.IsEnsGS v Γ ∧ S.dens Γ = ρ

/-- Weak Hohenberg–Kohn for a pure and an ensemble ground state. -/
theorem isGS_of_same_ensemble_density {v w : m → ℝ} {Γ : Matrix d d 𝕜} {ψ : d → 𝕜}
    (hΓ : S.IsEnsGS v Γ) (hψ : S.IsGS w ψ) (hρ : S.densPure ψ = S.dens Γ) :
    S.IsGS v ψ := by
  apply (S.isGS_iff_isEnsGS_pure v hψ.1).mpr
  exact (S.weak_hk_ens ((S.isGS_iff_isEnsGS_pure w hψ.1).mp hψ) hΓ
    ((S.dens_pure ψ).trans hρ)).1

/-- Within the degeneracy region at a fixed potential, failure of pure-state
representability persists in a relative neighbourhood. -/
theorem exists_ball_not_isPureVRep {v ρ : m → ℝ} (hρ : ¬ S.IsPureVRep ρ) :
    ∃ ε > 0, ∀ σ ∈ S.dens '' {Γ | S.IsEnsGS v Γ}, ‖σ - ρ‖ < ε → ¬ S.IsPureVRep σ := by
  let K := S.densPure '' {ψ | S.IsGS v ψ}
  have compact : IsCompact K :=
    (isCompact_unitVecs.inter_right (isClosed_eq (continuous_expv (S.ham v))
      (continuous_const (y := S.E v)))).image S.continuous_densPure
  have hout : ρ ∈ Kᶜ := fun ⟨ψ, hψ, he⟩ => hρ ⟨v, ψ, hψ, he⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp compact.isClosed.isOpen_compl ρ hout
  refine ⟨ε, hε, ?_⟩
  rintro σ ⟨Γ, hΓ, rfl⟩ hs ⟨w, ψ, hψ, he⟩
  apply hb (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  exact ⟨ψ, S.isGS_of_same_ensemble_density hΓ hψ he, he⟩

/-- An energy lower bound and a normalized positive matrix supported at that energy
certify both the variational energy and an ensemble ground state. -/
theorem isEnsGS_of_matrix_certificate [DecidableEq d] [Nonempty d] {v : m → ℝ} {e : ℝ}
    {Γ : Matrix d d 𝕜} (hlower : (S.ham v - (e : 𝕜) • 1).PosSemidef) (hΓ : Γ ∈ densMats)
    (hs : S.ham v * Γ = (e : 𝕜) • Γ) : S.E v = e ∧ S.IsEnsGS v Γ := by
  have ht : trv (S.ham v) Γ = e := by
    rw [trv, trace_mul_comm, hs, trace_smul, hΓ.2, smul_eq_mul, mul_one, ofReal_re]
  have he : S.E v = e := by
    apply le_antisymm ((S.E_le_trv v hΓ).trans_eq ht)
    apply le_csInf
    · exact ⟨_, _, single_mem_unitVecs (Classical.arbitrary d), rfl⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      have h := hlower.re_dotProduct_nonneg ψ
      change star ψ ⬝ᵥ ψ = 1 at hψ
      simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hψ,
        RCLike.smul_re, expv] using h
  exact ⟨he, hΓ, ht.trans he.symm⟩

private lemma trv_compress {g : ℕ} (U : Matrix d (Fin g) 𝕜) (B : Matrix d d 𝕜)
    (A : Matrix (Fin g) (Fin g) 𝕜) :
    trv (Uᴴ * B * U) A = trv B (U * A * Uᴴ) := by
  unfold trv
  simpa only [Matrix.mul_assoc] using congrArg re (trace_mul_cycle (A * Uᴴ) B U)

private theorem centralDensity_of_separation {v : m → ℝ} {g : ℕ} (hg : 0 < g)
    (U : Matrix d (Fin g) 𝕜) (hU : Uᴴ * U = 1)
    (heig : S.ham v * U = (S.E v : 𝕜) • U)
    (hspan : ∀ ψ, S.IsGS v ψ → ∃ c, U *ᵥ c = ψ)
    (hsep : ∀ c : Fin g → 𝕜,
      (fun i => trv (Uᴴ * S.B i * U) (vecMulVec c (star c))) ≠
        fun i => trv (Uᴴ * S.B i * U) ((g : 𝕜)⁻¹ • 1)) :
    let ρ := S.dens ((g : 𝕜)⁻¹ • (U * Uᴴ))
    S.IsEnsVRep ρ ∧ ¬ S.IsPureVRep ρ ∧
      ∃ ε > 0, ∀ σ ∈ S.dens '' {Γ | S.IsEnsGS v Γ}, ‖σ - ρ‖ < ε → ¬ S.IsPureVRep σ := by
  classical
  have hg₀ : (g : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Γ := (g : 𝕜)⁻¹ • (U * Uᴴ)
  have ht : Γ.trace = 1 := by
    simp [Γ, trace_smul, trace_mul_comm U, hU, hg₀]
  have hΓ : S.IsEnsGS v Γ := by
    refine ⟨⟨(posSemidef_self_mul_conjTranspose U).smul (by positivity), ht⟩, ?_⟩
    rw [trv, trace_mul_comm, show S.ham v * Γ = (S.E v : 𝕜) • Γ by
      dsimp only [Γ]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, heig, Matrix.smul_mul, smul_comm],
      trace_smul, ht, smul_eq_mul, mul_one, ofReal_re]
  have hexcl : ¬ S.IsPureVRep (S.dens Γ) := by
    rintro ⟨w, ψ, hψ, hρ⟩
    obtain ⟨c, rfl⟩ := hspan ψ (S.isGS_of_same_ensemble_density hΓ hψ hρ)
    apply hsep c
    funext i
    rw [trv_compress, trv_compress]
    simpa only [densPure, dens, Γ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trv_pure] using congrFun hρ i
  exact ⟨⟨v, Γ, hΓ, rfl⟩, hexcl, S.exists_ball_not_isPureVRep hexcl⟩

private lemma rank_central {K : Type*} [Field K] [CharZero K] {g : ℕ} (hg : 0 < g) :
    ((g : K)⁻¹ • (1 : Matrix (Fin g) (Fin g) K)).rank = g := by
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr
    (inv_ne_zero (Nat.cast_ne_zero.mpr hg.ne'))), rank_one, Fintype.card_fin]

/-- The equal-weight ground-space ensemble at a potential with degeneracy at least two
has a relatively open neighbourhood of non-pure-state v-representable densities if
the observables compressed to that ground space separate Hermitian matrices. -/
theorem centralDensity_not_isPureVRep {v : m → ℝ} {g : ℕ} (hg : 2 ≤ g)
    (U : Matrix d (Fin g) 𝕜) (hU : Uᴴ * U = 1)
    (heig : S.ham v * U = (S.E v : 𝕜) • U)
    (hspan : ∀ ψ, S.IsGS v ψ → ∃ c, U *ᵥ c = ψ)
    (hinj : InjOn (fun A : Matrix (Fin g) (Fin g) 𝕜 => fun i => trv (Uᴴ * S.B i * U) A)
      {A | A.IsHermitian}) :
    let ρ := S.dens ((g : 𝕜)⁻¹ • (U * Uᴴ))
    S.IsEnsVRep ρ ∧ ¬ S.IsPureVRep ρ ∧
      ∃ ε > 0, ∀ σ ∈ S.dens '' {Γ | S.IsEnsGS v Γ}, ‖σ - ρ‖ < ε → ¬ S.IsPureVRep σ := by
  apply S.centralDensity_of_separation (by omega) U hU heig hspan
  intro c he
  have heq := hinj (posSemidef_vecMulVec_self_star c).isHermitian
    (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (g : 𝕜)⁻¹)) he
  have hr := rank_vecMulVec_le c (star c)
  rw [heq, rank_central (by omega)] at hr
  omega

private lemma trv_ofReal {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (A : Matrix (Fin g) (Fin g) ℂ) :
    trv (T.map Complex.ofReal) A = trv T (A.map Complex.re) := by
  simp [trv, trace, Matrix.mul_apply, diag]

/-- With complex states and real compressed observables, separation on real symmetric
matrices suffices once the ground space has dimension at least three. -/
theorem centralDensity_not_isPureVRep_of_real (S : Scope ℂ d m) {v : m → ℝ} {g : ℕ} (hg : 3 ≤ g)
    (U : Matrix d (Fin g) ℂ) (hU : Uᴴ * U = 1)
    (heig : S.ham v * U = (S.E v : ℂ) • U)
    (hspan : ∀ ψ, S.IsGS v ψ → ∃ c, U *ᵥ c = ψ)
    (T : m → Matrix (Fin g) (Fin g) ℝ)
    (hreal : ∀ i, Uᴴ * S.B i * U = (T i).map Complex.ofReal)
    (hinj : InjOn (fun A : Matrix (Fin g) (Fin g) ℝ => fun i => trv (T i) A) {A | A.IsSymm}) :
    let ρ := S.dens ((g : ℂ)⁻¹ • (U * Uᴴ))
    S.IsEnsVRep ρ ∧ ¬ S.IsPureVRep ρ ∧
      ∃ ε > 0, ∀ σ ∈ S.dens '' {Γ | S.IsEnsGS v Γ}, ‖σ - ρ‖ < ε → ¬ S.IsPureVRep σ := by
  apply S.centralDensity_of_separation (by omega) U hU heig hspan
  intro c he
  let X : Matrix (Fin g) (Fin 2) ℝ := fun i => ![(c i).re, (c i).im]
  have hpure : (vecMulVec c (star c)).map Complex.re = X * Xᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, transpose_apply]
    simp [X, vecMulVec_apply, Complex.mul_re]
  have hcenter : (((g : ℂ)⁻¹ • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.re) =
      (g : ℝ)⁻¹ • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  have heq : X * Xᵀ = (g : ℝ)⁻¹ • 1 := by
    apply hinj (isSymm_mul_transpose_self X) (by simp [IsSymm])
    funext i
    simpa only [hreal, trv_ofReal, hpure, hcenter] using congrFun he i
  have hr : (X * Xᵀ).rank ≤ 2 := (rank_mul_le_left _ _).trans (rank_le_card_width X)
  rw [heq, rank_central (by omega)] at hr
  omega

end DFT.Scope
