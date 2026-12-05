/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Explicit
import QM.Green.HubbardSigma2

/-!
# The Hubbard dimer

Four modes `0 = 1↑`, `1 = 1↓`, `2 = 2↑`, `3 = 2↓`, hopping `-t` between the sites and on-site
interaction `U (n_{1↑} n_{1↓} + n_{2↑} n_{2↓})`, at half filling (`N = 2`). With `c = √(U² + 16t²)`
the two-particle ground state is `Ψ₀ = a (|{0,1}⟩ + |{2,3}⟩) + b (|{0,3}⟩ - |{1,2}⟩)`,
`a = 4t/𝒩`, `b = (U + c)/𝒩`, `𝒩² = 4c(c + U)`, with energy `E₀ = (U - c)/2`.

All computations are explicit on the 16 configurations: the Hamiltonian acts on a configuration by
`cre_mulVec_single`/`ann_mulVec_single`, and vector identities are checked entry by entry.

## Main results

* `isNGround_hubbardDimer` (**R4.1**): `Ψ₀` is a two-particle ground state (via an orthonormal
  eigenbasis of the two-particle sector and `le_re_inner_of_decomp`).
* `greenMat_hubbardDimer` (**R4.2**): `G = g_b P_b + g_a P_a` with four poles per spin and weights
  `½ ± 2t/c`.
* `selfEnergy_hubbardDimer`, `selfEnergy_hubbardDimer_not_static` (**R4.3**):
  `Σ = (U/2 + (U²/4)/(z - U/2 - 3t)) P_b + (U/2 + (U²/4)/(z - U/2 + 3t)) P_a`, not static for
  `U ≠ 0`.
* `tendsto_selfEnergy_hubbardDimer` (**R4.4**): `Σ_HF = U/2`, `Σ₂ = U²/4`.
* `isChemGap_hubbardDimer`, `hubbardDimer_green_determines_h` (**R4.5**): the charge gap, and C.1:
  the dimer's `G` determines the hopping among gapped Hamiltonians with the same interaction.
* `dimerV_eq_onsiteV`: `dimerV` is the on-site interaction `onsiteV` of `QM/Green/HubbardSigma2`
  (pairing `0 ↔ 1`, `2 ↔ 3`).
-/

namespace QM.Green.Dimer

open Matrix Complex QM.ManyBody

/-- The hopping pattern: `c_{1σ}† c_{2σ} + c_{2σ}† c_{1σ}`. -/
def hop : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The on-site interaction `U (n₀ n₁ + n₂ n₃)` as a pair matrix. -/
def dimerV (U : ℝ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun p q => if p = q ∧ (p = (0, 1) ∨ p = (1, 0) ∨ p = (2, 3) ∨ p = (3, 2)) then (U : ℂ) else 0

/-- The Hubbard dimer Hamiltonian `-t Σ_σ (c_{1σ}† c_{2σ} + h.c.) + U Σ_i n_{i↑} n_{i↓}`. -/
noncomputable def dimerH (t U : ℝ) : FockOp 4 := ham ((-(t : ℂ)) • hop) (dimerV U)

lemma dimerH_eq (t U : ℝ) : dimerH t U = ham ((-(t : ℂ)) • hop) (dimerV U) := rfl

/-- The dimer interaction is the on-site interaction pairing `0 ↔ 1` and `2 ↔ 3`. -/
lemma dimerV_eq_onsiteV (U : ℝ) : dimerV U = onsiteV U ![1, 0, 3, 2] := by
  funext x y
  obtain ⟨a, b⟩ := x
  fin_cases a <;> fin_cases b <;> simp [dimerV, onsiteV, and_comm]

lemma finset_fin_four (s : Finset (Fin 4)) :
    s ∈ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) := by
  revert s; decide

lemma twoBody_dimerV (U : ℝ) :
    twoBody (dimerV U) = ((U : ℂ) / 2) • (cre 0 * cre 1 * ann 1 * ann 0 +
      cre 1 * cre 0 * ann 0 * ann 1 + cre 2 * cre 3 * ann 3 * ann 2 +
      cre 3 * cre 2 * ann 2 * ann 3) := by
  simp only [twoBody, Fin.sum_univ_four, dimerV]
  simp (config := {decide := true}) only [ite_true, ite_false, zero_smul, add_zero, zero_add]
  rw [div_eq_inv_mul, ← smul_smul]
  simp only [smul_add]

/-- The action of the dimer Hamiltonian on a configuration. -/
lemma dimerH_mulVec_single (t U : ℝ) (s : Finset (Fin 4)) :
    dimerH t U *ᵥ Pi.single s 1 =
      (-(t : ℂ)) • (cre 0 *ᵥ (ann 2 *ᵥ Pi.single s 1) + cre 1 *ᵥ (ann 3 *ᵥ Pi.single s 1) +
        cre 2 *ᵥ (ann 0 *ᵥ Pi.single s 1) + cre 3 *ᵥ (ann 1 *ᵥ Pi.single s 1)) +
      ((U : ℂ) / 2) • (cre 0 *ᵥ (cre 1 *ᵥ (ann 1 *ᵥ (ann 0 *ᵥ Pi.single s 1))) +
        cre 1 *ᵥ (cre 0 *ᵥ (ann 0 *ᵥ (ann 1 *ᵥ Pi.single s 1))) +
        cre 2 *ᵥ (cre 3 *ᵥ (ann 3 *ᵥ (ann 2 *ᵥ Pi.single s 1))) +
        cre 3 *ᵥ (cre 2 *ᵥ (ann 2 *ᵥ (ann 3 *ᵥ Pi.single s 1)))) := by
  rw [dimerH, ham, twoBody_dimerV, add_mulVec, smul_mulVec]
  simp only [oneBody, Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Fin.sum_univ_four, hop, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
    cons_val_three, empty_val', cons_val_fin_one, head_cons, tail_cons, zero_smul, one_smul,
    zero_add, add_zero, head_fin_const, Matrix.add_mulVec, smul_add, Matrix.smul_apply, smul_eq_mul,
    mul_zero, mul_one]

/-- The configuration vector `|s⟩`. -/
noncomputable abbrev cfg (s : Finset (Fin 4)) : Finset (Fin 4) → ℂ := Pi.single s 1

/-- The (unnormalized) singlet `a (|{0,1}⟩ + |{2,3}⟩) + b (|{0,3}⟩ - |{1,2}⟩)`. -/
noncomputable def singlet (a b : ℝ) : Finset (Fin 4) → ℂ :=
  (a : ℂ) • cfg {0, 1} + (a : ℂ) • cfg {2, 3} + (b : ℂ) • cfg {0, 3} - (b : ℂ) • cfg {1, 2}

/-- Evaluating a vector equation on two modes' worth of configurations, entry by entry. -/
lemma funext_fin_four {v w : Finset (Fin 4) → ℂ}
    (h : ∀ u ∈ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))),
      v u = w u) : v = w :=
  funext fun u => h u (finset_fin_four u)

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 1000000 in
-- the 16 configurations times the 8 terms of `H` make this a long but mechanical computation
lemma dimerH_mulVec_singlet {t U a b c : ℝ} (h1 : (U + c) * a = 4 * t * b)
    (h3 : 4 * t * a = (c - U) * b) :
    dimerH t U *ᵥ singlet a b = (((U - c) / 2 : ℝ) : ℂ) • singlet a b := by
  have h1c : ((U : ℂ) + c) * a = 4 * t * b := by exact_mod_cast h1
  have h3c : 4 * (t : ℂ) * a = (c - U) * b := by exact_mod_cast h3
  simp only [singlet, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dimerH_mulVec_single]
  simp (config := {decide := true}) only [ann_mulVec_single, cre_mulVec_single, ite_true,
    ite_false, Matrix.mulVec_smul, Matrix.mulVec_zero, smul_zero, zero_add, add_zero, cfg]
  apply funext_fin_four
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro u (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
  simp (config := {decide := true}) [Pi.single_apply, jwSign, below] <;>
  first | linear_combination (1 / 2 : ℂ) * h1c | linear_combination (-1 / 2 : ℂ) * h3c |
    linear_combination (1 / 2 : ℂ) * h3c

/-- The three-particle eigenvectors `r (∓|{0,1,2}⟩ + |{0,2,3}⟩)`, `r (∓|{0,1,3}⟩ + |{1,2,3}⟩)`
(energies `U - t`, `U - t`, `U + t`, `U + t`). -/
noncomputable def phiVec (r : ℝ) : Fin 4 → Finset (Fin 4) → ℂ :=
  ![(r : ℂ) • (-cfg {0, 1, 2} + cfg {0, 2, 3}), (r : ℂ) • (-cfg {0, 1, 3} + cfg {1, 2, 3}),
    (r : ℂ) • (cfg {0, 1, 2} + cfg {0, 2, 3}), (r : ℂ) • (cfg {0, 1, 3} + cfg {1, 2, 3})]

/-- The one-particle eigenvectors `r (±|{0}⟩ + |{2}⟩)`, `r (±|{1}⟩ + |{3}⟩)`
(energies `-t`, `-t`, `t`, `t`). -/
noncomputable def chiVec (r : ℝ) : Fin 4 → Finset (Fin 4) → ℂ :=
  ![(r : ℂ) • (cfg {0} + cfg {2}), (r : ℂ) • (cfg {1} + cfg {3}),
    (r : ℂ) • (-cfg {0} + cfg {2}), (r : ℂ) • (-cfg {1} + cfg {3})]

/-- Three-particle energies. -/
def phiE (t U : ℝ) : Fin 4 → ℝ := ![U - t, U - t, U + t, U + t]

/-- One-particle energies. -/
def chiE (t : ℝ) : Fin 4 → ℝ := ![-t, -t, t, t]

section Eigen

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 1000000

/-- A tactic block: expand `H` on the configurations, then compare all 16 entries. -/
macro "dimer_compute" : tactic => `(tactic| (
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sub,
    dimerH_mulVec_single];
  simp (config := {decide := true}) only [ann_mulVec_single, cre_mulVec_single, ite_true,
    ite_false, Matrix.mulVec_smul, Matrix.mulVec_zero, smul_zero, zero_add, add_zero, cfg];
  apply funext_fin_four;
  simp only [Finset.mem_insert, Finset.mem_singleton];
  intro u hu;
  rcases hu with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
  simp (config := {decide := true}) [Pi.single_apply, jwSign, below]))

lemma dimerH_mulVec_phi (t U r : ℝ) (k : Fin 4) :
    dimerH t U *ᵥ phiVec r k = ((phiE t U k : ℝ) : ℂ) • phiVec r k := by
  fin_cases k <;>
  simp only [phiVec, phiE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
    cons_val_one, head_cons, tail_cons, cons_val_two, cons_val_three] <;>
  dimer_compute <;> ring

lemma dimerH_mulVec_chi (t U r : ℝ) (k : Fin 4) :
    dimerH t U *ᵥ chiVec r k = ((chiE t k : ℝ) : ℂ) • chiVec r k := by
  fin_cases k <;>
  simp only [chiVec, chiE, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
    cons_val_one, head_cons, tail_cons, cons_val_two, cons_val_three] <;>
  dimer_compute <;> ring

end Eigen

/-- The coefficients of `c_j† Ψ₀` in the three-particle eigenvectors. -/
noncomputable def alpha (a b r : ℝ) : Fin 4 → Fin 4 → ℂ := fun j k => (r : ℂ) *
  !![(a + b : ℂ), 0, a - b, 0; 0, a + b, 0, a - b; -(a + b), 0, a - b, 0; 0, -(a + b), 0, a - b] j k

/-- The coefficients of `c_i Ψ₀` in the one-particle eigenvectors. -/
noncomputable def beta (a b r : ℝ) : Fin 4 → Fin 4 → ℂ := fun i l => (r : ℂ) *
  !![(0 : ℂ), a + b, 0, b - a; -(a + b), 0, a - b, 0; 0, a + b, 0, a - b; -(a + b), 0, b - a, 0] i l

section Decomp

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 1000000

/-- A tactic block: expand creation/annihilation operators on configurations, compare entries. -/
macro "fock_compute" : tactic => `(tactic| (
  simp (config := {decide := true}) only [ann_mulVec_single, cre_mulVec_single, ite_true,
    ite_false, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_neg, smul_zero, zero_add, add_zero, cfg];
  apply funext_fin_four;
  simp only [Finset.mem_insert, Finset.mem_singleton];
  intro u hu;
  rcases hu with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
  simp (config := {decide := true}) [Pi.single_apply, jwSign, below]))

lemma cre_mulVec_singlet {a b r : ℝ} (hr : 2 * r * r = 1) (j : Fin 4) :
    cre j *ᵥ singlet a b = ∑ k, alpha a b r j k • phiVec r k := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  fin_cases j <;>
  simp only [singlet, alpha, phiVec, Fin.sum_univ_four, of_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cons_val_zero, cons_val_one, head_cons, tail_cons, cons_val_two,
    cons_val_three, cons_val', empty_val', cons_val_fin_one, head_fin_const] <;>
  fock_compute <;>
  first | ring1 | linear_combination (a : ℂ) * hrc | linear_combination (b : ℂ) * hrc |
    linear_combination (-(a : ℂ)) * hrc | linear_combination (-(b : ℂ)) * hrc

lemma ann_mulVec_singlet {a b r : ℝ} (hr : 2 * r * r = 1) (i : Fin 4) :
    ann i *ᵥ singlet a b = ∑ l, beta a b r i l • chiVec r l := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  fin_cases i <;>
  simp only [singlet, beta, chiVec, Fin.sum_univ_four, of_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, cons_val_zero, cons_val_one, head_cons, tail_cons, cons_val_two,
    cons_val_three, cons_val', empty_val', cons_val_fin_one, head_fin_const] <;>
  fock_compute <;>
  first | ring1 | linear_combination (a : ℂ) * hrc | linear_combination (b : ℂ) * hrc |
    linear_combination (-(a : ℂ)) * hrc | linear_combination (-(b : ℂ)) * hrc

end Decomp

/-! ### Fock-space vectors -/

/-- The ground state as a Fock vector. -/
noncomputable def psi0 (a b : ℝ) : Fock 4 := WithLp.toLp 2 (singlet a b)

/-- The three-particle eigenvectors as Fock vectors. -/
noncomputable def phi (r : ℝ) (k : Fin 4) : Fock 4 := WithLp.toLp 2 (phiVec r k)

/-- The one-particle eigenvectors as Fock vectors. -/
noncomputable def chi (r : ℝ) (l : Fin 4) : Fock 4 := WithLp.toLp 2 (chiVec r l)

section Orthonormal

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 1000000

lemma inner_toLp (v w : Finset (Fin 4) → ℂ) :
    inner ℂ (WithLp.toLp 2 v : Fock 4) (WithLp.toLp 2 w) = w ⬝ᵥ star v := rfl

lemma orthonormal_phi {r : ℝ} (hr : 2 * r * r = 1) : Orthonormal ℂ (phi r) := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  rw [orthonormal_iff_ite]
  intro k l
  simp only [phi, inner_toLp]
  fin_cases k <;> fin_cases l <;>
  simp (config := {decide := true}) [phiVec, cfg, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg,
    single_dotProduct, Pi.single_apply, star_add, star_smul, star_neg] <;>
  linear_combination hrc

lemma orthonormal_chi {r : ℝ} (hr : 2 * r * r = 1) : Orthonormal ℂ (chi r) := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  rw [orthonormal_iff_ite]
  intro k l
  simp only [chi, inner_toLp]
  fin_cases k <;> fin_cases l <;>
  simp (config := {decide := true}) [chiVec, cfg, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg,
    single_dotProduct, Pi.single_apply, star_add, star_smul, star_neg] <;>
  linear_combination hrc

end Orthonormal

/-! ### The Green's function -/

section Green

variable {t U a b c r : ℝ} (h1 : (U + c) * a = 4 * t * b) (h3 : 4 * t * a = (c - U) * b)
  (hr : 2 * r * r = 1)

include h1 h3 in
lemma dimerH_psi0 : toFockCLM (dimerH t U) (psi0 a b) = (((U - c) / 2 : ℝ) : ℂ) • psi0 a b := by
  rw [psi0, toEuclideanCLM_toLp, dimerH_mulVec_singlet h1 h3, WithLp.toLp_smul]

lemma dimerH_phi (k : Fin 4) :
    toFockCLM (dimerH t U) (phi r k) = ((phiE t U k : ℝ) : ℂ) • phi r k := by
  rw [phi, toEuclideanCLM_toLp, dimerH_mulVec_phi, WithLp.toLp_smul]

lemma dimerH_chi (l : Fin 4) :
    toFockCLM (dimerH t U) (chi r l) = ((chiE t l : ℝ) : ℂ) • chi r l := by
  rw [chi, toEuclideanCLM_toLp, dimerH_mulVec_chi, WithLp.toLp_smul]

include hr in
lemma creOp_psi0 (j : Fin 4) : creOp j (psi0 a b) = ∑ k, alpha a b r j k • phi r k := by
  rw [creOp, psi0, toEuclideanCLM_toLp, cre_mulVec_singlet hr, WithLp.toLp_sum]
  simp only [WithLp.toLp_smul, phi]

include hr in
lemma annOp_psi0 (i : Fin 4) : annOp i (psi0 a b) = ∑ l, beta a b r i l • chi r l := by
  rw [annOp, psi0, toEuclideanCLM_toLp, ann_mulVec_singlet hr, WithLp.toLp_sum]
  simp only [WithLp.toLp_smul, chi]

lemma dimerH_isHermitian (t U : ℝ) : (dimerH t U).IsHermitian := by
  have hh : ((-(t : ℂ)) • hop).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hop, Complex.conj_ofReal]
  refine (oneBody_isHermitian hh).add ?_
  rw [twoBody_dimerV, IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_add,
    conjTranspose_add]
  simp only [← star_eq_conjTranspose, star_div₀, Complex.star_def, Complex.conj_ofReal, map_ofNat,
    mul_assoc]
  simp only [star_mul, Green.star_ann, Green.star_cre, mul_assoc]

include h1 h3 hr in
/-- The site-basis Lehmann form of the dimer Green's function. -/
theorem greenMat_dimer_sites {z : ℂ} (hz : 0 < z.im) :
    greenMat (dimerH t U) (psi0 a b) z =
      (∑ k, (z - ((phiE t U k - (U - c) / 2 : ℝ) : ℂ))⁻¹ •
        vecMulVec (fun i => star (alpha a b r i k)) (fun j => alpha a b r j k)) +
      ∑ l, (z - (((U - c) / 2 - chiE t l : ℝ) : ℂ))⁻¹ •
        vecMulVec (fun i => beta a b r i l) (fun j => star (beta a b r j l)) :=
  greenMat_of_decomp (dimerH_isHermitian t U) (dimerH_psi0 h1 h3) (orthonormal_phi hr) dimerH_phi
    (creOp_psi0 hr) (orthonormal_chi hr) dimerH_chi (annOp_psi0 hr) hz

end Green

/-! ### The bonding/antibonding form -/

/-- The bonding (`b`) and antibonding (`a`) orbitals for each spin. -/
noncomputable def bUp (r : ℝ) : Fin 4 → ℂ := ![(r : ℂ), 0, r, 0]
noncomputable def bDn (r : ℝ) : Fin 4 → ℂ := ![0, (r : ℂ), 0, r]
noncomputable def aUp (r : ℝ) : Fin 4 → ℂ := ![(r : ℂ), 0, -r, 0]
noncomputable def aDn (r : ℝ) : Fin 4 → ℂ := ![0, (r : ℂ), 0, -r]

/-- The projector on the two bonding orbitals. -/
noncomputable def projB (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  vecMulVec (bUp r) (star (bUp r)) + vecMulVec (bDn r) (star (bDn r))

/-- The projector on the two antibonding orbitals. -/
noncomputable def projA (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  vecMulVec (aUp r) (star (aUp r)) + vecMulVec (aDn r) (star (aDn r))

/-- The bonding Green's function `w₊/(z - (E₀ + t)) + w₋/(z - (U + t - E₀))`. -/
noncomputable def gB (t U c wp wm : ℝ) (z : ℂ) : ℂ :=
  (wp : ℂ) / (z - (((U - c) / 2 + t : ℝ) : ℂ)) + (wm : ℂ) / (z - (((U + c) / 2 + t : ℝ) : ℂ))

/-- The antibonding Green's function `w₋/(z - (E₀ - t)) + w₊/(z - (U - t - E₀))`. -/
noncomputable def gA (t U c wp wm : ℝ) (z : ℂ) : ℂ :=
  (wm : ℂ) / (z - (((U - c) / 2 - t : ℝ) : ℂ)) + (wp : ℂ) / (z - (((U + c) / 2 - t : ℝ) : ℂ))

section Bond

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 2000000

variable {t U a b c r : ℝ} (h1 : (U + c) * a = 4 * t * b) (h3 : 4 * t * a = (c - U) * b)
  (hr : 2 * r * r = 1)

include h1 h3 hr in
/-- **R4.2 (abstract form)**: `G = g_b P_b + g_a P_a` with weights `(a ± b)²`. -/
theorem greenMat_dimer_bond {z : ℂ} (hz : 0 < z.im) :
    greenMat (dimerH t U) (psi0 a b) z =
      gB t U c ((a + b) ^ 2) ((a - b) ^ 2) z • projB r +
        gA t U c ((a + b) ^ 2) ((a - b) ^ 2) z • projA r := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  rw [greenMat_dimer_sites h1 h3 hr hz]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, smul_eq_mul,
    Fin.sum_univ_four, Pi.star_apply, projB, projA]
  fin_cases i <;> fin_cases j <;>
  simp [alpha, beta, phiE, chiE, bUp, bDn, aUp, aDn, gB, gA, Complex.conj_ofReal,
    div_eq_mul_inv] <;>
  push_cast <;> ring

end Bond

/-! ### The concrete parameters -/

section Params

variable (t U : ℝ)

/-- `c = √(U² + 16t²)`. -/
noncomputable def cD : ℝ := Real.sqrt (U ^ 2 + 16 * t ^ 2)
/-- The normalization `𝒩 = √(4c(c + U))`. -/
noncomputable def nD : ℝ := Real.sqrt (4 * cD t U * (cD t U + U))
/-- `a = 4t/𝒩`. -/
noncomputable def aD : ℝ := 4 * t / nD t U
/-- `b = (U + c)/𝒩`. -/
noncomputable def bD : ℝ := (U + cD t U) / nD t U
/-- `r = 1/√2`. -/
noncomputable def rD : ℝ := (Real.sqrt 2)⁻¹

variable {t U}

lemma cD_sq : cD t U ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)

lemma cD_pos (ht : t ≠ 0) : 0 < cD t U := Real.sqrt_pos.mpr (by positivity)

lemma abs_lt_cD (ht : t ≠ 0) : |U| < cD t U := by
  rw [cD, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [pow_pos (sq_pos_of_ne_zero ht) 1])

lemma two_abs_t_lt_cD (ht : t ≠ 0) : 2 * |t| < cD t U := by
  have h0 := cD_pos (U := U) ht
  have hsq : (2 * |t|) ^ 2 < cD t U ^ 2 := by
    rw [cD_sq, mul_pow, sq_abs]; nlinarith [sq_pos_of_ne_zero ht, sq_nonneg U]
  nlinarith [abs_nonneg t]

lemma cD_add_pos (ht : t ≠ 0) : 0 < cD t U + U := by
  have := abs_lt_cD (U := U) ht; have := neg_abs_le U; linarith

lemma nD_pos (ht : t ≠ 0) : 0 < nD t U :=
  Real.sqrt_pos.mpr (by have := cD_pos (U := U) ht; have := cD_add_pos (U := U) ht; positivity)

lemma nD_sq (ht : t ≠ 0) : nD t U ^ 2 = 4 * cD t U * (cD t U + U) :=
  Real.sq_sqrt (by have := cD_pos (U := U) ht; have := cD_add_pos (U := U) ht; positivity)

lemma rD_rel : 2 * rD * rD = 1 := by
  rw [rD, mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma rel1 (ht : t ≠ 0) : (U + cD t U) * aD t U = 4 * t * bD t U := by
  have := (nD_pos (U := U) ht).ne'
  rw [aD, bD]; field_simp

lemma rel3 (ht : t ≠ 0) : 4 * t * aD t U = (cD t U - U) * bD t U := by
  have := (nD_pos (U := U) ht).ne'
  rw [aD, bD]; field_simp; nlinarith [cD_sq (t := t) (U := U)]

lemma ab_norm (ht : t ≠ 0) : aD t U ^ 2 + bD t U ^ 2 = 1 / 2 := by
  have hn := nD_sq (U := U) ht
  have hpos := (nD_pos (U := U) ht).ne'
  have hc := cD_pos (U := U) ht
  have hcu := (cD_add_pos (U := U) ht).ne'
  rw [aD, bD, div_pow, div_pow, hn]
  field_simp
  nlinarith [cD_sq (t := t) (U := U)]

lemma ab_prod (ht : t ≠ 0) : aD t U * bD t U = t / cD t U := by
  have hn := nD_sq (U := U) ht
  have hpos := (nD_pos (U := U) ht).ne'
  have hc := (cD_pos (U := U) ht).ne'
  have hcu := (cD_add_pos (U := U) ht).ne'
  rw [aD, bD, div_mul_div_comm, ← sq, hn]
  field_simp
  ring

lemma weight_plus (ht : t ≠ 0) : (aD t U + bD t U) ^ 2 = 1 / 2 + 2 * t / cD t U := by
  have h1 := ab_norm (U := U) ht; have h2 := ab_prod (U := U) ht
  rw [mul_div_assoc, ← h2]; linear_combination h1

lemma weight_minus (ht : t ≠ 0) : (aD t U - bD t U) ^ 2 = 1 / 2 - 2 * t / cD t U := by
  have h1 := ab_norm (U := U) ht; have h2 := ab_prod (U := U) ht
  rw [mul_div_assoc, ← h2]; linear_combination h1

end Params

/-- **R4.2 (Green's function of the Hubbard dimer)**: for `t ≠ 0`, any `U`, and `Im z > 0`,
`G(z) = g_b(z) P_b + g_a(z) P_a` with `g_b = (½ + 2t/c)/(z - (U/2 + t - c/2)) +
(½ - 2t/c)/(z - (U/2 + t + c/2))` and `g_a = (½ - 2t/c)/(z - (U/2 - t - c/2)) +
(½ + 2t/c)/(z - (U/2 - t + c/2))`. -/
theorem greenMat_hubbardDimer {t U : ℝ} (ht : t ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    greenMat (dimerH t U) (psi0 (aD t U) (bD t U)) z =
      gB t U (cD t U) (1 / 2 + 2 * t / cD t U) (1 / 2 - 2 * t / cD t U) z • projB rD +
        gA t U (cD t U) (1 / 2 + 2 * t / cD t U) (1 / 2 - 2 * t / cD t U) z • projA rD := by
  rw [greenMat_dimer_bond (rel1 ht) (rel3 ht) rD_rel hz, weight_plus ht, weight_minus ht]

/-! ### The self-energy (R4.3) -/

section SelfEnergy

variable {r : ℝ} (hr : 2 * r * r = 1)
include hr

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 1000000 in
lemma proj_algebra :
    projB r + projA r = 1 ∧ projB r * projB r = projB r ∧ projA r * projA r = projA r ∧
      projB r * projA r = 0 ∧ projA r * projB r = 0 ∧ hop = projB r - projA r := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;>
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, projB,
    projA, vecMulVec_apply, Pi.star_apply] <;>
  fin_cases i <;> fin_cases j <;>
  simp [bUp, bDn, aUp, aDn, hop, Complex.conj_ofReal, one_apply] <;>
  first | ring1 | linear_combination hrc | linear_combination (-1 : ℂ) * hrc |
    linear_combination (r : ℂ) ^ 2 * hrc | linear_combination (-(r : ℂ) ^ 2) * hrc

/-- The inverse of `g_b P_b + g_a P_a`. -/
lemma inv_proj_comb {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x • projB r + y • projA r)⁻¹ = x⁻¹ • projB r + y⁻¹ • projA r := by
  obtain ⟨hPQ, hPP, hQQ, hPQ0, hQP0, -⟩ := proj_algebra hr
  refine Matrix.inv_eq_right_inv ?_
  simp only [add_mul, mul_add, smul_mul_smul_comm, hPP, hQQ, hPQ0, hQP0, smul_zero, add_zero,
    zero_add, mul_inv_cancel₀ hx, mul_inv_cancel₀ hy, one_smul, hPQ]

end SelfEnergy

/-- The bonding self-energy `U/2 + (U²/4)/(z - (U/2 + 3t))`. -/
noncomputable def sigB (t U : ℝ) (z : ℂ) : ℂ :=
  (U : ℂ) / 2 + ((U : ℂ) ^ 2 / 4) / (z - ((U / 2 + 3 * t : ℝ) : ℂ))

/-- The antibonding self-energy `U/2 + (U²/4)/(z - (U/2 - 3t))`. -/
noncomputable def sigA (t U : ℝ) (z : ℂ) : ℂ :=
  (U : ℂ) / 2 + ((U : ℂ) ^ 2 / 4) / (z - ((U / 2 - 3 * t : ℝ) : ℂ))

lemma sub_ofReal_ne_zero {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - (x : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

/-- The scalar identities behind R4.3. -/
lemma gB_eq {t U c wp wm : ℝ} (hw : wp + wm = 1) (hd : (wp - wm) * c = 4 * t)
    {z : ℂ} (hz : 0 < z.im) :
    gB t U c wp wm z = (z - ((U / 2 + 3 * t : ℝ) : ℂ)) /
      ((z - (((U - c) / 2 + t : ℝ) : ℂ)) * (z - (((U + c) / 2 + t : ℝ) : ℂ))) := by
  have h1 := sub_ofReal_ne_zero hz ((U - c) / 2 + t)
  have h2 := sub_ofReal_ne_zero hz ((U + c) / 2 + t)
  have hwc : (wp : ℂ) + wm = 1 := by exact_mod_cast hw
  have hdc : ((wp : ℂ) - wm) * c = 4 * t := by exact_mod_cast hd
  rw [gB, div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  push_cast
  linear_combination (z - (U / 2 + t) ) * (z - ((U - c) / 2 + t)) * (z - ((U + c) / 2 + t)) * hwc -
    (1 / 2 : ℂ) * (z - ((U - c) / 2 + t)) * (z - ((U + c) / 2 + t)) * hdc

lemma gA_eq {t U c wp wm : ℝ} (hw : wp + wm = 1) (hd : (wp - wm) * c = 4 * t)
    {z : ℂ} (hz : 0 < z.im) :
    gA t U c wp wm z = (z - ((U / 2 - 3 * t : ℝ) : ℂ)) /
      ((z - (((U - c) / 2 - t : ℝ) : ℂ)) * (z - (((U + c) / 2 - t : ℝ) : ℂ))) := by
  have h1 := sub_ofReal_ne_zero hz ((U - c) / 2 - t)
  have h2 := sub_ofReal_ne_zero hz ((U + c) / 2 - t)
  have hwc : (wp : ℂ) + wm = 1 := by exact_mod_cast hw
  have hdc : ((wp : ℂ) - wm) * c = 4 * t := by exact_mod_cast hd
  rw [gA, div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  push_cast
  linear_combination (z - (U / 2 - t)) * (z - ((U - c) / 2 - t)) * (z - ((U + c) / 2 - t)) * hwc +
    (1 / 2 : ℂ) * (z - ((U - c) / 2 - t)) * (z - ((U + c) / 2 - t)) * hdc

lemma sigB_eq {t U c : ℝ} (hc : c ^ 2 = U ^ 2 + 16 * t ^ 2) {z : ℂ} (hz : 0 < z.im) :
    sigB t U z = z + t - ((z - ((U / 2 + 3 * t : ℝ) : ℂ)) /
      ((z - (((U - c) / 2 + t : ℝ) : ℂ)) * (z - (((U + c) / 2 + t : ℝ) : ℂ))))⁻¹ := by
  have h0 := sub_ofReal_ne_zero hz (U / 2 + 3 * t)
  have hcc : (c : ℂ) ^ 2 = U ^ 2 + 16 * t ^ 2 := by exact_mod_cast hc
  rw [inv_div, sigB]
  push_cast at h0 ⊢
  have hwinv : (z - (U / 2 + 3 * t)) * (z - (U / 2 + 3 * t))⁻¹ = 1 := mul_inv_cancel₀ h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (z - U / 2 + t) * hwinv - ((z - (U / 2 + 3 * t))⁻¹ / 4) * hcc

lemma sigA_eq {t U c : ℝ} (hc : c ^ 2 = U ^ 2 + 16 * t ^ 2) {z : ℂ} (hz : 0 < z.im) :
    sigA t U z = z - t - ((z - ((U / 2 - 3 * t : ℝ) : ℂ)) /
      ((z - (((U - c) / 2 - t : ℝ) : ℂ)) * (z - (((U + c) / 2 - t : ℝ) : ℂ))))⁻¹ := by
  have h0 := sub_ofReal_ne_zero hz (U / 2 - 3 * t)
  have hcc : (c : ℂ) ^ 2 = U ^ 2 + 16 * t ^ 2 := by exact_mod_cast hc
  rw [inv_div, sigA]
  push_cast at h0 ⊢
  have hwinv : (z - (U / 2 - 3 * t)) * (z - (U / 2 - 3 * t))⁻¹ = 1 := mul_inv_cancel₀ h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (z - U / 2 - t) * hwinv - ((z - (U / 2 - 3 * t))⁻¹ / 4) * hcc

/-- **R4.3 (the self-energy of the Hubbard dimer)**: for `t ≠ 0` and `Im z > 0`,
`Σ(z) = (U/2 + (U²/4)/(z - (U/2 + 3t))) P_b + (U/2 + (U²/4)/(z - (U/2 - 3t))) P_a`. -/
theorem selfEnergy_hubbardDimer {t U : ℝ} (ht : t ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    selfEnergy ((-(t : ℂ)) • hop) (greenMat (dimerH t U) (psi0 (aD t U) (bD t U))) z =
      sigB t U z • projB rD + sigA t U z • projA rD := by
  set c := cD t U with hcdef
  have hc : c ^ 2 = U ^ 2 + 16 * t ^ 2 := cD_sq
  have hc0 : c ≠ 0 := (cD_pos ht).ne'
  have hw : (1 / 2 + 2 * t / c) + (1 / 2 - 2 * t / c) = 1 := by ring
  have hd : ((1 / 2 + 2 * t / c) - (1 / 2 - 2 * t / c)) * c = 4 * t := by field_simp; ring
  have eB := gB_eq (U := U) hw hd hz
  have eA := gA_eq (U := U) hw hd hz
  have nz : ∀ x y w : ℝ, (z - (x : ℂ)) / ((z - (y : ℂ)) * (z - (w : ℂ))) ≠ 0 := fun x y w =>
    div_ne_zero (sub_ofReal_ne_zero hz x)
      (mul_ne_zero (sub_ofReal_ne_zero hz y) (sub_ofReal_ne_zero hz w))
  obtain ⟨hPQ, -, -, -, -, hhop⟩ := proj_algebra rD_rel
  rw [selfEnergy, greenMat_hubbardDimer ht hz, eB, eA, inv_proj_comb rD_rel (nz _ _ _) (nz _ _ _),
    hhop, sigB_eq hc hz, sigA_eq hc hz, ← hPQ]
  module

/-! ### R4.3: the self-energy is dynamical; R4.4: its moments -/

lemma proj_mulVec_bUp {r : ℝ} (hr : 2 * r * r = 1) :
    projB r *ᵥ bUp r = bUp r ∧ projA r *ᵥ bUp r = 0 := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  constructor <;> ext i <;>
  simp only [projB, projA, mulVec, dotProduct, Matrix.add_apply, vecMulVec_apply,
    Fin.sum_univ_four, Pi.star_apply, Pi.zero_apply] <;>
  fin_cases i <;> simp [bUp, bDn, aUp, aDn, Complex.conj_ofReal] <;>
  first | ring1 | linear_combination (r : ℂ) * hrc

/-- **R4.3 (the dimer self-energy is not static)**: for `t ≠ 0` and `U ≠ 0`, `Σ(z)` is not constant
on the upper half plane. (Contrast R3.1: a pure two-mode state has a static self-energy.) -/
theorem selfEnergy_hubbardDimer_not_static {t U : ℝ} (ht : t ≠ 0) (hU : U ≠ 0) :
    ¬ ∃ S : Matrix (Fin 4) (Fin 4) ℂ, ∀ z : ℂ, 0 < z.im →
      selfEnergy ((-(t : ℂ)) • hop) (greenMat (dimerH t U) (psi0 (aD t U) (bD t U))) z = S := by
  rintro ⟨S, hS⟩
  obtain ⟨hB, hA⟩ := proj_mulVec_bUp rD_rel
  have hr0 : (rD : ℂ) ≠ 0 := by
    have : rD ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    exact_mod_cast this
  have hval : ∀ z : ℂ, 0 < z.im → sigB t U z * rD = (S *ᵥ bUp rD) 0 := by
    intro z hz
    rw [← hS z hz, selfEnergy_hubbardDimer ht hz, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hB, hA, smul_zero, add_zero]
    simp [bUp]
  have e : ∀ y : ℂ,
      sigB t U (((U / 2 + 3 * t : ℝ) : ℂ) + y) = (U : ℂ) / 2 + ((U : ℂ) ^ 2 / 4) / y :=
    fun y => by rw [sigB, add_sub_cancel_left]
  have h1 := hval (((U / 2 + 3 * t : ℝ) : ℂ) + I) (by simp)
  have h2 := hval (((U / 2 + 3 * t : ℝ) : ℂ) + 2 * I) (by simp)
  rw [← h2, e, e] at h1
  have h3 := add_left_cancel (mul_right_cancel₀ hr0 h1)
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  rw [div_eq_div_iff hI (mul_ne_zero two_ne_zero hI)] at h3
  have hU2 : (U : ℂ) ^ 2 = 0 := by
    have : (U : ℂ) ^ 2 * I = 0 := by linear_combination 4 * h3
    exact (mul_eq_zero.mp this).resolve_right hI
  exact hU (by exact_mod_cast (pow_eq_zero_iff two_ne_zero).mp hU2)

open Filter Topology in
/-- **R4.4 (moments)**: `Σ(iη) → Σ_HF = U/2` and `iη (Σ(iη) - U/2) → Σ₂ = U²/4 = U² n(1 - n)` with
`n = ½`. -/
theorem tendsto_selfEnergy_hubbardDimer {t U : ℝ} (ht : t ≠ 0) :
    Tendsto (fun η : ℝ => selfEnergy ((-(t : ℂ)) • hop)
        (greenMat (dimerH t U) (psi0 (aD t U) (bD t U))) (I * η)) atTop
        (𝓝 (((U : ℂ) / 2) • 1)) ∧
      Tendsto (fun η : ℝ => (I * η : ℂ) • (selfEnergy ((-(t : ℂ)) • hop)
        (greenMat (dimerH t U) (psi0 (aD t U) (bD t U))) (I * η) - ((U : ℂ) / 2) • 1)) atTop
        (𝓝 (((U : ℂ) ^ 2 / 4) • 1)) := by
  obtain ⟨hPQ, -, -, -, -, -⟩ := proj_algebra rD_rel
  have hev : ∀ᶠ η : ℝ in atTop, selfEnergy ((-(t : ℂ)) • hop)
      (greenMat (dimerH t U) (psi0 (aD t U) (bD t U))) (I * η) =
      ((U : ℂ) / 2) • 1 +
        ((U : ℂ) ^ 2 / 4 * ((I * η : ℂ) - ((U / 2 + 3 * t : ℝ) : ℂ))⁻¹) • projB rD +
        ((U : ℂ) ^ 2 / 4 * ((I * η : ℂ) - ((U / 2 - 3 * t : ℝ) : ℂ))⁻¹) • projA rD := by
    filter_upwards [eventually_gt_atTop 0] with η hη
    rw [selfEnergy_hubbardDimer ht (by simpa using hη), sigB, sigA, ← hPQ]
    simp only [div_eq_mul_inv]
    module
  constructor
  · have hB := ((tendsto_inv_I_mul_sub (U / 2 + 3 * t)).const_mul ((U : ℂ) ^ 2 / 4)).smul_const
      (projB rD)
    have hA := ((tendsto_inv_I_mul_sub (U / 2 - 3 * t)).const_mul ((U : ℂ) ^ 2 / 4)).smul_const
      (projA rD)
    have := (tendsto_const_nhds (x := ((U : ℂ) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ))).add
      (hB.add hA)
    simp only [mul_zero, zero_smul, add_zero] at this
    exact (this.congr' (by filter_upwards [hev] with η h; rw [h, add_assoc])).mono_left le_rfl
  · have hB := ((tendsto_I_mul_div (U / 2 + 3 * t)).const_mul ((U : ℂ) ^ 2 / 4)).smul_const
      (projB rD)
    have hA := ((tendsto_I_mul_div (U / 2 - 3 * t)).const_mul ((U : ℂ) ^ 2 / 4)).smul_const
      (projA rD)
    have := hB.add hA
    rw [mul_one, ← smul_add, hPQ] at this
    refine this.congr' ?_
    filter_upwards [hev] with η h
    rw [h]
    module

/-! ### Sector bounds (R4.1, R4.5) -/

section Sectors

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 2000000

lemma norm_eq_one_of_inner {x : Fock 4} (h : inner ℂ x x = 1) : ‖x‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖x‖ ^ 2 = 1 := by
    have h' : ((‖x‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
    exact_mod_cast h'
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]

lemma inner_toLp_left (v : Finset (Fin 4) → ℂ) (Φ : Fock 4) :
    inner ℂ (WithLp.toLp 2 v : Fock 4) Φ = Φ.ofLp ⬝ᵥ star v := rfl

/-- A one-particle state is a combination of the one-particle eigenvectors. -/
lemma decomp_one {r : ℝ} (hr : 2 * r * r = 1) {Φ : Fock 4} (hΦ : IsNState 1 Φ) :
    Φ = ∑ l, inner ℂ (chi r l) Φ • chi r l := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  have hs : ∀ s : Finset (Fin 4), s.card ≠ 1 → Φ s = 0 := fun s hs =>
    isNState_apply_eq_zero hΦ hs
  ext u
  simp only [chi, inner_toLp_left, Fin.sum_univ_four, chiVec, cons_val_zero, cons_val_one,
    head_cons, tail_cons, cons_val_two, cons_val_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_toLp]
  have hu := finset_fin_four u
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  have z0 := hs ∅ (by decide)
  rcases hu with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
  simp (config := {decide := true}) [cfg, dotProduct_add, dotProduct_smul, dotProduct_neg,
    dotProduct_single, star_add, star_smul, star_neg, hs, z0] <;>
  linear_combination (-(Φ.ofLp _)) * hrc

/-- A three-particle state is a combination of the three-particle eigenvectors. -/
lemma decomp_three {r : ℝ} (hr : 2 * r * r = 1) {Φ : Fock 4} (hΦ : IsNState 3 Φ) :
    Φ = ∑ k, inner ℂ (phi r k) Φ • phi r k := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  have hs : ∀ s : Finset (Fin 4), s.card ≠ 3 → Φ s = 0 := fun s hs =>
    isNState_apply_eq_zero hΦ hs
  ext u
  simp only [phi, inner_toLp_left, Fin.sum_univ_four, phiVec, cons_val_zero, cons_val_one,
    head_cons, tail_cons, cons_val_two, cons_val_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hu := finset_fin_four u
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  have z0 := hs ∅ (by decide)
  rcases hu with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
  simp (config := {decide := true}) [cfg, dotProduct_add, dotProduct_smul, dotProduct_neg,
    dotProduct_single, star_add, star_smul, star_neg, hs, z0] <;>
  linear_combination (-(Φ.ofLp _)) * hrc

end Sectors

/-! ### The two-particle sector -/

/-- An orthonormal eigenbasis of the two-particle sector: the two singlets
`a (|01⟩ + |23⟩) + b (|03⟩ - |12⟩)` and `b (|01⟩ + |23⟩) - a (|03⟩ - |12⟩)`, the ionic singlet
`r (|01⟩ - |23⟩)`, and the triplet states `r (|03⟩ + |12⟩)`, `|02⟩`, `|13⟩`. -/
noncomputable def twoVec (a b r : ℝ) : Fin 6 → Finset (Fin 4) → ℂ :=
  ![singlet a b, singlet b (-a), (r : ℂ) • (cfg {0, 1} - cfg {2, 3}),
    (r : ℂ) • (cfg {0, 3} + cfg {1, 2}), cfg {0, 2}, cfg {1, 3}]

/-- Their energies `(U - c)/2`, `(U + c)/2`, `U`, `0`, `0`, `0`. -/
noncomputable def twoE (U c : ℝ) : Fin 6 → ℝ := ![(U - c) / 2, (U + c) / 2, U, 0, 0, 0]

/-- The two-particle eigenbasis as Fock vectors. -/
noncomputable def two (a b r : ℝ) (k : Fin 6) : Fock 4 := WithLp.toLp 2 (twoVec a b r k)

section Two

-- explicit 16-configuration Fock-space computations (each case is closed by `simp`/`ring`)
set_option maxHeartbeats 2000000

variable {t U a b c r : ℝ}

lemma dimerH_mulVec_two (h1 : (U + c) * a = 4 * t * b) (h3 : 4 * t * a = (c - U) * b)
    (k : Fin 6) : dimerH t U *ᵥ twoVec a b r k = ((twoE U c k : ℝ) : ℂ) • twoVec a b r k := by
  fin_cases k
  · exact dimerH_mulVec_singlet h1 h3
  · have := dimerH_mulVec_singlet (t := t) (U := U) (a := b) (b := -a) (c := -c)
      (by linarith) (by linarith)
    simpa [twoVec, twoE, show (U - -c) / 2 = (U + c) / 2 by ring] using this
  all_goals
    simp only [twoVec, twoE, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] <;>
    dimer_compute <;> ring

lemma orthonormal_two (hab : 2 * a ^ 2 + 2 * b ^ 2 = 1) (hr : 2 * r * r = 1) :
    Orthonormal ℂ (two a b r) := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  have habc : 2 * (a : ℂ) ^ 2 + 2 * (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  rw [orthonormal_iff_ite]
  intro k l
  simp only [two, inner_toLp]
  fin_cases k <;> fin_cases l <;>
  simp (config := {decide := true}) [twoVec, singlet, cfg, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg, sub_dotProduct,
    dotProduct_sub, single_dotProduct, Pi.single_apply, star_add, star_smul, star_neg,
    star_sub] <;>
  first | ring1 | linear_combination habc | linear_combination hrc |
    (ring_nf; rw [show (r : ℂ) ^ 2 = 1 / 2 by linear_combination hrc / 2,
      show (b : ℂ) ^ 2 = 1 / 2 - (a : ℂ) ^ 2 by linear_combination habc / 2]; ring1)

/-- A two-particle state is a combination of the two-particle eigenbasis. -/
lemma decomp_two (hab : 2 * a ^ 2 + 2 * b ^ 2 = 1) (hr : 2 * r * r = 1) {Φ : Fock 4}
    (hΦ : IsNState 2 Φ) : Φ = ∑ k, inner ℂ (two a b r k) Φ • two a b r k := by
  have hrc : 2 * (r : ℂ) * r = 1 := by exact_mod_cast hr
  have habc : 2 * (a : ℂ) ^ 2 + 2 * (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hs : ∀ s : Finset (Fin 4), s.card ≠ 2 → Φ s = 0 := fun s hs =>
    isNState_apply_eq_zero hΦ hs
  have hr2 : (r : ℂ) ^ 2 = 1 / 2 := by linear_combination hrc / 2
  have hb2 : (b : ℂ) ^ 2 = 1 / 2 - (a : ℂ) ^ 2 := by linear_combination habc / 2
  ext u
  simp only [two, inner_toLp_left, Fin.sum_univ_six, twoVec, Matrix.cons_val,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hu := finset_fin_four u
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  have z0 := hs ∅ (by decide)
  rcases hu with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
  simp (config := {decide := true}) [singlet, cfg, dotProduct_add, dotProduct_smul,
    dotProduct_neg, dotProduct_sub, dotProduct_single, star_add, star_smul, star_neg, star_sub,
    hs, z0] <;>
  first | ring1 | (ring_nf; rw [hr2, hb2]; ring1)

end Two

/-! ### R4.1 and R4.5 -/

section Final

-- keep the elaborator from unfolding the 16 × 16 Hamiltonian in statements about energies
attribute [local irreducible] dimerH

variable {t U : ℝ}

lemma two_norm (ht : t ≠ 0) : 2 * aD t U ^ 2 + 2 * bD t U ^ 2 = 1 := by
  have := ab_norm (U := U) ht; linarith

lemma two_zero : two (aD t U) (bD t U) rD 0 = psi0 (aD t U) (bD t U) := rfl

lemma dimerH_two (ht : t ≠ 0) (k : Fin 6) :
    toFockCLM (dimerH t U) (two (aD t U) (bD t U) rD k) =
      ((twoE U (cD t U) k : ℝ) : ℂ) • two (aD t U) (bD t U) rD k := by
  rw [two, toEuclideanCLM_toLp, dimerH_mulVec_two (rel1 ht) (rel3 ht), WithLp.toLp_smul]

lemma isNState_psi0 (ht : t ≠ 0) : IsNState 2 (psi0 (aD t U) (bD t U)) := by
  refine isNState_of_support ((orthonormal_two (two_norm ht) rD_rel).1 0) fun s hs => ?_
  change singlet (aD t U) (bD t U) s = 0
  simp only [singlet, cfg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  have e : ∀ u : Finset (Fin 4), u.card = 2 → s ≠ u := fun u hu h => hs (h ▸ hu)
  rw [ite_eq_right (e _ rfl), ite_eq_right (e _ rfl), ite_eq_right (e _ rfl),
    ite_eq_right (e _ rfl)]
  ring

/-- **R4.1 (ground state)**: for `t ≠ 0` and any `U`, `Ψ₀` is a two-particle ground state of the
Hubbard dimer with energy `E₀ = (U - c)/2`. -/
theorem isNGround_hubbardDimer (ht : t ≠ 0) :
    IsNGround (dimerH t U) 2 (psi0 (aD t U) (bD t U)) ((U - cD t U) / 2) := by
  have hc := cD_pos (U := U) ht
  have hcU := abs_lt_cD (U := U) ht
  refine ⟨isNState_psi0 ht, dimerH_psi0 (rel1 ht) (rel3 ht), fun Φ hΦ => ?_⟩
  refine le_re_inner_of_decomp (orthonormal_two (two_norm ht) rD_rel) (dimerH_two ht) ?_
    (decomp_two (two_norm ht) rD_rel hΦ) hΦ.1
  intro k
  have := le_abs_self U; have := neg_abs_le U
  fin_cases k <;> simp [twoE] <;> linarith

/-- For nonzero hopping every normalized two-particle ground state is the explicit
singlet up to a phase, for every real on-site interaction. -/
theorem ground_hubbardDimer_unique (ht : t ≠ 0) {Φ : Fock 4} {e : ℝ}
    (hg : IsNGround (dimerH t U) 2 Φ e) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Φ = c • psi0 (aD t U) (bD t U) := by
  let v := two (aD t U) (bD t U) rD
  let e₀ := (U - cD t U) / 2
  have g := isNGround_hubbardDimer (U := U) ht
  have energy {ψ : Fock 4} {x : ℝ} (h : IsNGround (dimerH t U) 2 ψ x) :
      (inner ℂ ψ (toFockCLM (dimerH t U) ψ)).re = x := by
    rw [h.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K, h.1.1]
    simp
  have he : e = e₀ := le_antisymm (by simpa only [energy g] using hg.2.2 _ g.1)
    (by simpa only [energy hg] using g.2.2 _ hg.1)
  have hc := abs_lt_cD (U := U) ht
  have hpos := cD_pos (U := U) ht
  have hgap (k : Fin 6) (hk : k ≠ 0) : e ≠ twoE U (cD t U) k := by
    rw [he]; change (U - cD t U) / 2 ≠ _
    have := le_abs_self U; have := neg_abs_le U
    fin_cases k <;> simp_all [twoE] <;> linarith
  have orth (k : Fin 6) (hk : k ≠ 0) : inner ℂ (v k) Φ = 0 := by
    have H := (toFockCLM_isSelfAdjoint (dimerH_isHermitian t U)).isSymmetric (v k) Φ
    change inner ℂ (toFockCLM (dimerH t U) (v k)) Φ = inner ℂ (v k) (toFockCLM (dimerH t U) Φ) at H
    have hev : toFockCLM (dimerH t U) (v k) = (twoE U (cD t U) k : ℂ) • v k := dimerH_two ht k
    rw [hev, hg.2.1, inner_smul_left, inner_smul_right] at H
    simp only [Complex.conj_ofReal] at H
    exact (mul_eq_zero.mp (show ((twoE U (cD t U) k : ℂ) - e) * inner ℂ (v k) Φ = 0 by
      linear_combination H)).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (hgap k hk).symm))
  have hd := decomp_two (two_norm (U := U) ht) rD_rel hg.1
  change Φ = ∑ k, inner ℂ (v k) Φ • v k at hd
  rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [orth k hk, zero_smul]) (by simp)] at hd
  refine ⟨_, ?_, hd⟩
  have hn := hg.1.1
  rw [hd, norm_smul, show ‖v 0‖ = 1 from g.1.1, mul_one] at hn
  exact hn

/-- One-particle energies are at least `-|t|`. -/
lemma le_one_particle (Φ : Fock 4) (hΦ : IsNState 1 Φ) :
    -|t| ≤ (inner ℂ Φ (toFockCLM (dimerH t U) Φ)).re := by
  refine le_re_inner_of_decomp (orthonormal_chi rD_rel) (fun l => dimerH_chi l) ?_
    (decomp_one rD_rel hΦ) hΦ.1
  intro l
  have := neg_abs_le t; have := neg_le_abs t; have := le_abs_self t
  fin_cases l <;> simp [chiE] <;> linarith

/-- Three-particle energies are at least `U - |t|`. -/
lemma le_three_particle (Φ : Fock 4) (hΦ : IsNState 3 Φ) :
    U - |t| ≤ (inner ℂ Φ (toFockCLM (dimerH t U) Φ)).re := by
  refine le_re_inner_of_decomp (orthonormal_phi rD_rel) (fun k => dimerH_phi k) ?_
    (decomp_three rD_rel hΦ) hΦ.1
  intro k
  have := neg_abs_le t; have := neg_le_abs t; have := le_abs_self t
  fin_cases k <;> simp [phiE] <;> linarith

lemma hole_bound (ht : t ≠ 0) (Φ : Fock 4) (hΦ : IsNState 1 Φ) :
    (U - cD t U) / 2 - (inner ℂ Φ (toFockCLM (dimerH t U) Φ)).re <
      U - |t| - (U - cD t U) / 2 := by
  have hgap := two_abs_t_lt_cD (U := U) ht
  have h1 := le_one_particle (t := t) (U := U) Φ hΦ
  generalize (inner ℂ Φ (toFockCLM (dimerH t U) Φ)).re = x at h1 ⊢
  generalize cD t U = y at hgap ⊢
  linarith

lemma particle_bound (Φ : Fock 4) (hΦ : IsNState 3 Φ) :
    U - |t| - (U - cD t U) / 2 ≤
      (inner ℂ Φ (toFockCLM (dimerH t U) Φ)).re - (U - cD t U) / 2 := by
  have h3 := le_three_particle (t := t) (U := U) Φ hΦ
  generalize (inner ℂ Φ (toFockCLM (dimerH t U) Φ)).re = x at h3 ⊢
  linarith

/-- **R4.5 (charge gap)**: `μ = U - |t| - E₀` lies in the chemical-potential gap of the dimer's
ground level: every hole excitation is `≤ E₀ + |t| < μ` and every particle excitation is
`≥ U - |t| - E₀ = μ`. (So `E₃⁰ + E₁⁰ - 2E₂⁰ ≥ c - 2|t| > 0`.) -/
theorem isChemGap_hubbardDimer (ht : t ≠ 0) :
    IsChemGap (dimerH t U) 2 ((U - cD t U) / 2) (U - |t| - (U - cD t U) / 2) := by
  refine ⟨fun Φ hΦ => ?_, fun m Φ hm hΦ => ?_⟩
  · rw [show (2 : ℕ) + 1 = 3 from rfl] at hΦ
    exact particle_bound (t := t) (U := U) Φ hΦ
  · have hm1 : m = 1 := by omega
    subst hm1
    exact hole_bound (t := t) (U := U) ht Φ hΦ

/-- **R4.5 (C.1 for the dimer)**: with the dimer interaction fixed, any Hermitian `h'` with an
ensemble of two-particle eigenstates whose levels share a gap and whose Green's function equals the
dimer's ground-state Green's function is the dimer hopping, `h' = -t (c_{1σ}† c_{2σ} + h.c.)`. -/
theorem hubbardDimer_green_determines_h (ht : t ≠ 0) {h' : Matrix (Fin 4) (Fin 4) ℂ}
    (hH' : (ham h' (dimerV U)).IsHermitian) {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock 4}
    {E : Fin n → ℝ} {μ : ℝ} (hens : IsNEnsemble 2 w Ψ)
    (hΨ : ∀ k, toFockCLM (ham h' (dimerV U)) (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : ∀ k, IsChemGap (ham h' (dimerV U)) 2 (E k) μ)
    (hG : ∀ z : ℂ, 0 < z.im →
      greenMat (dimerH t U) (psi0 (aD t U) (bD t U)) z = greenEns (ham h' (dimerV U)) w Ψ z) :
    h' = (-(t : ℂ)) • hop := by
  have hens0 : IsNEnsemble 2 ![(1 : ℝ)] ![psi0 (aD t U) (bD t U)] :=
    ⟨fun _ => by simp, by simp, fun k => by fin_cases k; exact isNState_psi0 ht⟩
  rw [dimerH_eq] at hG
  refine (eq_of_greenEns_eq_of_gap (V := dimerV U) (h := (-(t : ℂ)) • hop)
    (by rw [← dimerH_eq]; exact dimerH_isHermitian t U) hH' hens0
    (E := ![(U - cD t U) / 2])
    (fun k => by fin_cases k; rw [← dimerH_eq]; exact dimerH_psi0 (rel1 ht) (rel3 ht))
    (μ := U - |t| - (U - cD t U) / 2)
    (fun k => by fin_cases k; rw [← dimerH_eq]; exact isChemGap_hubbardDimer ht)
    hens hΨ hgap (fun z hz => ?_)).symm
  rw [← hG z hz, greenEns, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_smul]

end Final

end QM.Green.Dimer
