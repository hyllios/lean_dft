import QM.ManyBody.Lattice.LiebAttractive

/-!
# Acceptance (lean_dft#5, K1 milestone 2): Lieb's theorem for the attractive Hubbard model

Specification: `SPEC.md` §4. Real symmetric hopping `t` (diagonal entries are site potentials),
nonzero on every edge of a connected graph `G` (entries off `G` are allowed), `U_x < 0` at every site
(site-dependent). Then, for `n ≤ M`:

* in the sector `N↑ = N↓ = n` the ground state is unique and its coefficient matrix
  `W_{αβ} = Ψ(α↑ ∪ β↓)` is positive definite for a suitable normalization (spin-space reflection
  positivity, E. H. Lieb, PRL 62, 1201 (1989), proof of theorem 1);
* in the sector of `N = 2n` electrons the ground state is unique and has total spin `S = 0`.

The two instances are proved from the general theorem; they show that its hypotheses can be met.
-/

open QM.ManyBody Matrix
open scoped ComplexOrder

variable {M : ℕ}

/-- Positivity: the `(n, n)` ground space is spanned by a state with positive definite `W`. -/
example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) :
    ∃ (E : ℝ) (Ψ : Fock (M + M)), IsGroundEnergyOn (hubbardHam t U) (upDnSector M n n) E ∧
      eigenspaceOn (hubbardHam t U) (upDnSector M n n) E = Submodule.span ℂ {Ψ} ∧
      (coeffMat n Ψ).PosDef :=
  hubbard_attractive_posDef ht hG hGt hU hn

/-- Uniqueness in the `S^z = 0` sector `N↑ = N↓ = n`. -/
example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t U) (upDnSector M n n) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (upDnSector M n n) E) = 1 :=
  hubbard_attractive_unique_upDnSector ht hG hGt hU hn

/-- **Lieb's theorem 1(b)**: unique ground state with `S = 0` among all `2n`-electron states. -/
example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t U) (numSector (M + M) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (numSector (M + M) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam t U) (numSector (M + M) (2 * n)) E,
        toFockCLM spinSq Ψ = 0 :=
  hubbard_attractive_unique ht hG hGt hU hn

/-- Instance: the attractive dimer, hopping `-1`, `U = -4`, two electrons. -/
example :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E ∧
      Module.finrank ℂ
        (eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E,
        toFockCLM spinSq Ψ = 0 :=
  hubbardDimer_attractive

/-- Instance: the 3-site path, hopping `-1`, site-dependent `U = (-1, -2, -3)`, `2n` electrons. -/
example {n : ℕ} (hn : n ≤ 3) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E, toFockCLM spinSq Ψ = 0 :=
  hubbardPath3_attractive hn
