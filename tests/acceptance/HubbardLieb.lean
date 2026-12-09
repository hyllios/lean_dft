import QM.ManyBody.Lattice.Lieb

/-!
# Acceptance (K1): Lieb's theorem for the half-filled repulsive Hubbard model

Specification: `SPEC.md` §7 (statements approved by Miguel Marques, 2026-12-09). On a connected
bipartite graph `G` with sublattices `A`, `Aᶜ`, real symmetric hopping nonzero exactly on the edges
and `U_x > 0`, the ground space of `M` electrons on `M` sites has dimension `2S + 1` and total spin
`S`, `2S = ||A| - |Aᶜ||` (E. H. Lieb, PRL 62, 1201 (1989), theorem 2).
-/

open QM.ManyBody Matrix

variable {M : ℕ}

/-- Lieb's theorem, site-dependent `U`, particle–hole symmetric form. -/
example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    {U : Fin M → ℝ} (hU : ∀ x, 0 < U x) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH t U) (numSector (M + M) M) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E) =
        ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E,
        toFockCLM spinSq Ψ =
          ((((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs *
            (((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 2) / 4 : ℝ) : ℂ) • Ψ :=
  lieb_hubbard ht hG htG A hA hU

/-- Lieb's theorem, constant `U`, Lieb's own form of the Hamiltonian. -/
example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {U : ℝ} (hU : 0 < U) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t fun _ => U) (numSector (M + M) M) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t fun _ => U) (numSector (M + M) M) E) =
        ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam t fun _ => U) (numSector (M + M) M) E,
        toFockCLM spinSq Ψ =
          ((((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs *
            (((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 2) / 4 : ℝ) : ℂ) • Ψ :=
  lieb_hubbard_const ht hG htG A hA hU

/-- The dimer: a unique singlet ground state. -/
example :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH !![0, -1; -1, 0] fun _ => 4)
        (numSector (2 + 2) 2) E ∧
      Module.finrank ℂ
        (eigenspaceOn (hubbardHamPH !![0, -1; -1, 0] fun _ => 4) (numSector (2 + 2) 2) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH !![0, -1; -1, 0] fun _ => 4) (numSector (2 + 2) 2) E,
        toFockCLM spinSq Ψ = 0 :=
  hubbardDimer_lieb

/-- The 3-site path, `U = (1, 2, 3)`: a doublet. -/
example :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3])
        (numSector (3 + 3) 3) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3])
        (numSector (3 + 3) 3) E) = 2 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3])
        (numSector (3 + 3) 3) E, toFockCLM spinSq Ψ = ((3 / 4 : ℝ) : ℂ) • Ψ :=
  hubbardPath3_lieb
