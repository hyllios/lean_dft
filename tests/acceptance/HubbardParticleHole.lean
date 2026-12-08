import QM.ManyBody.Lattice.HubbardParticleHole

/-!
# Acceptance (lean_dft#5, K1 milestone 3a): the partial particle–hole transformation

Specification: `SPEC.md` §5. `phDn A` exchanges occupied and empty spin-down orbitals with the
sublattice sign: `c_{x↓} ↦ ε_A(x) c†_{x↓}` (`ε_A = 1` on `A`, `-1` off `A`), `c_{x↑} ↦ c_{x↑}`. For a
hopping matrix that only connects `A` with its complement it maps the particle–hole symmetric Hubbard
Hamiltonian with `U` to the one with `-U` (E. H. Lieb, PRL 62, 1201 (1989), proof of theorem 2), and
the sector `(N↑, N↓) = (a, b)` to `(a, M - b)`; at half filling `a + b = M` this is `(a, a)`.
-/

open QM.ManyBody Matrix

variable {M : ℕ}

/-! ### The definitions, verbatim -/

example (A : Finset (Fin M)) (x : Fin M) : sublatticeSign A x = if x ∈ A then 1 else -1 := rfl

example (A : Finset (Fin M)) (w' w : Finset (Fin (M + M))) :
    phDn A w' w =
      if upPart w' = upPart w ∧ dnPart w' = (dnPart w)ᶜ then
        ∏ x ∈ dnPart w', (-1) ^ (x : ℕ) * sublatticeSign A x
      else 0 := rfl

/-! ### Unitarity and the operator transforms -/

example (A : Finset (Fin M)) : phDn A * (phDn A)ᴴ = 1 := phDn_mul_conjTranspose A

example (A : Finset (Fin M)) (x : Fin M) : phDn A * ann (upM x) * (phDn A)ᴴ = ann (upM x) :=
  phDn_ann_upM A x

example (A : Finset (Fin M)) (x : Fin M) :
    phDn A * ann (dnM x) * (phDn A)ᴴ = sublatticeSign A x • cre (dnM x) := phDn_ann_dnM A x

example (A : Finset (Fin M)) : phDn A * numUp * (phDn A)ᴴ = numUp := phDn_numUp A

example (A : Finset (Fin M)) : phDn A * numDn * (phDn A)ᴴ = (M : ℂ) • 1 - numDn := phDn_numDn A

/-- `S⁺` becomes the staggered pair creation operator `Σ_x ε_A(x) c†_{x↑} c†_{x↓}`. -/
example (A : Finset (Fin M)) :
    phDn A * spinPlus * (phDn A)ᴴ = ∑ x, sublatticeSign A x • (cre (upM x) * cre (dnM x)) :=
  phDn_spinPlus A

/-! ### The Hubbard Hamiltonian and the sectors -/

example (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) :
    phDn A * spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) * (phDn A)ᴴ =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) :=
  phDn_spinOneBody A ht hbip

/-- **Repulsive ↦ attractive**: `Φ H_PH(t, U) Φ† = H_PH(t, -U)` for bipartite `t`. -/
example (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    phDn A * hubbardHamPH t U * (phDn A)ᴴ = hubbardHamPH t (-U) :=
  phDn_hubbardHamPH A ht hbip U

example (A : Finset (Fin M)) {a b : ℕ} (hb : b ≤ M) {Ψ : Fock (M + M)} :
    toFockCLM (phDn A) Ψ ∈ upDnSector M a (M - b) ↔ Ψ ∈ upDnSector M a b :=
  phDn_mem_upDnSector_iff A hb
