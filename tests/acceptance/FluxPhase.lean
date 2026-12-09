import QM.ManyBody.Lattice.FluxPhasePlaquette

/-!
# Acceptance: the flux phase of the half-filled band (free electrons)

E. H. Lieb, *Flux phase of the half-filled band*, PRL 73, 2158 (1994), free-electron case: the
trace-norm reflection inequality, Lieb's reflection bound for the half-filled energy, and the
π-flux theorem for the two-leg ladder.
-/

open QM.ManyBody Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The trace-norm reflection inequality. -/
example {A B C : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hB : B.PosSemidef) :
    2 * (cfc (fun x : ℝ => |x|) (fromBlocks A B B C)).trace.re ≤
      (cfc (fun x : ℝ => |x|) (fromBlocks A B B (-A))).trace.re +
        (cfc (fun x : ℝ => |x|) (fromBlocks (-C) B B C)).trace.re :=
  trace_cfc_abs_reflection_le hA hC hB

/-- The half-filled energy is the sum of the negative eigenvalues. -/
example {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsHermitian) :
    fermiSeaEnergy T = ∑ i, min (hT.eigenvalues i) 0 :=
  fermiSeaEnergy_eq_sum hT

/-- Lieb's reflection bound. -/
example {A B C : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hB : B.PosSemidef) :
    fermiSeaEnergy (fromBlocks A B B (-A)) + fermiSeaEnergy (fromBlocks (-C) B B C) +
        (A.trace + C.trace).re ≤ 2 * fermiSeaEnergy (fromBlocks A B B C) :=
  fermiSeaEnergy_reflection hA hC hB

/-- The definitions of the ladder. -/
example (tL tR : ℕ → ℂ) (r : Fin n → ℂ) :
    ladderHop tL tR r = fromBlocks (legHop n tL) (diagonal r) (diagonal (star r)) (legHop n tR) :=
  rfl

example (t : ℕ → ℂ) (r : Fin n → ℂ) :
    piFluxLadder t r =
      ladderHop (fun j => (‖t j‖ : ℂ)) (fun j => -(‖t j‖ : ℂ)) (fun j => (‖r j‖ : ℂ)) :=
  rfl

/-- The flux-phase theorem for the half-filled ladder. -/
example (tL tR : ℕ → ℂ) (r : Fin n → ℂ) (ht : ∀ j, j + 1 < n → ‖tR j‖ = ‖tL j‖) :
    fermiSeaEnergy (piFluxLadder tL r) ≤ fermiSeaEnergy (ladderHop tL tR r) :=
  ladder_flux_phase tL tR r ht

/-! ### The square plaquette -/

example : fermiSeaEnergy plaquettePi = -2 * √2 := fermiSeaEnergy_plaquettePi

example : fermiSeaEnergy plaquetteZero = -2 := fermiSeaEnergy_plaquetteZero

/-- Every choice of phases on a unit-modulus square has energy at least `-2√2`. -/
example (tL tR : ℕ → ℂ) (r : Fin 2 → ℂ) (hL : ‖tL 0‖ = 1) (hR : ‖tR 0‖ = 1)
    (hr : ∀ j, ‖r j‖ = 1) :
    -2 * √2 ≤ fermiSeaEnergy (ladderHop tL tR r) :=
  plaquette_flux_phase tL tR r hL hR hr
