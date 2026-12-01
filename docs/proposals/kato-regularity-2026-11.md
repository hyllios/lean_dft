# Proposal: Kato's theorem for molecular eigenfunctions (A6 Tier 3, regularity) (2026-11-30)

Status: **K1–K6 approved by Miguel 2026-11-30** (docs/AGENTS.md §4). **K1–K5 done 2026-12-01** (see `qm_cusp.tex`).
K1.2 is used in regularised form only. **K6 done 2026-12-01** (K6.0 weighted form, K6.D, K6.1, plus the marginal
identity for `ρ`).

## 0. Goal and what is already done

The aim is `thm:kato-regularity` in `blueprint/src/chapters/qm_cusp.tex`. Every eigenfunction `ψ ∈ H²(ℝ^{3N})` of the
molecular Hamiltonian has a representative `e^F φ` with `φ ∈ C^{1,α}_loc` for every `α < 1`. Here `F` is the Jastrow
factor (`jastrow`).

Together with what is proved, this gives Kato's theorem in full.
- Kato (1957), Theorem II (p. 156). Eigenfunctions are continuous, with bounded first derivatives off the Coulomb
  singular points.
- Kato (1957), Theorem IIb (p. 159, eq. (2.13)). This is the cusp condition at every two-particle coalescence point.
  It follows from `kato_nuclear_cusp` and `kato_electron_cusp` (`QM/Schrodinger/KatoCusp`), which need only `φ`
  differentiable at the point and continuous near it.

Already proved (2026-11-30): `laplacian_jastrow` (`½ΔF = V` off `Σ`), `norm_gradient_jastrow_le`, `jastrow_gauge`
(pointwise, classical), the two cusp theorems, the Laplacian calculus (`ForMathlib/Analysis/LaplacianCalculus`) and
spherical averages.

Sources read: Kato, Comm. Pure Appl. Math. 10 (1957) 151–177; Fournais, Hoffmann-Ostenhof, Hoffmann-Ostenhof and
Sørensen (FHOS), Commun. Math. Phys. 255 (2005), arXiv math-ph/0312060, pp. 1–4; Steiner, J. Chem. Phys. 39 (1963)
2365.

## 1. Route: go around Calderón–Zygmund

FHOS prove `φ ∈ C^{1,α}` from interior elliptic regularity (Calderón–Zygmund `W^{2,p}` estimates, Morrey's embedding).
Mathlib has neither, nor Weyl's lemma, and each is a large project. We do not build them.

Instead we follow the spirit of Kato's proof. The equation is global, so we use an explicit global kernel. All analysis
is then integral inequalities for one concrete kernel. Mathlib already has the Gaussian Fourier transform
(`fourierIntegral_gaussian_innerProductSpace`), the Hölder bound for convolution integrands
(`eLpNorm_convolution_integrand_le`) and Fourier transforms of convolutions (`SchwartzMap.fourier_convolution`).

The one gap we fill is weak derivatives on `ℝⁿ`. The repo has them in the plane (`ForMathlib/Analysis/Sobolev/Weak`),
and the extension is routine.

The singular factor is removed globally by a cut-off Jastrow factor `F_c`. Then `φ = e^{-F_c} ψ` solves an equation
with bounded coefficients on all of `ℝ^{3N}`, with no singular set to excise.

Notation. `n = 3N`. `Σ` is the coalescence set. `χ : [0, ∞) → [0, 1]` is a fixed smooth cut-off, equal to 1 on `[0, 1]`
and 0 on `[2, ∞)`.

## 2. Statements (approved 2026-11-30)

### K1. The cut-off Jastrow factor

**Definition K1.0.** `F_c` is `F` with every `|y|` replaced by `|y| χ(|y|)`.

**Lemma K1.1.** `F_c - F` is smooth on `ℝ^{3N}`. `F_c` is Lipschitz and bounded. `|∇F_c|` is bounded.

**Lemma K1.2 (weak Laplacian).** There is a bounded smooth function `B` such that, for every `η ∈ C_c^∞(ℝ^{3N})`,
`∫ F_c Δη = ∫ (2V + B) η`. In particular `Δ|y| = 2/|y|` weakly in `ℝ³`, with no delta at `y = 0`.

Proof idea. Smooth `|y|` to `√(|y|² + ε²)`. Its Laplacian `(2|y|² + 3ε²)/(|y|² + ε²)^{3/2}` converges to `2/|y|` in
`L¹_loc`, which is dominated convergence. This is the trick used in the Hardy proof.

Effort: small.

### K2. Weak derivatives and the weak gauge

**Definition K2.0.** `HasWeakDeriv` on open subsets of a finite-dimensional real inner product space, with uniqueness
a.e. and linearity. `H¹` membership means `f, ∂_i f ∈ L²`. The planar file is the model.

**Lemma K2.1.** Elements of the kinetic domain `H²` (Physlib `SobolevSubmodule`, Fourier) have weak first and second
derivatives given by the Fourier multipliers. The product of an `H¹` function with a bounded Lipschitz function is in
`H¹`, with the product rule.

**Theorem K2.2 (weak gauge).** Let `ψ ∈ H²` with `Hψ = Eψ`. Then `φ = e^{-F_c} ψ ∈ H¹`. For every `η ∈ C_c^∞`,
`½ ∫ ∇φ·∇η = ∫ (∇F_c·∇φ + c φ) η`, where `c = ½|∇F_c|² + E - V + ½ΔF_c` is bounded. K1.2 makes `-V + ½ΔF_c = B/2`.

Effort: medium. Most of it is weak-derivative bookkeeping.

### K3. The Bessel kernel

**Definition K3.0.** For `λ > 0`, `G_λ(x) = ∫₀^∞ (2πt)^{-n/2} e^{-|x|²/(2t)} e^{-λt} dt`. This is the kernel of
`(-½Δ + λ)⁻¹`.

**Lemma K3.1.** `G_λ > 0`, `G_λ ∈ L¹`, and `G_λ` is smooth off `0`. Its Fourier transform is `1/(½|ξ|² + λ)` (Gaussian
Fourier transform plus Fubini).

**Lemma K3.2 (kernel bounds).** `G_λ(x) ≤ C |x|^{2-n} e^{-c|x|}` and `|∇G_λ(x)| ≤ C |x|^{1-n} e^{-c|x|}`. Also
`|∇G_λ(x) - ∇G_λ(x')| ≤ C |x - x'| |x|^{-n}` when `|x - x'| ≤ |x|/2`. Consequently `G_λ, ∇G_λ ∈ L^q` for every
`q < n/(n-1)`.

**Theorem K3.3 (representation).** In K2.2, with `f = 2∇F_c·∇φ + 2(c + λ)φ ∈ L²`, we have `φ = G_λ * f` and
`∇φ = (∇G_λ) * f` a.e. The proof compares Fourier transforms of both sides of the weak equation tested against
Schwartz functions.

Effort: large. This is the main analytic stage.

### K4. Bootstrap

**Lemma K4.1 (Young).** If `k ∈ L^q`, `f ∈ L^p` and `1 + 1/r = 1/p + 1/q` with `1 ≤ p, q, r ≤ ∞`, then
`‖k * f‖_r ≤ ‖k‖_q ‖f‖_p`. This is derived from `eLpNorm_convolution_integrand_le` if Mathlib lacks it.

**Lemma K4.2 (one step).** If `φ, ∇φ ∈ L^p`, then `φ, ∇φ ∈ L^r` for every `r` with `1/r > 1/p - 1/n`.

**Theorem K4.3 (boundedness).** `φ, ∇φ ∈ L^∞`, and both have continuous representatives. The proof is induction with
about `n/2` steps from `p = 2` to some `p > n`. There `∇G_λ ∈ L^{p'}`, so `(∇G_λ) * f` is bounded and continuous.

**Theorem K4.4 (Hölder gradient).** With `f ∈ L^∞`, `∇φ` is `C^{0,α}` for every `α < 1`. The proof uses the
difference bound of K3.2. The log-Lipschitz estimate `|x - x'| log(1/|x - x'|)` suffices.

Effort: medium to large.

### K5. Assembly: Kato's theorem

**Theorem K5.1 (`thm:kato-regularity`).** `ψ = e^F φ'` a.e. with `φ' = e^{F_c - F} φ ∈ C^{1,α}_loc` for every `α < 1`.

**Corollary K5.2 (Kato, Theorem II).** `ψ` has a continuous representative whose first derivatives exist and are
bounded off `Σ`.

**Corollary K5.3 (Kato, Theorem IIb).** At every two-particle coalescence point, `ψ` satisfies the nuclear cusp
`ψ̄'(0) = -Z_k ψ` and the electron–electron cusp `ψ̄'(0) = ½ψ`. This is K5.1 plus `kato_nuclear_cusp` and
`kato_electron_cusp`.

Effort: small.

### K6 (optional). The density cusp

**Revised 2026-12-01, approved by Miguel 2026-12-01** (K6.0 in the weighted form below, also approved). The approved K6.1 below assumed `e^{a|x|} ψ ∈ L²`. That
hypothesis does not give what the proof needs, and it is not needed. Differentiating `ρ̄` under the integral over the
other electrons needs a bound on `ψ` and `∇ψ` near the nucleus that is square integrable in the other coordinates.
Weighted `L²` decay does not give a pointwise bound. A uniform local estimate does, and it needs no decay at all.
Proving exponential decay itself (Agmon) needs `E` below the ionization threshold, hence the HVZ theorem. That is a
separate large project and is not part of K6.

**Lemma K6.0 (uniform local estimate, weighted form).** Let `φ` be the `C¹` representative of `e^{-F_c} Re ψ` (or
`Im ψ`) from K5. There are `C` and `c > 0` such that for every `x₀ ∈ ℝ^{3N}`,
`sup_{B(x₀,1)} (|φ| + |∇φ|)² ≤ C ∫ e^{-c|y-x₀|} (|φ|² + |∇φ|²)(y) dy`.

The unweighted form with `∫_{B(x₀,2)}` needs cut-offs and a localized weak equation. The weighted form follows from the
existing representation `φ = f₀ ⋆ G_λ` by Young's inequality with weights, since the Bessel kernels decay
exponentially, and it is all K6.1 needs.

Proof idea. `e^{-c|x-x₀|} ≤ e^{-c|y-x₀|} e^{c|x-y|}`, so the weighted functions satisfy the K4 convolution
inequalities with the kernels `e^{c|z|} G_λ`, `e^{c|z|} ∇G_λ`, which are in the same `L^q` for `c < √(λ/2)`. The K4
ladder, run quantitatively, gives a constant independent of `x₀`.

**Definition K6.D.** `ρ(r) = Σ_i ∫ |ψ̃(x)|² dx_{≠ i}` with `x_i = r`, for the continuous representative `ψ̃` of K5.

**Theorem K6.1 (Steiner 1963, eq. (1)).** For every `H²` eigenfunction of the molecular Hamiltonian (atomic units, as in
K5), `ρ` is finite and continuous, and `ρ̄_{R_k}'(0⁺) = -2 Z_k ρ(R_k)` for every nucleus `k`. There is no decay
hypothesis.

Proof idea. For almost every choice of the other electrons, the cusp of K5 applied to `ψ̃² = e^{2F} φ'²` gives the
slope `-2 Z_k ψ̃²` for the inner function. K6.0 bounds the difference quotients by
`C ∫ e^{-c|z-(R_k,X')|} (|φ|² + |∇φ|²)(z) dz`, and that is integrable in `X'` with integral at most a constant times
`‖φ‖²_{H¹}`. Dominated convergence finishes.

Together with `ρ(R_k) > 0` and regularity of `ρ` off the nuclei, this discharges part of F4 Tier 2 (Wilson's hypotheses
for ground-state densities). Positivity and regularity off the nuclei are not part of K6.

Effort: K6.0 medium to large (localizing the bootstrap), K6.1 medium.

The originally approved version, kept for reference.

> **Theorem K6.1 (Steiner 1963, eq. (1) and corollary).** Let `ψ` be as in K5 with the decay hypothesis
> `e^{a|x|} ψ ∈ L²` for some `a > 0`. Then the density `ρ(r) = N ∫ |ψ(r, x_2, …, x_N)|² dx_2 … dx_N` satisfies
> `ρ̄_{R_k}'(0⁺) = -2 Z_k ρ(R_k)`.

## 3. Order and files

1. K1 → `QM/Schrodinger/JastrowCut.lean`.
2. K2.0–K2.1 → `ForMathlib/Analysis/Sobolev/WeakRn.lean`.
3. K2.2 → `QM/Schrodinger/KatoRegularity.lean`.
4. K3 → `ForMathlib/Analysis/BesselKernel.lean`.
5. K4.1 → `ForMathlib/MeasureTheory/Young.lean`, if it is missing from Mathlib.
6. K4.2–K4.4 → `ForMathlib/Analysis/BesselBootstrap.lean`, stated for a general bounded-coefficient equation.
7. K5 → `QM/Schrodinger/KatoRegularity.lean`.
8. K6 → `ForMathlib/Analysis/WeightedBootstrap.lean` and `QM/Schrodinger/KatoLocal.lean` (K6.0),
   `ForMathlib/Analysis/SphericalAvgIntegral.lean`, `QM/Schrodinger/DensityCusp.lean` and
   `QM/Schrodinger/SteinerCusp.lean` (K6.D, K6.1).

K3 and K4 do not depend on the Coulomb problem. Once K1 and K2 are fixed, they can be done in parallel with K2.

## 4. Risks

- **K3.3.** Identifying the weak solution with `G_λ * f` needs a uniqueness argument for `(-½Δ + λ)u = f` in `H¹` (Fourier
  injectivity on `L²`). This should be fine, but it is the step most exposed to API friction with Physlib's Sobolev
  spaces.
- **K4.3.** The bootstrap needs about `3N/2` steps. That is a formal induction over exponents, which is fine, but the
  exponent bookkeeping in `ℝ≥0∞` will be tedious.
- **The `H²` hypothesis.** Kato works with `ψ ∈ D(Hⁿ)` for all `n`, which includes wave packets. We state the theorem for
  genuine eigenfunctions in `H² = D(H̄)` (E3), which is the case physics needs.
