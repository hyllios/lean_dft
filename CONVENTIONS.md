# Conventions — lean_dft

§A fixes the conventions of the Hubbard model and Lieb's theorem (lean_dft#5, [`SPEC.md`](SPEC.md)).
§§1–5 are the Matsubara conventions of lean_dft#1; they stay valid for `QM/Finite/Matsubara.lean` and
`QM/Green/Matsubara.lean`. All conventions agree with the existing code; none changes it.

## A. Lattice fermions with spin (lean_dft#5)

- **Modes.** `M` lattice sites `x : Fin M`; `2M` spin orbitals `Fin (M + M)`, all up modes first:
  `upM x = x` (`Fin.castAdd`), `dnM x = M + x` (`Fin.natAdd`) (`QM/ManyBody/Spin.lean`). A basis vector of
  `Fock (M + M)` is a set `w` of occupied modes; `w = spinConf u v` with `u = upPart w`, `v = dnPart w`.
- **Signs.** Jordan–Wigner order of `QM/ManyBody/Fock.lean`: `c†_i |s⟩ = (-1)^{#{j ∈ s, j < i}} |s ∪ {i}⟩`
  (`jwSign`), so `|spinConf u v⟩ = Π_{x∈u} c†_{x↑} Π_{y∈v} c†_{y↓} |0⟩` with the products in increasing
  order and all up operators to the left. On product vectors `(f ⊗ g)(w) = f(upPart w) g(dnPart w)`
  (`tens`), up operators act on `f`; a down operator acts on `g` and multiplies `f` by `(-1)^{|u|}`
  (`par`). Spin-conserving bilinears `c†_{xσ} c_{yσ}` carry no extra sign.
- **Hamiltonian.** `H = Σ_{x,y,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x n_{x↑} n_{x↓}` (`hubbardHam t U`) with
  `t` real, the same for both spins; `t_xx` is a site potential; no factor `½` and no minus sign in front
  of `t`. A physical hopping amplitude `τ > 0` corresponds to `t_xy = -τ`. `U_x > 0` is repulsive,
  `U_x < 0` attractive. Particle–hole symmetric form `Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)` (`hubbardHamPH`);
  the two differ by `-½ Σ_x U_x (n_{x↑} + n_{x↓}) + ¼ Σ_x U_x`, a constant on `N`-electron states only
  when `U` is constant.
- **Graphs.** `G : SimpleGraph (Fin M)`. "`t` lives on `G`": `t x y ≠ 0` for every edge (`hGt`), or
  `t x y ≠ 0 ↔ G.Adj x y` (`htG`, then `t_xx = 0`). Bipartite with sublattice `A`, `B = Aᶜ`: every edge
  joins `A` and `Aᶜ`; `ε_A(x) = 1` on `A`, `-1` on `B` (`sublatticeSign`).
- **Spin.** `S⁺ = Σ_x c†_{x↑} c_{x↓}`, `S⁻ = (S⁺)†`, `S^z = ½(N↑ - N↓)`, `S² = ½(S⁺S⁻ + S⁻S⁺) + (S^z)²`
  (units `ħ = 1`); `[S⁺, S⁻] = 2S^z`; eigenvalues `S(S + 1)`, `S ∈ ½ℕ`. "Total spin `S`" of a state
  means `S² Ψ = S(S + 1) Ψ`; the Lean statements write `S(S + 1) = d(d + 2)/4` with `d = 2S ∈ ℕ`.
- **Sectors and ground states.** `numSector K N`: `N̂Ψ = NΨ`; `upDnSector M a b`: `N↑Ψ = aΨ`, `N↓Ψ = bΨ`.
  Half filling: `N = M` electrons on `M` sites. `IsGroundEnergyOn H S E`: `E` is the minimum of
  `⟨Φ, HΦ⟩/‖Φ‖²` on `S` and an eigenvalue there; `eigenspaceOn H S E` is the ground space; "unique
  ground state" means `finrank = 1`. Inner product antilinear in the left slot (`inner ℂ Φ (H Φ)`).
- **Coefficient matrix.** For `Ψ` in sector `(n, n)`, `W_αβ = Ψ(spinConf α β)`, `α, β : Conf M n`
  (`coeffMat`). `H` acts as `W ↦ KW + WK + Σ_x U_x L_x W L_x` with `K` the `n`-particle matrix of
  `Σ t_xy c†_x c_y` and `L_x = diag(occF x)`. `Ψ ↦ W` is an isometry onto all `Conf M n × Conf M n`
  matrices (Frobenius norm).
- **Particle–hole map.** `phDn A`: `c_{x↑} ↦ c_{x↑}`, `c_{x↓} ↦ ε_A(x) c†_{x↓}`; on basis vectors
  `|u↑ ∪ v↓⟩ ↦ (Π_{x∈vᶜ} (-1)^x ε_A(x)) |u↑ ∪ vᶜ↓⟩`, sector `(a, b) ↦ (a, M - b)`. For bipartite `t`
  (no diagonal) it maps `hubbardHamPH t U` to `hubbardHamPH t (-U)`. Conjugation is written
  `Φ * X * Φᴴ` (left-associated).

# Matsubara formalism (lean_dft#1)

These conventions fix signs and normalizations for the imaginary-time (Matsubara) Green's functions
(specification of lean_dft#1, commit `9353e61`). They agree with the existing code (`QM/Finite/{Gibbs,KMS}`,
`QM/Green/{Lehmann,GibbsState,Thermal,RealTime}`) and with the textbooks in
[`REFERENCES.md`](REFERENCES.md) (Fetter–Walecka, Bruus–Flensberg, Mahan).

## 1. Units and states

- `ħ = k_B = 1`. Energies, frequencies, `μ` and `1/β = T` share one unit; `τ ∈ [0, β]` has the
  inverse unit.
- `K` is any Hermitian matrix on a finite-dimensional space `ℂ^d`. Grand-canonical use:
  `K = H - μN̂`, written `H - (μ : ℂ) • numTot` on the Fock space (`QM.ManyBody.numTot`).
- Gibbs state `ρ_β = e^{-βK} / Z`, `Z = Tr e^{-βK}` (`QM.Finite.gibbs K β`, `QM.Finite.partitionFn`).
  Thermal average `⟨X⟩ = Tr(ρ_β X)` (`QM.Finite.expect`), written `trace (gibbs K β * X)` in statements.
- Eigenbases: `b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)` with
  `K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k)`; weights `p_k = e^{-βE_k} / Σ_m e^{-βE_m}`
  (the form of `QM.Finite.gibbs_eq_sum`). Matrix elements
  `⟨φ_k|A|φ_l⟩ = star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b l))` (antilinear in the left slot).

## 2. Imaginary time

- Heisenberg picture at complex time `A(t) = e^{iKt} A e^{-iKt}` (`QM.Finite.heisC`). Imaginary time:
  `A(τ) = A(t = -iτ) = e^{τK} A e^{-τK}` (`QM.Finite.heisIm`). `A(τ)†` is not `A†(τ)` for real `τ ≠ 0`.
- KMS (`QM.Finite.kms`): `⟨A(t) B⟩ = ⟨B A(t + iβ)⟩`; in imaginary time `⟨A(τ) B⟩ = ⟨B A(τ - β)⟩`.
- Matsubara Green's function with statistics factor `ζ` (`ζ = -1` fermions, `ζ = +1` bosons):
  `G(τ) = -⟨T_τ A(τ) B⟩ = -θ(τ) ⟨A(τ) B⟩ - ζ θ(-τ) ⟨B A(τ)⟩`.
- **Equal time:** `G(0) := -⟨A B⟩`, the `τ ≥ 0` branch (`if 0 ≤ τ` in `QM.Finite.matsubaraGreen`).
  `G(0⁻) = -ζ⟨B A⟩`; the jump `G(0) - G(0⁻) = -⟨AB - ζBA⟩` is `-⟨{A, B}⟩` for fermions
  (`-δ_ij` for `A = c_i`, `B = c_j†`). Texts that need `G(0⁻)` for densities
  (`⟨c_j† c_i⟩ = G_ij(0⁻)` for fermions) use the one-sided limit, which is a theorem here (M2).
- (Anti)periodicity: `G(τ - β) = ζ G(τ)` for `0 < τ < β`.

## 3. Matsubara frequencies and transform

- `G(iω) = ∫_0^β e^{iωτ} G(τ) dτ` (`QM.Finite.matsubaraTransform`), sign `+iωτ` in the exponent.
- Fermionic `ω_n = (2n + 1)π/β` (`QM.Finite.fermionFreq`), bosonic `ν_n = 2nπ/β` (`QM.Finite.bosonFreq`),
  `n ∈ ℤ`; `e^{iω_nβ} = -1`, `e^{iν_nβ} = +1`. In general a frequency is "of statistics `ζ`" when
  `e^{iωβ} = ζ`.
- Free fermionic mode (`K = ε c†c`, `A = c`, `B = c†`): `G(iω_n) = 1/(iω_n - ε)`.
- Lehmann form: `G(iω) = Σ_{k,l} (p_k - ζ p_l) A_kl B_lk / (iω - (E_l - E_k))`; poles at the
  transition energies `E_l - E_k` of `K`.
- Tail: `iω G(iω) → ⟨A B⟩ - ζ⟨B A⟩` (`⟨{c_i, c_j†}⟩ = δ_ij` for fermions).
- Matsubara sums are symmetric partial sums over `n ∈ [-N, N)` (`Finset.Ico (-(N : ℤ)) N`), the
  natural truncation for fermions since `ω_{-n-1} = -ω_n`. Fermi function
  `f(ε) = 1/(e^{βε} + 1)`; the repository's `QM.Green.fermi β μ x` is `f(x - μ)`.
  `β⁻¹ Σ_n 1/(iω_n - ε) → f(ε) - 1/2` (no convergence factor `e^{iω_n0⁺}`; with it one gets
  `f(ε)`).

## 4. Real time and analytic continuation

- Retarded Green's function on the Fock space (`QM.Green.greenRetState`):
  `G^R_ij(t) = -iθ(t) Tr(ρ {c_i(t), c_j†})` with **real-time evolution by `H`** (not by `H - μN̂`),
  `c_i(t) = e^{iHt} c_i e^{-iHt}`; transform `G_ij(z) = ∫_0^∞ e^{izt} G^R_ij(t) dt`, `Im z > 0`
  (`QM.Green.greenState`). Its poles are the addition/removal energies `E_l - E_k` of `H`.
- The Matsubara function evolves with `K = H - μN̂`, so for number-conserving `H` its poles are
  shifted by `-μ`: `G^M_ij(iω_n) = G_ij(z = μ + iω_n)` for `ω_n > 0` (M8). For `ω_n < 0` the
  advanced function appears (not specified here).
- Repository many-body conventions are unchanged: `γ_ij = ⟨c_i† c_j⟩`,
  `D_ij,kl = ⟨c_i† c_j† c_l c_k⟩`, Jordan–Wigner signs as in `QM/ManyBody/Fock`.

## 5. Lean conventions

- `Complex.exp` for scalars, `NormedSpace.exp` for matrices (as in `QM/Finite/KMS`). Write
  `Complex.exp` (not the `cexp` notation) in statements.
- Casts: real quantities enter complex expressions as `((x : ℝ) : ℂ)`; real weights are computed in
  `ℝ` and cast once, as in `QM.Finite.gibbs_eq_sum`.
- Products are left-associated as in `QM.Finite.kms`: `gibbs K β * heisIm K τ A * B` means
  `(ρ * A(τ)) * B`. Limits are stated with `gibbs K β * (A * B)`.
- Division by zero is `0` in Lean: every formula with a denominator carries a hypothesis that makes
  the denominator nonzero (`ω ≠ 0` in M4/M5).
