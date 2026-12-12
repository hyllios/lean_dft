# Proposal: exact results for lattice models (K1–K4)

**Status.** Proposed on 2026-12-04. K3 is proved in the symmetric tensor representation for every uniform spin n/2 with n ≥ 1 on graphs with at least two sites. [Marshall signs and ground spin](../../QM/ManyBody/Lattice/GeneralSpin.lean) · [Lieb–Mattis ordering](../../QM/ManyBody/Lattice/LiebMattis.lean). [K2 is proved](../../QM/ManyBody/Lattice/Nagaoka.lean) in the projected first-quantized space. K4 is proved for interior densities, including the exchange–correlation energy and potential. [Spin-half input](../../QM/ManyBody/Lattice/Marshall.lean) · [K4 proof](../../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean)
K1 is proved: milestones 1, 2 and 3a in lean_dft#5 ([Hubbard](../../QM/ManyBody/Lattice/Hubbard.lean) · [LiebAttractive](../../QM/ManyBody/Lattice/LiebAttractive.lean) · [HubbardParticleHole](../../QM/ManyBody/Lattice/HubbardParticleHole.lean)), and the full statement of [SPEC §7](../../SPEC.md) (approved 2026-12-09) in [LiebSpin](../../QM/ManyBody/Lattice/LiebSpin.lean) · [Lieb](../../QM/ManyBody/Lattice/Lieb.lean). The draft K1 statement was **false** as written (site-dependent `U` in the `n↑n↓` form) and is corrected below.

Rigorous theorems about Hubbard and Heisenberg models provide benchmarks for lattice DFT and a research-scale flagship
(K1). Everything is finite-dimensional. Home folder `QM/ManyBody/Lattice` (new), namespace `QM.ManyBody`. The Hubbard
dimer item K4 belongs in `DFT/Lattice`. G7 (Mermin–Wagner) could move here later because it uses the same models.

| ID | Topic | First Lean milestone |
|---|---|---|
| K1 ★ | Lieb's theorem (1989) | Ground-state spin `\|\|A\| - \|B\|\|/2` for the half-filled bipartite Hubbard model |
| K2 | Nagaoka's theorem | Saturated ferromagnetism at `U = ∞` with one hole |
| K3 | Marshall sign rule and lattice Lieb–Mattis | Sign structure, uniqueness and level ordering for bipartite Heisenberg antiferromagnets |
| K4 | Exact functional of the Hubbard dimer | Closed-form `F[ρ]` and `v_xc[ρ]` |

## Draft statements

Notation. A finite connected graph `Λ = A ⊔ B` (bipartite when stated), real hoppings `t_xy` supported on edges, and the
Hubbard Hamiltonian `H = Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x n_{x↑} n_{x↓}`.

- **K1 ★ · Lieb's theorem.** Let `Λ` be bipartite and connected, `t` nonzero exactly on the edges, `U_x > 0` for all
  `x`, and `N = |Λ|`. Then the ground states of the particle–hole symmetric Hamiltonian
  `Σ t c†c + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)` in the `N`-particle sector have total spin `S = ½||A| - |B||` and form
  exactly one spin multiplet (dimension `2S + 1`). For constant `U` the same holds for `H` above (Lieb's statement).
  *Correction (2026-12-08):* with site-dependent `U` the `n↑n↓` form fails, e.g. on the 4-cycle with
  `U = (1, 1, 20, 20)` the ground state is a triplet below the singlet (SPEC D1); the two forms differ by the site
  potential `-½ Σ U_x n_x`. `|Λ|` even is not needed (SPEC D2). The proof uses spin-space reflection positivity:
  write states in the sector `N↑ = N↓` as matrices `W` with `ψ = Σ W_{αβ} |α↑⟩|β↓⟩`, show the energy does not increase
  under `W ↦ |W|` for attractive `U`, conclude with a Perron–Frobenius-type argument (Lieb's attractive theorem), and
  map the repulsive half-filled model to the attractive one by a partial particle–hole transformation. SPEC §7 gives
  a route to the spin value without Lieb's `U → ∞` limit. The Perron–Frobenius pieces in
  `DFT/Lattice/Basic/SingleParticle.lean` cannot be imported from `QM` (layering); reuse ideas only.
- **K2 · Nagaoka (proved).** With one hole, no double occupancy and symmetric nonnegative hopping
  of zero diagonal on a connected graph, the ground energy is the least eigenvalue of `-t`.
  A fully polarized ground state exists. The proof derives the negative hopping sign by encoding
  alternating labelled wavefunctions. If positive hops connect all configurations of each fixed
  down-spin count, every ground vector has the form `p(x)c(k)`, where `p` is the positive hole
  profile and `k` counts down spins. The spin-lowering formula and the dimension `N+1` give one
  spin-`N/2` multiplet. A hub attached to a connected graph suffices for connectivity.
  The theorem uses the projected Hamiltonian directly. Convergence from finite repulsion is a separate question.
- **K3 · Marshall and Lieb–Mattis.** For the Heisenberg model `H = Σ J_xy S_x·S_y` with strictly positive `J_xy` on the edges of a connected
  finite bipartite graph with at least one edge and uniform spin `s = n/2 > 0`, the ground state in each `S^z` sector is unique. Its coefficients in the Ising basis
  have the sign `(-1)^{Σ_{x∈A}(s - m_x)}` up to an overall phase, where `m_x` is the `S^z` eigenvalue at `x`. The lowest energy `E(S)` with total spin `S`
  is strictly increasing for `S ≥ s||A| - |B||`, and the ground state has `S = s||A| - |B||`. Lean computes each level in the highest-weight component
  by imposing both magnetic quantum number `S` and the Casimir eigenvalue `S(S+1)`. The sector minimum equals the absolute
  minimum precisely for magnetizations from `-S₀` through `S₀`, with `S₀` the imbalance spin. The continuum line counterpart
  `DFT/Continuum/Line/GroundState/Applications/LiebMattisW.lean` is a different theorem (orbital Lieb–Mattis). Only the
  ideas carry over.
- **K4 · Hubbard dimer functional.** For two sites, two electrons, hopping `t > 0`, on-site `U ≥ 0` and site-potential
  difference `Δv = v₀ − v₁`, the target is to recover the potential from the density difference
  `Δn = n₀ − n₁` and evaluate the interacting and Kohn–Sham functionals. The scalar equation below
  selects the physical root directly at a prescribed density. Subtracting the spin-summed on-site Hartree term gives the exact exchange–correlation
  energy and potential difference. The resulting energies would also give a
  benchmark for D1's adiabatic connection. [Lattice correlation-energy sign constraints](../../DFT/Lattice/KohnSham/AdiabaticConnection.lean)

## K4 at a prescribed density

Write $x=(n_0-n_1)/2$, so the density is $(1+x,1-x)$. The symmetric value $x=0$ is already
formalized. For $0<|x|<1$, the theorem gives both the functional and the representing
potential from one scalar root. [Symmetric theorem](../../DFT/Lattice/Bridge/HubbardDimer.lean) · [Approved blueprint statement](../../blueprint/src/chapters/kohn_sham.tex#L366)

**Reduction to one variable.** In configuration order $(00,01,10,11)$, write $(a,b,c,d)$ for
the square roots of the diagonal entries of an admissible ensemble $\Gamma$. The pure state
with these amplitudes has the same density and on-site energy. Its hopping energy is at most
that of $\Gamma$, since $|\Gamma_{ij}|\le\sqrt{\Gamma_{ii}\Gamma_{jj}}$ and each hopping
matrix entry is $-t$. At fixed $a,d$, the hopping term $-2t(a+d)(b+c)$ is minimized by
$b=c=\sqrt{(1-a^2-d^2)/2}$. These replacements preserve $x=a^2-d^2$. Pure states are
themselves admissible ensembles, so this reduction also evaluates the ensemble search in
the repository's Lieb functional. [Lattice duality, `lieb_eq_Fe`](../../DFT/Lattice/KohnSham/Duality.lean)

Take $z=(a+d)^2$. Then $a=(\sqrt z+x/\sqrt z)/2$ and $d=(\sqrt z-x/\sqrt z)/2$.
Nonnegativity and normalization give exactly $|x|\le z\le 1+\sqrt{1-x^2}$.
With $S_x(z)=\sqrt{2z-z^2-x^2}$ the energy to minimize is

$$
f_x(z)=\frac U2\left(z+\frac{x^2}{z}\right)-2tS_x(z).
$$

On the interior, $f_x''(z)=Ux^2/z^3+2t(1-x^2)/S_x(z)^3>0$.
The first derivative is negative at $|x|$ and nonnegative at $1$. Thus the minimizer is the
unique root in $(|x|,1]$ of

$$
\frac U2(1-x^2/z^2)S_x(z)=2t(1-z).
$$

**Potential inversion.** Write $z_*$ for this root and $F(x)=f_x(z_*)$.
The representing potential gives an affine lower bound on $F(y)$ touching at $y=x$.
Keeping $z_*$ fixed in the trial state gives the upper bound $F(y)\le f_y(z_*)$ near $x$.
Both bounds have slope $Ux/z_*+2tx/S_x(z_*)$ at $x$, so this is $F'(x)$.
In the gauge $v_1=0$ the potential term is $v_0(1+x)$, giving $v_0=-F'(x)$.
Setting $U=0$ gives $z_*=1$, $T_s(x)=-2t\sqrt{1-x^2}$ and $v_{s,0}=-2tx/\sqrt{1-x^2}$.

**Exchange–correlation energy and potential.** With the spin-summed convention,
$E_{\rm H}=U(n_0^2+n_1^2)/2=U(1+x^2)$ and $E_{\rm xc}(x)=F(x)-T_s(x)-U(1+x^2)$.
The half-imbalance derivative gives the site-0 minus site-1 potential difference:

$$
E_{\rm xc}'(x)=v_{s,0}-v_0-2Ux
=\frac{Ux}{z_*}+\frac{2tx}{S_x(z_*)}-\frac{2tx}{\sqrt{1-x^2}}-2Ux.
$$

At $x=0$ the potential difference vanishes and $E_{\rm xc}(0)=(U-\sqrt{U^2+16t^2})/2+2t-U$.
At $U=0$ the XC energy vanishes identically.
[Lean proof](../../DFT/Lattice/Bridge/HubbardDimerXC.lean) · [Hartree convention, Carrascal et al., Eqs. 51–54](https://arxiv.org/pdf/1502.02194)

**N4 cross-check.** At $t=1$, $U=4$, the density $(5/4,3/4)$ gives $x=1/4$.
An exact rational bracket for $z_*$ is $(l,r)=(0.44964157,0.44964158)$.
To reproduce it, take $D(z)=2z-z^2-1/16$ and
$P(z)=(1-1/(16z^2))^2D(z)-(1-z)^2$. Substitution gives $P(l)<0<P(r)$.
Both sides of the root equation are nonnegative here, so squaring preserves the sign comparison.
For $W(z)=2(z+1/(16z))$, both $D$ and $W$ increase on this bracket. Squaring the
positive quantities gives $(W(l)+0.415961)^2>4D(r)$ and
$(W(r)+0.415960)^2<4D(l)$. Hence the exact formula yields

$$
-0.415961 < F(1/4) < -0.415960,
$$

inside the independently Lean-certified interval $[-0.416,-0.4158]$.
[Scalar-root certificate](../../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) · [N4 variational certificate](../../DFT/Lattice/Bridge/HubbardDimerCertificate.lean)

## Order of work

K4 (warm-up and benchmark) → K3 → K2 → K1. K1 is the research-scale item that keeps the F-track rule of one active
hard problem.

## References

- E. H. Lieb, Phys. Rev. Lett. 62, 1201 (1989), https://doi.org/10.1103/PhysRevLett.62.1201.
- Y. Nagaoka, Phys. Rev. 147, 392 (1966). H. Tasaki, Prog. Theor. Phys. 99, 489 (1998).
- W. Marshall, Proc. R. Soc. A 232, 48 (1955). E. H. Lieb and D. Mattis, J. Math. Phys. 3, 749 (1962).
- D. J. Carrascal, J. Ferrer, J. C. Smith and K. Burke, J. Phys. Condens. Matter 27, 393001 (2015),
  https://doi.org/10.1088/0953-8984/27/39/393001.
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems*, Springer (2020).
