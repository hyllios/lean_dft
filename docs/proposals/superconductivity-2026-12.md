# Proposal: superconductivity and electron–phonon theory (G1–G8)

**G1 and G2 are complete. G3–G8 are proposed.** New statements need approval before Lean work.

## Overview

For G1, antisymmetry of the equal-time pairing matrix and its vanishing in number-conserving states are proved. The exact retarded Green matrix for a paired spinful orbital is also proved, including its normal and anomalous entries. The generalized one-body density matrix is a positive contraction for every finite-mode density matrix, including states with nonzero pairing. G2 gives the exact occupation and its fixed-filling limit for the number-conserving η-pair state. G5–G8 require explicit approximation or limit hypotheses before their physical conclusions can be stated. [Pairing matrix](../../QM/ManyBody/Pairing.lean) · [Nambu resolvent](../../QM/Green/TwoMode/Nambu.lean)

| ID | Topic | First Lean milestone |
|---|---|---|
| G1 ✅ | Nambu–Gor’kov space | Proved the generalized density bounds and identified the normal and anomalous entries of the paired-orbital Green matrix. |
| G2 ✅ | Off-diagonal long-range order (ODLRO) | Proved the staggered pair occupation and its scaling at fixed filling. |
| G3 | Minimal coupling | Prove local gauge covariance of a finite lattice hopping Hamiltonian with Peierls phases. |
| G4 | Adiabatic approximation | Apply A2’s leakage bound to a slowly varying, gapped electronic Hamiltonian along a nuclear path. |
| G5 | Migdal’s theorem | Define the first electron–phonon vertex correction and specify the metallic scaling regime for a quantitative bound. |
| G6 | Eliashberg equations | Formulate the finite Matsubara gap and renormalization equations and derive the linearized pairing criterion. |
| G7 | Mermin–Wagner theorem | Prove the thermal Bogoliubov inequality in finite volume, then derive the infrared estimate for a short-range isotropic spin model. |
| G8 | Kohn–Luttinger mechanism | Exhibit an attractive angular-momentum component of the second-order Cooper vertex in a specified weakly repulsive model. |


## Milestones


**Pairing and electromagnetic fields**

- **G1 ✅ Nambu–Gor’kov and Bogoliubov–de Gennes (BdG).** With field order `(c, c†)`, the generalized one-body density matrix satisfies `0 ≤ Γ ≤ I`. Its lower-left block is the antisymmetric pairing matrix, which vanishes when the state commutes with total number. For one spinful orbital with a complex pairing source, the retarded Fock-space Green matrix equals the BdG resolvent and reduces to the diagonal particle and hole propagators at zero source. [Generalized one-body density matrix](../../QM/ManyBody/Pairing.lean) · [Paired-orbital Green matrix](../../QM/Green/TwoMode/Nambu.lean) · [Nambu](https://doi.org/10.1103/PhysRev.117.648)
- **G2 ✅ Yang’s pair ODLRO.** In the normalized state of `m` on-site pairs on `L > 0` sites, the site amplitudes `(-1)^i/√L` form an eigenvector of the on-site two-particle density matrix with occupation `m(L−m+1)/L`. Each up–down pair appears once in the on-site matrix. The full ordered-pair 2-RDM has the normalized antisymmetric staggered mode as an exact eigenvector with twice this occupation. The on-site occupation per site converges to `ν(1−ν)` at filling `m/L → ν`, and the anomalous expectation vanishes at every size. [Lean proof](../../QM/ManyBody/EtaPairing.lean) · [Yang’s criterion](https://doi.org/10.1103/RevModPhys.34.694) · [η-pairing construction](https://doi.org/10.1103/PhysRevLett.63.2144)
- **G3 · Minimal coupling.** Fix charge, orientation and units. On a lattice, show that adding a site-phase difference to the link phases gives unitary conjugation of the Hamiltonian and leaves the loop flux invariant modulo a flux quantum. On a torus, target the corresponding quadratic-form identity for `−i∇ − qA`. Reuse D7’s gauge-action lemmas and F5’s one-particle flux spectrum. [Gauge action on kinetic energy](../../QM/ManyBody/Torus/Ring/GaugeKinetic.lean)
- **G4 · Electronic and nuclear time scales.** Start with a prescribed slow nuclear trajectory and a smooth electronic band separated by a uniform gap. Specialize A2’s `O(ε)` leakage estimate. The Born–Oppenheimer extension introduces nuclear kinetic energy, an effective nuclear Hamiltonian with Berry connection, and a dynamical error bound in a specified mass-ratio limit. [Existing adiabatic theorem](../../QM/Finite/Adiabatic.lean) · [Spohn and Teufel](https://arxiv.org/abs/math-ph/0104024)

**Electron–phonon and correlation effects**

- **G5 · Migdal.** Start with a finite electron–phonon model, oscillator cutoff and explicit one-loop vertex expression. The metallic target is suppression of the vertex correction relative to the bare vertex as the phonon-to-Fermi energy ratio tends to zero. State the dispersion, coupling scaling, external momenta and frequencies, and the domain of uniformity. Removing the momentum and phonon cutoffs is part of the estimate. [Migdal](https://jetp.ras.ru/cgi-bin/e/index/e/7/6/p996?a=list)
- **G6 · Eliashberg.** Use C4 and G1 to express the normal mass renormalization and anomalous self-energy on a finite Matsubara grid for a specified phonon kernel. Prove that the normal branch solves the gap equation and that its linearization admits a nonzero solution exactly when the pairing operator has eigenvalue one. Control of frequency truncation, bifurcation of the nonlinear solutions and the physical accuracy of the vertex approximation are later milestones. [Eliashberg](https://www.jetp.ras.ru/cgi-bin/e/index/e/11/3/p696?a=list)
- **G7 · Mermin–Wagner.** For a finite-range isotropic Heisenberg ferromagnet at positive temperature, derive a finite-volume bound on magnetization in a symmetry-breaking field. Use the divergent infrared sum in dimensions one and two, taking the thermodynamic limit before sending the field to zero. The target is absence of spontaneous magnetization. A superconducting U(1) version needs its own order parameter and interaction hypotheses; algebraic correlations in two dimensions are compatible with vanishing spontaneous order. [Finite Gibbs theory](../../QM/Finite/Gibbs.lean) · [Mermin and Wagner](https://doi.org/10.1103/PhysRevLett.17.1133) · [Hohenberg](https://doi.org/10.1103/PhysRev.158.383)
- **G8 · Kohn–Luttinger.** Fix a three-dimensional Fermi surface and a short-range repulsion. Compute the second-order particle–hole contribution to the Cooper kernel and certify a negative partial-wave coefficient for an explicit interaction and channel in the stated sign convention. A claim about the full many-body instability or transition temperature also needs control of higher orders. This gives a pairing route independent of the phonon model in G5. [Kohn and Luttinger](https://doi.org/10.1103/PhysRevLett.15.524)
