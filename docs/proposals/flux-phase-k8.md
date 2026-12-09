# K8 · Which planar graphs minimize the energy at canonical flux?

The unrestricted face rule has a counterexample. Lieb and Loss give one on a square grid with four bounded faces. Weaken the four bonds to the central vertex. In the limit the outer eight-site ring prefers flux π, whereas π on each bounded face gives outer flux zero. The strict energy gap persists for sufficiently small positive central hoppings. Their Theorem 5.1 gives a positive result for bipartite **trees of rings**, graphs admitting a plane embedding in which every simple cycle encloses no vertex. This includes two squares sharing an edge with arbitrary positive hopping moduli. [Lieb and Loss, §VII(B)](https://arxiv.org/pdf/cond-mat/9209031#page=23) · [Theorem 5.1](https://arxiv.org/pdf/cond-mat/9209031#page=17)

## A five-site exact counterexample

Draw three two-edge paths between the same endpoints, ordered top, middle, bottom. This embeds $K_{2,3}$ with two bounded square faces. In sublattice order the Hermitian hopping matrix is $T(B)=\left(\begin{smallmatrix}0&B\\ B^*&0\end{smallmatrix}\right)$. Use the repository's energy per spin, the sum of the negative eigenvalues. The nonzero levels are the signed singular values of $B$ and the remaining levels are zero. With two rows and $G=BB^*$, this gives

$$
E(T(B))=-\sqrt{\operatorname{tr}G+2\sqrt{\det G}}.
$$

Fix the first row at $(1,1,1)$ and the second-row moduli at $(3,4,5)$. The different moduli distinguish the three paths and the two endpoints. The two face fluxes are the relative phases of adjacent second-row entries, up to orientation. Thus π on both faces fixes the row to $(3,-4,5)$ up to a common phase. Compare it with $(3,4i,-3-4i)$, which has exactly the same moduli.

| Second row | Off-diagonal entry of $G$ | $\det G$ | Energy per spin |
|---|---:|---:|---:|
| $(3,-4,5)$ | $4$ | $134$ | $-\sqrt{53+2\sqrt{134}}$ |
| $(3,4i,-3-4i)$ | $0$ | $150$ | $-\sqrt{53+2\sqrt{150}}$ |

Both Gram matrices have diagonal $(3,50)$. The second row choice strictly lowers the energy since $150>134$. It also minimizes it globally for these moduli, since the determinant is $150-|G_{12}|^2$. The computation uses the free-electron energy already defined for K7. [Energy and gauge invariance](../../QM/ManyBody/Lattice/FluxPhase.lean)

The same graph also fails with all six moduli equal to one. The second row $(1,-1,1)$ gives $E=-2-\sqrt{2}$. The row $(1,\omega,\omega^2)$ with $\omega=e^{2\pi i/3}$ gives $E=-2\sqrt{3}$, strictly lower.

**Even, balanced example.** Attach a sixth site by a bond of modulus $1/100$ to the top path's middle vertex, drawing the bond in the outer face. Each sublattice now has three vertices and the two bounded faces are unchanged. Starting with an isolated sixth site, the new entry changes the nuclear norm (sum of singular values) of either hopping block by at most $1/100$, by the triangle inequality. The table gives $E_{\rm trial}<-8.80$ and $E_{\rm canonical}>-8.73$ by squaring positive numbers. The strict ordering therefore survives at the nonzero bond strength. This also supplies an instance with an integer number of occupied levels at half filling.

## Approved K8 and its Lean proof

The geometric input is a circular order of distinct vertex positions, with no crossing between disjoint occupied edge chords. This is the circular-drawing characterization of outerplanar graphs. Lean takes the order as input. Extracting it from a topological plane drawing is outside the formalization. [Circular drawings of outerplanar graphs](https://doi.org/10.1016/j.comgeo.2022.101975)

1. **The two-row cases.** The energy is minus the sum of singular values for every rectangular hopping block, including zero modes. The two-row identity above certifies the strict five-site comparison. For a square with rows $(a,b,p)$ and $(c,dw,0)$, where $a,b,c,d>0$ and $|w|=1$, the only phase-dependent term in the Gram determinant is $-2abcd\operatorname{Re}w$. Its unique maximum is at $w=-1$, even when the pendant weight vanishes. [Bipartite energy and examples](../../QM/ManyBody/Lattice/FluxPhaseBipartite.lean)

2. **The signing and the cycle flux.** Cut the vertex order at any gap. An edge gets its hopping modulus with a plus sign if its row vertex precedes its column vertex, and a minus sign otherwise. For any square minor, a Vandermonde product of vertex differences records its row permutation sign. The endpoints of one matched chord lie on the same side of each other matched chord, so every pair contributes a positive factor. All nonzero determinant terms then have the same sign. The absolute determinant reaches the triangle bound regardless of the prescribed magnitudes. Around a simple cycle of length $2k$, the two alternating matchings differ by a cyclic permutation with sign $(-1)^{k-1}$. Their agreement as determinant terms gives exactly this sign for the product of the edge phases. [Noncrossing determinant and cycle proofs](../../ForMathlib/LinearAlgebra/Matrix/NoncrossingSigning.lean)

3. **Energy and the shared-edge example.** Cauchy–Binet expresses the shifted Gram determinant as a sum over squared absolute minors with nonnegative coefficients. Comparing these determinants at every positive scale and integrating their logarithms bounds the energy. The theorem specializes to seven independently weighted bonds on two edge-sharing squares. The canonical assignment has flux π on both squares and zero on their six-edge perimeter. [Gram minors](../../ForMathlib/LinearAlgebra/Matrix/GramMinors.lean) · [Energy minimum and two squares](../../QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean)

## Further question

**Necessity when the moduli may vary.** Fix a phase assignment and ask whether it minimizes the energy for *every* choice of positive moduli on that graph. If one cycle of length $2k$ has the wrong phase product, give its bonds unit modulus and all other bonds modulus $\varepsilon$. At $\varepsilon=0$ only that ring contributes. Its $k$-by-$k$ bipartite determinant has two matching terms, and the canonical cycle flux is the unique flux that aligns them. Every proper minor is phase-independent in absolute value because deleting a vertex breaks the only cycle. The log-determinant comparison above is therefore strict for a competing assignment that corrects the cycle. Continuity of the nuclear norm preserves the energy gap for small positive $\varepsilon$. Together with a sufficiency proof for an arbitrary graph admitting such a signing, this would characterize the assignments that work for arbitrary moduli. For prescribed moduli the five-site computation shows how the optimum can instead depend on their values.
