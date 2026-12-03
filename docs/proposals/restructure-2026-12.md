# Proposal: file structure and readability (2026-12-01)

Status: **stages 1–6 complete (2026-12-03).**
The stage 1 and 3 tables record the moves as committed. A subsequent reorganization placed
the line modules under `Line/GroundState`, the torus density modules under
`Torus/TimeDependent/Density`, and the ring modules under `Torus/TimeDependent/Current/Ring`.
See the [current continuum layout](../ARCHITECTURE.md#dftcontinuum-folder-order).
Paths are relative to the repository root unless a section says otherwise.

## 0. Rules for the whole refactor

- Stages 1–5 changed module paths and preserved declaration names. The subsequent namespace
  alignment updated declaration references in the blueprint, the main-results index and Lean callers.
- One commit per stage. Each stage: `git mv`, rewrite the `import` lines, `lake exe mk_all`,
  `python3 scripts/ci/gen_module_index.py`, `lake build`, all CI checks. Update path references in `docs/`, `blueprint/`,
  `README.md` and module docstrings in the same commit (about 545 references mention `Torus/TDDFT`).
- No deprecation aliases (AGENTS §5): call sites are updated directly.
- Register the folders in `docs/LOCKS.md` before each stage; no other agent works there meanwhile.
- File names do not repeat their folder (`Krho/Unique`, not `Krho/KrhoUnique`).
- Every new folder layout was checked against the **current** imports with the rule of `scripts/ci/check_layers.py`
  (the folder graph has no cycles). The check must be rerun if files are added before the move.

## 1. Stage 1: split `DFT/Continuum/Torus/TDDFT` (238 files in one folder)

Completed 2026-12-03 with Stefano Pittalis’s agreement for D6 and D7. During the split the
density and one-body product estimates were consolidated in `QM/ManyBody/Torus/Bilinear.lean`
and `OneBody.lean`. The real-exponent bounds now supply their natural-exponent specializations.
The paper statements retain their names. The spectral, viscosity and spin proofs also share
the coefficient convergence, time derivative and energy comparison lemmas.

The folders follow the real dependency order, not just the file-name prefixes: a pure prefix split
(`Krho*`, `NLS*`, `Full*`, `Paper*`, …) creates a cycle through 14 folders. The modules used by
`Main` (Theorem 2.6) form `TDDFT/Momentum/`, ordered like Sec. 3 of the paper. The other TDDFT folders build on these results. The ring-current result (D7) is a separate theorem and leaves the TDDFT folder.

Folder order (each folder imports only folders above it):

1. `TDDFT/Momentum/Basic`: the statement (`Defs`), the nonlinear potentials, force balance, compactness
2. `TDDFT/Momentum/Krho`: Lemma 3.2
3. `TDDFT/Momentum/Damped`: Lemma 3.10
4. `TDDFT/Momentum/NLS`: Lemmas 3.5 and 3.11
5. `TDDFT/Momentum/Regularity`: Lemmas 3.8 and 3.12, the space `H¹₂`
6. `TDDFT/Momentum/Existence`: Lemmas 3.6–3.9
7. `TDDFT/Momentum/Main`: **Theorem 2.6** (the only file directly in `Momentum/`)
8. `TDDFT/Literal`: Sec. 3 in the paper's literal form (the former `PaperLemmas{,2,3,4}` and related files)
9. `TDDFT/Model`: the one-particle model and the squared-gradient counterexample
10. `TDDFT/Position`: position-space versions, Theorem 2.6 in position space (`Position/Main`)
11. `TDDFT/Interaction`: the Coulomb interaction and the interaction stress
12. `TDDFT/Spectral`: spectral resolution, cutoffs and graph norms of the interacting Hamiltonian
13. `TDDFT/Direct`: the linear Schrödinger evolution
14. `TDDFT/PlaneWave`: plane-wave approximants
15. `TDDFT/SpectralLimit`: Lemma 3.9 through the spectral limit; density representability
16. `TDDFT/Viscosity`: positive viscosity
17. `TDDFT/Spin`: finite spin
18. `Ring/Flow` → `Ring/Galerkin` → `Ring`: current representability on the ring (D7);
    `Ring/Representability` is the main result

Largest folder after the split: `TDDFT/Spin` (36 files). `Ring/` holds 14 files, `Ring/Flow` 17, `Ring/Galerkin` 21.

Exact renames. Old names are files in `DFT/Continuum/Torus/TDDFT/`; new names are files in the folder in bold.
A name shown alone keeps its name.

- **`Torus/TDDFT/Momentum/Basic/`** (5): `Compactness`, `Defs`, `ForceBalance`, `NonlinearPotential`, `PositionPoint` → `PointValues`
- **`Torus/TDDFT/Momentum/Krho/`** (3): `KrhoEstimate` → `Estimate`, `KrhoExist` → `Exist`, `KrhoUnique` → `Unique`
- **`Torus/TDDFT/Momentum/Damped/`** (5): `DampedBounds` → `Bounds`, `DampedEnergy` → `Energy`, `DampedEnergyIdentity` → `EnergyIdentity`, `DampedPositivity` → `Positivity`, `DampedSobolev` → `Sobolev`
- **`Torus/TDDFT/Momentum/NLS/`** (8): `NLSEnergy` → `Energy`, `NLSEnergyBound` → `EnergyBound`, `NLSEnergyComm` → `EnergyComm`, `NLSEnergyLip` → `EnergyLip`, `NLSEnergyOps` → `EnergyOps`, `OrbitalEnergyDifference`, `QPsiBound`, `VPsiCont`
- **`Torus/TDDFT/Momentum/Regularity/`** (8): `Regularity` → `Continuity`, `RegularityEnergy` → `Energy`, `RegularityDeriv` → `EnergyPropagation`, `RealH12` → `H12`, `RegularityOps` → `Ops`, `RegularityReal` → `Rearrangement`, `RegularitySum` → `Sum`, `RegularitySymbol` → `Symbol`
- **`Torus/TDDFT/Momentum/Existence/`** (14): `NLSExistsCont` → `Cont`, `NLSExistsCurrent` → `Current`, `NLSExistsEnergy` → `Energy`, `NLSExistsEnergyBound` → `EnergyBound`, `NLSExistsGalerkin` → `Galerkin`, `NLSExistsH2` → `H2`, `NLSExistsLimit` → `Limit`, `NLSExistsMul` → `Mul`, `NLSExistsODE` → `ODE`, `NLSExistsPot` → `Pot`, `NLSExistsRate` → `Rate`, `NLSExists` → `Solution`, `NLSExistsTrunc` → `Trunc`, `NLSExistsUniform` → `Uniform`
- **`Torus/TDDFT/Momentum/`** (1): `Main`
- **`Torus/TDDFT/Literal/`** (9): `PaperLemmas2` → `Differences`, `PaperEllipticInterpolation` → `EllipticInterpolation`, `EssentialPotential`, `EssentialState`, `PaperLemmas4` → `Lemma38Form`, `LimitEnergyContinuity`, `PaperDamped310` → `LionsMagenes`, `PaperLemmas3` → `RealExponents`, `PaperLemmas` → `Section3`
- **`Torus/TDDFT/Model/`** (7): `ModelClassicalRate` → `ClassicalRate`, `ModelCommutator` → `Commutator`, `ModelComparison` → `Comparison`, `ModelGradient` → `Gradient`, `ModelGradientCounterexample` → `GradientCounterexample`, `ModelGradientPosition` → `GradientPosition`, `ModelHighEnergy` → `HighEnergy`
- **`Torus/TDDFT/Position/`** (15): `PositionDensityTime` → `DensityTime`, `PositionElliptic` → `Elliptic`, `PositionEllipticDual` → `EllipticDual`, `PositionForce` → `Force`, `DistributionalForceBalance` → `ForceBalance`, `ForceBalanceSpatial`, `PositionInteractionStress` → `InteractionStress`, `PositionMain` → `Main`, `PositionMixedTime` → `MixedTime`, `PositionMomentum` → `Momentum`, `PositionNonlinear` → `Nonlinear`, `PaperProductsPosition` → `Products`, `PositionStress` → `Stress`, `TotalMomentumTest`, `PaperWeakElliptic` → `WeakElliptic`
- **`Torus/TDDFT/Interaction/`** (6): `CoulombMultiplier`, `CoulombRegularity`, `SpectatorCancellation`, `FullInteractionStress` → `Stress`, `FullStressBound` → `StressBound`, `FullStressPosition` → `StressPosition`
- **`Torus/TDDFT/Spectral/`** (27): `SpectralCutoff` → `Cutoff`, `SpectralCutoffH2` → `CutoffH2`, `SpectralDuhamel` → `Duhamel`, `SpectralDuhamelDomain` → `DuhamelDomain`, `SpectralDynamics` → `Dynamics`, `SpectralEnergyDeriv` → `EnergyDeriv`, `SpectralForcingGraph` → `ForcingGraph`, `FullForcingGraph`, `FullHamiltonianEvolution` → `FullHamiltonian`, `FullSpacePrimitive`, `FullSpectralSquareRoot` → `FullSquareRoot`, `SpectralGalerkinBounds` → `GalerkinBounds`, `SpectralGalerkinExistence` → `GalerkinExistence`, `PaperGraphRate` → `GraphCommutatorRate`, `SpectralGraphEnergy` → `GraphEnergy`, `PaperGraph37` → `GraphGronwall`, `SpectralGraphOperator` → `GraphOperator`, `SpectralHamiltonianGraph` → `HamiltonianGraph`, `SpectralMomentum` → `Momentum`, `SpectralMultiplication` → `Multiplication`, `SpectralODE` → `ODE`, `SpectralPilot` → `Pilot`, `SpectralPotential` → `Potential`, `SpectralRates` → `Rates`, `SpectralSquareRoot` → `SquareRoot`, `SpectralTimeControl` → `TimeControl`, `SpectralWeightedSquareRoot` → `WeightedSquareRoot`
- **`Torus/TDDFT/Direct/`** (5): `DirectDensityRange` → `DensityRange`, `DirectDuhamel` → `Duhamel`, `DirectExistenceUniqueness` → `ExistenceUniqueness`, `DirectPerturbation` → `Perturbation`, `DirectUniqueness` → `Uniqueness`
- **`Torus/TDDFT/PlaneWave/`** (4): `PlaneWaveAmbientCurve` → `AmbientCurve`, `PlaneWaveGraphRate` → `GraphRate`, `OrbitalPrimitiveStrong` → `OrbitalLimit`, `PlaneWavePrimitive` → `Primitive`
- **`Torus/TDDFT/SpectralLimit/`** (24): `SpectralAgreement` → `Agreement`, `SpectralAmbientTest` → `AmbientTest`, `SpectralApproximateDuhamel` → `ApproximateDuhamel`, `SpectralApproximateEquation` → `ApproximateEquation`, `SpectralCompactness` → `Compactness`, `SpectralCutoffRemoval` → `CutoffRemoval`, `SpectralFatou` → `Fatou`, `SpectralFlowWeakSolution` → `FlowWeakSolution`, `SpectralLimitPotential` → `LimitPotential`, `SpectralMildLimit` → `MildLimit`, `SpectralProjectedForcing` → `ProjectedForcing`, `DensityRepresentabilityBySpectralLimit` → `Representability`, `PaperScope` → `Scope`, `SpectralStrongDuhamel` → `StrongDuhamel`, `SpectralStrongLimit` → `StrongLimit`, `SpectralUniformFields` → `UniformFields`, `SpectralUniformForcing` → `UniformForcing`, `SpectralUniformMultiplication` → `UniformMultiplication`, `SpectralWeakDuhamel` → `WeakDuhamel`, `SpectralWeakEquation` → `WeakEquation`, `SpectralWeakPassage` → `WeakPassage`, `SpectralWeakPotential` → `WeakPotential`, `PaperWeak39` → `WeakSolution`, `SpectralWeakTest` → `WeakTest`
- **`Torus/TDDFT/Viscosity/`** (9): `PositiveViscosity` → `Feedback`, `ViscosityLimitPotential` → `LimitPotential`, `ViscosityPotential` → `Potential`, `ViscosityRates` → `Rates`, `ViscositySpectralField` → `SpectralField`, `ViscositySpectralODE` → `SpectralODE`, `ViscositySpectralUniform` → `SpectralUniform`, `ViscositySpectralWeak` → `SpectralWeak`, `ViscositySquare` → `Square`
- **`Torus/TDDFT/Spin/`** (36): `SpinCompactness` → `Compactness`, `SpinCutoffField` → `CutoffField`, `SpinCutoffInitial` → `CutoffInitial`, `SpinCutoffLipschitz` → `CutoffLipschitz`, `SpinCutoffRate` → `CutoffRate`, `SpinCutoffUniform` → `CutoffUniform`, `SpinDampingForm` → `DampingForm`, `SpinDirectInverse` → `DirectInverse`, `SpinDirectUniqueness` → `DirectUniqueness`, `SpinEnergyContinuity` → `EnergyContinuity`, `SpinEnergyPropagation` → `EnergyPropagation`, `SpinFeedbackDifference` → `FeedbackDifference`, `SpinFieldBounds` → `FieldBounds`, `SpinFieldContinuity` → `FieldContinuity`, `SpinForceBalance` → `ForceBalance`, `SpinGalerkinExchange` → `GalerkinExchange`, `SpinGalerkinExistence` → `GalerkinExistence`, `SpinGalerkinFamily` → `GalerkinFamily`, `SpinGalerkinField` → `GalerkinField`, `SpinGalerkinODE` → `GalerkinODE`, `SpinGalerkinStrongLimit` → `GalerkinStrongLimit`, `SpinGalerkinTime` → `GalerkinTime`, `SpinInverse` → `Inverse`, `SpinInverseUpgrade` → `InverseUpgrade`, `SpinKineticComparison` → `KineticComparison`, `SpinLimitFields` → `LimitFields`, `SpinMismatch` → `Mismatch`, `SpinNonlinearUniqueness` → `NonlinearUniqueness`, `SpinPositionData` → `PositionData`, `SpinPositionInverse` → `PositionInverse`, `SpinPotential` → `Potential`, `SpinRegularity` → `Regularity`, `SpinReproduction` → `Reproduction`, `SpinUniqueness` → `Uniqueness`, `SpinWeightedRate` → `WeightedRate`, `SpinWeightedTrace` → `WeightedTrace`
- **`Torus/Ring/Flow/`** (17): `RingCirculation` → `Circulation`, `RingComparisonEnergy` → `ComparisonEnergy`, `RingCurrent` → `Current`, `RingCurrentDefect` → `CurrentDefect`, `RingData` → `Data`, `RingDriftEnergy` → `DriftEnergy`, `RingDrive` → `Drive`, `RingDriveContinuity` → `DriveContinuity`, `RingFeedback` → `Feedback`, `RingForce` → `Force`, `RingGaugeCurrent` → `GaugeCurrent`, `RingGaugeField` → `GaugeField`, `RingInitialPotential` → `InitialPotential`, `RingInputDifference` → `InputDifference`, `RingMomentum` → `Momentum`, `RingFlowData` → `PrescribedData`, `RingWeakDrive` → `WeakDrive`
- **`Torus/Ring/Galerkin/`** (21): `RingCompactness` → `Compactness`, `RingCutoffBounds` → `CutoffBounds`, `RingCutoffExistence` → `CutoffExistence`, `RingCutoffFamily` → `CutoffFamily`, `RingCutoffField` → `CutoffField`, `RingCutoffSolutions` → `CutoffSolutions`, `RingGalerkinRate` → `Dissipation`, `RingFeedbackDifference` → `FeedbackDifference`, `RingGraphBound` → `GraphBound`, `RingIntegrated` → `Integrated`, `RingLimitFields` → `LimitFields`, `RingMovingDensity` → `MovingDensity`, `RingMovingSolution` → `MovingSolution`, `RingReproduction` → `Reproduction`, `RingScalarBridge` → `ScalarBridge`, `RingStateStability` → `StateStability`, `RingStrongFlow` → `StrongFlow`, `RingTimeFeedback` → `TimeFeedback`, `RingGalerkin` → `UniformControl`, `RingUniquenessEstimate` → `UniquenessEstimate`, `RingWaveLimit` → `WaveLimit`
- **`Torus/Ring/`** (14): `RingCompatibleState` → `CompatibleState`, `RingExistence` → `Existence`, `RingInitialGauge` → `InitialGauge`, `RingInverseGauge` → `InverseGauge`, `RingInverseTranslation` → `InverseTranslation`, `RingLaboratory` → `Laboratory`, `RingLaboratoryEquation` → `LaboratoryEquation`, `RingRecognizeDrive` → `RecognizeDrive`, `RingRecognizeFlow` → `RecognizeFlow`, `RingRepresentability` → `Representability`, `RingRepresentingDensity` → `RepresentingDensity`, `RingTemporalCurrent` → `TemporalCurrent`, `RingTemporalEquation` → `TemporalEquation`, `RingUniformUniqueness` → `UniformUniqueness`

`ARCHITECTURE.md` item 10 of the continuum list is replaced by the folder order above.

## 2. Stage 2: the generic Hohenberg–Kohn folders of `DFT/Lattice`

Completed 2026-12-03. `Genericity/` holds the ingredients and `GenericHK/Main` proves the generic theorem.
`PathSum` and `StrongPotential` lie between the two folders in the import order. The two former one-file
`DensityDim/` folders are folded into their parents.

| Old (`DFT/Lattice/`) | New (`DFT/Lattice/`) |
|---|---|
| `Generic/` (folder) | `Genericity/` |
| `Generic/Krylov` | `Genericity/Krylov` |
| `Generic/NullSets` | `Genericity/NullSets` |
| `Generic/Eliminate` | `Genericity/Eliminate` |
| `Generic/SquareCertificate` | `Genericity/SquareCertificate` |
| `Generic/SquarePlane` | `Genericity/SquarePlane` |
| `Generic/DensityDim` | `Genericity/Codimension` |
| `Generic/DensityDim/Gap` | `Genericity/GapLipschitz` |
| `GenericHK` (file) | `GenericHK/Main` |
| `GenericHK/SignGauge` | `GenericHK/SignGauge` |
| `GenericHK/ShortestPathSign` | `GenericHK/ShortestPathSign` |
| `GenericHK/DensityDim/Fermions` | `GenericHK/Codimension` |

The lattice list in `docs/ARCHITECTURE.md` records `Genericity` at item 4 and `GenericHK` at item 7.

## 3. Stage 3: one-dimensional continuum material under `Line`

Completed 2026-12-03. The 17 modules for the interval `[0, 1]` and its Cartesian powers now live under `Line/`.
The four top-level continuum folders are `General/`, `Line/`, `Torus/` and `Coulomb/`.

| Old (`DFT/Continuum/`) | New (`DFT/Continuum/`) |
|---|---|
| `Box/*` (8 files) | `Line/Box/*` (same file names) |
| `Spectral/Orbitals` | `Line/Spectral/Orbitals` |
| `Sine/*` (8 files) | `Line/Sine/*` (same file names) |

These modules now form the `Box`, `Spectral` and `Sine` folders under `Line/GroundState`.

## 4. Stage 4: `scripts/`

Completed 2026-12-03. CI checks live in `scripts/ci/`, certificate generators in `scripts/gen/`, and numerical
experiments and their data in `numerics/`. The GitHub workflow invokes the checks from their new paths.

| Old | New |
|---|---|
| `scripts/check_axioms.sh`, `check_generated.sh`, `check_hygiene.py`, `check_layers.py`, `check_main_results.py`, `test_axiom_check.sh`, `AxiomCheck.lean`, `gen_module_index.py` | `scripts/ci/` (same names) |
| `scripts/gen_frustrated_square_lean.py`, `gen_hubbard_sym_lean.py`, `gen_nondegenerate.py` | `scripts/gen/` (same names) |
| `scripts/green_dimer_selfconsistent.py`, `green_fixed_w_gap.py`, `green_hubbard_dimer.py`, `green_ring_thermal.py`, `green_uniqueness.py`, `gw_hubbard_atom.py` | `numerics/green/` (same names) |
| `scripts/generic_hk.py`, `hstar_exact.py`, `hstar_exact_upper.py`, `pathsum.py`, `slater_check.py`, `square.py` | `numerics/lattice_hk/` (same names) |
| `scripts/data/*.json`, `scripts/data/*.log` | `numerics/lattice_hk/data/` |
| `scripts/f3/` | `numerics/f3/` |
| `scripts/data/f3/` | `numerics/f3/data/` |

## 5. Stage 5: documents for human readers (no code moves)

Completed 2026-12-03. The [README map](../../README.md#repository-map) links six research topics to
their Lean sources and shows the first two levels of the repository. The [main results](../MAIN_RESULTS.md)
are grouped by topic, with a link to the defining file for each declaration. The first paper guide is
the [Green's-function representability appendix](../papers/green-representability.md).

## 6. Stage 6: limits, so that the problem does not come back

CI enforces at most 40 Lean files directly in each library folder and 1,000 physical lines per
Lean file. Running `python3 scripts/ci/check_hygiene.py` locally reports violations with their
paths and counts. CI uses `--strict` to fail on violations. Nested folders are counted separately.

Each original module remains an import entry point for its results. The eight splits follow
these mathematical dependencies.

| Original module | Extracted module | Contents of the extracted module |
|---|---|---|
| [Differences](../../DFT/Continuum/Torus/TimeDependent/Density/Literal/Differences.lean) | [CutoffEnergyError](../../DFT/Continuum/Torus/TimeDependent/Density/Literal/CutoffEnergyError.lean) | Lemma 3.8 and its regularized energy error estimate |
| [TwoMode](../../QM/Green/TwoMode.lean) | [TwoModeSpectrum](../../QM/Green/TwoModeSpectrum.lean) | Two-pole Green functions and Hubbard-atom self-energies used in Dyson uniqueness |
| [KatoGauge](../../QM/Schrodinger/KatoGauge.lean) | [KatoGaugeGradient](../../QM/Schrodinger/KatoGaugeGradient.lean) | Weak first derivatives of the Jastrow-gauged eigenfunction |
| [HVZZhislin](../../QM/Schrodinger/HVZZhislin.lean) | [ZhislinTrial](../../QM/Schrodinger/ZhislinTrial.lean) | Separated-electron trial functions and their form bounds |
| [HVZUpper](../../QM/Schrodinger/HVZUpper.lean) | [HVZWavePackets](../../QM/Schrodinger/HVZWavePackets.lean) | Compact approximate eigenvectors and escaping electron wave packets |
| [SquarePlane](../../DFT/Lattice/Genericity/SquarePlane.lean) | [SquareSectors](../../DFT/Lattice/Genericity/SquareSectors.lean) | Ground states in the two symmetry sectors and exceptional potentials |
| [CGCoeff](../../QM/AngularMomentum/CGCoeff.lean) | [CoupledBasis](../../QM/AngularMomentum/CoupledBasis.lean) | Normalized bases, coefficient orthogonality and recursion used in Racah’s formula |
| [Jacobi](../../ForMathlib/LinearAlgebra/Matrix/Jacobi.lean) | [SturmRecurrence](../../ForMathlib/LinearAlgebra/Matrix/SturmRecurrence.lean) | Interlacing and Sturm root counts for three-term polynomial recurrences |

## 7. Order and decisions needed

Stages 2, 3, 4, 5 and 1 were completed in that order. Stage 6 completed the restructuring after the continuum namespace alignment.

Miguel approved aligning the line ground-state, torus density and ring current namespaces with
their physical problems. The [architecture guide](../ARCHITECTURE.md#dftcontinuum-folder-order)
lists their public names and the modules that define them.
