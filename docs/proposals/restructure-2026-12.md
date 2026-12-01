# Proposal: file structure and readability (2026-12-01)

Status: **pending Miguel's approval.** Nothing has moved yet. Paths are relative to the repository root unless a section
says otherwise.

## 0. Rules for the whole refactor

- **Only module paths change.** No declaration is renamed and no namespace changes, so `MAIN_RESULTS.md` and every
  `\lean{...}` in the blueprint stay valid. (Files that move out of `Torus/TDDFT` keep their namespace
  `DFT.Continuum.Torus.TDDFT…`; aligning namespaces with folders is a separate, later question.)
- One commit per stage. Each stage: `git mv`, rewrite the `import` lines, `lake exe mk_all`,
  `python3 scripts/gen_module_index.py`, `lake build`, all CI checks. Update path references in `docs/`, `blueprint/`,
  `README.md` and module docstrings in the same commit (about 545 references mention `Torus/TDDFT`).
- No deprecation aliases (AGENTS §5): call sites are updated directly.
- Register the folders in `docs/LOCKS.md` before each stage; no other agent works there meanwhile.
- File names do not repeat their folder (`Krho/Unique`, not `Krho/KrhoUnique`).
- Every new folder layout was checked against the **current** imports with the rule of `scripts/check_layers.py`
  (the folder graph has no cycles). The check must be rerun if files are added before the move.

## 1. Stage 1: split `DFT/Continuum/Torus/TDDFT` (238 files in one folder)

Needs Stefano Pittalis's agreement (he maintains D6 and D7).

The folders follow the real dependency order, not just the file-name prefixes: a pure prefix split
(`Krho*`, `NLS*`, `Full*`, `Paper*`, …) creates a cycle through 14 folders. The core is the 41 files that
`Main` (Theorem 2.6) imports, so they form `TDDFT/Momentum/`, ordered like Sec. 3 of the paper. Everything else
builds on top. The ring-current result (D7) is a separate theorem and leaves the TDDFT folder.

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

Today `Generic/`, `GenericHK/` and `GenericHK.lean` sit side by side, and each folder has its own `DensityDim/`
subfolder holding one file. The two folders cannot be merged: `PathSum` and `StrongPotential` lie between them in the
layer order. So the names are made to say which is which, and the one-file subfolders go.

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

`ARCHITECTURE.md`: item 4 becomes `Genericity`; item 7 becomes `GenericHK`.

## 3. Stage 3: one-dimensional continuum material under `Line`

`Box`, `Spectral` and `Sine` all work on `[0, 1]` or `[0, 1]^N` and are used only by `Line` (and by each other).
`General`, `Line`, `Torus` and `Coulomb` then describe the geometry, and `Continuum/` has four folders instead of seven.

| Old (`DFT/Continuum/`) | New (`DFT/Continuum/`) |
|---|---|
| `Box/*` (8 files) | `Line/Box/*` (same file names) |
| `Spectral/Orbitals` | `Line/Spectral/Orbitals` |
| `Sine/*` (8 files) | `Line/Sine/*` (same file names) |

Unchanged: `General/`, `Coulomb/` (one file today, but F4 Tier 2 will add more), `Torus/`.
`ARCHITECTURE.md`: items 2, 3 and 5 of the continuum list become `Line/Box`, `Line/Spectral` and `Line/Sine`, in
the same positions.

## 4. Stage 4: `scripts/`

`scripts/` mixes CI checks, Lean generators and physics numerics. CI paths in `.github/workflows/blueprint.yml` and
`check_generated.sh` (its generator → file pairs, and the relative output path of the generator) are updated in the
same commit.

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

1. **A map at the top of `README.md`**: the folder tree two levels deep, one line per folder, and a short
   "where is …" list (HK on a lattice, the line, Scope, TDDFT, Green's functions, Schrödinger operators).
   `MODULES.md` stays as the complete generated index.
2. **`MAIN_RESULTS.md` grouped by topic** (lattice, Scope, line, torus, Green's functions, Schrödinger operators), with
   the file of each result. The list of names does not change.
3. **`docs/papers/`**: one file per paper, with a table from each theorem in the paper to its Lean name and file. The
   first one is the Green's-function paper (its appendix table).

## 6. Stage 6: limits, so that the problem does not come back

Add to `scripts/ci/check_hygiene.py` (warning first, enforcing once the tree is clean):
- at most 40 Lean files directly in one folder;
- at most 1000 lines per file.

Files over 1000 lines today (split plans to be proposed one by one, after stages 1–3):
`Torus/TDDFT/Literal/Differences` (now `PaperLemmas2`, 1329), `QM/Green/TwoMode` (1320),
`Torus/TDDFT/Literal/RealExponents` (now `PaperLemmas3`, 1112), `DFT/Lattice/Genericity/SquarePlane` (1065),
`QM/AngularMomentum/CGCoeff` (1046), `ForMathlib/LinearAlgebra/Matrix/Jacobi` (1032).

## 7. Order and decisions needed

Order: 2, 3, 4 (mechanical, low risk), 5, then 1 when Stefano agrees, then 6.

Decisions for Miguel:
- the folder names (`Momentum`, `Literal`, `Ring`, `Genericity`, `numerics/`);
- whether `Ring/` leaves `TDDFT/` (proposed) or stays as `TDDFT/Ring/`;
- whether namespaces should later follow the new folders (not part of this proposal).
