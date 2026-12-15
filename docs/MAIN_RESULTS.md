# Main results

This index groups the main scientific and mathematical results by topic. Each entry points to a representative Lean declaration. The [blueprint](../blueprint/src/chapters/) records supporting results and proof steps. See the [contribution rules](AGENTS.md) for statement review.

- Lean checks every declaration for existence with `lake exe checkdecls`.
- The blueprint must reference every declaration with `\lean{...}`. CI verifies this with `scripts/ci/check_main_results.py --strict`.
- Changing the *statement* of a listed result needs explicit approval by Miguel.

## Lattice DFT

| Declaration | Source file |
|---|---|
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric` | [DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean](../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.Response.no_static_kernel` | [DFT/Lattice/Bridge/HubbardDimerResponse.lean](../DFT/Lattice/Bridge/HubbardDimerResponse.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.Response.dressed_residues` | [DFT/Lattice/Bridge/HubbardDimerKernel.lean](../DFT/Lattice/Bridge/HubbardDimerKernel.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.Response.excitation_residues` | [DFT/Lattice/Bridge/HubbardDimerEnsemble.lean](../DFT/Lattice/Bridge/HubbardDimerEnsemble.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.Response.fixed_density_correction` | [DFT/Lattice/Bridge/HubbardDimerEnsemble.lean](../DFT/Lattice/Bridge/HubbardDimerEnsemble.lean) |
| `DFT.Lattice.KohnSham.ScalarResponse.pole_iff` | [DFT/Lattice/KohnSham/KernelPoles.lean](../DFT/Lattice/KohnSham/KernelPoles.lean) |
| `DFT.Lattice.KohnSham.ScalarResponse.single_transition_count` | [DFT/Lattice/KohnSham/KernelPoles.lean](../DFT/Lattice/KohnSham/KernelPoles.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.hasDerivAt_dimerXCEnergy` | [DFT/Lattice/Bridge/HubbardDimerXC.lean](../DFT/Lattice/Bridge/HubbardDimerXC.lean) |
| `DFT.Lattice.GenericHK.generic_hk_lattice_fermions_w` | [DFT/Lattice/GenericHK/Main.lean](../DFT/Lattice/GenericHK/Main.lean) |
| `DFT.Lattice.Genericity.dimH_nonUVDens_le` | [DFT/Lattice/Genericity/Codimension.lean](../DFT/Lattice/Genericity/Codimension.lean) |
| `DFT.Lattice.KohnSham.shamSchluter_iff_density_match` | [DFT/Lattice/KohnSham/ShamSchluter.lean](../DFT/Lattice/KohnSham/ShamSchluter.lean) |
| `DFT.Lattice.KohnSham.staticResponse_dyson` | [DFT/Lattice/KohnSham/StaticResponse.lean](../DFT/Lattice/KohnSham/StaticResponse.lean) |
| `DFT.Lattice.KohnSham.local_inverse_bound` | [DFT/Lattice/KohnSham/LocalInverse.lean](../DFT/Lattice/KohnSham/LocalInverse.lean) |
| `DFT.Lattice.KohnSham.Static.response_kernel` | [DFT/Lattice/KohnSham/InvisibleFields.lean](../DFT/Lattice/KohnSham/InvisibleFields.lean) |
| `DFT.Lattice.KohnSham.Static.recover_potential` | [DFT/Lattice/KohnSham/InvisibleFields.lean](../DFT/Lattice/KohnSham/InvisibleFields.lean) |
| `DFT.Lattice.KohnSham.ks_potential_exists_interior` | [DFT/Lattice/KohnSham/Hypersimplex.lean](../DFT/Lattice/KohnSham/Hypersimplex.lean) |
| `DFT.Lattice.KohnSham.lattice_myksoda` | [DFT/Lattice/KohnSham/RegularizedKS.lean](../DFT/Lattice/KohnSham/RegularizedKS.lean) |
| `DFT.Lattice.KohnSham.ks_potential_generic_unique` | [DFT/Lattice/KohnSham/Uniqueness.lean](../DFT/Lattice/KohnSham/Uniqueness.lean) |
| `DFT.Lattice.KohnSham.xcEnergy_sub_exchange_eq_acfd` | [DFT/Lattice/KohnSham/ACFD.lean](../DFT/Lattice/KohnSham/ACFD.lean) |
| `DFT.Lattice.KohnSham.Thermal.thermal_acfd` | [DFT/Lattice/KohnSham/ThermalACFD.lean](../DFT/Lattice/KohnSham/ThermalACFD.lean) |
| `DFT.Lattice.KohnSham.Thermal.existsUnique_potential` | [DFT/Lattice/KohnSham/ThermalInversion.lean](../DFT/Lattice/KohnSham/ThermalInversion.lean) |
| `DFT.Lattice.KohnSham.Thermal.canonical_acfd` | [DFT/Lattice/KohnSham/ThermalPath.lean](../DFT/Lattice/KohnSham/ThermalPath.lean) |
| `DFT.Lattice.KohnSham.Thermal.cooling_selection` | [DFT/Lattice/KohnSham/ThermalSelection.lean](../DFT/Lattice/KohnSham/ThermalSelection.lean) |
| `DFT.Lattice.Bridge.Square.biased_cooling` | [DFT/Lattice/Bridge/ThermalSquare.lean](../DFT/Lattice/Bridge/ThermalSquare.lean) |
| `DFT.Lattice.Bridge.Square.inverse_lower_bound` | [DFT/Lattice/Bridge/ThermalSquare.lean](../DFT/Lattice/Bridge/ThermalSquare.lean) |
| `DFT.Lattice.Spin.generic_hk_spin` | [DFT/Lattice/Spin/Resolved.lean](../DFT/Lattice/Spin/Resolved.lean) |

## Time-dependent DFT on lattices

| Declaration | Source file |
|---|---|
| `DFT.Lattice.TDDFT.ft_theorem2_counterexample` | [DFT/Lattice/TDDFT/Counterexample.lean](../DFT/Lattice/TDDFT/Counterexample.lean) |
| `DFT.Lattice.TDDFT.td_kohn_sham_ensemble` | [DFT/Lattice/TDDFT/Ensemble.lean](../DFT/Lattice/TDDFT/Ensemble.lean) |
| `DFT.Lattice.TDDFT.van_leeuwen_ens` | [DFT/Lattice/TDDFT/Ensemble.lean](../DFT/Lattice/TDDFT/Ensemble.lean) |
| `DFT.Lattice.TDDFT.td_existence` | [DFT/Lattice/TDDFT/Existence.lean](../DFT/Lattice/TDDFT/Existence.lean) |
| `DFT.Lattice.TDDFT.hubbard_triplet_frozen` | [DFT/Lattice/TDDFT/Frozen.lean](../DFT/Lattice/TDDFT/Frozen.lean) |
| `DFT.Lattice.TDDFT.td_global` | [DFT/Lattice/TDDFT/Global.lean](../DFT/Lattice/TDDFT/Global.lean) |
| `DFT.Lattice.TDDFT.generic_ground_mem_omega` | [DFT/Lattice/TDDFT/GroundStart.lean](../DFT/Lattice/TDDFT/GroundStart.lean) |
| `DFT.Lattice.TDDFT.td_kohn_sham` | [DFT/Lattice/TDDFT/KohnSham.lean](../DFT/Lattice/TDDFT/KohnSham.lean) |
| `DFT.Lattice.TDDFT.van_leeuwen` | [DFT/Lattice/TDDFT/KohnSham.lean](../DFT/Lattice/TDDFT/KohnSham.lean) |
| `DFT.Lattice.TDDFT.td_spin_existence` | [DFT/Lattice/TDDFT/Spin.lean](../DFT/Lattice/TDDFT/Spin.lean) |

## Scope and its lattice instances

| Declaration | Source file |
|---|---|
| `DFT.Lattice.KohnSham.integral_trv_lieb_coupling` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.correlation_energy_signs` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.janak_occupation_derivative` | [DFT/Lattice/KohnSham/Janak.lean](../DFT/Lattice/KohnSham/Janak.lean) |
| `DFT.Lattice.KohnSham.fundamentalGap` | [DFT/Lattice/KohnSham/FundamentalGap.lean](../DFT/Lattice/KohnSham/FundamentalGap.lean) |
| `DFT.Lattice.KohnSham.collinearExchange_spin_scaling` | [DFT/Lattice/KohnSham/SpinScaling.lean](../DFT/Lattice/KohnSham/SpinScaling.lean) |
| `DFT.Lattice.KohnSham.xcEnergy_eq_integral_covariance` | [DFT/Lattice/KohnSham/Hartree.lean](../DFT/Lattice/KohnSham/Hartree.lean) |
| `DFT.Lattice.KohnSham.numberEnsembleEnergy_lowerConvexEnvelope` | [DFT/Lattice/KohnSham/FractionalNumber.lean](../DFT/Lattice/KohnSham/FractionalNumber.lean) |
| `DFT.Lattice.RDMFT.rdmftScope_Be` | [DFT/Lattice/RDMFT/Scope.lean](../DFT/Lattice/RDMFT/Scope.lean) |
| `DFT.Scope.PhotonDimer.cutoff_groundEnergy` | [DFT/Scope/PhotonDimer.lean](../DFT/Scope/PhotonDimer.lean) |
| `DFT.Scope.PhotonDimer.cutoff_densitySearch` | [DFT/Scope/PhotonDimer.lean](../DFT/Scope/PhotonDimer.lean) |
| `DFT.Scope.Bp_eq_Be_of_abelian` | [DFT/Scope/Abelian.lean](../DFT/Scope/Abelian.lean) |
| `DFT.Lattice.Degeneracy.triangle_open` | [DFT/Lattice/Degeneracy/Triangle.lean](../DFT/Lattice/Degeneracy/Triangle.lean) |
| `DFT.Scope.centralDensity_not_isPureVRep` | [DFT/Scope/Degeneracy.lean](../DFT/Scope/Degeneracy.lean) |
| `DFT.Scope.Fe_eq_iSup` | [DFT/Scope/Duality.lean](../DFT/Scope/Duality.lean) |
| `DFT.Scope.eigenstate_vrep` | [DFT/Scope/Eigenstates.lean](../DFT/Scope/Eigenstates.lean) |
| `DFT.Scope.strong_hk` | [DFT/Scope/HK.lean](../DFT/Scope/HK.lean) |
| `DFT.Scope.exists_purification_marginals_iff` | [DFT/Scope/WeightedPurification.lean](../DFT/Scope/WeightedPurification.lean) |
| `QM.Finite.Ensemble.minimum` | [QM/Finite/Ensemble/Variational.lean](../QM/Finite/Ensemble/Variational.lean) |
| `DFT.Scope.fixed_minimum` | [DFT/Scope/WeightedSearch.lean](../DFT/Scope/WeightedSearch.lean) |
| `DFT.Scope.supports_iff` | [DFT/Scope/WeightedSearch.lean](../DFT/Scope/WeightedSearch.lean) |
| `DFT.Scope.exists_support` | [DFT/Scope/WeightedSearch.lean](../DFT/Scope/WeightedSearch.lean) |
| `DFT.Scope.qq_Fe_lt_Fp` | [DFT/Scope/Qubits.lean](../DFT/Scope/Qubits.lean) |
| `DFT.Scope.ensemble_vrep` | [DFT/Scope/Representability.lean](../DFT/Scope/Representability.lean) |
| `DFT.Scope.thermal_range` | [DFT/Scope/Thermal.lean](../DFT/Scope/Thermal.lean) |
| `DFT.Scope.cooling_selection` | [DFT/Scope/ThermalSelection.lean](../DFT/Scope/ThermalSelection.lean) |
| `DFT.Scope.Fp_eq_Fe_iff_recovery` | [DFT/Scope/Functionals.lean](../DFT/Scope/Functionals.lean) |

## Continuum Hohenberg–Kohn theory

| Declaration | Source file |
|---|---|
| `DFT.Continuum.Coulomb.exists_coulombic_ground_density` | [DFT/Continuum/Coulomb/GroundPositivity.lean](../DFT/Continuum/Coulomb/GroundPositivity.lean) |
| `DFT.Continuum.Coulomb.isCoulombicDensity_iff` | [DFT/Continuum/Coulomb/NuclearDensity.lean](../DFT/Continuum/Coulomb/NuclearDensity.lean) |
| `DFT.Continuum.Coulomb.molecular_force` | [DFT/Continuum/Coulomb/MolecularForce.lean](../DFT/Continuum/Coulomb/MolecularForce.lean) |
| `DFT.Continuum.Coulomb.fermionic_ground_virial` | [DFT/Continuum/Coulomb/MolecularVirial.lean](../DFT/Continuum/Coulomb/MolecularVirial.lean) |
| `DFT.Continuum.Coulomb.fermionic_ground_density_form_lieb` | [DFT/Continuum/Coulomb/FormGroundDensity.lean](../DFT/Continuum/Coulomb/FormGroundDensity.lean) |
| `DFT.Continuum.Coulomb.exists_fixedDensity_minimizer` | [DFT/Continuum/Coulomb/ConstrainedSearch.lean](../DFT/Continuum/Coulomb/ConstrainedSearch.lean) |
| `DFT.Continuum.Coulomb.lowerSemicontinuous_pureStateLevyLieb` | [DFT/Continuum/Coulomb/ConstrainedSearch.lean](../DFT/Continuum/Coulomb/ConstrainedSearch.lean) |
| `DFT.Continuum.Coulomb.finiteEnsembleLevyLieb_isGreatest` | [DFT/Continuum/Coulomb/FiniteEnsemble.lean](../DFT/Continuum/Coulomb/FiniteEnsemble.lean) |
| `DFT.Continuum.Coulomb.ensembleLevyLieb_attained` | [DFT/Continuum/Coulomb/EnsembleEpigraph.lean](../DFT/Continuum/Coulomb/EnsembleEpigraph.lean) |
| `DFT.Continuum.Coulomb.ensembleLevyLieb_eq_lieb` | [DFT/Continuum/Coulomb/LiebDuality.lean](../DFT/Continuum/Coulomb/LiebDuality.lean) |
| `DFT.Continuum.General.hk_of_ucp` | [DFT/Continuum/General/HK.lean](../DFT/Continuum/General/HK.lean) |
| `DFT.Continuum.Torus.Grid.ring_limit` | [DFT/Continuum/Torus/Grid/Functional.lean](../DFT/Continuum/Torus/Grid/Functional.lean) |
| `DFT.Continuum.Torus.GroundState.continuous_potential_grid_limit` | [DFT/Continuum/Torus/GroundState/ContinuousPotential.lean](../DFT/Continuum/Torus/GroundState/ContinuousPotential.lean) |
| `DFT.Continuum.Torus.GroundState.potential_eq_of_ground_density` | [DFT/Continuum/Torus/GroundState/Inversion.lean](../DFT/Continuum/Torus/GroundState/Inversion.lean) |
| `DFT.Continuum.Torus.GroundState.sobolev_density_inversion` | [DFT/Continuum/Torus/GroundState/SobolevGroundState.lean](../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean) |
| `DFT.Continuum.Torus.GroundState.sobolev_potential_unique` | [DFT/Continuum/Torus/GroundState/SobolevGroundState.lean](../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean) |
| `DFT.Continuum.Torus.GroundState.periodic_hoffmann_ostenhof` | [DFT/Continuum/Torus/GroundState/ManyParticleForm.lean](../DFT/Continuum/Torus/GroundState/ManyParticleForm.lean) |
| `DFT.Continuum.Torus.GroundState.fermionic_density_realization` | [DFT/Continuum/Torus/GroundState/FermionicTrial.lean](../DFT/Continuum/Torus/GroundState/FermionicTrial.lean) |
| `DFT.Continuum.Torus.GroundState.ring_ensemble_v_representability` | [DFT/Continuum/Torus/GroundState/Ensemble.lean](../DFT/Continuum/Torus/GroundState/Ensemble.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_ensemble_characterization` | [DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean](../DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_kinetic_derivative` | [DFT/Continuum/Torus/GroundState/KineticDerivative.lean](../DFT/Continuum/Torus/GroundState/KineticDerivative.lean) |

## Euclidean kinetic energy

| Declaration | Source file |
|---|---|
| `DFT.Continuum.General.Scaling.uniformCoordinateScaling` | [DFT/Continuum/General/CoordinateScaling.lean](../DFT/Continuum/General/CoordinateScaling.lean) |
| `DFT.Continuum.General.Scaling.strongCoupling` | [DFT/Continuum/General/Transport.lean](../DFT/Continuum/General/Transport.lean) |
| `DFT.Continuum.General.Scaling.Recovery.smooth` | [DFT/Continuum/General/Recovery/Smooth.lean](../DFT/Continuum/General/Recovery/Smooth.lean) |
| `DFT.Continuum.General.hoffmannOstenhof` | [DFT/Continuum/General/Weizsaecker.lean](../DFT/Continuum/General/Weizsaecker.lean) |
| `DFT.Continuum.General.Spin.seriesGradient` | [DFT/Continuum/General/SpinGradientSeries.lean](../DFT/Continuum/General/SpinGradientSeries.lean) |
| `QM.ManyBody.LiebThirring.occupation` | [QM/ManyBody/LiebThirring/Contraction.lean](../QM/ManyBody/LiebThirring/Contraction.lean) |
| `QM.ManyBody.LiebThirring.fermionic` | [QM/ManyBody/LiebThirring/Pauli.lean](../QM/ManyBody/LiebThirring/Pauli.lean) |
| `QM.ManyBody.LiebOxford.lieb_oxford` | [QM/ManyBody/LiebOxford/Indirect.lean](../QM/ManyBody/LiebOxford/Indirect.lean) |
| `QM.ManyBody.Localization.Interface.neutral` | [QM/ManyBody/Localization/Neutral.lean](../QM/ManyBody/Localization/Neutral.lean) |
| `QM.ManyBody.UniformGas.shape` | [QM/ManyBody/UniformGas/Shape.lean](../QM/ManyBody/UniformGas/Shape.lean) |
| `QM.ManyBody.UniformGas.local_density` | [QM/ManyBody/UniformGas/Local.lean](../QM/ManyBody/UniformGas/Local.lean) |
| `DFT.Continuum.ThomasFermi.molecular_minimum` | [DFT/Continuum/ThomasFermi/Charge.lean](../DFT/Continuum/ThomasFermi/Charge.lean) |
| `DFT.Continuum.ThomasFermi.Minimizer.neutral` | [DFT/Continuum/ThomasFermi/Neutral.lean](../DFT/Continuum/ThomasFermi/Neutral.lean) |
| `DFT.Continuum.ThomasFermi.teller` | [DFT/Continuum/ThomasFermi/Teller.lean](../DFT/Continuum/ThomasFermi/Teller.lean) |
| `DFT.Continuum.ThomasFermi.atomization` | [DFT/Continuum/ThomasFermi/Atoms.lean](../DFT/Continuum/ThomasFermi/Atoms.lean) |
| `DFT.Continuum.General.Inversion.represents_iff` | [DFT/Continuum/General/InversionUnique.lean](../DFT/Continuum/General/InversionUnique.lean) |

## Electron-gas response, spin densities and localization

| Declaration | Source file |
|---|---|
| `DFT.Continuum.HEG.KohnLuttinger.pWave_second_order` | [DFT/Continuum/HEG/KohnLuttinger.lean](../DFT/Continuum/HEG/KohnLuttinger.lean) |
| `DFT.Continuum.HEG.LinearResponse.uniformResponse_iff` | [DFT/Continuum/HEG/KineticResponse.lean](../DFT/Continuum/HEG/KineticResponse.lean) |
| `QM.Finite.SpinDensity.rotating_envelope_sharp` | [QM/Finite/SpinDensity.lean](../QM/Finite/SpinDensity.lean) |
| `QM.ManyBody.yukawaVertex_add_insertion_eq` | [QM/ManyBody/YukawaInsertion.lean](../QM/ManyBody/YukawaInsertion.lean) |

## Semiclassical exchange

| Declaration | Source file |
|---|---|
| `DFT.Continuum.HEG.ExchangeGradient.screenedExchangeKernel_quadratic_remainder` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.HEG.ExchangeGradient.tendsto_screenedExchangeKernel_weakScreening` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.General.PBEExchange.exchange_scale` | [DFT/Continuum/General/PBEExchange.lean](../DFT/Continuum/General/PBEExchange.lean) |

## Particles on a line and in a box

| Declaration | Source file |
|---|---|
| `DFT.Continuum.Line.GroundState.CollisionTrace.collisionTrace_iff` | [DFT/Continuum/Line/GroundState/Applications/GirardeauTrace.lean](../DFT/Continuum/Line/GroundState/Applications/GirardeauTrace.lean) |
| `DFT.Continuum.Line.GroundState.Box.hk_box_complete` | [DFT/Continuum/Line/GroundState/Box/Ground.lean](../DFT/Continuum/Line/GroundState/Box/Ground.lean) |
| `DFT.Continuum.Line.GroundState.Box.lieb_box` | [DFT/Continuum/Line/GroundState/Box/Lieb.lean](../DFT/Continuum/Line/GroundState/Box/Lieb.lean) |
| `DFT.Continuum.Line.GroundState.ks_aufbau` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Aufbau.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Aufbau.lean) |
| `DFT.Continuum.Line.GroundState.hasDerivAt_liebNH` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Diff.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Diff.lean) |
| `DFT.Continuum.Line.GroundState.hasDerivAt_xcNH` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Hartree.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Hartree.lean) |
| `DFT.Continuum.Line.GroundState.liebNH_bos_free` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean) |

## Time-dependent DFT on the torus

| Declaration | Source file |
|---|---|
| `DFT.Continuum.Torus.TimeDependent.Density.inverse_problem_position_weak_spectral` | [DFT/Continuum/Torus/TimeDependent/Density/SpectralLimit/Representability.lean](../DFT/Continuum/Torus/TimeDependent/Density/SpectralLimit/Representability.lean) |
| `DFT.Continuum.Torus.TimeDependent.Current.Ring.prescribedCurrent` | [DFT/Continuum/Torus/TimeDependent/Current/Ring/Representability.lean](../DFT/Continuum/Torus/TimeDependent/Current/Ring/Representability.lean) |

## Pure-state occupation spectra

| Declaration | Source file |
|---|---|
| `QM.ManyBody.Klyachko.borlandDennis_necessary` | [QM/ManyBody/Klyachko/BorlandDennis.lean](../QM/ManyBody/Klyachko/BorlandDennis.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_borlandDennis` | [QM/ManyBody/Klyachko/BorlandDennis.lean](../QM/ManyBody/Klyachko/BorlandDennis.lean) |
| `QM.ManyBody.Klyachko.borlandDennis_quasipinning` | [QM/ManyBody/Klyachko/BorlandDennis.lean](../QM/ManyBody/Klyachko/BorlandDennis.lean) |
| `QM.ManyBody.Klyachko.exists_finset_klyachko_inequalities` | [QM/ManyBody/Klyachko/FiniteTests.lean](../QM/ManyBody/Klyachko/FiniteTests.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_of_le_seven` | [QM/ManyBody/Klyachko/SmallDimensions.lean](../QM/ManyBody/Klyachko/SmallDimensions.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_iff_remaining` | [QM/ManyBody/Klyachko/ParticleHole.lean](../QM/ManyBody/Klyachko/ParticleHole.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_two_fermions` | [QM/ManyBody/Klyachko/TwoFermionNecessity.lean](../QM/ManyBody/Klyachko/TwoFermionNecessity.lean) |

## Electronic transition probability along a prescribed nuclear path

| Declaration | Source file |
|---|---|
| `QM.Finite.adiabatic_transition_probability` | [QM/Finite/Adiabatic.lean](../QM/Finite/Adiabatic.lean) |
| `QM.Finite.BornOppenheimer.physical_time` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |

## Minimal coupling on a lattice and on the ring

| Declaration | Source file |
|---|---|
| `QM.Finite.peierlsHopping_gauge` | [QM/Finite/Peierls.lean](../QM/Finite/Peierls.lean) |
| `QM.ManyBody.Torus.Ring.magneticKineticForm_gauge` | [QM/ManyBody/Torus/Ring/MagneticForm.lean](../QM/ManyBody/Torus/Ring/MagneticForm.lean) |

## Band theory and nearsightedness

| Declaration | Source file |
|---|---|
| `QM.Finite.hellmann_feynman_of_gap` | [QM/Finite/HellmannFeynman.lean](../QM/Finite/HellmannFeynman.lean) |
| `QM.Finite.analytic_eigenpair_of_simple` | [QM/Finite/HellmannFeynman.lean](../QM/Finite/HellmannFeynman.lean) |
| `QM.Finite.kramers_even_finrank` | [QM/Finite/Kramers.lean](../QM/Finite/Kramers.lean) |
| `QM.Finite.Galerkin.ritz_interlacing` | [QM/Finite/Galerkin/Ritz.lean](../QM/Finite/Galerkin/Ritz.lean) |
| `QM.Finite.Galerkin.kato_temple` | [QM/Finite/Galerkin/Residual.lean](../QM/Finite/Galerkin/Residual.lean) |
| `QM.Finite.double_eigenvalue_graph` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.hermitian_double_eigenvalue_graph` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.twoLevel_transverse_sign` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.finite_degeneracy_cover` | [QM/Finite/Topology/Degeneracy.lean](../QM/Finite/Topology/Degeneracy.lean) |
| `QM.Finite.blochMatrix_conj` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.trace_cfc_eq_sum_kGrid` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.nearsightedness` | [QM/Finite/Bands/Nearsightedness.lean](../QM/Finite/Bands/Nearsightedness.lean) |
| `QM.Finite.latticeChernNumber_integral` | [QM/Finite/Topology/LatticeChern.lean](../QM/Finite/Topology/LatticeChern.lean) |
| `QM.Finite.Chern.Band.quantization` | [QM/Finite/Topology/Chern/Grid.lean](../QM/Finite/Topology/Chern/Grid.lean) |
| `QM.Finite.wannierCentre_phase_sum` | [QM/Finite/Topology/WannierCentre.lean](../QM/Finite/Topology/WannierCentre.lean) |
| `QM.Finite.ssh_berryPhase_of_projector_eq` | [QM/Finite/Topology/SSH.lean](../QM/Finite/Topology/SSH.lean) |

## Green’s functions and response

| Declaration | Source file |
|---|---|
| `QM.Green.selectedGround_not_injective` | [QM/Green/GroundEdge/SelectedGround.lean](../QM/Green/GroundEdge/SelectedGround.lean) |
| `QM.Green.IsVRepGreenEqBy.unique_one` | [QM/Green/GroundEdge/OneParticle.lean](../QM/Green/GroundEdge/OneParticle.lean) |
| `QM.Green.not_isNRepGreen_pauliWitness` | [QM/Green/TwoMode/PauliWitness.lean](../QM/Green/TwoMode/PauliWitness.lean) |
| `QM.Green.eq_of_greenEns_eq_of_activeGap` | [QM/Green/FixedInteraction.lean](../QM/Green/FixedInteraction.lean) |
| `QM.Green.galitskii_migdal` | [QM/Green/GalitskiiMigdal.lean](../QM/Green/GalitskiiMigdal.lean) |
| `QM.Green.isPole_iff_det_dyson_eq_zero` | [QM/Green/Quasiparticle.lean](../QM/Green/Quasiparticle.lean) |
| `QM.Green.greenTwoState_eq_lehmann` | [QM/Green/TwoParticle.lean](../QM/Green/TwoParticle.lean) |
| `QM.Finite.hasDerivAt_kubo` | [QM/Finite/Kubo.lean](../QM/Finite/Kubo.lean) |
| `QM.Finite.symmetrizedWeight_eq_coth` | [QM/Finite/FluctuationDissipation.lean](../QM/Finite/FluctuationDissipation.lean) |
| `QM.Finite.thermal_f_sum_rule` | [QM/Finite/Matsubara.lean](../QM/Finite/Matsubara.lean) |
| `QM.Finite.thermal_bogoliubov` | [QM/Finite/Bogoliubov.lean](../QM/Finite/Bogoliubov.lean) |
| `QM.Finite.tendsto_sum_matsubaraTransform` | [QM/Finite/Matsubara.lean](../QM/Finite/Matsubara.lean) |
| `QM.Finite.tendsto_connectedBosonMode` | [QM/Finite/BosonicSum.lean](../QM/Finite/BosonicSum.lean) |
| `QM.Green.matsubaraTransform_eq_greenState` | [QM/Green/Matsubara.lean](../QM/Green/Matsubara.lean) |
| `QM.Green.norm_residue_sub_recovery_le` | [QM/Green/MatsubaraSamples.lean](../QM/Green/MatsubaraSamples.lean) |
| `QM.Green.residues_eq_of_fermionFreq_samples` | [QM/Green/MatsubaraSamples.lean](../QM/Green/MatsubaraSamples.lean) |
| `QM.Green.thermal_round_trip` | [QM/Green/ThermalStability.lean](../QM/Green/ThermalStability.lean) |
| `QM.Green.thermal_inverse_stability` | [QM/Green/ThermalStability.lean](../QM/Green/ThermalStability.lean) |
| `QM.Green.isLeast_trialEnergy` | [QM/Green/TrialEnergy.lean](../QM/Green/TrialEnergy.lean) |
| `QM.Finite.exists_matsubaraCoupling_radius` | [QM/Finite/MatsubaraCoupling.lean](../QM/Finite/MatsubaraCoupling.lean) |
| `QM.Green.Wick.matsubara_coeff_two_wick` | [QM/Green/Wick/Matsubara.lean](../QM/Green/Wick/Matsubara.lean) |
| `QM.Finite.integral_imagResponse` | [QM/Finite/ImaginaryResponse.lean](../QM/Finite/ImaginaryResponse.lean) |
| `QM.Green.lw_stationary_iff_dyson` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.screened_stationary_iff_dyson` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.quarticMoments_iff_eq_integral` | [QM/Green/QuarticMoments.lean](../QM/Green/QuarticMoments.lean) |
| `QM.Green.equalWeight_ground_not_injective` | [QM/Green/GroundEdge/EqualWeightCollision.lean](../QM/Green/GroundEdge/EqualWeightCollision.lean) |
| `QM.Green.isNRepGreen_iff_sectorGram` | [QM/Green/Representability/GramCriterion.lean](../QM/Green/Representability/GramCriterion.lean) |
| `QM.Green.FermionicQuartic.exists_propagator_iff` | [QM/Green/FermionicQuartic.lean](../QM/Green/FermionicQuartic.lean) |
| `QM.Green.FermionicQuartic.no_probability_moments` | [QM/Green/FermionicQuartic.lean](../QM/Green/FermionicQuartic.lean) |

## Self-consistent field convergence

| Declaration | Source file |
|---|---|
| `QM.ManyBody.optimalDamping_cluster_stationary` | [QM/ManyBody/SCF/OptimalDamping.lean](../QM/ManyBody/SCF/OptimalDamping.lean) |
| `Semialgebraic.scalar_projection` | [ForMathlib/Analysis/Polynomial/Elimination.lean](../ForMathlib/Analysis/Polynomial/Elimination.lean) |
| `QM.ManyBody.roothaan_parity` | [QM/ManyBody/SCF/RoothaanProjection.lean](../QM/ManyBody/SCF/RoothaanProjection.lean) |
| `QM.ManyBody.roothaan_converges_of_strict_fock_bound` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.roothaan_two_cycle_at_gap` | [QM/ManyBody/SCF/RoothaanCycle.lean](../QM/ManyBody/SCF/RoothaanCycle.lean) |

## Magnetic order in spin systems

| Declaration | Source file |
|---|---|
| `QM.ManyBody.LiebMattis.Model.marshall` | [QM/ManyBody/Lattice/GeneralSpin.lean](../QM/ManyBody/Lattice/GeneralSpin.lean) |
| `QM.ManyBody.LiebMattis.Model.lieb_mattis` | [QM/ManyBody/Lattice/GeneralSpin.lean](../QM/ManyBody/Lattice/GeneralSpin.lean) |
| `QM.ManyBody.LiebMattis.Model.ground_spin` | [QM/ManyBody/Lattice/GeneralSpin.lean](../QM/ManyBody/Lattice/GeneralSpin.lean) |
| `QM.ManyBody.MerminWagner.mermin_wagner` | [QM/ManyBody/Lattice/MerminWagner.lean](../QM/ManyBody/Lattice/MerminWagner.lean) |
| `QM.ManyBody.Ising.spontaneous` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.XXZ.isotropic_limit` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.pinned_gap` | [QM/ManyBody/Lattice/XXZGap.lean](../QM/ManyBody/Lattice/XXZGap.lean) |
| `QM.ManyBody.XXZ.perimeter_decay` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.surface_order` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.easy_axis_order` | [QM/ManyBody/Lattice/Order/EasyAxis.lean](../QM/ManyBody/Lattice/Order/EasyAxis.lean) |
| `QM.ManyBody.XXZ.free_order` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.refined_quarter_bounds` | [QM/ManyBody/Lattice/Order/Grouped/Threshold.lean](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) |
| `QM.ManyBody.XXZ.Blocks.spontaneous_iff` | [QM/ManyBody/Lattice/Order/Blocks/Criterion.lean](../QM/ManyBody/Lattice/Order/Blocks/Criterion.lean) |
| `QM.ManyBody.XXZ.activation` | [QM/ManyBody/Lattice/Order/Blocks/Activation.lean](../QM/ManyBody/Lattice/Order/Blocks/Activation.lean) |

## Hubbard magnetism and lattice flux

| Declaration | Source file |
|---|---|
| `QM.ManyBody.Nagaoka.nagaoka` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.Nagaoka.nagaoka_multiplet` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.hubbard_attractive_unique` | [QM/ManyBody/Lattice/LiebAttractive.lean](../QM/ManyBody/Lattice/LiebAttractive.lean) |
| `QM.ManyBody.lieb_hubbard` | [QM/ManyBody/Lattice/Lieb.lean](../QM/ManyBody/Lattice/Lieb.lean) |
| `QM.ManyBody.exists_mirror_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseMirror.lean](../QM/ManyBody/Lattice/FluxPhaseMirror.lean) |
| `QM.ManyBody.squareTorus_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseSquareTorus.lean](../QM/ManyBody/Lattice/FluxPhaseSquareTorus.lean) |
| `QM.ManyBody.exists_hubbard_mirror_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean) |
| `QM.ManyBody.squareTorus_hubbard_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseHubbardTorus.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardTorus.lean) |
| `QM.ManyBody.theta_flux_counterexample` | [QM/ManyBody/Lattice/FluxPhaseBipartite.lean](../QM/ManyBody/Lattice/FluxPhaseBipartite.lean) |
| `QM.ManyBody.outerplanar_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean](../QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean) |

## Electronic structure and many-body perturbation theory

| Declaration | Source file |
|---|---|
| `QM.ManyBody.ringCCD_energy` | [QM/ManyBody/Response/RingRiccati.lean](../QM/ManyBody/Response/RingRiccati.lean) |
| `QM.ManyBody.casida_frequencies` | [QM/ManyBody/Response/RingRiccati.lean](../QM/ManyBody/Response/RingRiccati.lean) |
| `QM.ManyBody.Thouless.thouless` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.particle_hole_stability` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.Flat.counterexample` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.slaterCondon_diag` | [QM/ManyBody/Wavefunction/SlaterCondon.lean](../QM/ManyBody/Wavefunction/SlaterCondon.lean) |
| `QM.ManyBody.brillouin` | [QM/ManyBody/Wavefunction/Brillouin.lean](../QM/ManyBody/Wavefunction/Brillouin.lean) |
| `QM.ManyBody.exp_bijOn` | [QM/ManyBody/Wavefunction/Exponential.lean](../QM/ManyBody/Wavefunction/Exponential.lean) |
| `QM.ManyBody.sizeConsistent` | [QM/ManyBody/Wavefunction/SizeConsistency.lean](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| `QM.ManyBody.hubbardDimer_cid_gt` | [QM/ManyBody/Wavefunction/SizeConsistency.lean](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| `QM.ManyBody.canonical_mp2` | [QM/ManyBody/Wavefunction/MP2.lean](../QM/ManyBody/Wavefunction/MP2.lean) |
| `QM.Finite.freeEnergy_perturbation_limits` | [QM/Finite/ThermalPerturbation.lean](../QM/Finite/ThermalPerturbation.lean) |
| `QM.Finite.finite_curvature_iff_scalar` | [QM/Finite/DegeneratePerturbation.lean](../QM/Finite/DegeneratePerturbation.lean) |
| `QM.Finite.degenerate_ground_quadratic` | [QM/Finite/DegenerateGroundEnergy.lean](../QM/Finite/DegenerateGroundEnergy.lean) |
| `QM.Finite.thermal_ground_agreement` | [QM/Finite/ThermalGroundAgreement.lean](../QM/Finite/ThermalGroundAgreement.lean) |
| `QM.ManyBody.koopmans_removal` | [QM/ManyBody/Koopmans.lean](../QM/ManyBody/Koopmans.lean) |

## One-body density matrices and quasi-free states

| Declaration | Source file |
|---|---|
| `DFT.Lattice.RDMFT.ensembleRepresentable_iff_quasiFree` | [DFT/Lattice/RDMFT/QuasiFree.lean](../DFT/Lattice/RDMFT/QuasiFree.lean) |
| `QM.ManyBody.quasiFree_fixedNumber_iff` | [QM/ManyBody/QuasiFreeNumber.lean](../QM/ManyBody/QuasiFreeNumber.lean) |

## Superconductivity and pairing

| Declaration | Source file |
|---|---|
| `QM.Green.Eliashberg.linearized_pairing_iff` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.Migdal.uniform_vertex` | [QM/Green/Superconductivity/Migdal.lean](../QM/Green/Superconductivity/Migdal.lean) |
| `QM.Green.Migdal.static_limit` | [QM/Green/Superconductivity/Migdal.lean](../QM/Green/Superconductivity/Migdal.lean) |
| `QM.Green.Migdal.forward_limit` | [QM/Green/Superconductivity/ForwardVertex.lean](../QM/Green/Superconductivity/ForwardVertex.lean) |
| `QM.Green.nambuGreen_eq_resolvent` | [QM/Green/TwoMode/Nambu.lean](../QM/Green/TwoMode/Nambu.lean) |
| `QM.ManyBody.tendsto_rdm2_etaPair_eigenvalue_per_site` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.QuadraticFermion.vacuum` | [QM/ManyBody/QuadraticFermions.lean](../QM/ManyBody/QuadraticFermions.lean) |
| `QM.ManyBody.Nambu.represents_iff` | [QM/ManyBody/Pairing/StrictBounds.lean](../QM/ManyBody/Pairing/StrictBounds.lean) |
| `QM.ManyBody.Nambu.projector_iff` | [QM/ManyBody/Pairing/ProjectorInverse.lean](../QM/ManyBody/Pairing/ProjectorInverse.lean) |
| `DFT.Lattice.Bridge.Pairing.projector_iff` | [DFT/Lattice/Bridge/PairingCompletion.lean](../DFT/Lattice/Bridge/PairingCompletion.lean) |
| `DFT.Lattice.Bridge.PairedSites.no_vacuum` | [DFT/Lattice/Bridge/PairedSiteDensities.lean](../DFT/Lattice/Bridge/PairedSiteDensities.lean) |
| `QM.ManyBody.projector_tangent` | [QM/ManyBody/PairingResponse.lean](../QM/ManyBody/PairingResponse.lean) |
| `DFT.Lattice.Bridge.PairedSites.quadratic_onset` | [DFT/Lattice/Bridge/PairingPerturbation.lean](../DFT/Lattice/Bridge/PairingPerturbation.lean) |
| `DFT.Lattice.Bridge.PairedSites.ensemble_exists` | [DFT/Lattice/Bridge/PairingEnsemble.lean](../DFT/Lattice/Bridge/PairingEnsemble.lean) |
| `DFT.Lattice.Bridge.PairedSites.zero_hopping_scalar` | [DFT/Lattice/Bridge/PairingEnsemble.lean](../DFT/Lattice/Bridge/PairingEnsemble.lean) |
| `DFT.Lattice.Bridge.PairedSites.hopping_stability` | [DFT/Lattice/Bridge/PairingStability.lean](../DFT/Lattice/Bridge/PairingStability.lean) |
| `DFT.Lattice.Bridge.PairedSites.degenerate_reference` | [DFT/Lattice/Bridge/PairingDegeneracy.lean](../DFT/Lattice/Bridge/PairingDegeneracy.lean) |
| `DFT.Lattice.Bridge.PairedSites.Obstructed.gap_bound` | [DFT/Lattice/Bridge/PairingGap.lean](../DFT/Lattice/Bridge/PairingGap.lean) |
| `DFT.Lattice.Bridge.PairedSites.no_fixed_cooling` | [DFT/Lattice/Bridge/PairingThermal.lean](../DFT/Lattice/Bridge/PairingThermal.lean) |
| `DFT.Lattice.Bridge.PairedSites.limit_eq_iff` | [DFT/Lattice/Bridge/PairingSelection.lean](../DFT/Lattice/Bridge/PairingSelection.lean) |
| `QM.ManyBody.Nambu.Exchange.probabilities` | [QM/ManyBody/Pairing/OccupationSpectrum.lean](../QM/ManyBody/Pairing/OccupationSpectrum.lean) |
| `QM.ManyBody.QuadraticFermion.reflection` | [QM/ManyBody/Pairing/Reflection.lean](../QM/ManyBody/Pairing/Reflection.lean) |
| `DFT.Lattice.Bridge.PairedSites.Cooling.minimum` | [DFT/Lattice/Bridge/Cooling/Optimum.lean](../DFT/Lattice/Bridge/Cooling/Optimum.lean) |
| `DFT.Lattice.Bridge.PairedSites.Cooling.rank_four` | [DFT/Lattice/Bridge/Cooling/Spectrum.lean](../DFT/Lattice/Bridge/Cooling/Spectrum.lean) |
| `DFT.Lattice.Bridge.PairedSites.Cooling.excitations` | [DFT/Lattice/Bridge/Cooling/Spectrum.lean](../DFT/Lattice/Bridge/Cooling/Spectrum.lean) |
| `DFT.Lattice.Bridge.PairedSites.Cooling.absolute` | [DFT/Lattice/Bridge/Cooling/Absolute.lean](../DFT/Lattice/Bridge/Cooling/Absolute.lean) |
| `DFT.Lattice.Bridge.PairedSites.Cooling.fields` | [DFT/Lattice/Bridge/Cooling/Sources.lean](../DFT/Lattice/Bridge/Cooling/Sources.lean) |
| `QM.ManyBody.PairSource.pairing_eq_zero_iff` | [QM/ManyBody/Pairing/Source.lean](../QM/ManyBody/Pairing/Source.lean) |
| `QM.ManyBody.BoseMode.ham_displaced` | [QM/ManyBody/Bose/Displacement.lean](../QM/ManyBody/Bose/Displacement.lean) |
| `DFT.Lattice.Bridge.BoseMode.thermal_inverse` | [DFT/Lattice/Bridge/BoseMode.lean](../DFT/Lattice/Bridge/BoseMode.lean) |
| `DFT.Lattice.Bridge.BoseMode.Squeezed.ground_range` | [DFT/Lattice/Bridge/BoseSqueezing.lean](../DFT/Lattice/Bridge/BoseSqueezing.lean) |
| `DFT.Lattice.Bridge.BoseMode.order_of_limits` | [DFT/Lattice/Bridge/BoseLimits.lean](../DFT/Lattice/Bridge/BoseLimits.lean) |
| `DFT.Lattice.Bridge.BoseCloud.Shells.order_of_limits` | [DFT/Lattice/Bridge/BoseDispersion.lean](../DFT/Lattice/Bridge/BoseDispersion.lean) |
| `DFT.Lattice.Bridge.BoseCloud.Cubic.order_of_limits` | [DFT/Lattice/Bridge/BoseCubic/Source.lean](../DFT/Lattice/Bridge/BoseCubic/Source.lean) |
| `DFT.Lattice.Bridge.BoseCloud.Cubic.joint_gap` | [DFT/Lattice/Bridge/BoseCubic/Gap.lean](../DFT/Lattice/Bridge/BoseCubic/Gap.lean) |
| `DFT.Lattice.Bridge.BoseCloud.Cubic.target_limit` | [DFT/Lattice/Bridge/BoseCubic/Targets.lean](../DFT/Lattice/Bridge/BoseCubic/Targets.lean) |
| `DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive.fixed_density` | [DFT/Lattice/Bridge/BoseCubic/Repulsive/Order.lean](../DFT/Lattice/Bridge/BoseCubic/Repulsive/Order.lean) |
| `DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive.survival` | [DFT/Lattice/Bridge/BoseCubic/Repulsive/Inverse.lean](../DFT/Lattice/Bridge/BoseCubic/Repulsive/Inverse.lean) |
| `QM.ManyBody.Bose.Repulsive.order_of_limits` | [QM/ManyBody/Bose/Order.lean](../QM/ManyBody/Bose/Order.lean) |
| `DFT.Lattice.Bridge.BoseMode.Interacting.small_fields` | [DFT/Lattice/Bridge/BoseInteracting.lean](../DFT/Lattice/Bridge/BoseInteracting.lean) |
| `DFT.Lattice.Bridge.BoseLattice.thermal_inverse` | [DFT/Lattice/Bridge/BoseLattice/Inverse.lean](../DFT/Lattice/Bridge/BoseLattice/Inverse.lean) |
| `DFT.Lattice.Bridge.BoseLattice.Onsite.cancellation` | [DFT/Lattice/Bridge/BoseLattice/Neighbours.lean](../DFT/Lattice/Bridge/BoseLattice/Neighbours.lean) |
| `DFT.Lattice.Bridge.BoseLattice.Paired.ground_range` | [DFT/Lattice/Bridge/BoseLattice/Pairing.lean](../DFT/Lattice/Bridge/BoseLattice/Pairing.lean) |
| `DFT.Lattice.Bridge.BoseLattice.Paired.onsite_range` | [DFT/Lattice/Bridge/BoseLattice/OnsiteRange.lean](../DFT/Lattice/Bridge/BoseLattice/OnsiteRange.lean) |
| `DFT.Lattice.Bridge.BoseLattice.Paired.imaginary_fit` | [DFT/Lattice/Bridge/BoseLattice/Imaginary.lean](../DFT/Lattice/Bridge/BoseLattice/Imaginary.lean) |
| `DFT.Lattice.Bridge.BoseLattice.Paired.Flux.uniform_range` | [DFT/Lattice/Bridge/BoseLattice/FluxRange.lean](../DFT/Lattice/Bridge/BoseLattice/FluxRange.lean) |
| `DFT.Lattice.Bridge.BoseLattice.gap_bounds` | [DFT/Lattice/Bridge/BoseLattice/Cooling.lean](../DFT/Lattice/Bridge/BoseLattice/Cooling.lean) |

## London dispersion and hydrogen dissociation

| Declaration | Source file |
|---|---|
| `QM.Dispersion.finite_fragment_london` | [QM/Dispersion/FiniteFragments.lean](../QM/Dispersion/FiniteFragments.lean) |
| `QM.Dispersion.hydrogen_london_uniform` | [QM/Dispersion/Channels/UniformLondon.lean](../QM/Dispersion/Channels/UniformLondon.lean) |
| `QM.Dispersion.hydrogen_singlet_london_seventh_order` | [QM/Dispersion/Channels/Response/SingletRate.lean](../QM/Dispersion/Channels/Response/SingletRate.lean) |
| `QM.Dispersion.tendsto_hydrogen_dissociation` | [QM/Dispersion/MolecularLowerBound.lean](../QM/Dispersion/MolecularLowerBound.lean) |

## Dispersion in dielectrics, sheets and wires

| Declaration | Source file |
|---|---|
| `QM.Dispersion.DiluteDielectrics.tendsto_freeEnergyPerArea` | [QM/Dispersion/DiluteLondon.lean](../QM/Dispersion/DiluteLondon.lean) |
| `QM.Dispersion.DielectricSpectrum.zero_temperature_limit` | [QM/Dispersion/ZeroTemperature.lean](../QM/Dispersion/ZeroTemperature.lean) |
| `QM.Dispersion.idealMirrorEnergy_eq` | [QM/Dispersion/IdealMirror.lean](../QM/Dispersion/IdealMirror.lean) |
| `QM.Dispersion.OrderedFluid.pressure_pos` | [QM/Dispersion/FluidPressure.lean](../QM/Dispersion/FluidPressure.lean) |
| `QM.Dispersion.grapheneEnergy_law` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.tendsto_runningGrapheneEnergy` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.tendsto_mixedSheetEnergy` | [QM/Dispersion/MixedSheet.lean](../QM/Dispersion/MixedSheet.lean) |
| `QM.Dispersion.tendsto_metallicWireEnergy` | [QM/Dispersion/MetallicWire.lean](../QM/Dispersion/MetallicWire.lean) |
| `QM.Dispersion.RetardedMatsubara.static_freeEnergy` | [QM/Dispersion/RetardedMatsubara.lean](../QM/Dispersion/RetardedMatsubara.lean) |
| `QM.Dispersion.HalfSpacePair.freeEnergyPerArea_eq` | [QM/Dispersion/Hamaker.lean](../QM/Dispersion/Hamaker.lean) |
| `QM.Dispersion.plasmonEnergyPerArea_eq` | [QM/Dispersion/MetallicSheet.lean](../QM/Dispersion/MetallicSheet.lean) |
| `QM.Dispersion.tendsto_hydrodynamicEnergyPerArea` | [QM/Dispersion/MetallicSheet.lean](../QM/Dispersion/MetallicSheet.lean) |
| `QM.Dispersion.tendsto_sternSheetEnergy` | [QM/Dispersion/SternSheet.lean](../QM/Dispersion/SternSheet.lean) |
| `QM.Dispersion.fermiDiskPolarizability_eq` | [QM/Dispersion/FermiDisk.lean](../QM/Dispersion/FermiDisk.lean) |

## Thermal DFT and grid limits on the ring

| Declaration | Source file |
|---|---|
| `DFT.Continuum.Torus.Thermal.RingSpectrum.heatOperator_trace` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_unique` | [DFT/Continuum/Torus/Thermal/Uniqueness.lean](../DFT/Continuum/Torus/Thermal/Uniqueness.lean) |
| `DFT.Continuum.Torus.Thermal.variational_partition_isLUB` | [DFT/Continuum/Torus/Thermal/Partition.lean](../DFT/Continuum/Torus/Thermal/Partition.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_density_potential` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_constrained_search` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_differentiable_iff` | [DFT/Continuum/Torus/Thermal/Derivative.lean](../DFT/Continuum/Torus/Thermal/Derivative.lean) |
| `QM.ManyBody.Torus.Ring.grid_ground_limit` | [QM/ManyBody/Torus/Ring/GroundLimit.lean](../QM/ManyBody/Torus/Ring/GroundLimit.lean) |
| `QM.ManyBody.Torus.Ring.tendsto_discreteHeatTrace` | [QM/ManyBody/Torus/Ring/HeatTraceLimit.lean](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) |

## Partially filled Fourier shells

| Declaration | Source file |
|---|---|
| `QM.ManyBody.Torus.OpenShell.hasEnergy_iff_mem_groundSpace` | [QM/ManyBody/Torus/OpenShell.lean](../QM/ManyBody/Torus/OpenShell.lean) |
| `QM.ManyBody.Torus.OpenShell.groundSpace_finrank` | [QM/ManyBody/Torus/OpenShell.lean](../QM/ManyBody/Torus/OpenShell.lean) |

## Schrödinger operators

| Declaration | Source file |
|---|---|
| `SturmLiouville.exists_eigenvalues_courant` | [ForMathlib/Analysis/SturmLiouville/Courant.lean](../ForMathlib/Analysis/SturmLiouville/Courant.lean) |
| `QM.ManyBody.Torus.Ring.isLeast_fluxEnergy` | [QM/ManyBody/Torus/Ring/Flux.lean](../QM/ManyBody/Torus/Ring/Flux.lean) |
| `SchwartzMap.hardy_inequality` | [ForMathlib/Analysis/Hardy.lean](../ForMathlib/Analysis/Hardy.lean) |
| `QM.Schrodinger.Basis.WeakCusp.kinetic_cutoff` | [QM/Schrodinger/Basis/Cutoff.lean](../QM/Schrodinger/Basis/Cutoff.lean) |
| `QM.Schrodinger.Basis.Ritz.cusp_rate` | [QM/Schrodinger/Basis/Variational.lean](../QM/Schrodinger/Basis/Variational.lean) |
| `QM.Schrodinger.Basis.Ritz.leading` | [QM/Schrodinger/Basis/LeadingError.lean](../QM/Schrodinger/Basis/LeadingError.lean) |
| `QM.Schrodinger.Dirac.subcritical` | [QM/Schrodinger/Dirac/Coupling.lean](../QM/Schrodinger/Dirac/Coupling.lean) |
| `QM.Schrodinger.Dirac.Electrostatic.pauli` | [QM/Schrodinger/Dirac/SchwartzPauli.lean](../QM/Schrodinger/Dirac/SchwartzPauli.lean) |
| `QM.Schrodinger.HVZ.coulomb_virial` | [QM/Schrodinger/HVZ/Virial.lean](../QM/Schrodinger/HVZ/Virial.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_equilibrium` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hvz` | [QM/Schrodinger/HVZ/Ground.lean](../QM/Schrodinger/HVZ/Ground.lean) |
| `QM.Schrodinger.HVZ.fermionic_hvz` | [QM/Schrodinger/HVZ/FermionicUpper.lean](../QM/Schrodinger/HVZ/FermionicUpper.lean) |
| `QM.Schrodinger.HVZ.fermionic_zhislin` | [QM/Schrodinger/HVZ/FermionicBinding.lean](../QM/Schrodinger/HVZ/FermionicBinding.lean) |
| `QM.Schrodinger.HVZ.fermionic_molecule_ground_state_density` | [QM/Schrodinger/HVZ/FermionicBinding.lean](../QM/Schrodinger/HVZ/FermionicBinding.lean) |
| `QM.Schrodinger.HVZ.molecular_minMax` | [QM/Schrodinger/HVZ/MolecularMinMax.lean](../QM/Schrodinger/HVZ/MolecularMinMax.lean) |
| `QM.Schrodinger.HVZ.molecule_ground_state` | [QM/Schrodinger/HVZ/Ground.lean](../QM/Schrodinger/HVZ/Ground.lean) |
| `QM.Schrodinger.HVZ.zhislin` | [QM/Schrodinger/HVZ/Ground.lean](../QM/Schrodinger/HVZ/Ground.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_electron` | [QM/Schrodinger/Kato/Theorem.lean](../QM/Schrodinger/Kato/Theorem.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_nuclear` | [QM/Schrodinger/Kato/Theorem.lean](../QM/Schrodinger/Kato/Theorem.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.kato_regularity` | [QM/Schrodinger/Kato/Theorem.lean](../QM/Schrodinger/Kato/Theorem.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_isEssentiallySelfAdjoint` | [QM/Schrodinger/Molecular.lean](../QM/Schrodinger/Molecular.lean) |

## Spherical harmonics

| Declaration | Source file |
|---|---|
| `QM.AngularMomentum.SphericalHarmonics.Ylm_addition` | [QM/AngularMomentum/SphericalHarmonics/Addition.lean](../QM/AngularMomentum/SphericalHarmonics/Addition.lean) |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_hilbertBasis` | [QM/AngularMomentum/SphericalHarmonics/Completeness.lean](../QM/AngularMomentum/SphericalHarmonics/Completeness.lean) |
| `QM.AngularMomentum.SphericalHarmonics.finrank_sphericalHarmonics` | [QM/AngularMomentum/SphericalHarmonics/Restriction.lean](../QM/AngularMomentum/SphericalHarmonics/Restriction.lean) |

## History

**Status (2026-11-25): seeded automatically** from the declarations named in the README section "Main results".
2026-11-26: `DFT.Lattice.Spin.generic_hk_hubbard` removed by Miguel (it is a corollary of `DFT.Lattice.Spin.generic_hk_spin`). Every listed
result is now in the blueprint, and CI runs the blueprint check with `--strict`.
2026-11-30: Hardy's inequality and Kato's theorem (E3) added by Miguel; results in the Mathlib/Physlib namespaces
`SchwartzMap`, `QuantumMechanics` and `LinearPMap` are now recognized by the check.
2026-11-27: `DFT.Lattice.KohnSham.ks_potential_exists` and `DFT.Lattice.KohnSham.ks_potential_exists_interior` generalised by Miguel's approval: the
hypotheses `0 < N < M` were dropped (no longer used since the proof goes through the scope framework).
2026-12-01: Kato's cusp theorem added by Miguel (`kato_regularity`, `kato_cusp_nuclear`, `kato_cusp_electron`). Every
H² eigenfunction of the molecular Hamiltonian satisfies the nuclear and electron–electron cusp conditions.
2026-12-02: the HVZ theorem, Zhislin's theorem and the existence of molecular ground states added by Miguel (`hvz`,
`zhislin`, `molecule_ground_state`; no symmetry constraint).

On 2026-12-15 the index was reduced from 908 declarations to 259 main results. All supporting declarations remain in Lean and the blueprint.
