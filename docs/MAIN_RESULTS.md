# Main results

The declarations listed here are the main results of the repository. The [contribution rules](AGENTS.md) govern this list.

- Lean checks every declaration for existence with `lake exe checkdecls`.
- The blueprint must reference every declaration with `\lean{...}`. CI verifies this with `scripts/ci/check_main_results.py --strict`.
- Changing the *statement* of a listed result needs explicit approval by Miguel.

## Lattice DFT

| Declaration | Source file |
|---|---|
| `DFT.Lattice.Bridge.HubbardDimer.existsUnique_dimerRoot` | [DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean](../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric` | [DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean](../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric_KS` | [DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean](../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric_benchmark` | [DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean](../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.Response.frequency_residues` | [DFT/Lattice/Bridge/HubbardDimerResponse.lean](../DFT/Lattice/Bridge/HubbardDimerResponse.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.Response.no_static_kernel` | [DFT/Lattice/Bridge/HubbardDimerResponse.lean](../DFT/Lattice/Bridge/HubbardDimerResponse.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.dimerXCEnergy_eq` | [DFT/Lattice/Bridge/HubbardDimerXC.lean](../DFT/Lattice/Bridge/HubbardDimerXC.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.hasDerivAt_dimerXCEnergy` | [DFT/Lattice/Bridge/HubbardDimerXC.lean](../DFT/Lattice/Bridge/HubbardDimerXC.lean) |
| `DFT.Lattice.Bridge.HubbardDimer.hasDerivAt_dimerXCEnergy_zero` | [DFT/Lattice/Bridge/HubbardDimerXC.lean](../DFT/Lattice/Bridge/HubbardDimerXC.lean) |
| `DFT.Lattice.Bridge.HubbardTrimer.lieb_certificate` | [DFT/Lattice/Bridge/HubbardTrimerCertificate.lean](../DFT/Lattice/Bridge/HubbardTrimerCertificate.lean) |
| `DFT.Lattice.GenericHK.dimH_nonUVDens_lattice_fermions_w` | [DFT/Lattice/GenericHK/Codimension.lean](../DFT/Lattice/GenericHK/Codimension.lean) |
| `DFT.Lattice.GenericHK.generic_hk_lattice_fermions_w` | [DFT/Lattice/GenericHK/Main.lean](../DFT/Lattice/GenericHK/Main.lean) |
| `DFT.Lattice.Genericity.NonUVDens` | [DFT/Lattice/Genericity/Codimension.lean](../DFT/Lattice/Genericity/Codimension.lean) |
| `DFT.Lattice.Genericity.dimH_nonUVDens_le` | [DFT/Lattice/Genericity/Codimension.lean](../DFT/Lattice/Genericity/Codimension.lean) |
| `DFT.Lattice.KohnSham.shamSchluter_density_error` | [DFT/Lattice/KohnSham/ShamSchluter.lean](../DFT/Lattice/KohnSham/ShamSchluter.lean) |
| `DFT.Lattice.KohnSham.shamSchluter_iff_density_match` | [DFT/Lattice/KohnSham/ShamSchluter.lean](../DFT/Lattice/KohnSham/ShamSchluter.lean) |
| `DFT.Lattice.KohnSham.staticResponse_dyson` | [DFT/Lattice/KohnSham/StaticResponse.lean](../DFT/Lattice/KohnSham/StaticResponse.lean) |
| `DFT.Lattice.KohnSham.staticResponse_xc_kernel` | [DFT/Lattice/KohnSham/StaticResponse.lean](../DFT/Lattice/KohnSham/StaticResponse.lean) |
| `DFT.Lattice.KohnSham.aufbau_lowest` | [DFT/Lattice/KohnSham/Aufbau.lean](../DFT/Lattice/KohnSham/Aufbau.lean) |
| `DFT.Lattice.KohnSham.ks_potential_exists` | [DFT/Lattice/KohnSham/Existence.lean](../DFT/Lattice/KohnSham/Existence.lean) |
| `DFT.Lattice.KohnSham.ks_potential_exists_interior` | [DFT/Lattice/KohnSham/Hypersimplex.lean](../DFT/Lattice/KohnSham/Hypersimplex.lean) |
| `DFT.Lattice.KohnSham.lattice_myksoda` | [DFT/Lattice/KohnSham/RegularizedKS.lean](../DFT/Lattice/KohnSham/RegularizedKS.lean) |
| `DFT.Lattice.KohnSham.ks_potential_generic_unique` | [DFT/Lattice/KohnSham/Uniqueness.lean](../DFT/Lattice/KohnSham/Uniqueness.lean) |
| `DFT.Lattice.KohnSham.xcEnergy_sub_exchange_eq_acfd` | [DFT/Lattice/KohnSham/ACFD.lean](../DFT/Lattice/KohnSham/ACFD.lean) |
| `DFT.Lattice.KohnSham.Thermal.integral_pairEnergy` | [DFT/Lattice/KohnSham/ThermalACFD.lean](../DFT/Lattice/KohnSham/ThermalACFD.lean) |
| `DFT.Lattice.KohnSham.Thermal.correlation_nonpos` | [DFT/Lattice/KohnSham/ThermalACFD.lean](../DFT/Lattice/KohnSham/ThermalACFD.lean) |
| `DFT.Lattice.KohnSham.Thermal.thermal_acfd` | [DFT/Lattice/KohnSham/ThermalACFD.lean](../DFT/Lattice/KohnSham/ThermalACFD.lean) |
| `DFT.Lattice.Spin.generic_hk_spin_field` | [DFT/Lattice/Spin/Field.lean](../DFT/Lattice/Spin/Field.lean) |
| `DFT.Lattice.Spin.groundState_field_shift` | [DFT/Lattice/Spin/Field.lean](../DFT/Lattice/Spin/Field.lean) |
| `DFT.Lattice.Spin.generic_hk_spin` | [DFT/Lattice/Spin/Resolved.lean](../DFT/Lattice/Spin/Resolved.lean) |
| `DFT.Lattice.StrongPotential.T` | [DFT/Lattice/StrongPotential/PowerSums.lean](../DFT/Lattice/StrongPotential/PowerSums.lean) |
| `DFT.dimH_image_le_of_pointwise_lipschitz` | [ForMathlib/MeasureTheory/ZeroSetDim.lean](../ForMathlib/MeasureTheory/ZeroSetDim.lean) |
| `DFT.dimH_zeroSet_add_one_le` | [ForMathlib/MeasureTheory/ZeroSetDim.lean](../ForMathlib/MeasureTheory/ZeroSetDim.lean) |

## Time-dependent DFT on lattices

| Declaration | Source file |
|---|---|
| `DFT.Lattice.TDDFT.ft_theorem2_counterexample` | [DFT/Lattice/TDDFT/Counterexample.lean](../DFT/Lattice/TDDFT/Counterexample.lean) |
| `DFT.Lattice.TDDFT.kfb_sq_w` | [DFT/Lattice/TDDFT/Counterexample.lean](../DFT/Lattice/TDDFT/Counterexample.lean) |
| `DFT.Lattice.TDDFT.square_not_mem_omega` | [DFT/Lattice/TDDFT/Counterexample.lean](../DFT/Lattice/TDDFT/Counterexample.lean) |
| `DFT.Lattice.TDDFT.ens_purify` | [DFT/Lattice/TDDFT/Ensemble.lean](../DFT/Lattice/TDDFT/Ensemble.lean) |
| `DFT.Lattice.TDDFT.td_kohn_sham_ensemble` | [DFT/Lattice/TDDFT/Ensemble.lean](../DFT/Lattice/TDDFT/Ensemble.lean) |
| `DFT.Lattice.TDDFT.van_leeuwen_ens` | [DFT/Lattice/TDDFT/Ensemble.lean](../DFT/Lattice/TDDFT/Ensemble.lean) |
| `DFT.Lattice.TDDFT.td_existence` | [DFT/Lattice/TDDFT/Existence.lean](../DFT/Lattice/TDDFT/Existence.lean) |
| `DFT.Lattice.TDDFT.td_uniqueness` | [DFT/Lattice/TDDFT/Existence.lean](../DFT/Lattice/TDDFT/Existence.lean) |
| `DFT.Lattice.TDDFT.square_kMat_degenerate` | [DFT/Lattice/TDDFT/ForceBalance.lean](../DFT/Lattice/TDDFT/ForceBalance.lean) |
| `DFT.Lattice.TDDFT.hubbard_triplet_frozen` | [DFT/Lattice/TDDFT/Frozen.lean](../DFT/Lattice/TDDFT/Frozen.lean) |
| `DFT.Lattice.TDDFT.hubbard_triplet_not_mem_omega` | [DFT/Lattice/TDDFT/Frozen.lean](../DFT/Lattice/TDDFT/Frozen.lean) |
| `DFT.Lattice.TDDFT.not_mem_omega_of_frozen` | [DFT/Lattice/TDDFT/Frozen.lean](../DFT/Lattice/TDDFT/Frozen.lean) |
| `DFT.Lattice.TDDFT.goodOn_unique` | [DFT/Lattice/TDDFT/Global.lean](../DFT/Lattice/TDDFT/Global.lean) |
| `DFT.Lattice.TDDFT.td_global` | [DFT/Lattice/TDDFT/Global.lean](../DFT/Lattice/TDDFT/Global.lean) |
| `DFT.Lattice.TDDFT.generic_ground_mem_omega` | [DFT/Lattice/TDDFT/GroundStart.lean](../DFT/Lattice/TDDFT/GroundStart.lean) |
| `DFT.Lattice.TDDFT.td_kohn_sham` | [DFT/Lattice/TDDFT/KohnSham.lean](../DFT/Lattice/TDDFT/KohnSham.lean) |
| `DFT.Lattice.TDDFT.van_leeuwen` | [DFT/Lattice/TDDFT/KohnSham.lean](../DFT/Lattice/TDDFT/KohnSham.lean) |
| `DFT.Lattice.TDDFT.van_leeuwen_unique` | [DFT/Lattice/TDDFT/KohnSham.lean](../DFT/Lattice/TDDFT/KohnSham.lean) |
| `DFT.Lattice.TDDFT.generic_ground_mem_omega_spin` | [DFT/Lattice/TDDFT/Spin.lean](../DFT/Lattice/TDDFT/Spin.lean) |
| `DFT.Lattice.TDDFT.td_spin_existence` | [DFT/Lattice/TDDFT/Spin.lean](../DFT/Lattice/TDDFT/Spin.lean) |
| `DFT.Lattice.TDDFT.td_spin_uniqueness` | [DFT/Lattice/TDDFT/Spin.lean](../DFT/Lattice/TDDFT/Spin.lean) |

## Scope and its lattice instances

| Declaration | Source file |
|---|---|
| `DFT.Lattice.KohnSham.lieb_concaveOn_coupling` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.deriv_lieb_coupling_eq_trv` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.integral_deriv_lieb_coupling` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.integral_trv_lieb_coupling` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.correlation_energy_signs` | [DFT/Lattice/KohnSham/AdiabaticConnection.lean](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) |
| `DFT.Lattice.KohnSham.hasDerivAt_fractionalOrbitalEnergy` | [DFT/Lattice/KohnSham/Janak.lean](../DFT/Lattice/KohnSham/Janak.lean) |
| `DFT.Lattice.KohnSham.janak_occupation_derivative` | [DFT/Lattice/KohnSham/Janak.lean](../DFT/Lattice/KohnSham/Janak.lean) |
| `DFT.Lattice.KohnSham.fundamentalGap` | [DFT/Lattice/KohnSham/FundamentalGap.lean](../DFT/Lattice/KohnSham/FundamentalGap.lean) |
| `DFT.Lattice.KohnSham.fundamentalGap_gauge` | [DFT/Lattice/KohnSham/FundamentalGap.lean](../DFT/Lattice/KohnSham/FundamentalGap.lean) |
| `DFT.Lattice.KohnSham.collinearExchange_eq` | [DFT/Lattice/KohnSham/SpinScaling.lean](../DFT/Lattice/KohnSham/SpinScaling.lean) |
| `DFT.Lattice.KohnSham.collinearExchange_spin_scaling` | [DFT/Lattice/KohnSham/SpinScaling.lean](../DFT/Lattice/KohnSham/SpinScaling.lean) |
| `DFT.Lattice.KohnSham.xcEnergy_eq_integral_covariance` | [DFT/Lattice/KohnSham/Hartree.lean](../DFT/Lattice/KohnSham/Hartree.lean) |
| `DFT.Lattice.KohnSham.exists_two_sector_minimizer` | [DFT/Lattice/KohnSham/FractionalNumber.lean](../DFT/Lattice/KohnSham/FractionalNumber.lean) |
| `DFT.Lattice.KohnSham.numberEnsembleEnergy_lowerConvexEnvelope` | [DFT/Lattice/KohnSham/FractionalNumber.lean](../DFT/Lattice/KohnSham/FractionalNumber.lean) |
| `DFT.Lattice.KohnSham.numberEnsembleEnergy_adjacent` | [DFT/Lattice/KohnSham/FractionalNumber.lean](../DFT/Lattice/KohnSham/FractionalNumber.lean) |
| `DFT.Lattice.KohnSham.numberEnsembleEnergy_isLeast_sectorHamiltonians` | [DFT/Lattice/KohnSham/FractionalNumber.lean](../DFT/Lattice/KohnSham/FractionalNumber.lean) |
| `DFT.Lattice.KohnSham.lieb_eq_Fe` | [DFT/Lattice/KohnSham/Duality.lean](../DFT/Lattice/KohnSham/Duality.lean) |
| `DFT.Lattice.RDMFT.rdmftScope_Be` | [DFT/Lattice/RDMFT/Scope.lean](../DFT/Lattice/RDMFT/Scope.lean) |
| `DFT.Scope.PhotonDimer.Orbital.cut_error` | [DFT/Scope/PhotonDimer.lean](../DFT/Scope/PhotonDimer.lean) |
| `DFT.Scope.PhotonDimer.cutoff_groundEnergy` | [DFT/Scope/PhotonDimer.lean](../DFT/Scope/PhotonDimer.lean) |
| `DFT.Scope.PhotonDimer.cutoff_densitySearch` | [DFT/Scope/PhotonDimer.lean](../DFT/Scope/PhotonDimer.lean) |
| `DFT.Scope.PhotonDimer.groundEnergy_densitySearch` | [DFT/Scope/PhotonDimer.lean](../DFT/Scope/PhotonDimer.lean) |
| `DFT.Scope.Bp_eq_Be_of_abelian` | [DFT/Scope/Abelian.lean](../DFT/Scope/Abelian.lean) |
| `DFT.Lattice.Degeneracy.triangle_open` | [DFT/Lattice/Degeneracy/Triangle.lean](../DFT/Lattice/Degeneracy/Triangle.lean) |
| `DFT.Lattice.Degeneracy.fourSites_open` | [DFT/Lattice/Degeneracy/FourSites.lean](../DFT/Lattice/Degeneracy/FourSites.lean) |
| `DFT.Lattice.Degeneracy.Cuboctahedron.uniform_exclusion` | [DFT/Lattice/Degeneracy/Cuboctahedron.lean](../DFT/Lattice/Degeneracy/Cuboctahedron.lean) |
| `DFT.Scope.centralDensity_not_isPureVRep` | [DFT/Scope/Degeneracy.lean](../DFT/Scope/Degeneracy.lean) |
| `DFT.Scope.centralDensity_not_isPureVRep_of_real` | [DFT/Scope/Degeneracy.lean](../DFT/Scope/Degeneracy.lean) |
| `DFT.Scope.Fe_eq_iSup` | [DFT/Scope/Duality.lean](../DFT/Scope/Duality.lean) |
| `DFT.Scope.eigenstate_vrep` | [DFT/Scope/Eigenstates.lean](../DFT/Scope/Eigenstates.lean) |
| `DFT.Scope.le_Fe_of_convexOn` | [DFT/Scope/Functionals.lean](../DFT/Scope/Functionals.lean) |
| `DFT.Scope.isCritical_iff_det` | [DFT/Scope/HK.lean](../DFT/Scope/HK.lean) |
| `DFT.Scope.strong_hk` | [DFT/Scope/HK.lean](../DFT/Scope/HK.lean) |
| `DFT.Scope.purify_Fp` | [DFT/Scope/Purification.lean](../DFT/Scope/Purification.lean) |
| `DFT.Scope.hasDerivAt_densPure_orbit` | [DFT/Scope/MomentMap.lean](../DFT/Scope/MomentMap.lean) |
| `DFT.Scope.lieDensity_conj` | [DFT/Scope/MomentMap.lean](../DFT/Scope/MomentMap.lean) |
| `DFT.Scope.exists_purification_marginals_iff` | [DFT/Scope/WeightedPurification.lean](../DFT/Scope/WeightedPurification.lean) |
| `DFT.Scope.purify_weightedFunctional` | [DFT/Scope/WeightedPurification.lean](../DFT/Scope/WeightedPurification.lean) |
| `DFT.Scope.qq_Fe_lt_Fp` | [DFT/Scope/Qubits.lean](../DFT/Scope/Qubits.lean) |
| `DFT.Scope.Be_eq_convexHull_Bp` | [DFT/Scope/Ranges.lean](../DFT/Scope/Ranges.lean) |
| `DFT.Scope.reduce_Fp` | [DFT/Scope/Reduction.lean](../DFT/Scope/Reduction.lean) |
| `DFT.Scope.ensemble_vrep` | [DFT/Scope/Representability.lean](../DFT/Scope/Representability.lean) |

## Continuum Hohenberg–Kohn theory

| Declaration | Source file |
|---|---|
| `ForMathlib.exists_laplacian_contact` | [ForMathlib/Analysis/Sobolev/WeakMinimum.lean](../ForMathlib/Analysis/Sobolev/WeakMinimum.lean) |
| `ForMathlib.positive_of_weak_laplacian_le` | [ForMathlib/Analysis/Sobolev/PositiveBarrier.lean](../ForMathlib/Analysis/Sobolev/PositiveBarrier.lean) |
| `DFT.Continuum.Coulomb.ground_modulus` | [DFT/Continuum/Coulomb/GroundModulus.lean](../DFT/Continuum/Coulomb/GroundModulus.lean) |
| `DFT.Continuum.Coulomb.unrestricted_ground_density` | [DFT/Continuum/Coulomb/GroundPositivity.lean](../DFT/Continuum/Coulomb/GroundPositivity.lean) |
| `DFT.Continuum.Coulomb.exists_coulombic_ground_density` | [DFT/Continuum/Coulomb/GroundPositivity.lean](../DFT/Continuum/Coulomb/GroundPositivity.lean) |
| `DFT.Continuum.Coulomb.oneDensity_pos_iff` | [DFT/Continuum/Coulomb/NuclearDensity.lean](../DFT/Continuum/Coulomb/NuclearDensity.lean) |
| `DFT.Continuum.Coulomb.isCoulombicDensity_iff` | [DFT/Continuum/Coulomb/NuclearDensity.lean](../DFT/Continuum/Coulomb/NuclearDensity.lean) |
| `DFT.Continuum.Coulomb.oneElectron_ground_density` | [DFT/Continuum/Coulomb/OneElectron.lean](../DFT/Continuum/Coulomb/OneElectron.lean) |
| `DFT.Continuum.Coulomb.nuclear_density_pairing` | [DFT/Continuum/Coulomb/DensityPairing.lean](../DFT/Continuum/Coulomb/DensityPairing.lean) |
| `DFT.Continuum.Coulomb.fermionic_ground_state_nuclear_pairing` | [DFT/Continuum/Coulomb/DensityPairing.lean](../DFT/Continuum/Coulomb/DensityPairing.lean) |
| `DFT.Continuum.Coulomb.fermionicEnergy_derivative` | [DFT/Continuum/Coulomb/MolecularForce.lean](../DFT/Continuum/Coulomb/MolecularForce.lean) |
| `DFT.Continuum.Coulomb.molecular_force` | [DFT/Continuum/Coulomb/MolecularForce.lean](../DFT/Continuum/Coulomb/MolecularForce.lean) |
| `DFT.Continuum.Coulomb.molecular_virial` | [DFT/Continuum/Coulomb/MolecularVirial.lean](../DFT/Continuum/Coulomb/MolecularVirial.lean) |
| `DFT.Continuum.Coulomb.fermionic_ground_virial` | [DFT/Continuum/Coulomb/MolecularVirial.lean](../DFT/Continuum/Coulomb/MolecularVirial.lean) |
| `DFT.Continuum.Coulomb.equilibrium_virial` | [DFT/Continuum/Coulomb/MolecularVirial.lean](../DFT/Continuum/Coulomb/MolecularVirial.lean) |
| `DFT.Continuum.Coulomb.molecularTrialEnergy_nuclear` | [DFT/Continuum/Coulomb/GroundDensity.lean](../DFT/Continuum/Coulomb/GroundDensity.lean) |
| `DFT.Continuum.Coulomb.MolecularTrial.ground_density_eq` | [DFT/Continuum/Coulomb/GroundDensity.lean](../DFT/Continuum/Coulomb/GroundDensity.lean) |
| `DFT.Continuum.Coulomb.fermionic_ground_density_lieb` | [DFT/Continuum/Coulomb/GroundDensity.lean](../DFT/Continuum/Coulomb/GroundDensity.lean) |
| `QM.Schrodinger.HVZ.exists_fermionic_form_approx` | [QM/Schrodinger/HVZ/FermionicFormDomain.lean](../QM/Schrodinger/HVZ/FermionicFormDomain.lean) |
| `QM.Schrodinger.HVZ.fermionicEnergy_le_form` | [QM/Schrodinger/HVZ/FermionicFormBound.lean](../QM/Schrodinger/HVZ/FermionicFormBound.lean) |
| `DFT.Continuum.Coulomb.MolecularTrial.ground_density_form_eq` | [DFT/Continuum/Coulomb/FormGroundDensity.lean](../DFT/Continuum/Coulomb/FormGroundDensity.lean) |
| `DFT.Continuum.Coulomb.fermionic_ground_density_form_lieb` | [DFT/Continuum/Coulomb/FormGroundDensity.lean](../DFT/Continuum/Coulomb/FormGroundDensity.lean) |
| `QM.Schrodinger.HVZ.exists_subseq_form_local` | [QM/Schrodinger/HVZ/FormRellich.lean](../QM/Schrodinger/HVZ/FormRellich.lean) |
| `DFT.Continuum.Coulomb.configuration_mass_le_density` | [DFT/Continuum/Coulomb/FixedDensityCompact.lean](../DFT/Continuum/Coulomb/FixedDensityCompact.lean) |
| `DFT.Continuum.Coulomb.isCompact_fixedDensity_kineticSublevel` | [DFT/Continuum/Coulomb/FixedDensityCompact.lean](../DFT/Continuum/Coulomb/FixedDensityCompact.lean) |
| `DFT.Continuum.Coulomb.exists_fixedDensity_minimizer` | [DFT/Continuum/Coulomb/ConstrainedSearch.lean](../DFT/Continuum/Coulomb/ConstrainedSearch.lean) |
| `DFT.Continuum.Coulomb.lowerSemicontinuous_pureStateLevyLieb` | [DFT/Continuum/Coulomb/ConstrainedSearch.lean](../DFT/Continuum/Coulomb/ConstrainedSearch.lean) |
| `DFT.Continuum.Coulomb.finiteEnsembleLevyLieb_isGreatest` | [DFT/Continuum/Coulomb/FiniteEnsemble.lean](../DFT/Continuum/Coulomb/FiniteEnsemble.lean) |
| `DFT.Continuum.Coulomb.tendsto_truncatedEnsemblePair` | [DFT/Continuum/Coulomb/CountableEnsemble.lean](../DFT/Continuum/Coulomb/CountableEnsemble.lean) |
| `DFT.Continuum.Coulomb.exists_countableEnsemble_of_tendsto` | [DFT/Continuum/Coulomb/EnsembleRecovery.lean](../DFT/Continuum/Coulomb/EnsembleRecovery.lean) |
| `DFT.Continuum.Coulomb.ensembleLevyLieb_epigraph` | [DFT/Continuum/Coulomb/EnsembleEpigraph.lean](../DFT/Continuum/Coulomb/EnsembleEpigraph.lean) |
| `DFT.Continuum.Coulomb.ensembleLevyLieb_attained` | [DFT/Continuum/Coulomb/EnsembleEpigraph.lean](../DFT/Continuum/Coulomb/EnsembleEpigraph.lean) |
| `DFT.Continuum.Coulomb.MolecularFormTrial.integrable_potential_density` | [DFT/Continuum/Coulomb/PhysicalPotential.lean](../DFT/Continuum/Coulomb/PhysicalPotential.lean) |
| `DFT.Continuum.Coulomb.ensembleLevyLieb_eq_lieb` | [DFT/Continuum/Coulomb/LiebDuality.lean](../DFT/Continuum/Coulomb/LiebDuality.lean) |
| `DFT.Continuum.General.lattice_hk_of_hstar` | [DFT/Continuum/General/FromLattice.lean](../DFT/Continuum/General/FromLattice.lean) |
| `DFT.Continuum.General.hk_of_ucp` | [DFT/Continuum/General/HK.lean](../DFT/Continuum/General/HK.lean) |
| `DFT.Continuum.General.subgrad_unique` | [DFT/Continuum/General/Lieb.lean](../DFT/Continuum/General/Lieb.lean) |
| `DFT.Continuum.Torus.GroundState.density_inversion` | [DFT/Continuum/Torus/GroundState/Inversion.lean](../DFT/Continuum/Torus/GroundState/Inversion.lean) |
| `DFT.Continuum.Torus.GroundState.exists_classical_periodic_ground_orbital` | [DFT/Continuum/Torus/GroundState/ContinuousPotential.lean](../DFT/Continuum/Torus/GroundState/ContinuousPotential.lean) |
| `DFT.Continuum.Torus.GroundState.continuous_potential_grid_limit` | [DFT/Continuum/Torus/GroundState/ContinuousPotential.lean](../DFT/Continuum/Torus/GroundState/ContinuousPotential.lean) |
| `DFT.Continuum.Torus.GroundState.potential_eq_of_ground_density` | [DFT/Continuum/Torus/GroundState/Inversion.lean](../DFT/Continuum/Torus/GroundState/Inversion.lean) |
| `DFT.Continuum.Torus.GroundState.periodic_dual_form_bound` | [DFT/Continuum/Torus/GroundState/DualForm.lean](../DFT/Continuum/Torus/GroundState/DualForm.lean) |
| `DFT.Continuum.Torus.GroundState.sobolevPotential_apply` | [DFT/Continuum/Torus/GroundState/SobolevInversion.lean](../DFT/Continuum/Torus/GroundState/SobolevInversion.lean) |
| `DFT.Continuum.Torus.GroundState.sobolev_groundStateTransform` | [DFT/Continuum/Torus/GroundState/SobolevInversion.lean](../DFT/Continuum/Torus/GroundState/SobolevInversion.lean) |
| `DFT.Continuum.Torus.GroundState.sobolev_minimizer_iff` | [DFT/Continuum/Torus/GroundState/SobolevGroundState.lean](../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean) |
| `DFT.Continuum.Torus.GroundState.sobolev_density_inversion` | [DFT/Continuum/Torus/GroundState/SobolevGroundState.lean](../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean) |
| `DFT.Continuum.Torus.GroundState.sobolev_potential_unique` | [DFT/Continuum/Torus/GroundState/SobolevGroundState.lean](../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean) |
| `QM.ManyBody.Torus.Ring.integral_totalDensity` | [QM/ManyBody/Torus/Ring/DensityIncrements.lean](../QM/ManyBody/Torus/Ring/DensityIncrements.lean) |
| `DFT.Continuum.Torus.GroundState.periodic_hoffmann_ostenhof` | [DFT/Continuum/Torus/GroundState/ManyParticleForm.lean](../DFT/Continuum/Torus/GroundState/ManyParticleForm.lean) |
| `DFT.Continuum.Torus.GroundState.many_particle_form_bound` | [DFT/Continuum/Torus/GroundState/ManyParticleForm.lean](../DFT/Continuum/Torus/GroundState/ManyParticleForm.lean) |
| `DFT.Continuum.Torus.GroundState.fermionic_density_realization` | [DFT/Continuum/Torus/GroundState/FermionicTrial.lean](../DFT/Continuum/Torus/GroundState/FermionicTrial.lean) |
| `DFT.Continuum.Torus.GroundState.ring_dual_attainment` | [DFT/Continuum/Torus/GroundState/DualAttainment.lean](../DFT/Continuum/Torus/GroundState/DualAttainment.lean) |
| `DFT.Continuum.Torus.GroundState.ring_ground_ensemble_realization` | [DFT/Continuum/Torus/GroundState/Ensemble.lean](../DFT/Continuum/Torus/GroundState/Ensemble.lean) |
| `DFT.Continuum.Torus.GroundState.ring_ensemble_v_representability` | [DFT/Continuum/Torus/GroundState/Ensemble.lean](../DFT/Continuum/Torus/GroundState/Ensemble.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_ks_potential_unique` | [DFT/Continuum/Torus/GroundState/KohnShamUniqueness.lean](../DFT/Continuum/Torus/GroundState/KohnShamUniqueness.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_ks_mean_zero_unique` | [DFT/Continuum/Torus/GroundState/KohnShamUniqueness.lean](../DFT/Continuum/Torus/GroundState/KohnShamUniqueness.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_ground_density_positive` | [DFT/Continuum/Torus/GroundState/PositiveDensity.lean](../DFT/Continuum/Torus/GroundState/PositiveDensity.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_ensemble_density_positive` | [DFT/Continuum/Torus/GroundState/PositiveDensity.lean](../DFT/Continuum/Torus/GroundState/PositiveDensity.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_representable_iff` | [DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean](../DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_ensemble_characterization` | [DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean](../DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean) |
| `DFT.Continuum.Torus.GroundState.spinless_kinetic_derivative` | [DFT/Continuum/Torus/GroundState/KineticDerivative.lean](../DFT/Continuum/Torus/GroundState/KineticDerivative.lean) |

## Euclidean kinetic energy

| Declaration | Source file |
|---|---|
| `DFT.Continuum.General.Scaling.uniformCoordinateScaling` | [DFT/Continuum/General/CoordinateScaling.lean](../DFT/Continuum/General/CoordinateScaling.lean) |
| `DFT.Continuum.General.Scaling.correlation_one` | [DFT/Continuum/General/CoordinateScaling.lean](../DFT/Continuum/General/CoordinateScaling.lean) |
| `DFT.Continuum.General.hoffmannOstenhof` | [DFT/Continuum/General/Weizsaecker.lean](../DFT/Continuum/General/Weizsaecker.lean) |

## Electron-gas response, spin densities and localization

| Declaration | Source file |
|---|---|
| `EuclideanSpace.RadialMoment.transverse_integral` | [ForMathlib/Analysis/RadialMoment.lean](../ForMathlib/Analysis/RadialMoment.lean) |
| `MeasureTheory.Sobolev.memLp_six_of_dense_core` | [ForMathlib/Analysis/Sobolev/DenseCore.lean](../ForMathlib/Analysis/Sobolev/DenseCore.lean) |
| `MeasureTheory.exponential_current_integrable` | [ForMathlib/MeasureTheory/Function/WeightedDensity.lean](../ForMathlib/MeasureTheory/Function/WeightedDensity.lean) |
| `Real.NewtonPotential.weightedBackgroundLoss_bound` | [ForMathlib/Analysis/NewtonPotential.lean](../ForMathlib/Analysis/NewtonPotential.lean) |
| `DFT.Continuum.HEG.KineticGradient.legendreFourth_eq` | [DFT/Continuum/HEG/KineticGradient.lean](../DFT/Continuum/HEG/KineticGradient.lean) |
| `DFT.Continuum.HEG.KohnLuttinger.bubble_eq_lindhard` | [DFT/Continuum/HEG/KohnLuttinger.lean](../DFT/Continuum/HEG/KohnLuttinger.lean) |
| `DFT.Continuum.HEG.KohnLuttinger.pWave_second_order` | [DFT/Continuum/HEG/KohnLuttinger.lean](../DFT/Continuum/HEG/KohnLuttinger.lean) |
| `DFT.Continuum.HEG.LinearResponse.lindhard_multiplier_bound` | [DFT/Continuum/HEG/Lindhard.lean](../DFT/Continuum/HEG/Lindhard.lean) |
| `DFT.Continuum.HEG.LinearResponse.endpoint_bound` | [DFT/Continuum/HEG/KineticResponse.lean](../DFT/Continuum/HEG/KineticResponse.lean) |
| `DFT.Continuum.HEG.LinearResponse.uniformResponse_iff` | [DFT/Continuum/HEG/KineticResponse.lean](../DFT/Continuum/HEG/KineticResponse.lean) |
| `QM.Finite.SpinDensity.rankOne_variation_energy` | [QM/Finite/SpinDensity.lean](../QM/Finite/SpinDensity.lean) |
| `QM.Finite.SpinDensity.rotating_envelope_sharp` | [QM/Finite/SpinDensity.lean](../QM/Finite/SpinDensity.lean) |
| `QM.Spin.Pauli.field_norm_sq` | [QM/Spin/Pauli.lean](../QM/Spin/Pauli.lean) |
| `QM.ManyBody.sphereAreaMeasure_conv` | [QM/ManyBody/ShellOverlap.lean](../QM/ManyBody/ShellOverlap.lean) |
| `QM.ManyBody.integral_fermiOccupationQuotient_cylindrical` | [QM/ManyBody/FermiOccupation.lean](../QM/ManyBody/FermiOccupation.lean) |
| `QM.ManyBody.integral_fermiOccupationQuotient_axial_shells` | [QM/ManyBody/FermiOccupation.lean](../QM/ManyBody/FermiOccupation.lean) |
| `QM.ManyBody.integral_fermiOccupationQuotient_eq` | [QM/ManyBody/FermiOccupation.lean](../QM/ManyBody/FermiOccupation.lean) |
| `QM.ManyBody.integrable_yukawaVertex` | [QM/ManyBody/FermiOccupation.lean](../QM/ManyBody/FermiOccupation.lean) |
| `QM.ManyBody.integral_yukawaVertex_le` | [QM/ManyBody/FermiOccupation.lean](../QM/ManyBody/FermiOccupation.lean) |
| `QM.ManyBody.integral_sphere_height_azimuth` | [QM/ManyBody/ShellCoordinates.lean](../QM/ManyBody/ShellCoordinates.lean) |
| `QM.ManyBody.fermiOccupationMass_expansion` | [QM/ManyBody/YukawaExpansion.lean](../QM/ManyBody/YukawaExpansion.lean) |
| `QM.ManyBody.yukawaShell_eq_average` | [QM/ManyBody/YukawaExpansion.lean](../QM/ManyBody/YukawaExpansion.lean) |
| `QM.ManyBody.yukawaFockSlope_sq_eq` | [QM/ManyBody/YukawaExpansion.lean](../QM/ManyBody/YukawaExpansion.lean) |
| `QM.ManyBody.yukawaFockEnergy_ball` | [QM/ManyBody/YukawaFock.lean](../QM/ManyBody/YukawaFock.lean) |
| `QM.ManyBody.yukawaFockEnergy_hasDerivWithinAt` | [QM/ManyBody/YukawaFock.lean](../QM/ManyBody/YukawaFock.lean) |
| `QM.ManyBody.yukawaFockEnergy_hasDerivAt` | [QM/ManyBody/YukawaFock.lean](../QM/ManyBody/YukawaFock.lean) |
| `QM.ManyBody.eventually_integrable_yukawaBubble` | [QM/ManyBody/YukawaInsertion.lean](../QM/ManyBody/YukawaInsertion.lean) |
| `QM.ManyBody.yukawaBubble_hasDerivAt` | [QM/ManyBody/YukawaInsertion.lean](../QM/ManyBody/YukawaInsertion.lean) |
| `QM.ManyBody.deriv_yukawaBubble_neg` | [QM/ManyBody/YukawaInsertion.lean](../QM/ManyBody/YukawaInsertion.lean) |
| `QM.ManyBody.yukawaVertex_add_insertion_eq` | [QM/ManyBody/YukawaInsertion.lean](../QM/ManyBody/YukawaInsertion.lean) |
| `QM.ManyBody.integral_fermiOccupationQuotient_shells` | [QM/ManyBody/YukawaVertex.lean](../QM/ManyBody/YukawaVertex.lean) |
| `QM.ManyBody.integral_yukawaVertex_eq` | [QM/ManyBody/YukawaVertex.lean](../QM/ManyBody/YukawaVertex.lean) |
| `QM.ManyBody.integral_yukawaWeight_shellConv` | [QM/ManyBody/YukawaShell.lean](../QM/ManyBody/YukawaShell.lean) |
| `QM.ManyBody.Marginal.totalDensity_pos_ae` | [QM/ManyBody/Marginal.lean](../QM/ManyBody/Marginal.lean) |
| `QM.ManyBody.Sampling.integral_pairSum` | [QM/ManyBody/Sampling.lean](../QM/ManyBody/Sampling.lean) |
| `QM.ManyBody.Localization.kinetic_sum_bound` | [QM/ManyBody/Localization/Geometry.lean](../QM/ManyBody/Localization/Geometry.lean) |
| `QM.ManyBody.Localization.sum_reduced_kinetic` | [QM/ManyBody/Localization/RadialOrbital.lean](../QM/ManyBody/Localization/RadialOrbital.lean) |
| `QM.ManyBody.Localization.orbital_potential_eq_point` | [QM/ManyBody/Localization/RadialOrbital.lean](../QM/ManyBody/Localization/RadialOrbital.lean) |
| `QM.Schrodinger.Kato.integral_hydrogenDensity_div_dist` | [QM/Schrodinger/Kato/HydrogenCusp.lean](../QM/Schrodinger/Kato/HydrogenCusp.lean) |
| `QM.Schrodinger.Kato.integral_hydrogenDensity_exp` | [QM/Schrodinger/Kato/HydrogenCusp.lean](../QM/Schrodinger/Kato/HydrogenCusp.lean) |
| `DFT.Scope.Fp_eq_Fe_iff_recovery` | [DFT/Scope/Functionals.lean](../DFT/Scope/Functionals.lean) |

## Semiclassical exchange

| Declaration | Source file |
|---|---|
| `DFT.Continuum.HEG.ExchangeGradient.screenedExchangeKernel` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.HEG.ExchangeGradient.screenedExchangeKernel_quadratic_remainder` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.HEG.ExchangeGradient.tendsto_screenedExchangeKernel` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.HEG.ExchangeGradient.tendsto_screenedExchangeKernel_quotient` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.HEG.ExchangeGradient.tendsto_screenedExchangeKernel_weakScreening` | [DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean) |
| `DFT.Continuum.HEG.ExchangeGradient.tendsto_yukawaCoefficient` | [DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean](../DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean) |
| `DFT.Continuum.General.PBEExchange.enhancement_bounds` | [DFT/Continuum/General/PBEExchange.lean](../DFT/Continuum/General/PBEExchange.lean) |
| `DFT.Continuum.General.PBEExchange.energyDensity_integrable` | [DFT/Continuum/General/PBEExchange.lean](../DFT/Continuum/General/PBEExchange.lean) |
| `DFT.Continuum.General.PBEExchange.exchange_scale` | [DFT/Continuum/General/PBEExchange.lean](../DFT/Continuum/General/PBEExchange.lean) |

## Particles on a line and in a box

| Declaration | Source file |
|---|---|
| `DFT.Continuum.Line.GroundState.CollisionTrace.collisionTrace_iff` | [DFT/Continuum/Line/GroundState/Applications/GirardeauTrace.lean](../DFT/Continuum/Line/GroundState/Applications/GirardeauTrace.lean) |
| `DFT.Continuum.Line.GroundState.Box.hk_box` | [DFT/Continuum/Line/GroundState/Box/Basic.lean](../DFT/Continuum/Line/GroundState/Box/Basic.lean) |
| `DFT.Continuum.Line.GroundState.Box.exists_isGS` | [DFT/Continuum/Line/GroundState/Box/Ground.lean](../DFT/Continuum/Line/GroundState/Box/Ground.lean) |
| `DFT.Continuum.Line.GroundState.Box.hk_box_complete` | [DFT/Continuum/Line/GroundState/Box/Ground.lean](../DFT/Continuum/Line/GroundState/Box/Ground.lean) |
| `DFT.Continuum.Line.GroundState.Box.lieb_box` | [DFT/Continuum/Line/GroundState/Box/Lieb.lean](../DFT/Continuum/Line/GroundState/Box/Lieb.lean) |
| `DFT.Continuum.Line.GroundState.gs_free_fer` | [DFT/Continuum/Line/GroundState/Neumann/Orbitals/Free.lean](../DFT/Continuum/Line/GroundState/Neumann/Orbitals/Free.lean) |
| `DFT.Continuum.Line.GroundState.exists_neuOrbitals` | [DFT/Continuum/Line/GroundState/Neumann/Orbitals/Spec.lean](../DFT/Continuum/Line/GroundState/Neumann/Orbitals/Spec.lean) |
| `DFT.Continuum.Line.GroundState.ks_aufbau` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Aufbau.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Aufbau.lean) |
| `DFT.Continuum.Line.GroundState.hasDerivAt_liebNH` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Diff.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Diff.lean) |
| `DFT.Continuum.Line.GroundState.ks_exact` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Exact.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Exact.lean) |
| `DFT.Continuum.Line.GroundState.hasDerivAt_xcNH` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Hartree.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Hartree.lean) |
| `DFT.Continuum.Line.GroundState.liebNH_bos_free` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean) |
| `DFT.Continuum.Line.GroundState.tksNH_attained` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean) |
| `DFT.Continuum.Line.GroundState.levyDerivativeAtDensity` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/LevyDerivative.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/LevyDerivative.lean) |
| `DFT.Continuum.Line.GroundState.orderedHartree` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/OrderedHartree.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/OrderedHartree.lean) |
| `DFT.Continuum.Line.GroundState.orderedPairSum` | [DFT/Continuum/Line/GroundState/KohnSham/Neumann/OrderedHartree.lean](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/OrderedHartree.lean) |
| `DFT.Continuum.Line.GroundState.Spectral.exists_orbitals` | [DFT/Continuum/Line/GroundState/Spectral/Orbitals.lean](../DFT/Continuum/Line/GroundState/Spectral/Orbitals.lean) |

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
| `QM.ManyBody.Klyachko.borlandDennis_pinning` | [QM/ManyBody/Klyachko/BorlandDennis.lean](../QM/ManyBody/Klyachko/BorlandDennis.lean) |
| `QM.ManyBody.Klyachko.borlandDennis_quasipinning` | [QM/ManyBody/Klyachko/BorlandDennis.lean](../QM/ManyBody/Klyachko/BorlandDennis.lean) |
| `QM.ManyBody.Klyachko.exists_finset_klyachko_inequalities` | [QM/ManyBody/Klyachko/FiniteTests.lean](../QM/ManyBody/Klyachko/FiniteTests.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_rat_klyachko` | [QM/ManyBody/Klyachko/FiniteTests.lean](../QM/ManyBody/Klyachko/FiniteTests.lean) |
| `QM.ManyBody.Klyachko.rdm1_of_maximizing_weightPolynomial` | [QM/ManyBody/Klyachko/PolynomialRealization.lean](../QM/ManyBody/Klyachko/PolynomialRealization.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_weightPolynomial` | [QM/ManyBody/Klyachko/PolynomialRealization.lean](../QM/ManyBody/Klyachko/PolynomialRealization.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_rational_weightPolynomials` | [QM/ManyBody/Klyachko/PolynomialRealization.lean](../QM/ManyBody/Klyachko/PolynomialRealization.lean) |
| `QM.ManyBody.Klyachko.occupationPolytope_vertices` | [QM/ManyBody/Klyachko/VertexPolynomials.lean](../QM/ManyBody/Klyachko/VertexPolynomials.lean) |
| `QM.ManyBody.Klyachko.isPolynomialWeight_of_vertices` | [QM/ManyBody/Klyachko/VertexPolynomials.lean](../QM/ManyBody/Klyachko/VertexPolynomials.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_vertex_weightPolynomials` | [QM/ManyBody/Klyachko/VertexPolynomials.lean](../QM/ManyBody/Klyachko/VertexPolynomials.lean) |
| `QM.ManyBody.Klyachko.exists_rat_of_occupation_vertex` | [QM/ManyBody/Klyachko/VertexPolynomials.lean](../QM/ManyBody/Klyachko/VertexPolynomials.lean) |
| `QM.ManyBody.Klyachko.hasSchubertFlag_of_lower_action` | [QM/ManyBody/Klyachko/TriangularFlags.lean](../QM/ManyBody/Klyachko/TriangularFlags.lean) |
| `QM.ManyBody.Klyachko.hasSchubertFlag_one_fermion` | [QM/ManyBody/Klyachko/TriangularFlags.lean](../QM/ManyBody/Klyachko/TriangularFlags.lean) |
| `QM.ManyBody.Klyachko.hasSchubertFlag_iff_exists_isUnit` | [QM/ManyBody/Klyachko/AlgebraicFlags.lean](../QM/ManyBody/Klyachko/AlgebraicFlags.lean) |
| `QM.ManyBody.Klyachko.hasSchubertFlag_of_cut_le_one` | [QM/ManyBody/Klyachko/SingleCutFlag.lean](../QM/ManyBody/Klyachko/SingleCutFlag.lean) |
| `QM.ManyBody.Klyachko.borlandDennis_of_satisfiesKlyachko` | [QM/ManyBody/Klyachko/SixOrbitalTests.lean](../QM/ManyBody/Klyachko/SixOrbitalTests.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_three_six` | [QM/ManyBody/Klyachko/SixOrbitalCriterion.lean](../QM/ManyBody/Klyachko/SixOrbitalCriterion.lean) |
| `QM.ManyBody.Klyachko.sixOrbital_extremePoints` | [QM/ManyBody/Klyachko/SixOrbitalCriterion.lean](../QM/ManyBody/Klyachko/SixOrbitalCriterion.lean) |
| `QM.ManyBody.Klyachko.SevenOrbital.klyachko_seven_inequalities` | [QM/ManyBody/Klyachko/SevenOrbitalFlags.lean](../QM/ManyBody/Klyachko/SevenOrbitalFlags.lean) |
| `QM.ManyBody.Klyachko.klyachko_seven_of_satisfiesKlyachko` | [QM/ManyBody/Klyachko/SevenOrbitalTests.lean](../QM/ManyBody/Klyachko/SevenOrbitalTests.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_three_seven` | [QM/ManyBody/Klyachko/SevenOrbitalCriterion.lean](../QM/ManyBody/Klyachko/SevenOrbitalCriterion.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_of_le_seven` | [QM/ManyBody/Klyachko/SmallDimensions.lean](../QM/ManyBody/Klyachko/SmallDimensions.lean) |
| `QM.ManyBody.Klyachko.sixOrbital_quartics_spec` | [QM/ManyBody/Klyachko/SixOrbitalQuartics.lean](../QM/ManyBody/Klyachko/SixOrbitalQuartics.lean) |
| `QM.ManyBody.Klyachko.sixOrbital_quartic_weights` | [QM/ManyBody/Klyachko/SixOrbitalQuartics.lean](../QM/ManyBody/Klyachko/SixOrbitalQuartics.lean) |
| `QM.ManyBody.Klyachko.threeParticle_six_weights` | [QM/ManyBody/Klyachko/SixOrbitalQuartics.lean](../QM/ManyBody/Klyachko/SixOrbitalQuartics.lean) |
| `QM.ManyBody.Klyachko.hasOrbitalWeight_of_rows` | [QM/ManyBody/Klyachko/RowWeight.lean](../QM/ManyBody/Klyachko/RowWeight.lean) |
| `QM.ManyBody.Klyachko.threeParticle_five_weights` | [QM/ManyBody/Klyachko/FiveOrbitalWeights.lean](../QM/ManyBody/Klyachko/FiveOrbitalWeights.lean) |
| `QM.ManyBody.Klyachko.threeParticle_five_vertex_weights` | [QM/ManyBody/Klyachko/FiveOrbitalWeights.lean](../QM/ManyBody/Klyachko/FiveOrbitalWeights.lean) |
| `QM.ManyBody.Klyachko.hasSchubertFlag_of_label_support` | [QM/ManyBody/Klyachko/ConfigurationWitnesses.lean](../QM/ManyBody/Klyachko/ConfigurationWitnesses.lean) |
| `QM.ManyBody.Klyachko.isPolynomialWeight_slater` | [QM/ManyBody/Klyachko/ConfigurationWitnesses.lean](../QM/ManyBody/Klyachko/ConfigurationWitnesses.lean) |
| `QM.ManyBody.Klyachko.isClosed_hasSchubertFlag` | [QM/ManyBody/Klyachko/FlagLimits.lean](../QM/ManyBody/Klyachko/FlagLimits.lean) |
| `QM.ManyBody.Klyachko.threeParticlePfaffian_spec` | [QM/ManyBody/Klyachko/ThreeParticleVertex.lean](../QM/ManyBody/Klyachko/ThreeParticleVertex.lean) |
| `QM.ManyBody.Klyachko.threeParticle_half_weight` | [QM/ManyBody/Klyachko/ThreeParticleVertex.lean](../QM/ManyBody/Klyachko/ThreeParticleVertex.lean) |
| `QM.ManyBody.Klyachko.threeParticle_half_vertex` | [QM/ManyBody/Klyachko/ThreeParticleVertex.lean](../QM/ManyBody/Klyachko/ThreeParticleVertex.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_three_modes` | [QM/ManyBody/Klyachko/ThreeModes.lean](../QM/ManyBody/Klyachko/ThreeModes.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_iff_paired_four_modes` | [QM/ManyBody/Klyachko/FourModes.lean](../QM/ManyBody/Klyachko/FourModes.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_klyachko_four_modes` | [QM/ManyBody/Klyachko/FourModes.lean](../QM/ManyBody/Klyachko/FourModes.lean) |
| `QM.ManyBody.Klyachko.oddOccupationSum_le_of_satisfiesKlyachko` | [QM/ManyBody/Klyachko/TwoFermionCriterion.lean](../QM/ManyBody/Klyachko/TwoFermionCriterion.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_of_klyachko_two_fermions` | [QM/ManyBody/Klyachko/TwoFermionCriterion.lean](../QM/ManyBody/Klyachko/TwoFermionCriterion.lean) |
| `QM.ManyBody.Klyachko.satisfiesKlyachko_of_two_fermions` | [QM/ManyBody/Klyachko/TwoFermionNecessity.lean](../QM/ManyBody/Klyachko/TwoFermionNecessity.lean) |
| `QM.ManyBody.Klyachko.satisfiesKlyachko_slaterState` | [QM/ManyBody/Klyachko/SlaterTests.lean](../QM/ManyBody/Klyachko/SlaterTests.lean) |
| `QM.ManyBody.Klyachko.satisfiesKlyachko_particleHole_iff` | [QM/ManyBody/Klyachko/ParticleHoleTests.lean](../QM/ManyBody/Klyachko/ParticleHoleTests.lean) |
| `QM.ManyBody.Klyachko.exists_rdm1_particleHole_iff` | [QM/ManyBody/Klyachko/ParticleHole.lean](../QM/ManyBody/Klyachko/ParticleHole.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_iff_remaining` | [QM/ManyBody/Klyachko/ParticleHole.lean](../QM/ManyBody/Klyachko/ParticleHole.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_two_holes` | [QM/ManyBody/Klyachko/ParticleHole.lean](../QM/ManyBody/Klyachko/ParticleHole.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_one_hole` | [QM/ManyBody/Klyachko/OneHoleCriterion.lean](../QM/ManyBody/Klyachko/OneHoleCriterion.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_one_fermion` | [QM/ManyBody/Klyachko/OneFermionCriterion.lean](../QM/ManyBody/Klyachko/OneFermionCriterion.lean) |
| `QM.ManyBody.Klyachko.pureFermionCriterion_two_fermions` | [QM/ManyBody/Klyachko/TwoFermionNecessity.lean](../QM/ManyBody/Klyachko/TwoFermionNecessity.lean) |

## Electronic transition probability along a prescribed nuclear path

| Declaration | Source file |
|---|---|
| `QM.Finite.adiabatic_transition_probability` | [QM/Finite/Adiabatic.lean](../QM/Finite/Adiabatic.lean) |
| `QM.Finite.BornOppenheimer.comparison` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |
| `QM.Finite.BornOppenheimer.embed_isometry` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |
| `QM.Finite.BornOppenheimer.compression` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |
| `QM.Finite.BornOppenheimer.berry_gauge` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |
| `QM.Finite.BornOppenheimer.born_oppenheimer` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |
| `QM.Finite.BornOppenheimer.heavy_mass_limit` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |
| `QM.Finite.BornOppenheimer.physical_time` | [QM/Finite/BornOppenheimer.lean](../QM/Finite/BornOppenheimer.lean) |

## Minimal coupling on a lattice and on the ring

| Declaration | Source file |
|---|---|
| `QM.Finite.peierlsHopping_gauge` | [QM/Finite/Peierls.lean](../QM/Finite/Peierls.lean) |
| `QM.Finite.spectrum_peierlsHopping_gauge` | [QM/Finite/Peierls.lean](../QM/Finite/Peierls.lean) |
| `QM.Finite.peierlsLoopPhase_gauge` | [QM/Finite/Peierls.lean](../QM/Finite/Peierls.lean) |
| `QM.Finite.peierlsPhase_eq_iff` | [QM/Finite/Peierls.lean](../QM/Finite/Peierls.lean) |
| `QM.ManyBody.Torus.Ring.gaugeState_memWs_one` | [QM/ManyBody/Torus/Ring/MagneticForm.lean](../QM/ManyBody/Torus/Ring/MagneticForm.lean) |
| `QM.ManyBody.Torus.Ring.magneticMomentum_gauge` | [QM/ManyBody/Torus/Ring/MagneticForm.lean](../QM/ManyBody/Torus/Ring/MagneticForm.lean) |
| `QM.ManyBody.Torus.Ring.magneticKineticForm_gauge` | [QM/ManyBody/Torus/Ring/MagneticForm.lean](../QM/ManyBody/Torus/Ring/MagneticForm.lean) |

## Band theory and nearsightedness

| Declaration | Source file |
|---|---|
| `QM.Finite.exists_local_eigenvector_of_gap` | [QM/Finite/HellmannFeynman.lean](../QM/Finite/HellmannFeynman.lean) |
| `QM.Finite.hellmann_feynman_of_gap` | [QM/Finite/HellmannFeynman.lean](../QM/Finite/HellmannFeynman.lean) |
| `QM.Finite.analytic_eigenpair_of_simple` | [QM/Finite/HellmannFeynman.lean](../QM/Finite/HellmannFeynman.lean) |
| `QM.Finite.kramers_even_finrank` | [QM/Finite/Kramers.lean](../QM/Finite/Kramers.lean) |
| `QM.Finite.twoLevel_spectrum` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.Galerkin.ritz_interlacing` | [QM/Finite/Galerkin/Ritz.lean](../QM/Finite/Galerkin/Ritz.lean) |
| `QM.Finite.Galerkin.ground_ritz_error` | [QM/Finite/Galerkin/GroundError.lean](../QM/Finite/Galerkin/GroundError.lean) |
| `QM.Finite.Galerkin.temple` | [QM/Finite/Galerkin/Residual.lean](../QM/Finite/Galerkin/Residual.lean) |
| `QM.Finite.Galerkin.kato_temple` | [QM/Finite/Galerkin/Residual.lean](../QM/Finite/Galerkin/Residual.lean) |
| `QM.Finite.twoLevel_crossing_iff` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.twoLevel_eigenvector_sign` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.isClosed_repeated_eigenvalue` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.double_eigenvalue_equations` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.isolated_double_eigenvalue` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.double_eigenvalue_graph` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.hermitian_double_eigenvalue_equations` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.isolated_hermitian_double_eigenvalue` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.hermitian_double_eigenvalue_graph` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.twoLevel_transverse_sign` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.isolated_degeneracy` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.localized_crossing_equations` | [QM/Finite/ConicalIntersection.lean](../QM/Finite/ConicalIntersection.lean) |
| `QM.Finite.RegularEquationsAt.chart` | [QM/Finite/Topology/Degeneracy.lean](../QM/Finite/Topology/Degeneracy.lean) |
| `QM.Finite.finite_degeneracy_cover` | [QM/Finite/Topology/Degeneracy.lean](../QM/Finite/Topology/Degeneracy.lean) |
| `QM.Finite.spinTimeReversal_sq` | [QM/Finite/Kramers.lean](../QM/Finite/Kramers.lean) |
| `QM.Finite.kramers_odd_spins` | [QM/Finite/Kramers.lean](../QM/Finite/Kramers.lean) |
| `QM.Finite.mul_blochMatrix` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.blochMatrix_conjTranspose_mul` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.blochMatrix_mul_conjTranspose` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.blochMatrix_conj` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.mulVec_blochWave` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.trace_cfc_eq_sum` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.trace_cfc_eq_sum_kGrid` | [QM/Finite/Bands/Bloch.lean](../QM/Finite/Bands/Bloch.lean) |
| `QM.Finite.norm_specProj_apply_le` | [QM/Finite/Bands/Nearsightedness.lean](../QM/Finite/Bands/Nearsightedness.lean) |
| `QM.Finite.nearsightedness` | [QM/Finite/Bands/Nearsightedness.lean](../QM/Finite/Bands/Nearsightedness.lean) |
| `QM.Finite.latticeChernNumber_integral` | [QM/Finite/Topology/LatticeChern.lean](../QM/Finite/Topology/LatticeChern.lean) |
| `QM.Finite.latticeChernNumber_gauge` | [QM/Finite/Topology/LatticeChern.lean](../QM/Finite/Topology/LatticeChern.lean) |
| `QM.Finite.latticeChernNumber_eq_of_projector_eq` | [QM/Finite/Topology/LatticeChern.lean](../QM/Finite/Topology/LatticeChern.lean) |
| `QM.Finite.discreteBerryPhase_eq_of_projector_eq` | [QM/Finite/Topology/DiscreteBerryPhase.lean](../QM/Finite/Topology/DiscreteBerryPhase.lean) |
| `QM.Finite.projectedPositionShift_circuit` | [QM/Finite/Topology/WannierCentre.lean](../QM/Finite/Topology/WannierCentre.lean) |
| `QM.Finite.wannierCentre_phase_sum` | [QM/Finite/Topology/WannierCentre.lean](../QM/Finite/Topology/WannierCentre.lean) |
| `QM.Finite.ssh_berryPhase_of_projector_eq` | [QM/Finite/Topology/SSH.lean](../QM/Finite/Topology/SSH.lean) |

## Green’s functions and many-body energies

| Declaration | Source file |
|---|---|
| `QM.Green.selectedGround_not_injective` | [QM/Green/GroundEdge/SelectedGround.lean](../QM/Green/GroundEdge/SelectedGround.lean) |
| `QM.Green.IsVRepGreenEqBy.unique_one` | [QM/Green/GroundEdge/OneParticle.lean](../QM/Green/GroundEdge/OneParticle.lean) |
| `QM.Green.IsVRepGreenEqBy.unique_one_hole` | [QM/Green/GroundEdge/OneHole.lean](../QM/Green/GroundEdge/OneHole.lean) |
| `QM.Green.posSemidef_sigma2_ens` | [QM/Green/SecondMoment.lean](../QM/Green/SecondMoment.lean) |
| `QM.Green.not_isNRepGreen_pauliWitness` | [QM/Green/TwoMode/PauliWitness.lean](../QM/Green/TwoMode/PauliWitness.lean) |
| `QM.Green.Dimer.ground_hubbardDimer_unique` | [QM/Green/HubbardDimer.lean](../QM/Green/HubbardDimer.lean) |
| `QM.Green.eq_of_greenEns_eq_of_activeGap` | [QM/Green/FixedInteraction.lean](../QM/Green/FixedInteraction.lean) |
| `QM.Green.diag_eq_of_greenEns_diag_eq_of_activeGap` | [QM/Green/LocalGreen.lean](../QM/Green/LocalGreen.lean) |
| `QM.Green.isLeast_trialEnergy_of_activeGap` | [QM/Green/TrialEnergy.lean](../QM/Green/TrialEnergy.lean) |
| `QM.Green.galitskii_migdal` | [QM/Green/GalitskiiMigdal.lean](../QM/Green/GalitskiiMigdal.lean) |
| `QM.Green.isPole_greenEns_iff` | [QM/Green/Quasiparticle.lean](../QM/Green/Quasiparticle.lean) |
| `QM.Green.isPole_iff_det_dyson_eq_zero` | [QM/Green/Quasiparticle.lean](../QM/Green/Quasiparticle.lean) |
| `QM.Green.greenTwoState_eq_lehmann` | [QM/Green/TwoParticle.lean](../QM/Green/TwoParticle.lean) |
| `QM.Finite.hasDerivAt_kubo` | [QM/Finite/Kubo.lean](../QM/Finite/Kubo.lean) |
| `QM.Finite.hasDerivAt_kubo_stationary` | [QM/Finite/Kubo.lean](../QM/Finite/Kubo.lean) |
| `QM.Finite.orderedWeight_detailedBalance` | [QM/Finite/FluctuationDissipation.lean](../QM/Finite/FluctuationDissipation.lean) |
| `QM.Finite.commutatorWeight_eq_thermalFactor` | [QM/Finite/FluctuationDissipation.lean](../QM/Finite/FluctuationDissipation.lean) |
| `QM.Finite.symmetrizedWeight_eq_coth` | [QM/Finite/FluctuationDissipation.lean](../QM/Finite/FluctuationDissipation.lean) |
| `QM.Finite.retardedSusceptibility_eq_gapSum` | [QM/Finite/FluctuationDissipation.lean](../QM/Finite/FluctuationDissipation.lean) |
| `QM.Finite.thermal_f_sum_rule` | [QM/Finite/Matsubara.lean](../QM/Finite/Matsubara.lean) |
| `QM.Finite.thermal_bogoliubov` | [QM/Finite/Bogoliubov.lean](../QM/Finite/Bogoliubov.lean) |
| `QM.Finite.tendsto_sum_matsubaraTransform` | [QM/Finite/Matsubara.lean](../QM/Finite/Matsubara.lean) |
| `QM.Finite.connectedBosonMode_of_commute` | [QM/Finite/BosonicCovariance.lean](../QM/Finite/BosonicCovariance.lean) |
| `QM.Finite.hasSum_connectedBosonMode_of_commute` | [QM/Finite/BosonicCovariance.lean](../QM/Finite/BosonicCovariance.lean) |
| `QM.Finite.tendsto_connectedBosonMode` | [QM/Finite/BosonicSum.lean](../QM/Finite/BosonicSum.lean) |
| `QM.Finite.tendsto_density_modes` | [QM/Finite/BosonicSum.lean](../QM/Finite/BosonicSum.lean) |
| `QM.Finite.degenerateQubit_connectedBosonMode` | [QM/Finite/BosonicCovariance.lean](../QM/Finite/BosonicCovariance.lean) |
| `QM.Green.matsubaraTransform_eq_greenState` | [QM/Green/Matsubara.lean](../QM/Green/Matsubara.lean) |
| `QM.Green.norm_residue_sub_recovery_le` | [QM/Green/MatsubaraSamples.lean](../QM/Green/MatsubaraSamples.lean) |
| `QM.Green.residues_eq_of_fermionFreq_samples` | [QM/Green/MatsubaraSamples.lean](../QM/Green/MatsubaraSamples.lean) |
| `QM.Green.exists_fermionFreq_diagonal_ne_three_pole_fit` | [QM/Green/TwoMode/MatsubaraFit.lean](../QM/Green/TwoMode/MatsubaraFit.lean) |
| `QM.Green.Eliashberg.nambu_band_weights` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.Eliashberg.normal_solution` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.Eliashberg.mass_hasFDerivAt_zero` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.Eliashberg.gap_hasFDerivAt_zero` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.Eliashberg.linearized_pairing_iff` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.Eliashberg.one_frequency_threshold` | [QM/Green/Superconductivity/Eliashberg.lean](../QM/Green/Superconductivity/Eliashberg.lean) |
| `QM.Green.nambuGreen_eq_resolvent` | [QM/Green/TwoMode/Nambu.lean](../QM/Green/TwoMode/Nambu.lean) |
| `QM.Green.nambuGreen_entries` | [QM/Green/TwoMode/Nambu.lean](../QM/Green/TwoMode/Nambu.lean) |
| `QM.Green.nambuGreen_zero_pairing` | [QM/Green/TwoMode/Nambu.lean](../QM/Green/TwoMode/Nambu.lean) |
| `QM.Green.thermal_round_trip` | [QM/Green/ThermalStability.lean](../QM/Green/ThermalStability.lean) |
| `QM.Green.thermal_inverse_stability` | [QM/Green/ThermalStability.lean](../QM/Green/ThermalStability.lean) |
| `QM.Green.isLeast_trialEnergy` | [QM/Green/TrialEnergy.lean](../QM/Green/TrialEnergy.lean) |
| `QM.Green.trialEnergy_eq_expectation` | [QM/Green/TrialEnergy.lean](../QM/Green/TrialEnergy.lean) |
| `QM.Green.fderiv_phiExchange` | [QM/Green/Variational.lean](../QM/Green/Variational.lean) |
| `QM.Finite.exists_matsubaraCoupling_radius` | [QM/Finite/MatsubaraCoupling.lean](../QM/Finite/MatsubaraCoupling.lean) |
| `QM.Finite.matsubaraCoupling_eq_real` | [QM/Finite/MatsubaraCoupling.lean](../QM/Finite/MatsubaraCoupling.lean) |
| `QM.Finite.matsubaraCoupling_coefficients` | [QM/Finite/MatsubaraCoupling.lean](../QM/Finite/MatsubaraCoupling.lean) |
| `QM.Finite.matsubaraCoupling_coeff_one` | [QM/Finite/MatsubaraCoupling.lean](../QM/Finite/MatsubaraCoupling.lean) |
| `QM.Finite.matsubaraCoupling_coeff_two` | [QM/Finite/MatsubaraCoupling.lean](../QM/Finite/MatsubaraCoupling.lean) |
| `QM.Green.Wick.matsubara_coeff_one_wick` | [QM/Green/Wick/Matsubara.lean](../QM/Green/Wick/Matsubara.lean) |
| `QM.Green.Wick.matsubara_coeff_two_wick` | [QM/Green/Wick/Matsubara.lean](../QM/Green/Wick/Matsubara.lean) |
| `QM.Finite.integral_imagResponse` | [QM/Finite/ImaginaryResponse.lean](../QM/Finite/ImaginaryResponse.lean) |
| `QM.ManyBody.exists_optimalDampingStep` | [QM/ManyBody/SCF/OptimalDamping.lean](../QM/ManyBody/SCF/OptimalDamping.lean) |
| `QM.ManyBody.optimalDamping_energy_antitone` | [QM/ManyBody/SCF/OptimalDamping.lean](../QM/ManyBody/SCF/OptimalDamping.lean) |
| `QM.ManyBody.optimalDamping_cluster_stationary` | [QM/ManyBody/SCF/OptimalDamping.lean](../QM/ManyBody/SCF/OptimalDamping.lean) |
| `QM.ManyBody.roothaan_descent` | [QM/ManyBody/SCF/Roothaan.lean](../QM/ManyBody/SCF/Roothaan.lean) |
| `QM.ManyBody.roothaan_summable_sq` | [QM/ManyBody/SCF/Roothaan.lean](../QM/ManyBody/SCF/Roothaan.lean) |
| `QM.ManyBody.roothaan_cluster_pair` | [QM/ManyBody/SCF/Roothaan.lean](../QM/ManyBody/SCF/Roothaan.lean) |
| `QM.ManyBody.roothaan_parity_of_local_gradient_inequality` | [QM/ManyBody/SCF/Roothaan.lean](../QM/ManyBody/SCF/Roothaan.lean) |
| `QM.ManyBody.roothaan_parity_of_curve_selection` | [QM/ManyBody/SCF/Roothaan.lean](../QM/ManyBody/SCF/Roothaan.lean) |
| `exists_monotoneOn_or_antitoneOn_of_polynomial` | [ForMathlib/Analysis/Polynomial/Monotonicity.lean](../ForMathlib/Analysis/Polynomial/Monotonicity.lean) |
| `QM.ManyBody.roothaan_level_comparison` | [QM/ManyBody/SCF/RoothaanLevels.lean](../QM/ManyBody/SCF/RoothaanLevels.lean) |
| `QM.ManyBody.roothaanLevelChoice_spec` | [QM/ManyBody/SCF/RoothaanLevels.lean](../QM/ManyBody/SCF/RoothaanLevels.lean) |
| `QM.ManyBody.roothaan_displacement_le_level_dist` | [QM/ManyBody/SCF/RoothaanLevels.lean](../QM/ManyBody/SCF/RoothaanLevels.lean) |
| `QM.ManyBody.roothaan_length_of_level_variation` | [QM/ManyBody/SCF/RoothaanLevels.lean](../QM/ManyBody/SCF/RoothaanLevels.lean) |
| `QM.ManyBody.roothaan_parity_of_level_monotonicity` | [QM/ManyBody/SCF/RoothaanLevels.lean](../QM/ManyBody/SCF/RoothaanLevels.lean) |
| `QM.ManyBody.roothaan_parity_of_polynomial_comparisons` | [QM/ManyBody/SCF/RoothaanLevels.lean](../QM/ManyBody/SCF/RoothaanLevels.lean) |
| `Semialgebraic.Projection.exists_vector` | [ForMathlib/Analysis/Polynomial/Projection.lean](../ForMathlib/Analysis/Polynomial/Projection.lean) |
| `Semialgebraic.Projection.minimizers` | [ForMathlib/Analysis/Polynomial/Projection.lean](../ForMathlib/Analysis/Polynomial/Projection.lean) |
| `Semialgebraic.Projection.graph_comparison` | [ForMathlib/Analysis/Polynomial/Projection.lean](../ForMathlib/Analysis/Polynomial/Projection.lean) |
| `Semialgebraic.Formula.signTest` | [ForMathlib/Analysis/Polynomial/Projection.lean](../ForMathlib/Analysis/Polynomial/Projection.lean) |
| `QM.ManyBody.roothaanStep_formula` | [QM/ManyBody/SCF/RoothaanProjection.lean](../QM/ManyBody/SCF/RoothaanProjection.lean) |
| `QM.ManyBody.roothaanLevelSelector_formula` | [QM/ManyBody/SCF/RoothaanProjection.lean](../QM/ManyBody/SCF/RoothaanProjection.lean) |
| `QM.ManyBody.roothaanLevelSelector_signTests` | [QM/ManyBody/SCF/RoothaanProjection.lean](../QM/ManyBody/SCF/RoothaanProjection.lean) |
| `QM.ManyBody.roothaan_parity_of_projection` | [QM/ManyBody/SCF/RoothaanProjection.lean](../QM/ManyBody/SCF/RoothaanProjection.lean) |
| `IsCompact.isConnected_mapClusterPt_of_dist_tendsto_zero` | [ForMathlib/Topology/ClusterSequence.lean](../ForMathlib/Topology/ClusterSequence.lean) |
| `QM.ManyBody.roothaan_parity_cluster_connected` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.roothaan_parity_of_countable` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.RoothaanStep.gap_mul_norm_sub_le` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.roothaan_parity_of_local_fock_bound` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.roothaan_parity_of_fock_bound` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.roothaan_converges_of_strict_fock_bound` | [QM/ManyBody/SCF/RoothaanConvergence.lean](../QM/ManyBody/SCF/RoothaanConvergence.lean) |
| `QM.ManyBody.roothaan_two_cycle_at_gap` | [QM/ManyBody/SCF/RoothaanCycle.lean](../QM/ManyBody/SCF/RoothaanCycle.lean) |
| `QM.ManyBody.marshall_spin_half` | [QM/ManyBody/Lattice/Marshall.lean](../QM/ManyBody/Lattice/Marshall.lean) |
| `QM.ManyBody.LiebMattis.Model.marshall` | [QM/ManyBody/Lattice/GeneralSpin.lean](../QM/ManyBody/Lattice/GeneralSpin.lean) |
| `QM.ManyBody.LiebMattis.Model.lieb_mattis` | [QM/ManyBody/Lattice/GeneralSpin.lean](../QM/ManyBody/Lattice/GeneralSpin.lean) |
| `QM.ManyBody.LiebMattis.Model.ground_spin` | [QM/ManyBody/Lattice/GeneralSpin.lean](../QM/ManyBody/Lattice/GeneralSpin.lean) |
| `QM.ManyBody.MerminWagner.double_commutator` | [QM/ManyBody/Lattice/SpinRotation.lean](../QM/ManyBody/Lattice/SpinRotation.lean) |
| `QM.ManyBody.MerminWagner.rotation_bound` | [QM/ManyBody/Lattice/SpinRotation.lean](../QM/ManyBody/Lattice/SpinRotation.lean) |
| `QM.ManyBody.MerminWagner.finite_bound` | [QM/ManyBody/Lattice/MerminWagner.lean](../QM/ManyBody/Lattice/MerminWagner.lean) |
| `QM.ManyBody.MerminWagner.uniform_local` | [QM/ManyBody/Lattice/MerminWagner.lean](../QM/ManyBody/Lattice/MerminWagner.lean) |
| `QM.ManyBody.MerminWagner.mermin_wagner` | [QM/ManyBody/Lattice/MerminWagner.lean](../QM/ManyBody/Lattice/MerminWagner.lean) |
| `QM.ManyBody.Ising.spin_walls` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.walls_inside` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.contour` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.candidate_count` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.deletion` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.peierls` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.ordered` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.Ising.spontaneous` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.XXZ.cost` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.finite_bound` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.logarithmic` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.uniform_local` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.spontaneous_bound` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.isotropic_limit` | [QM/ManyBody/Lattice/XXZ.lean](../QM/ManyBody/Lattice/XXZ.lean) |
| `QM.ManyBody.XXZ.pinned_symm` | [QM/ManyBody/Lattice/XXZGap.lean](../QM/ManyBody/Lattice/XXZGap.lean) |
| `QM.ManyBody.XXZ.wall_energy` | [QM/ManyBody/Lattice/XXZGap.lean](../QM/ManyBody/Lattice/XXZGap.lean) |
| `QM.ManyBody.XXZ.plus_ground` | [QM/ManyBody/Lattice/XXZGap.lean](../QM/ManyBody/Lattice/XXZGap.lean) |
| `QM.ManyBody.XXZ.pinned_gap` | [QM/ManyBody/Lattice/XXZGap.lean](../QM/ManyBody/Lattice/XXZGap.lean) |
| `QM.ManyBody.Ising.peierls_of_contours` | [QM/ManyBody/Lattice/Ising.lean](../QM/ManyBody/Lattice/Ising.lean) |
| `QM.ManyBody.XXZ.heat_compare` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.diagonal_compare` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.trace_bound` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.contour_weight` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.quantum_deletion` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.ordered` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.spontaneous` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.strong_axis` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.pinnedMoment_eq_trace` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.strong_order` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.Finite.HeatTrace.displacement_le` | [QM/Finite/HeatFluctuation.lean](../QM/Finite/HeatFluctuation.lean) |
| `QM.Finite.HeatTrace.duhamel_bound` | [QM/Finite/HeatFluctuation.lean](../QM/Finite/HeatFluctuation.lean) |
| `QM.Finite.HeatTrace.duhamel_mid` | [QM/Finite/HeatConvexity.lean](../QM/Finite/HeatConvexity.lean) |
| `QM.Finite.HeatTrace.gap_mid` | [QM/Finite/HeatConvexity.lean](../QM/Finite/HeatConvexity.lean) |
| `QM.Finite.HeatTrace.weighted_tangent` | [QM/Finite/HeatWeights.lean](../QM/Finite/HeatWeights.lean) |
| `QM.Finite.HeatTrace.gram_tangent` | [QM/Finite/HeatWeights.lean](../QM/Finite/HeatWeights.lean) |
| `QM.Finite.HeatTrace.insertion_bound` | [QM/Finite/HeatWeights.lean](../QM/Finite/HeatWeights.lean) |
| `QM.Finite.HeatTrace.binary_trace` | [QM/Finite/HeatMixture.lean](../QM/Finite/HeatMixture.lean) |
| `QM.Finite.HeatTrace.partition_trial` | [QM/Finite/HeatPartition.lean](../QM/Finite/HeatPartition.lean) |
| `QM.Finite.HeatTrace.quadratic_trace` | [QM/Finite/HeatPartition.lean](../QM/Finite/HeatPartition.lean) |
| `QM.Finite.HeatTrace.operator_tangent` | [QM/Finite/HeatWeights.lean](../QM/Finite/HeatWeights.lean) |
| `QM.Finite.HeatTrace.Sampling.moments` | [QM/Finite/HeatSampling.lean](../QM/Finite/HeatSampling.lean) |
| `QM.Finite.HeatTrace.Sampling.sampling_trace` | [QM/Finite/HeatSampling.lean](../QM/Finite/HeatSampling.lean) |
| `QM.Finite.HeatTrace.interpolate` | [QM/Finite/HeatTrace.lean](../QM/Finite/HeatTrace.lean) |
| `QM.Finite.HeatTrace.localize` | [QM/Finite/HeatTrace.lean](../QM/Finite/HeatTrace.lean) |
| `QM.Finite.HeatTrace.exit_tangent` | [QM/Finite/HeatTrace.lean](../QM/Finite/HeatTrace.lean) |
| `QM.Finite.HeatTrace.restricted_tangent` | [QM/Finite/HeatTrace.lean](../QM/Finite/HeatTrace.lean) |
| `QM.ManyBody.XXZ.colder_contour_weight` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.colder_deletion` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.colder_ordered` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.colder_spontaneous` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.low_temperature` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.dilute_walls` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.logarithmic_cooling` | [QM/ManyBody/Lattice/XXZThermal.lean](../QM/ManyBody/Lattice/XXZThermal.lean) |
| `QM.ManyBody.XXZ.monitored_trace` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.monitored_peierls` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.moment_of_monitoring` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.equal_time_contour` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.ordered_of_flux` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.short_contour` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.perimeter_decay` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.partial_decay` | [QM/ManyBody/Lattice/XXZContour.lean](../QM/ManyBody/Lattice/XXZContour.lean) |
| `QM.ManyBody.XXZ.turn_count` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.sparse_count` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.sparse_tail` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.sparse_rare` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.partial_rare` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.block_count` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.block_tail` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.block_eventually` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.long_blocks` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.moment_of_rough` | [QM/ManyBody/Lattice/XXZTurns.lean](../QM/ManyBody/Lattice/XXZTurns.lean) |
| `QM.ManyBody.XXZ.gap_density` | [QM/ManyBody/Lattice/XXZDomains.lean](../QM/ManyBody/Lattice/XXZDomains.lean) |
| `QM.ManyBody.XXZ.gap_cooling` | [QM/ManyBody/Lattice/XXZDomains.lean](../QM/ManyBody/Lattice/XXZDomains.lean) |
| `QM.ManyBody.XXZ.row_stability` | [QM/ManyBody/Lattice/XXZDomains.lean](../QM/ManyBody/Lattice/XXZDomains.lean) |
| `QM.ManyBody.XXZ.average_order` | [QM/ManyBody/Lattice/XXZDomains.lean](../QM/ManyBody/Lattice/XXZDomains.lean) |
| `QM.ManyBody.XXZ.domain_bound` | [QM/ManyBody/Lattice/XXZDomains.lean](../QM/ManyBody/Lattice/XXZDomains.lean) |
| `QM.ManyBody.XXZ.local_pressure` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.square_walls` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.surface_order` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.multiscale_walls` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.moment_of_dispersed` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.crowded_tail` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.all_radii` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.moment_linear` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.separated_misses` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.moment_separated` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.moment_blocks` | [QM/ManyBody/Lattice/XXZLocal.lean](../QM/ManyBody/Lattice/XXZLocal.lean) |
| `QM.ManyBody.XXZ.Order.activity_mul` | [QM/ManyBody/Lattice/Order/Split.lean](../QM/ManyBody/Lattice/Order/Split.lean) |
| `QM.ManyBody.XXZ.Order.history_peierls` | [QM/ManyBody/Lattice/Order/Peierls.lean](../QM/ManyBody/Lattice/Order/Peierls.lean) |
| `QM.ManyBody.XXZ.Order.marked_power` | [QM/ManyBody/Lattice/Order/Kernel.lean](../QM/ManyBody/Lattice/Order/Kernel.lean) |
| `QM.ManyBody.XXZ.Order.path_moment` | [QM/ManyBody/Lattice/Order/Growth.lean](../QM/ManyBody/Lattice/Order/Growth.lean) |
| `QM.ManyBody.XXZ.Order.layer_estimate` | [QM/ManyBody/Lattice/Order/Estimate.lean](../QM/ManyBody/Lattice/Order/Estimate.lean) |
| `QM.ManyBody.XXZ.Order.jump_rows` | [QM/ManyBody/Lattice/Order/Rates.lean](../QM/ManyBody/Lattice/Order/Rates.lean) |
| `QM.ManyBody.XXZ.Order.encode_slice` | [QM/ManyBody/Lattice/Order/Tour.lean](../QM/ManyBody/Lattice/Order/Tour.lean) |
| `QM.ManyBody.XXZ.Order.codes_count` | [QM/ManyBody/Lattice/Order/Tour.lean](../QM/ManyBody/Lattice/Order/Tour.lean) |
| `QM.ManyBody.XXZ.Order.slice_count` | [QM/ManyBody/Lattice/Order/Sum.lean](../QM/ManyBody/Lattice/Order/Sum.lean) |
| `QM.ManyBody.XXZ.Order.saturation` | [QM/ManyBody/Lattice/Order/Sum.lean](../QM/ManyBody/Lattice/Order/Sum.lean) |
| `QM.ManyBody.XXZ.uniform_saturation` | [QM/ManyBody/Lattice/Order/EasyAxis.lean](../QM/ManyBody/Lattice/Order/EasyAxis.lean) |
| `QM.ManyBody.XXZ.easy_axis_order` | [QM/ManyBody/Lattice/Order/EasyAxis.lean](../QM/ManyBody/Lattice/Order/EasyAxis.lean) |
| `QM.ManyBody.XXZ.easy_axis_trace` | [QM/ManyBody/Lattice/Order/EasyAxis.lean](../QM/ManyBody/Lattice/Order/EasyAxis.lean) |
| `QM.ManyBody.XXZ.freeMoment_eq` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.free_comparison` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.remove_pins` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.free_saturation` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.free_order` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.free_strong_order` | [QM/ManyBody/Lattice/Order/Free.lean](../QM/ManyBody/Lattice/Order/Free.lean) |
| `QM.ManyBody.XXZ.Half.identify` | [QM/ManyBody/Lattice/Order/Identification.lean](../QM/ManyBody/Lattice/Order/Identification.lean) |
| `QM.ManyBody.XXZ.Half.measurement` | [QM/ManyBody/Lattice/Order/Moment.lean](../QM/ManyBody/Lattice/Order/Moment.lean) |
| `QM.ManyBody.XXZ.free_logarithmic` | [QM/ManyBody/Lattice/Order/Weak.lean](../QM/ManyBody/Lattice/Order/Weak.lean) |
| `QM.ManyBody.XXZ.quarter_necessary` | [QM/ManyBody/Lattice/Order/Weak.lean](../QM/ManyBody/Lattice/Order/Weak.lean) |
| `QM.ManyBody.XXZ.threshold_upper` | [QM/ManyBody/Lattice/Order/Scale.lean](../QM/ManyBody/Lattice/Order/Scale.lean) |
| `QM.ManyBody.XXZ.threshold_lower` | [QM/ManyBody/Lattice/Order/Scale.lean](../QM/ManyBody/Lattice/Order/Scale.lean) |
| `QM.ManyBody.XXZ.slice_obstruction` | [QM/ManyBody/Lattice/Order/Scale.lean](../QM/ManyBody/Lattice/Order/Scale.lean) |
| `QM.ManyBody.XXZ.quarter_bounds` | [QM/ManyBody/Lattice/Order/Scale.lean](../QM/ManyBody/Lattice/Order/Scale.lean) |
| `QM.ManyBody.XXZ.Order.interval_estimate` | [QM/ManyBody/Lattice/Order/Estimate.lean](../QM/ManyBody/Lattice/Order/Estimate.lean) |
| `QM.ManyBody.XXZ.Order.distance_count` | [QM/ManyBody/Lattice/Order/Grouped/Distance.lean](../QM/ManyBody/Lattice/Order/Grouped/Distance.lean) |
| `QM.ManyBody.XXZ.refined_saturation` | [QM/ManyBody/Lattice/Order/Grouped/Threshold.lean](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) |
| `QM.ManyBody.XXZ.refined_quarter_bounds` | [QM/ManyBody/Lattice/Order/Grouped/Threshold.lean](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) |
| `QM.ManyBody.XXZ.Blocks.spontaneous_iff` | [QM/ManyBody/Lattice/Order/Blocks/Criterion.lean](../QM/ManyBody/Lattice/Order/Blocks/Criterion.lean) |
| `QM.ManyBody.XXZ.Blocks.tail_ceiling` | [QM/ManyBody/Lattice/Order/Blocks/Cost.lean](../QM/ManyBody/Lattice/Order/Blocks/Cost.lean) |
| `QM.ManyBody.XXZ.Blocks.deficit_bound` | [QM/ManyBody/Lattice/Order/Blocks/Cost.lean](../QM/ManyBody/Lattice/Order/Blocks/Cost.lean) |
| `QM.ManyBody.XXZ.Blocks.strict_deficit` | [QM/ManyBody/Lattice/Order/Blocks/Cost.lean](../QM/ManyBody/Lattice/Order/Blocks/Cost.lean) |
| `QM.ManyBody.XXZ.Blocks.support_trace` | [QM/ManyBody/Lattice/Order/Blocks/Subsolution.lean](../QM/ManyBody/Lattice/Order/Blocks/Subsolution.lean) |
| `QM.ManyBody.XXZ.Blocks.Packet.sector_trace` | [QM/ManyBody/Lattice/Order/Blocks/Packet.lean](../QM/ManyBody/Lattice/Order/Blocks/Packet.lean) |
| `QM.ManyBody.XXZ.Blocks.Packet.thermal_floor` | [QM/ManyBody/Lattice/Order/Blocks/Gas.lean](../QM/ManyBody/Lattice/Order/Blocks/Gas.lean) |
| `QM.ManyBody.XXZ.Blocks.Packet.thermal_lower` | [QM/ManyBody/Lattice/Order/Blocks/Gas.lean](../QM/ManyBody/Lattice/Order/Blocks/Gas.lean) |
| `QM.ManyBody.XXZ.Blocks.thermal_upper` | [QM/ManyBody/Lattice/Order/Blocks/Thermal.lean](../QM/ManyBody/Lattice/Order/Blocks/Thermal.lean) |
| `QM.ManyBody.XXZ.activation_bounds` | [QM/ManyBody/Lattice/Order/Blocks/Activation.lean](../QM/ManyBody/Lattice/Order/Blocks/Activation.lean) |
| `QM.ManyBody.XXZ.activation` | [QM/ManyBody/Lattice/Order/Blocks/Activation.lean](../QM/ManyBody/Lattice/Order/Blocks/Activation.lean) |
| `QM.ManyBody.XXZ.relative_activation` | [QM/ManyBody/Lattice/Order/Blocks/Activation.lean](../QM/ManyBody/Lattice/Order/Blocks/Activation.lean) |
| `QM.ManyBody.Nagaoka.projected_encode` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.Nagaoka.nagaoka` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.Nagaoka.ground_levels` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.Nagaoka.lower_level` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.Nagaoka.nagaoka_multiplet` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.Nagaoka.hub_connectivity` | [QM/ManyBody/Lattice/Nagaoka.lean](../QM/ManyBody/Lattice/Nagaoka.lean) |
| `QM.ManyBody.hubbard_attractive_unique` | [QM/ManyBody/Lattice/LiebAttractive.lean](../QM/ManyBody/Lattice/LiebAttractive.lean) |
| `QM.ManyBody.phDn_hubbardHamPH` | [QM/ManyBody/Lattice/HubbardParticleHole.lean](../QM/ManyBody/Lattice/HubbardParticleHole.lean) |
| `QM.ManyBody.lieb_hubbard` | [QM/ManyBody/Lattice/Lieb.lean](../QM/ManyBody/Lattice/Lieb.lean) |
| `QM.ManyBody.ladder_flux_phase` | [QM/ManyBody/Lattice/FluxPhase.lean](../QM/ManyBody/Lattice/FluxPhase.lean) |
| `QM.ManyBody.exists_mirror_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseMirror.lean](../QM/ManyBody/Lattice/FluxPhaseMirror.lean) |
| `QM.ManyBody.mirror_circuit_product` | [QM/ManyBody/Lattice/FluxPhaseMirror.lean](../QM/ManyBody/Lattice/FluxPhaseMirror.lean) |
| `QM.ManyBody.cylindricalLadder_flux_minimum` | [QM/ManyBody/Lattice/FluxPhasePeriodic.lean](../QM/ManyBody/Lattice/FluxPhasePeriodic.lean) |
| `QM.ManyBody.squareCylinder_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseSquareTorus.lean](../QM/ManyBody/Lattice/FluxPhaseSquareTorus.lean) |
| `QM.ManyBody.squareTorus_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseSquareTorus.lean](../QM/ManyBody/Lattice/FluxPhaseSquareTorus.lean) |
| `QM.ManyBody.spatialReflection_sector_bound` | [QM/ManyBody/Lattice/FluxPhaseReflection.lean](../QM/ManyBody/Lattice/FluxPhaseReflection.lean) |
| `QM.ManyBody.spatialHubbard_expectation` | [QM/ManyBody/Lattice/FluxPhaseHubbardEnergy.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardEnergy.lean) |
| `QM.ManyBody.hubbard_spatial_reflection` | [QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean) |
| `QM.ManyBody.exists_hubbard_mirror_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean) |
| `QM.ManyBody.squareCylinder_hubbard_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseHubbardTorus.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardTorus.lean) |
| `QM.ManyBody.squareTorus_hubbard_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseHubbardTorus.lean](../QM/ManyBody/Lattice/FluxPhaseHubbardTorus.lean) |
| `QM.ManyBody.fermiSeaEnergy_twoRows` | [QM/ManyBody/Lattice/FluxPhaseBipartite.lean](../QM/ManyBody/Lattice/FluxPhaseBipartite.lean) |
| `QM.ManyBody.theta_flux_counterexample` | [QM/ManyBody/Lattice/FluxPhaseBipartite.lean](../QM/ManyBody/Lattice/FluxPhaseBipartite.lean) |
| `QM.ManyBody.pendant_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseBipartite.lean](../QM/ManyBody/Lattice/FluxPhaseBipartite.lean) |
| `QM.ManyBody.outerplanar_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean](../QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean) |
| `QM.ManyBody.twoSquares_flux_minimum` | [QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean](../QM/ManyBody/Lattice/FluxPhaseOuterplanar.lean) |
| `Matrix.orderSigning_cycle_flux` | [ForMathlib/LinearAlgebra/Matrix/NoncrossingSigning.lean](../ForMathlib/LinearAlgebra/Matrix/NoncrossingSigning.lean) |
| `Matrix.trace_cfc_abs_reflection_le` | [ForMathlib/Analysis/Matrix/ReflectionTraceNorm.lean](../ForMathlib/Analysis/Matrix/ReflectionTraceNorm.lean) |
| `QM.ManyBody.existsUnique_ringRiccati` | [QM/ManyBody/Response/RingRiccati.lean](../QM/ManyBody/Response/RingRiccati.lean) |
| `QM.ManyBody.ringCCD_energy` | [QM/ManyBody/Response/RingRiccati.lean](../QM/ManyBody/Response/RingRiccati.lean) |
| `QM.ManyBody.casida_eigenspaces` | [QM/ManyBody/Response/RingRiccati.lean](../QM/ManyBody/Response/RingRiccati.lean) |
| `QM.ManyBody.casida_frequencies` | [QM/ManyBody/Response/RingRiccati.lean](../QM/ManyBody/Response/RingRiccati.lean) |
| `QM.ManyBody.Thouless.second_variation` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.thouless` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.particle_hole_forms` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.particle_hole_stability` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.Minimum.stable` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.Minimum.stationary` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.sufficient_along` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.Flat.flat` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.Flat.quartic` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.Thouless.Flat.counterexample` | [QM/ManyBody/Response/Thouless.lean](../QM/ManyBody/Response/Thouless.lean) |
| `QM.ManyBody.slaterCondon_diag` | [QM/ManyBody/Wavefunction/SlaterCondon.lean](../QM/ManyBody/Wavefunction/SlaterCondon.lean) |
| `QM.ManyBody.slaterCondon_single` | [QM/ManyBody/Wavefunction/SlaterCondon.lean](../QM/ManyBody/Wavefunction/SlaterCondon.lean) |
| `QM.ManyBody.slaterCondon_double` | [QM/ManyBody/Wavefunction/SlaterCondon.lean](../QM/ManyBody/Wavefunction/SlaterCondon.lean) |
| `QM.ManyBody.slaterCondon_eq_zero` | [QM/ManyBody/Wavefunction/SlaterCondon.lean](../QM/ManyBody/Wavefunction/SlaterCondon.lean) |
| `QM.ManyBody.brillouin` | [QM/ManyBody/Wavefunction/Brillouin.lean](../QM/ManyBody/Wavefunction/Brillouin.lean) |
| `QM.ManyBody.fockMatrix_eq_zero` | [QM/ManyBody/Wavefunction/Brillouin.lean](../QM/ManyBody/Wavefunction/Brillouin.lean) |
| `QM.ManyBody.clusterSpace_commute` | [QM/ManyBody/Wavefunction/Exponential.lean](../QM/ManyBody/Wavefunction/Exponential.lean) |
| `QM.ManyBody.pow_card_succ_eq_zero` | [QM/ManyBody/Wavefunction/Exponential.lean](../QM/ManyBody/Wavefunction/Exponential.lean) |
| `QM.ManyBody.exp_bijOn` | [QM/ManyBody/Wavefunction/Exponential.lean](../QM/ManyBody/Wavefunction/Exponential.lean) |
| `QM.ManyBody.exp_eigen_iff` | [QM/ManyBody/Wavefunction/Exponential.lean](../QM/ManyBody/Wavefunction/Exponential.lean) |
| `QM.ManyBody.sizeConsistent` | [QM/ManyBody/Wavefunction/SizeConsistency.lean](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| `QM.ManyBody.groundOne_two_lt_cidTwo` | [QM/ManyBody/Wavefunction/SizeConsistency.lean](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| `QM.ManyBody.hubbardDimer_cid_gt` | [QM/ManyBody/Wavefunction/SizeConsistency.lean](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| `QM.ManyBody.TwoDimerCID.determinant_bijective` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.halfFilled_iff_card` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.cid_iff_substitutions` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.determinant_counts` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.paired_action` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.project_paired` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.cid_paired_matrix` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.ground_bound` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.ground_state` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.ground_eigenspace` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.canonical_mp2` | [QM/ManyBody/Wavefunction/MP2.lean](../QM/ManyBody/Wavefunction/MP2.lean) |
| `QM.Finite.groundEnergy_perturbation` | [QM/Finite/Perturbation.lean](../QM/Finite/Perturbation.lean) |
| `QM.Finite.freeEnergy_perturbation_limits` | [QM/Finite/ThermalPerturbation.lean](../QM/Finite/ThermalPerturbation.lean) |
| `QM.Finite.degenerate_curvature_limit` | [QM/Finite/DegeneratePerturbation.lean](../QM/Finite/DegeneratePerturbation.lean) |
| `QM.Finite.finite_curvature_iff_scalar` | [QM/Finite/DegeneratePerturbation.lean](../QM/Finite/DegeneratePerturbation.lean) |
| `QM.Finite.degenerate_ground_quadratic` | [QM/Finite/DegenerateGroundEnergy.lean](../QM/Finite/DegenerateGroundEnergy.lean) |
| `QM.Finite.thermal_ground_agreement` | [QM/Finite/ThermalGroundAgreement.lean](../QM/Finite/ThermalGroundAgreement.lean) |
| `QM.Finite.PerturbationExamples.three_ground_coefficient` | [QM/Finite/PerturbationExamples.lean](../QM/Finite/PerturbationExamples.lean) |
| `QM.Finite.freeEnergy_coupling_derivatives` | [QM/Finite/FreeEnergyCoupling.lean](../QM/Finite/FreeEnergyCoupling.lean) |
| `QM.ManyBody.TwoDimerCID.cid_minimum` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.TwoDimerCID.zero_hopping` | [QM/ManyBody/Wavefunction/TwoDimerCID.lean](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| `QM.ManyBody.exists_ciTwo_eigen` | [QM/ManyBody/Wavefunction/SizeConsistency.lean](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| `QM.Green.lw_selfEnergy_stationary_iff` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.lw_stationary_iff_dyson` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.screened_stationary_iff_dyson` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.exchange_stationary_iff_dyson` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.gw_stationary_iff_dyson` | [QM/Green/LuttingerWard.lean](../QM/Green/LuttingerWard.lean) |
| `QM.Green.fderiv_psiGW` | [QM/Green/Variational.lean](../QM/Green/Variational.lean) |
| `QM.Green.quarticMoments_unique` | [QM/Green/QuarticMoments.lean](../QM/Green/QuarticMoments.lean) |
| `QM.Green.quarticMoments_iff_eq_integral` | [QM/Green/QuarticMoments.lean](../QM/Green/QuarticMoments.lean) |
| `QM.Green.equalWeight_ground_not_injective` | [QM/Green/GroundEdge/EqualWeightCollision.lean](../QM/Green/GroundEdge/EqualWeightCollision.lean) |
| `QM.Green.isNRepGreenPure_iff_poleRows` | [QM/Green/Representability/PureResidues.lean](../QM/Green/Representability/PureResidues.lean) |
| `QM.Green.isNRepGreenPure_iff_sectorGram` | [QM/Green/Representability/GramCriterion.lean](../QM/Green/Representability/GramCriterion.lean) |
| `QM.Green.isNRepGreen_iff_sectorGram` | [QM/Green/Representability/GramCriterion.lean](../QM/Green/Representability/GramCriterion.lean) |
| `QM.Green.FermionicQuartic.quartic_integrals` | [QM/Green/FermionicQuartic.lean](../QM/Green/FermionicQuartic.lean) |
| `QM.Green.FermionicQuartic.exists_propagator_iff` | [QM/Green/FermionicQuartic.lean](../QM/Green/FermionicQuartic.lean) |
| `QM.Green.FermionicQuartic.propagator_eq_iff` | [QM/Green/FermionicQuartic.lean](../QM/Green/FermionicQuartic.lean) |
| `QM.Green.FermionicQuartic.no_probability_moments` | [QM/Green/FermionicQuartic.lean](../QM/Green/FermionicQuartic.lean) |
| `DFT.Lattice.RDMFT.ensembleRepresentable_iff_quasiFree` | [DFT/Lattice/RDMFT/QuasiFree.lean](../DFT/Lattice/RDMFT/QuasiFree.lean) |
| `DFT.Lattice.RDMFT.exists_fixedNumber_quasiFree_iff` | [DFT/Lattice/RDMFT/QuasiFree.lean](../DFT/Lattice/RDMFT/QuasiFree.lean) |
| `QM.ManyBody.numberVariance_quasiFree` | [QM/ManyBody/QuasiFreeNumber.lean](../QM/ManyBody/QuasiFreeNumber.lean) |
| `QM.ManyBody.numberVariance_quasiFree_eigenvalues` | [QM/ManyBody/QuasiFreeNumber.lean](../QM/ManyBody/QuasiFreeNumber.lean) |
| `QM.ManyBody.quasiFree_fixedNumber_iff` | [QM/ManyBody/QuasiFreeNumber.lean](../QM/ManyBody/QuasiFreeNumber.lean) |
| `QM.ManyBody.etaPairState_isNState` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.etaPairState_anomalous_eq_zero` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.etaPairDensity_mulVec` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.rdm2_etaPairState_mulVec` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.tendsto_rdm2_etaPair_eigenvalue_per_site` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.tendsto_etaPairOccupation_per_site` | [QM/ManyBody/EtaPairing.lean](../QM/ManyBody/EtaPairing.lean) |
| `QM.ManyBody.pairingMatrix_transpose` | [QM/ManyBody/Pairing.lean](../QM/ManyBody/Pairing.lean) |
| `QM.ManyBody.pairingMatrix_eq_zero_of_commute` | [QM/ManyBody/Pairing.lean](../QM/ManyBody/Pairing.lean) |
| `QM.ManyBody.generalizedRDM_posSemidef` | [QM/ManyBody/Pairing.lean](../QM/ManyBody/Pairing.lean) |
| `QM.ManyBody.one_sub_generalizedRDM_posSemidef` | [QM/ManyBody/Pairing.lean](../QM/ManyBody/Pairing.lean) |
| `QM.ManyBody.koopmans_addition` | [QM/ManyBody/Koopmans.lean](../QM/ManyBody/Koopmans.lean) |
| `QM.ManyBody.koopmans_removal` | [QM/ManyBody/Koopmans.lean](../QM/ManyBody/Koopmans.lean) |

## Dispersion between metallic sheets

| Declaration | Source file |
|---|---|
| `QM.Dispersion.finite_fragment_london` | [QM/Dispersion/FiniteFragments.lean](../QM/Dispersion/FiniteFragments.lean) |
| `QM.Dispersion.londonCoefficient_pos_iff` | [QM/Dispersion/FiniteFragments.lean](../QM/Dispersion/FiniteFragments.lean) |
| `QM.Dispersion.HydrogenPair.radial_variational_enclosure` | [QM/Dispersion/RadialWeakForm.lean](../QM/Dispersion/RadialWeakForm.lean) |
| `QM.Dispersion.HydrogenPair.dipolePairRadialGap` | [QM/Dispersion/RadialKinetic.lean](../QM/Dispersion/RadialKinetic.lean) |
| `QM.Dispersion.HydrogenPair.dipolePair_resolvent_certificate` | [QM/Dispersion/RadialKinetic.lean](../QM/Dispersion/RadialKinetic.lean) |
| `QM.Dispersion.hydrogen_ground_energy_upper_remainder` | [QM/Dispersion/LondonRemainder.lean](../QM/Dispersion/LondonRemainder.lean) |
| `QM.Dispersion.hydrogen_atomic_ground_energy` | [QM/Dispersion/AtomicThreshold.lean](../QM/Dispersion/AtomicThreshold.lean) |
| `QM.Dispersion.atomic_ground_form_identity` | [QM/Dispersion/AtomicGroundForm.lean](../QM/Dispersion/AtomicGroundForm.lean) |
| `QM.Dispersion.atomic_ground_form_unique` | [QM/Dispersion/AtomicGroundUniqueness.lean](../QM/Dispersion/AtomicGroundUniqueness.lean) |
| `QM.Dispersion.eventually_hydrogen_molecular_complement_gap` | [QM/Dispersion/Channels/MolecularChannelGap.lean](../QM/Dispersion/Channels/MolecularChannelGap.lean) |
| `QM.Dispersion.continuumLondon_variational` | [QM/Dispersion/Channels/ReducedResolvent.lean](../QM/Dispersion/Channels/ReducedResolvent.lean) |
| `QM.Dispersion.eventually_hydrogen_continuum_upper` | [QM/Dispersion/Channels/ContinuumUpper.lean](../QM/Dispersion/Channels/ContinuumUpper.lean) |
| `QM.Dispersion.hydrogen_london_asymptotic` | [QM/Dispersion/Channels/ContinuumLondon.lean](../QM/Dispersion/Channels/ContinuumLondon.lean) |
| `QM.Dispersion.continuumLondonCoefficient_ge_trial` | [QM/Dispersion/Channels/ContinuumLondon.lean](../QM/Dispersion/Channels/ContinuumLondon.lean) |
| `QM.Dispersion.continuumLondonCoefficient_rational_bounds` | [QM/Dispersion/Channels/LondonFluxWeak.lean](../QM/Dispersion/Channels/LondonFluxWeak.lean) |
| `QM.Dispersion.continuumLondonCoefficient_isotropic` | [QM/Dispersion/Channels/UniformLondon.lean](../QM/Dispersion/Channels/UniformLondon.lean) |
| `QM.Dispersion.hydrogen_london_uniform` | [QM/Dispersion/Channels/UniformLondon.lean](../QM/Dispersion/Channels/UniformLondon.lean) |
| `QM.Dispersion.hydrogen_singlet_london_asymptotic` | [QM/Dispersion/Channels/SingletLondon.lean](../QM/Dispersion/Channels/SingletLondon.lean) |
| `QM.Dispersion.hydrogen_singlet_london_seventh_order` | [QM/Dispersion/Channels/Response/SingletRate.lean](../QM/Dispersion/Channels/Response/SingletRate.lean) |
| `QM.Dispersion.hydrogen_neutral_pair_form_gap` | [QM/Dispersion/Channels/NeutralPairGap.lean](../QM/Dispersion/Channels/NeutralPairGap.lean) |
| `QM.Dispersion.hydrogen_atomic_form_gap` | [QM/Dispersion/AtomicGap.lean](../QM/Dispersion/AtomicGap.lean) |
| `QM.Dispersion.hydrogen_ground_energy_dissociation_lower` | [QM/Dispersion/MolecularLowerBound.lean](../QM/Dispersion/MolecularLowerBound.lean) |
| `QM.Dispersion.tendsto_hydrogen_dissociation` | [QM/Dispersion/MolecularLowerBound.lean](../QM/Dispersion/MolecularLowerBound.lean) |
| `QM.Dispersion.hydrogen_ionic_channel_gap` | [QM/Dispersion/MolecularLowerBound.lean](../QM/Dispersion/MolecularLowerBound.lean) |
| `QM.Dispersion.eventually_hydrogen_scaled_energy_lt` | [QM/Dispersion/MolecularUpperBound.lean](../QM/Dispersion/MolecularUpperBound.lean) |
| `QM.Dispersion.tendsto_singlet_molecular_quotient` | [QM/Dispersion/SingletTrial.lean](../QM/Dispersion/SingletTrial.lean) |
| `QM.Dispersion.halfSpaceLondonEnergy_eq` | [QM/Dispersion/DiluteLondon.lean](../QM/Dispersion/DiluteLondon.lean) |
| `QM.Dispersion.DiluteDielectrics.tendsto_freeEnergyPerArea` | [QM/Dispersion/DiluteLondon.lean](../QM/Dispersion/DiluteLondon.lean) |
| `QM.Dispersion.DielectricSpectrum.absolute_integrability` | [QM/Dispersion/ZeroTemperature.lean](../QM/Dispersion/ZeroTemperature.lean) |
| `QM.Dispersion.DielectricSpectrum.zero_temperature_limit` | [QM/Dispersion/ZeroTemperature.lean](../QM/Dispersion/ZeroTemperature.lean) |
| `QM.Dispersion.idealMirror_integrable` | [QM/Dispersion/IdealMirror.lean](../QM/Dispersion/IdealMirror.lean) |
| `QM.Dispersion.idealMirrorEnergy_eq` | [QM/Dispersion/IdealMirror.lean](../QM/Dispersion/IdealMirror.lean) |
| `QM.Dispersion.OrderedFluid.absolute_convergence` | [QM/Dispersion/FluidPressure.lean](../QM/Dispersion/FluidPressure.lean) |
| `QM.Dispersion.OrderedFluid.hasDerivAt_freeEnergy` | [QM/Dispersion/FluidPressure.lean](../QM/Dispersion/FluidPressure.lean) |
| `QM.Dispersion.OrderedFluid.pressure_pos` | [QM/Dispersion/FluidPressure.lean](../QM/Dispersion/FluidPressure.lean) |
| `QM.Dispersion.OrderedFluid.static_te` | [QM/Dispersion/FluidPressure.lean](../QM/Dispersion/FluidPressure.lean) |
| `QM.Dispersion.sheetResponseMatrix_det` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.sheetDeterminantRatio` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.mixedSheetDeterminant` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.metalSheetEnergy_eq_stern` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.grapheneEnergy_law` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.integrable_runningGraphene` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.tendsto_runningGrapheneEnergy` | [QM/Dispersion/GrapheneReflection.lean](../QM/Dispersion/GrapheneReflection.lean) |
| `QM.Dispersion.integrable_mixedSheet` | [QM/Dispersion/MixedSheet.lean](../QM/Dispersion/MixedSheet.lean) |
| `QM.Dispersion.tendsto_mixedSheetEnergy` | [QM/Dispersion/MixedSheet.lean](../QM/Dispersion/MixedSheet.lean) |
| `Real.integral_mul_macdonaldZero_sq` | [ForMathlib/Analysis/SpecialFunctions/MacdonaldZero.lean](../ForMathlib/Analysis/SpecialFunctions/MacdonaldZero.lean) |
| `QM.Dispersion.integrableOn_wireModeShift` | [QM/Dispersion/MetallicWire.lean](../QM/Dispersion/MetallicWire.lean) |
| `QM.Dispersion.tendsto_metallicWireEnergy` | [QM/Dispersion/MetallicWire.lean](../QM/Dispersion/MetallicWire.lean) |
| `QM.Dispersion.RetardedMatsubara.integrable_kernel` | [QM/Dispersion/RetardedMatsubara.lean](../QM/Dispersion/RetardedMatsubara.lean) |
| `QM.Dispersion.RetardedMatsubara.absolute_convergence` | [QM/Dispersion/RetardedMatsubara.lean](../QM/Dispersion/RetardedMatsubara.lean) |
| `QM.Dispersion.RetardedMatsubara.static_freeEnergy` | [QM/Dispersion/RetardedMatsubara.lean](../QM/Dispersion/RetardedMatsubara.lean) |
| `QM.Dispersion.DielectricInterface.te_matching_iff` | [QM/Dispersion/DielectricInterface.lean](../QM/Dispersion/DielectricInterface.lean) |
| `QM.Dispersion.DielectricInterface.tm_matching_iff` | [QM/Dispersion/DielectricInterface.lean](../QM/Dispersion/DielectricInterface.lean) |
| `QM.Dispersion.DielectricInterface.reflection_bounds` | [QM/Dispersion/DielectricInterface.lean](../QM/Dispersion/DielectricInterface.lean) |
| `QM.Dispersion.DielectricInterface.static_reflections` | [QM/Dispersion/DielectricInterface.lean](../QM/Dispersion/DielectricInterface.lean) |
| `QM.Dispersion.HalfSpacePair.absolute_convergence` | [QM/Dispersion/Hamaker.lean](../QM/Dispersion/Hamaker.lean) |
| `QM.Dispersion.HalfSpacePair.freeEnergyPerArea_eq` | [QM/Dispersion/Hamaker.lean](../QM/Dispersion/Hamaker.lean) |
| `QM.Dispersion.HalfSpacePair.hamaker_nonneg` | [QM/Dispersion/Hamaker.lean](../QM/Dispersion/Hamaker.lean) |
| `QM.Dispersion.HalfSpacePair.hamaker_pos_iff` | [QM/Dispersion/Hamaker.lean](../QM/Dispersion/Hamaker.lean) |
| `QM.Dispersion.plasmonCoefficient_pos` | [QM/Dispersion/MetallicSheet.lean](../QM/Dispersion/MetallicSheet.lean) |
| `QM.Dispersion.plasmonEnergyPerArea_eq` | [QM/Dispersion/MetallicSheet.lean](../QM/Dispersion/MetallicSheet.lean) |
| `QM.Dispersion.tendsto_hydrodynamicEnergyPerArea` | [QM/Dispersion/MetallicSheet.lean](../QM/Dispersion/MetallicSheet.lean) |
| `QM.Dispersion.hydrodynamicLogResponse_integral` | [QM/Dispersion/SheetResponse.lean](../QM/Dispersion/SheetResponse.lean) |
| `QM.Dispersion.sheetResponseEnergy_eq` | [QM/Dispersion/SheetResponse.lean](../QM/Dispersion/SheetResponse.lean) |
| `QM.Dispersion.tendsto_sheetResponseEnergy` | [QM/Dispersion/SheetResponse.lean](../QM/Dispersion/SheetResponse.lean) |
| `QM.Dispersion.sternReflection_eq_screened` | [QM/Dispersion/SternSheet.lean](../QM/Dispersion/SternSheet.lean) |
| `QM.Dispersion.sternReflection_le` | [QM/Dispersion/SternSheet.lean](../QM/Dispersion/SternSheet.lean) |
| `QM.Dispersion.tendsto_sternSheetEnergy` | [QM/Dispersion/SternSheet.lean](../QM/Dispersion/SternSheet.lean) |
| `QM.Dispersion.fermiDiskPolarizability_eq` | [QM/Dispersion/FermiDisk.lean](../QM/Dispersion/FermiDisk.lean) |
| `QM.Dispersion.fermiDisk_screening_eq` | [QM/Dispersion/FermiDisk.lean](../QM/Dispersion/FermiDisk.lean) |

## Schrödinger operators

| Declaration | Source file |
|---|---|
| `SturmLiouville.exists_eigenvalues_courant` | [ForMathlib/Analysis/SturmLiouville/Courant.lean](../ForMathlib/Analysis/SturmLiouville/Courant.lean) |
| `QM.ManyBody.Torus.Ring.isLeast_fluxEnergy` | [QM/ManyBody/Torus/Ring/Flux.lean](../QM/ManyBody/Torus/Ring/Flux.lean) |
| `QM.ManyBody.Torus.Ring.planeWave_current_eq_neg_deriv` | [QM/ManyBody/Torus/Ring/Flux.lean](../QM/ManyBody/Torus/Ring/Flux.lean) |
| `QM.ManyBody.Torus.Ring.hasSum_freeHeatTrace` | [QM/ManyBody/Torus/Ring/Thermal.lean](../QM/ManyBody/Torus/Ring/Thermal.lean) |
| `QM.ManyBody.Torus.Ring.freeGibbsDensity_eq_one` | [QM/ManyBody/Torus/Ring/Thermal.lean](../QM/ManyBody/Torus/Ring/Thermal.lean) |
| `DFT.Continuum.Torus.Thermal.ringHamiltonian_isSelfAdjoint` | [DFT/Continuum/Torus/Thermal/Hamiltonian.lean](../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) |
| `DFT.Continuum.Torus.Thermal.ringHamiltonian_resolvent` | [DFT/Continuum/Torus/Thermal/Hamiltonian.lean](../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) |
| `DFT.Continuum.Torus.Thermal.ringHamiltonian_form` | [DFT/Continuum/Torus/Thermal/Hamiltonian.lean](../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) |
| `DFT.Continuum.Torus.Thermal.ringHamiltonian_lower_bound` | [DFT/Continuum/Torus/Thermal/Hamiltonian.lean](../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) |
| `DFT.Continuum.Torus.Thermal.ringResolvent_compact` | [DFT/Continuum/Torus/Thermal/Hamiltonian.lean](../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) |
| `DFT.Continuum.Torus.Thermal.ringSpectrum` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.heatOperator_eigen` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.heatOperator_positive` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.heatOperator_trace` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.partition_pos` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.partition_bound` | [DFT/Continuum/Torus/Thermal/GibbsTrace.lean](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_positive` | [DFT/Continuum/Torus/Thermal/CanonicalState.lean](../DFT/Continuum/Torus/Thermal/CanonicalState.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_trace` | [DFT/Continuum/Torus/Thermal/CanonicalState.lean](../DFT/Continuum/Torus/Thermal/CanonicalState.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_injective` | [DFT/Continuum/Torus/Thermal/CanonicalState.lean](../DFT/Continuum/Torus/Thermal/CanonicalState.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_kinetic` | [DFT/Continuum/Torus/Thermal/CanonicalState.lean](../DFT/Continuum/Torus/Thermal/CanonicalState.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.variationalFreeEnergy_eq` | [DFT/Continuum/Torus/Thermal/Minimum.lean](../DFT/Continuum/Torus/Thermal/Minimum.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.helmholtz_minimum` | [DFT/Continuum/Torus/Thermal/Minimum.lean](../DFT/Continuum/Torus/Thermal/Minimum.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_unique` | [DFT/Continuum/Torus/Thermal/Uniqueness.lean](../DFT/Continuum/Torus/Thermal/Uniqueness.lean) |
| `DFT.Continuum.Torus.Thermal.thermalLieb_at_positive` | [DFT/Continuum/Torus/Thermal/DensityDuality.lean](../DFT/Continuum/Torus/Thermal/DensityDuality.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_density_duality` | [DFT/Continuum/Torus/Thermal/DensityDuality.lean](../DFT/Continuum/Torus/Thermal/DensityDuality.lean) |
| `DFT.Continuum.Torus.Thermal.formGraph_closed` | [DFT/Continuum/Torus/Thermal/FormDomain.lean](../DFT/Continuum/Torus/Thermal/FormDomain.lean) |
| `DFT.Continuum.Torus.Thermal.formInclusion_compact` | [DFT/Continuum/Torus/Thermal/FormDomain.lean](../DFT/Continuum/Torus/Thermal/FormDomain.lean) |
| `DFT.Continuum.Torus.Thermal.shifted_energy_equivalent` | [DFT/Continuum/Torus/Thermal/FormDomain.lean](../DFT/Continuum/Torus/Thermal/FormDomain.lean) |
| `DFT.Continuum.Torus.Thermal.mem_fermionSpace_iff` | [DFT/Continuum/Torus/Thermal/FermionSpace.lean](../DFT/Continuum/Torus/Thermal/FermionSpace.lean) |
| `DFT.Continuum.Torus.Thermal.canonical_family_heat_bound` | [DFT/Continuum/Torus/Thermal/HeatBound.lean](../DFT/Continuum/Torus/Thermal/HeatBound.lean) |
| `DFT.Continuum.Torus.Thermal.canonical_family_heat_summable` | [DFT/Continuum/Torus/Thermal/HeatBound.lean](../DFT/Continuum/Torus/Thermal/HeatBound.lean) |
| `DFT.Continuum.Torus.Thermal.FormEnsemble.density_series` | [DFT/Continuum/Torus/Thermal/FormEnsemble.lean](../DFT/Continuum/Torus/Thermal/FormEnsemble.lean) |
| `DFT.Continuum.Torus.Thermal.FormEnsemble.density_mass` | [DFT/Continuum/Torus/Thermal/FormEnsemble.lean](../DFT/Continuum/Torus/Thermal/FormEnsemble.lean) |
| `DFT.Continuum.Torus.Thermal.FormEnsemble.entropy_bound` | [DFT/Continuum/Torus/Thermal/FormEnsemble.lean](../DFT/Continuum/Torus/Thermal/FormEnsemble.lean) |
| `DFT.Continuum.Torus.Thermal.variational_partition_isLUB` | [DFT/Continuum/Torus/Thermal/Partition.lean](../DFT/Continuum/Torus/Thermal/Partition.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_dual_attainment` | [DFT/Continuum/Torus/Thermal/Variational.lean](../DFT/Continuum/Torus/Thermal/Variational.lean) |
| `DFT.Continuum.Torus.Thermal.potential_scalar_iff` | [DFT/Continuum/Torus/Thermal/Variational.lean](../DFT/Continuum/Torus/Thermal/Variational.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_density_positive` | [DFT/Continuum/Torus/Thermal/PositiveDensity.lean](../DFT/Continuum/Torus/Thermal/PositiveDensity.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.density_of_maximum` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_density_potential` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.gibbs_density_eq_iff` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_constrained_search` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.RingSpectrum.derivative_at_gibbs_density` | [DFT/Continuum/Torus/Thermal/Correspondence.lean](../DFT/Continuum/Torus/Thermal/Correspondence.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_lieb_derivative` | [DFT/Continuum/Torus/Thermal/Derivative.lean](../DFT/Continuum/Torus/Thermal/Derivative.lean) |
| `DFT.Continuum.Torus.Thermal.thermal_differentiable_iff` | [DFT/Continuum/Torus/Thermal/Derivative.lean](../DFT/Continuum/Torus/Thermal/Derivative.lean) |
| `QM.ManyBody.Torus.Ring.grid_ground_limit` | [QM/ManyBody/Torus/Ring/GroundLimit.lean](../QM/ManyBody/Torus/Ring/GroundLimit.lean) |
| `QM.ManyBody.Torus.Ring.tendsto_discreteHeatTrace` | [QM/ManyBody/Torus/Ring/HeatTraceLimit.lean](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) |
| `QM.ManyBody.Torus.FilledShell.groundEnergy` | [QM/ManyBody/Torus/FilledShell.lean](../QM/ManyBody/Torus/FilledShell.lean) |
| `QM.ManyBody.Torus.FilledShell.shell_density` | [QM/ManyBody/Torus/FilledShell.lean](../QM/ManyBody/Torus/FilledShell.lean) |
| `QM.ManyBody.Torus.FilledShell.first_square_and_cube` | [QM/ManyBody/Torus/FilledShell.lean](../QM/ManyBody/Torus/FilledShell.lean) |
| `QM.ManyBody.Torus.OpenShell.groundEnergy` | [QM/ManyBody/Torus/OpenShell.lean](../QM/ManyBody/Torus/OpenShell.lean) |
| `QM.ManyBody.Torus.OpenShell.hasEnergy_iff_mem_groundSpace` | [QM/ManyBody/Torus/OpenShell.lean](../QM/ManyBody/Torus/OpenShell.lean) |
| `QM.ManyBody.Torus.OpenShell.groundSpace_finrank` | [QM/ManyBody/Torus/OpenShell.lean](../QM/ManyBody/Torus/OpenShell.lean) |
| `QM.ManyBody.Torus.OpenShell.three_fermions_square` | [QM/ManyBody/Torus/OpenShell.lean](../QM/ManyBody/Torus/OpenShell.lean) |
| `QM.ManyBody.Torus.Square.firstShell_groundEnergy` | [QM/ManyBody/Torus/Square/FilledShell.lean](../QM/ManyBody/Torus/Square/FilledShell.lean) |
| `QM.ManyBody.Torus.Square.firstShell_fourier_eigenstate` | [QM/ManyBody/Torus/Square/FilledShell.lean](../QM/ManyBody/Torus/Square/FilledShell.lean) |
| `QM.ManyBody.Torus.Square.firstShell_density` | [QM/ManyBody/Torus/Square/FilledShell.lean](../QM/ManyBody/Torus/Square/FilledShell.lean) |
| `SchwartzMap.hardy_inequality` | [ForMathlib/Analysis/Hardy.lean](../ForMathlib/Analysis/Hardy.lean) |
| `SchwartzMap.hardy_inequality_partialSqOf` | [ForMathlib/Analysis/Hardy.lean](../ForMathlib/Analysis/Hardy.lean) |
| `QM.Schrodinger.HVZ.coulomb_virial` | [QM/Schrodinger/HVZ/Virial.lean](../QM/Schrodinger/HVZ/Virial.lean) |
| `QM.Schrodinger.HVZ.atomic_virial` | [QM/Schrodinger/HVZ/Virial.lean](../QM/Schrodinger/HVZ/Virial.lean) |
| `QM.Schrodinger.HVZ.fermionic_atomic_virial` | [QM/Schrodinger/HVZ/Virial.lean](../QM/Schrodinger/HVZ/Virial.lean) |
| `QM.Schrodinger.HVZ.molecular_dilation_limit` | [QM/Schrodinger/HVZ/Virial.lean](../QM/Schrodinger/HVZ/Virial.lean) |
| `QM.Schrodinger.HVZ.hydrogenIon_trial_closed_energy` | [QM/Schrodinger/HVZ/HydrogenIon.lean](../QM/Schrodinger/HVZ/HydrogenIon.lean) |
| `QM.Schrodinger.HVZ.hydrogenIon_binding` | [QM/Schrodinger/HVZ/HydrogenIon.lean](../QM/Schrodinger/HVZ/HydrogenIon.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_continuous` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_collision` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_dissociation` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_two` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_lower` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_far` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_exclusion` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_bounds` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hydrogenIonEnergy_equilibrium` | [QM/Schrodinger/HVZ/HydrogenIonCurve.lean](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) |
| `QM.Schrodinger.HVZ.hvz` | [QM/Schrodinger/HVZ/Ground.lean](../QM/Schrodinger/HVZ/Ground.lean) |
| `QM.Schrodinger.HVZ.molEnergy_eq_sInf_schwartz` | [QM/Schrodinger/HVZ/SchwartzCore.lean](../QM/Schrodinger/HVZ/SchwartzCore.lean) |
| `QM.Schrodinger.HVZ.isSelfAdjoint_fermionicHamiltonian` | [QM/Schrodinger/HVZ/FermionicHamiltonian.lean](../QM/Schrodinger/HVZ/FermionicHamiltonian.lean) |
| `QM.Schrodinger.HVZ.fermionicEnergy_eq_sInf_schwartz` | [QM/Schrodinger/HVZ/FermionicEnergy.lean](../QM/Schrodinger/HVZ/FermionicEnergy.lean) |
| `QM.Schrodinger.HVZ.fermionic_hvz` | [QM/Schrodinger/HVZ/FermionicUpper.lean](../QM/Schrodinger/HVZ/FermionicUpper.lean) |
| `QM.Schrodinger.HVZ.fermionic_zhislin` | [QM/Schrodinger/HVZ/FermionicBinding.lean](../QM/Schrodinger/HVZ/FermionicBinding.lean) |
| `QM.Schrodinger.HVZ.fermionic_molecule_ground_state_density` | [QM/Schrodinger/HVZ/FermionicBinding.lean](../QM/Schrodinger/HVZ/FermionicBinding.lean) |
| `QM.Schrodinger.HVZ.molecular_minMax` | [QM/Schrodinger/HVZ/MolecularMinMax.lean](../QM/Schrodinger/HVZ/MolecularMinMax.lean) |
| `QM.Schrodinger.HVZ.fermionic_minMax` | [QM/Schrodinger/HVZ/MolecularMinMax.lean](../QM/Schrodinger/HVZ/MolecularMinMax.lean) |
| `QM.Schrodinger.HVZ.molecule_ground_state` | [QM/Schrodinger/HVZ/Ground.lean](../QM/Schrodinger/HVZ/Ground.lean) |
| `QM.Schrodinger.HVZ.zhislin` | [QM/Schrodinger/HVZ/Ground.lean](../QM/Schrodinger/HVZ/Ground.lean) |
| `LinearPMap.lowerBound_add_of_relBound` | [QM/Schrodinger/KatoRellichLowerBound.lean](../QM/Schrodinger/KatoRellichLowerBound.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_electron` | [QM/Schrodinger/Kato/Theorem.lean](../QM/Schrodinger/Kato/Theorem.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_nuclear` | [QM/Schrodinger/Kato/Theorem.lean](../QM/Schrodinger/Kato/Theorem.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.kato_regularity` | [QM/Schrodinger/Kato/Theorem.lean](../QM/Schrodinger/Kato/Theorem.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_bddBelow` | [QM/Schrodinger/Molecular.lean](../QM/Schrodinger/Molecular.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_closure_domain` | [QM/Schrodinger/Molecular.lean](../QM/Schrodinger/Molecular.lean) |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_isEssentiallySelfAdjoint` | [QM/Schrodinger/Molecular.lean](../QM/Schrodinger/Molecular.lean) |

## Spherical harmonics

| Declaration | Source file |
|---|---|
| `ForMathlib.assocLegendre_rodrigues` | [ForMathlib/Analysis/SpecialFunctions/Legendre.lean](../ForMathlib/Analysis/SpecialFunctions/Legendre.lean) |
| `ForMathlib.integral_pow_xy_toSphere` | [ForMathlib/Analysis/SphereIntegral.lean](../ForMathlib/Analysis/SphereIntegral.lean) |
| `ForMathlib.toSphere_univ_euclidean_fin_three` | [ForMathlib/Analysis/SphereIntegral.lean](../ForMathlib/Analysis/SphereIntegral.lean) |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_addition` | [QM/AngularMomentum/SphericalHarmonics/Addition.lean](../QM/AngularMomentum/SphericalHarmonics/Addition.lean) |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_hilbertBasis` | [QM/AngularMomentum/SphericalHarmonics/Completeness.lean](../QM/AngularMomentum/SphericalHarmonics/Completeness.lean) |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_orthonormal` | [QM/AngularMomentum/SphericalHarmonics/Explicit.lean](../QM/AngularMomentum/SphericalHarmonics/Explicit.lean) |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_spherical` | [QM/AngularMomentum/SphericalHarmonics/Explicit.lean](../QM/AngularMomentum/SphericalHarmonics/Explicit.lean) |
| `QM.AngularMomentum.SphericalHarmonics.Lz_eigen_sphere_orthogonal` | [QM/AngularMomentum/SphericalHarmonics/Orthogonality.lean](../QM/AngularMomentum/SphericalHarmonics/Orthogonality.lean) |
| `QM.AngularMomentum.SphericalHarmonics.harmonic_sphere_orthogonal` | [QM/AngularMomentum/SphericalHarmonics/Orthogonality.lean](../QM/AngularMomentum/SphericalHarmonics/Orthogonality.lean) |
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
