# Main results

The declarations listed here are the main results of the repository. Rules (`AGENTS.md` §4):

- every name listed here must exist (checked by `scripts/ci/check_main_results.py`, enforcing);
- every name listed here must be referenced in the blueprint with `\lean{...}` (same script with `--strict`, enforcing);
- changing the *statement* of a listed result needs explicit approval by Miguel.

**Status (2026-11-25): seeded automatically** from the declarations named in the README section "Main results".
2026-11-26: `DFT.generic_hk_hubbard` removed by Miguel (it is a corollary of `DFT.generic_hk_spin`). Every listed
result is now in the blueprint, and CI runs the blueprint check with `--strict`.
2026-11-30: Hardy's inequality and Kato's theorem (E3) added by Miguel; results in the Mathlib/Physlib namespaces
`SchwartzMap`, `QuantumMechanics` and `LinearPMap` are now recognized by the check.
2026-11-27: `DFT.ks_potential_exists` and `DFT.ks_potential_exists_interior` generalised by Miguel's approval: the
hypotheses `0 < N < M` were dropped (no longer used since the proof goes through the scope framework).
2026-12-01: Kato's cusp theorem added by Miguel (`kato_regularity`, `kato_cusp_nuclear`, `kato_cusp_electron`). Every
H² eigenfunction of the molecular Hamiltonian satisfies the nuclear and electron–electron cusp conditions.
2026-12-02: the HVZ theorem, Zhislin's theorem and the existence of molecular ground states added by Miguel (`hvz`,
`zhislin`, `molecule_ground_state`; no symmetry constraint).

| Declaration | In blueprint |
|---|---|
| `QM.Green.galitskii_migdal` | yes |
| `QM.ManyBody.koopmans_removal` | yes |
| `QM.ManyBody.koopmans_addition` | yes |
| `QM.Green.isPole_greenEns_iff` | yes |
| `QM.Green.isPole_iff_det_dyson_eq_zero` | yes |
| `QM.Green.trialEnergy_eq_expectation` | yes |
| `QM.Green.isLeast_trialEnergy` | yes |
| `QM.Green.fderiv_psiGW` | yes |
| `QM.Green.fderiv_phiExchange` | yes |
| `DFT.aufbau_lowest` | yes |
| `DFT.Continuum.Torus.TDDFT.inverse_problem_position_weak_spectral` | yes |
| `DFT.Continuum.Torus.TDDFT.RingCurrent.prescribedCurrent` | yes |
| `DFT.Continuum.Box.exists_isGS` | yes |
| `DFT.Continuum.Box.hk_box` | yes |
| `DFT.Continuum.Box.hk_box_complete` | yes |
| `DFT.Continuum.Box.lieb_box` | yes |
| `DFT.Continuum.hk_of_ucp` | yes |
| `DFT.Continuum.lattice_hk_of_hstar` | yes |
| `DFT.Continuum.Line.CollisionTrace.collisionTrace_iff` | yes |
| `DFT.Continuum.Line.orderedPairSum` | yes |
| `DFT.Continuum.Line.orderedHartree` | yes |
| `DFT.Continuum.Line.levyDerivativeAtDensity` | yes |
| `DFT.Continuum.Line.hasDerivAt_liebNH` | yes |
| `DFT.Continuum.Line.hasDerivAt_xcNH` | yes |
| `DFT.Continuum.Line.ks_exact` | yes |
| `DFT.Continuum.Line.gs_free_fer` | yes |
| `DFT.Continuum.Line.ks_aufbau` | yes |
| `DFT.Continuum.Line.tksNH_attained` | yes |
| `DFT.Continuum.Line.liebNH_bos_free` | yes |
| `DFT.Continuum.Line.exists_neuOrbitals` | yes |
| `DFT.Continuum.Spectral.exists_orbitals` | yes |
| `DFT.Scope.Be_eq_convexHull_Bp` | yes |
| `DFT.Scope.Fe_eq_iSup` | yes |
| `DFT.Scope.le_Fe_of_convexOn` | yes |
| `DFT.Scope.ensemble_vrep` | yes |
| `DFT.Scope.strong_hk` | yes |
| `DFT.Scope.isCritical_iff_det` | yes |
| `DFT.lieb_eq_Fe` | yes |
| `DFT.Scope.Bp_eq_Be_of_abelian` | yes |
| `DFT.Scope.eigenstate_vrep` | yes |
| `DFT.Scope.reduce_Fp` | yes |
| `DFT.Scope.purify_Fp` | yes |
| `DFT.Scope.qq_Fe_lt_Fp` | yes |
| `DFT.Lattice.RDMFT.rdmftScope_Be` | yes |
| `DFT.Continuum.subgrad_unique` | yes |
| `DFT.dimH_image_le_of_pointwise_lipschitz` | yes |
| `DFT.dimH_nonUVDens_lattice_fermions_w` | yes |
| `DFT.dimH_nonUVDens_le` | yes |
| `DFT.dimH_zeroSet_add_one_le` | yes |
| `DFT.ens_purify` | yes |
| `DFT.ft_theorem2_counterexample` | yes |
| `DFT.generic_ground_mem_omega` | yes |
| `DFT.generic_ground_mem_omega_spin` | yes |
| `DFT.generic_hk_lattice_fermions_w` | yes |
| `DFT.generic_hk_spin` | yes |
| `DFT.generic_hk_spin_field` | yes |
| `DFT.goodOn_unique` | yes |
| `DFT.groundState_field_shift` | yes |
| `DFT.hubbard_triplet_frozen` | yes |
| `DFT.hubbard_triplet_not_mem_omega` | yes |
| `DFT.kfb_sq_w` | yes |
| `DFT.ks_potential_exists` | yes |
| `DFT.ks_potential_exists_interior` | yes |
| `DFT.ks_potential_generic_unique` | yes |
| `DFT.lattice_myksoda` | yes |
| `DFT.NonUVDens` | yes |
| `DFT.not_mem_omega_of_frozen` | yes |
| `DFT.square_kMat_degenerate` | yes |
| `DFT.square_not_mem_omega` | yes |
| `DFT.T` | yes |
| `DFT.td_existence` | yes |
| `DFT.td_global` | yes |
| `DFT.td_kohn_sham` | yes |
| `DFT.td_kohn_sham_ensemble` | yes |
| `DFT.td_spin_existence` | yes |
| `DFT.td_spin_uniqueness` | yes |
| `DFT.td_uniqueness` | yes |
| `DFT.van_leeuwen` | yes |
| `DFT.van_leeuwen_ens` | yes |
| `DFT.van_leeuwen_unique` | yes |
| `SchwartzMap.hardy_inequality` | yes |
| `SchwartzMap.hardy_inequality_partialSqOf` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_isEssentiallySelfAdjoint` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_closure_domain` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_bddBelow` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.kato_regularity` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_nuclear` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.kato_cusp_electron` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.hvz` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.zhislin` | yes |
| `QuantumMechanics.SpaceDQuantumSystem.molecule_ground_state` | yes |
| `ForMathlib.toSphere_univ_euclidean_fin_three` | yes |
| `ForMathlib.integral_pow_xy_toSphere` | yes |
| `ForMathlib.assocLegendre_rodrigues` | yes |
| `QM.AngularMomentum.SphericalHarmonics.finrank_sphericalHarmonics` | yes |
| `QM.AngularMomentum.SphericalHarmonics.harmonic_sphere_orthogonal` | yes |
| `QM.AngularMomentum.SphericalHarmonics.Lz_eigen_sphere_orthogonal` | yes |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_spherical` | yes |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_orthonormal` | yes |
| `QM.AngularMomentum.SphericalHarmonics.Ylm_hilbertBasis` | yes |
