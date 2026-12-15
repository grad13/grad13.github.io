# Standalone Lean 4 Formalization (`Paper`)

Machine-checked Lean 4 formalization for:

> **Jet Geometry and Ratchet Flow: The Native Geometry and Generalized Lorentzian Dynamics of Neural Networks**
> Takuo Hamaguchi (2026)

- **Toolchain**: `leanprover/lean4:v4.35.0`
- **Dependencies**: `Mathlib` `v4.35.0` **only** (zero external local dependencies)
- **Verification Status**: `Paper.lean` + **51** `Paper/**/*.lean` modules (**52** Lean files, **1,268** `Paper.*` declarations), **0 `sorry`**, **0 `admit`**, **0 warnings**, standard foundational axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Quick Build Instructions

With [`elan` / Lean 4](https://leanprover-community.github.io/get_started.html) installed:

```bash
lake exe cache get
LEAN_NUM_THREADS=1 lake --fail-fast build Paper
```

## Module Inventory (51 Modules)

| Module | Key Verified Theorems & Declarations |
|---|---|
| `Paper/Shared.lean` | `ccTension_excess_identity`, `starProjection_of_le`, `bandProj_orthogonal`, `bandProj_parseval`, `ceFisherWeight_le_exp_neg` |
| `Paper/Ch0JetAlgebra.lean` | `theorem_2_1_discrete_second_order_faa_di_bruno`, `theorem_2_2_jet2_associativity_and_depth_L_collapse`, `theorem_2_3_half_adder_group_and_carry_orthogonality`, `theorem_2_4_partA_partB_porteous_and_ratchet` |
| `Paper/Ch0JetDynamics.lean` | `theorem_2_5_residual_channel_preservation_vs_plain_decay`, `theorem_2_6_finite_time_partB_to_partA_transition` |
| `Paper/JetFiltration/SingularFiltration.lean` | `theorem_2_1_intrinsic_filtration_gauge_invariance`, `theorem_continuous_gauge_symmetry_mem_K2_str`, `theorem_transversality_forces_K2_str_eq_bot`, `theorem_3_1_multidim_finite_t_rank_birth`, `theorem_3_1_saddle_birth_and_K2_inert` |
| `Paper/JetFiltration/PitchforkNormalForm.lean` | `theorem_2_2b_pitchfork_normal_form_gd` |
| `Paper/Ch2MetricJetCoupling.lean` | `theorem_3_1_metric_birth_equation`, `theorem_3_2_metric_evolution_and_eos_coupling`, `theorem_3_1b_cokernel_schur_metric_birth`, `theorem_3_1c_stationary_saddle_auto_metric_birth`, `theorem_3_1d_finite_t_rank_birth`, `theorem_3_2b_bilinear_family_metric_evolution`, `theorem_3_2c_full_hessian_directional_derivative` |
| `Paper/Ch2ThirdJetCascade.lean` | `theorem_3_3_third_jet_associativity_cascade_and_selection`, `theorem_3_3b_depth_L_third_jet_cascade_decomposition`, `theorem_3_4_discrete_third_order_faa_di_bruno`, `theorem_3_4b_unconditional_discrete_third_order_faa_di_bruno` |
| `Paper/JetFiltration/InfoGeo.lean` | `theorem_4_0_exp_family_kl_jet_specialization`, `theorem_4_1_amari_info_geo_pullback`, `theorem_4_1b_connection_invariance_and_exact_boundary`, `theorem_4_1c_polarized_dual_connection_identity`, `theorem_4_1d_radical_christoffel_equals_schur_shift` |
| `Paper/Ch11DiscreteUpgrades.lean` | `theorem_3_5_discrete_one_step_eos_and_metric_birth`, `theorem_4_2_discrete_bregman_partA_partB_and_displacement_bound`, `theorem_7_4_discrete_graph_dag_uncertainty`, `concrete_realistic_O1_discrete_witnesses` |
| `Paper/Ch12DiscreteSeparation.lean` | `theorem_5_1_contagion_of_infinity_and_scaling_holonomy`, `theorem_3_6_discrete_continuous_separation` |
| `Paper/Ch13EmergentLimitPurged.lean` | `theorem_5_3_discrete_levy_area_and_permutation_holonomy`, `theorem_5_4_relu_kink_crossing_secant_and_switching_carry`, `concrete_emergent_limit_purged_witness` |
| `Paper/Ch14StructuralResolutions.lean` | `proposition_3_1_cut_and_slack_closure`, `proposition_5_1_symmetry_fiber_pruning`, `proposition_5_2_end_to_end_two_layer_relu_witness` |
| `Paper/Ch1DualPlancherel.lean` | `theorem_1_1_dual_kronecker_laplacian_plancherel`, `dual_cross_hessian_plancherel`, `theorem_1_2_symmetry_selection_rule_vanishing`, `theorem_1_3_two_sided_littlewood_paley_frame` |
| `Paper/Ch2JetWavelets.lean` | `theorem_2_1_first_order_symmetric_vanishing` .. `theorem_2_10_batchnorm_data_axis_duality_and_multiplicative_cloud` |
| `Paper/Ch3Uncertainty.lean` | `theorem_3_1_universal_lipschitz_tension_split_uncertainty`, `theorem_3_2_smooth_excess_tension_heisenberg_bound`, `theorem_3_3_neural_bernstein_dirichlet_gate`, `theorem_3_4_dipole_uncertainty_saturation_witness`, `theorem_3_5_relative_dimension_tension_renormalization` |
| `Paper/Ch3RedundantEnergy.lean` | `theorem_3_5_redundant_energy_mean_variance_and_dilution`, `theorem_15_16_momentum_snr_and_adam_permeability_gate`, `theorem_15_17_dual_schur_coordinates_and_discrete_hyperbolic_boost` |
| `Paper/Ch5PeriodicElements.lean` | `theorem_5_4_relu_faber_schauder_analysis_and_h1_parseval`, `theorem_5_1_swiglu_bilinear_second_jet`, `theorem_5_2_muon_spectral_tension_and_rp_muon_ratchet`, `theorem_5_3_dropout_scale_relative_and_label_smoothing_cap`, `theorem_5_5_gnn_oversmoothing_vs_jet_gnn_rescue` |
| `Paper/Ch8FaberSchauderScaling.lean` | `theorem_8_1b_piecewise_linear_faber_schauder_synthesis`, `prop_11_1_data_augmentation_reynolds_projection`, `prop_11_2_h1_and_l2_power_law_scaling` |
| `Paper/Ch7HighDimPackets.lean` | `theorem_7_3_additive_ridge_parseval_and_parity_obstruction`, `theorem_7_4_pyramid_finite_interpolation_and_overlap_boundary`, `theorem_7_5_depth2_threshold_dynamic_reachability_and_converses` |
| `Paper/Ch10DataDAGBundling.lean` | `theorem_10_4_tree_like_dag_spectral_gap_and_collapse`, `theorem_10_5_label_bundling_quotient_dirichlet_and_cutoff`, `theorem_10_6_ssl_vs_supervised_ratchet_transfer_and_aug_commutation`, `concrete_4leaf_tree_bundling_witness` |
| `Paper/Ch4SpectralFilter.lean` | `theorem_4_1_four_quadrant_dual_frequency_filter`, `theorem_4_2_spectrogram_staircase_vs_corner_dichotomy`, `theorem_4_3_asgd_multipoint_diffusion_and_scale_relative_pinch` |
| `Paper/Ch6FlatMinima.lean` | `theorem_6_3_unfired_kernel_nullity_and_carry_trace_jump`, `theorem_6_4_dinh_gauge_trace_amgm_and_divergence`, `theorem_6_4b_dinh_parameter_step_distortion`, `theorem_6_5_nyquist_ceiling_and_coherent_carry_gating`, `theorem_5_1b_psd_local_min_kernel_inclusion` .. `theorem_5_3d_multidim_effective_rank_threshold` |
| `Paper/HingeOptimize/*` (6 modules) | `HingeShared`, `HingePoincare`, `OrbitEquivarianceNoGo`, `DepthNecessity`, `MultilayerDepthCeiling`, `FeedbackAlignmentTransition` |
| `Paper/MultilayerSGD/*` (6 modules) | `VanillaModel`, `MultilayerRatioLaw`, `RatioDischarge` (`theorem_15_8`, `theorem_15_8b`), `MultilayerJetBundle`, `MarginLockStep`, `BatchNormGaugePinning` (`theorem_15_12`, `theorem_15_13`, `theorem_15_13b`) |
| `Paper/AntiLazy/*` (6 modules) | `TanhNonlinearityFloor`, `TanhTwoJetOriginBonus`, `AntiLazyBoost`, `RatchetMetric`, `UniversalTwoJetSecant`, `NonGronwallLOO` |
| `Paper/RatchetFlow/*` (5 modules) | `GeneralDimCocycle`, `MatrixAMGMFloor`, `LorentzBoostBalance`, `CocycleRankHandoff`, `TanhKurtosisPinching` |
| `Paper/JetRelativity/*` (6 modules) | `DiscreteADMFoliation`, `DiscreteRaychaudhuri`, `TrappedSurfaceHorizon`, `MemorizationEventHorizon`, `DiscreteRicciWeyl`, `CoherentPrivateMetricSplit` |
| `Paper/DeepClosure/*` (6 modules) | `BulkUnsaturationAMGM`, `BulkTwoJetSecant`, `HyperbolicBregmanRidge`, `RMSNormBulkTransfer`, `DepthOneClosureToolkit`, `FiniteGaussianConditioning` |
