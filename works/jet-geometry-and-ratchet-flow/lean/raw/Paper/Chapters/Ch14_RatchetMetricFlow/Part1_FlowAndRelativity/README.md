# `Paper/Chapters/Ch14_RatchetMetricFlow/Part1_FlowAndRelativity/` — Chapter 14 Part 1 (Sec 14.1–14.5)

Assembles and proves the 28 numbered monograph theorems for Chapter 14 Sections 14.1–14.5 on top of
`Paper.Definition.*` and `Paper.Library.{AntiLazy, RatchetFlow, JetRelativity, DeepClosure}`.

| File | Sections | Monograph Theorems |
|---|---|---|
| `NonlinearitySelfBoost.lean` | Sec 14.1–14.2 | `prop_P1_m2_active_nonlinearity_floor`, `prop_P2_arbitrary_depth_amgm_ntk_floor`, `exact_polarization_decoupling`, `prop_P4_global_energy_ceiling`, `prop_P4_finite_step_dissipation_floor` |
| `ShearFreeRatchetCocycle.lean` | Sec 14.3 | `shear_invariance_det_and_schur`, `ratchet_log_det_telescope`, `universal_twojet_secant_diff`, `areaPairing_primal_dual_shear`, `contrast_gram_cocycle_assembly`, `prop_P7_gauss_newton_contraction_and_residual_dissipation` |
| `GrassmannianMatrixAMGM.lean` | Sec 14.4 | `ratchet_log_det_telescope_gen`, `boost_lorentz_metric_cancellation`, `grassmannAlign_dinh_invariant`, `arbitrary_depth_rank_gram_amgm_floor`, `m2_two_zone_wavelet_ipr_contraction` |
| `DiscreteADMRaychaudhuri.lean` | Sec 14.5 | `adm_borel_triad_exact_evolution`, `velocity_pythagoras_and_sq_trace`, `discrete_riccati_focusing_arrival`, `bilateral_antiTrapped_invariant_and_ntk_boost` |
| `BilateralConesCurvature.lean` | Sec 14.5 | `coherent_generalization_cone_vs_memorization_horizon`, `ricci_weyl_orthogonal_pythagoras`, `blockSymMat_five_way_orthogonal_pythagoras` |
| `BulkOutlierDeepClosure.lean` | Sec 14.5 | `bulk_outlier_matrix_amgm_floor`, `ridge_mahalanobis_split_ceiling`, `markov_ipr_bulk_unsaturation_floor`, `two_sided_proj_orthogonal_decomp`, `softmax_fisher_quadForm_le` |
