module

public import Paper.Shared
public import Paper.SingularFiltration
public import Paper.ThirdJetCascade
public import Paper.MetricBirth
public import Paper.PitchforkNormalForm
public import Paper.InfoGeo
public import Paper.FlatMinima

/-!
# Jet Geometry — Standalone Lean 4 Formalization

Entrypoint umbrella for **Series Paper 11 (`11-jet`)**:
*Jet Geometry: Where Manifold Theory Goes Blind and Neural Networks Live*.

All modules compile with zero `sorry`, zero warnings, and standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`), verified via
`./hammer/code/hammer check --strict publish/11-jet`.
-/

namespace Paper

@[expose] public section

-- Paper-aligned public aliases (1:1 with Appendix A, Table 3; Sections 3–6)

-- Section 3: Intrinsic Singular Jets and Filtration (Theorem 3.1, Proposition 3.2)
abbrev theorem_3_1_intrinsic_filtration_gauge_invariance :=
  @Paper.SingularFiltration.theorem_2_1_intrinsic_filtration_gauge_invariance

abbrev theorem_transversality_forces_K2_str_eq_bot :=
  @Paper.SingularFiltration.theorem_transversality_forces_K2_str_eq_bot

abbrev proposition_3_2_third_jet_group_and_selection :=
  @Paper.ThirdJetCascade.theorem_3_3_third_jet_associativity_cascade_and_selection

abbrev proposition_3_2_unconditional_discrete_third_order_fdb :=
  @Paper.ThirdJetCascade.theorem_3_4b_unconditional_discrete_third_order_faa_di_bruno

-- Section 4: Metric Birth and Curvature–Birth Coupling (Theorem 4.1, Proposition 4.2)
abbrev theorem_4_1_cokernel_schur_metric_birth :=
  @Paper.MetricBirth.theorem_3_1b_cokernel_schur_metric_birth

abbrev theorem_4_1_multidim_finite_t_rank_birth :=
  @Paper.SingularFiltration.theorem_3_1_multidim_finite_t_rank_birth

abbrev theorem_4_1_saddle_birth_and_K2_inert :=
  @Paper.SingularFiltration.theorem_3_1_saddle_birth_and_K2_inert

abbrev proposition_4_2_pitchfork_normal_form_gd :=
  @Paper.PitchforkNormalForm.theorem_2_2b_pitchfork_normal_form_gd

abbrev proposition_4_2_full_hessian_directional_derivative :=
  @Paper.MetricBirth.theorem_3_2c_full_hessian_directional_derivative

abbrev proposition_4_2_bilinear_family_metric_evolution :=
  @Paper.MetricBirth.theorem_3_2b_bilinear_family_metric_evolution

-- Section 5: Corollary — Singular Information Geometry (Corollary 5.1)
abbrev corollary_5_1_amari_info_geo_pullback :=
  @Paper.InfoGeo.theorem_4_1_amari_info_geo_pullback

abbrev corollary_5_1_polarized_dual_connection_identity :=
  @Paper.InfoGeo.theorem_4_1c_polarized_dual_connection_identity

abbrev corollary_5_1_radical_christoffel_equals_schur_shift :=
  @Paper.InfoGeo.theorem_4_1d_radical_christoffel_equals_schur_shift

abbrev corollary_5_1_connection_invariance_and_exact_boundary :=
  @Paper.InfoGeo.theorem_4_1b_connection_invariance_and_exact_boundary

-- Section 6: Corollary — Deconstructing Flat Minima (Corollary 6.1, Propositions 6.2–6.3)
abbrev corollary_6_1_unfired_kernel_nullity :=
  @Paper.FlatMinima.theorem_6_3_unfired_kernel_nullity_and_carry_trace_jump

abbrev corollary_6_1_psd_local_min_kernel_inclusion :=
  @Paper.FlatMinima.theorem_5_1b_psd_local_min_kernel_inclusion

abbrev proposition_6_2_continuous_gauge_symmetry_mem_K2_str :=
  @Paper.SingularFiltration.theorem_continuous_gauge_symmetry_mem_K2_str

abbrev proposition_6_2_scale_gauge_pullback :=
  @Paper.FlatMinima.theorem_5_2b_scale_pullback_hessian

abbrev proposition_6_2_scale_gauge_amgm_divergence :=
  @Paper.FlatMinima.theorem_6_4_dinh_gauge_trace_amgm_and_divergence

abbrev proposition_6_3_minibatch_singular_freezing :=
  @Paper.FlatMinima.theorem_5_3b_minibatch_singular_freezing

abbrev proposition_6_3_K_batch_amgm_suppression :=
  @Paper.FlatMinima.theorem_5_3c_K_batch_amgm_suppression

abbrev proposition_6_3_multidim_effective_rank_threshold :=
  @Paper.FlatMinima.theorem_5_3d_multidim_effective_rank_threshold

end
end Paper
