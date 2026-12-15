module

public import Paper.Shared
public import Paper.HingePoincare
public import Paper.FeatureAndOrbitNoGo
public import Paper.DepthNecessity

/-!
# The Cross-Hessian — Standalone Lean 4 Formalization

Entrypoint umbrella for *The Cross-Hessian: Data Laplacians and Diagonal Blindness*.

All modules compile with zero `sorry`, zero warnings, and standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`), matching Table 2 in Appendix A 1:1.
-/

namespace Paper

@[expose] public section

-- Section 2: The Cross-Hessian Hinge
abbrev theorem_2_1_poincare_cross_hessian_bound :=
  @Paper.HingePoincare.theorem_2_1a_poincare_cross_hessian_bound

abbrev theorem_2_1_psd_range_containment :=
  @Paper.HingePoincare.theorem_2_1b_psd_range_containment

abbrev theorem_2_1_block_kron_schur :=
  @Paper.HingePoincare.theorem_2_1c_block_kron_schur

-- Section 3: Filtering Models at a Single Scale
abbrev theorem_3_1_linear_fixed_kernel_nogo :=
  @Paper.FeatureAndOrbitNoGo.theorem_3_1_linear_fixed_kernel_nogo

abbrev proposition_3_2_disjoint_partition_tradeoff :=
  @Paper.FeatureAndOrbitNoGo.proposition_3_2_disjoint_partition_tradeoff

abbrev theorem_3_3_macro_orbit_equivariance :=
  @Paper.FeatureAndOrbitNoGo.theorem_3_3_macro_orbit_equivariance

-- Section 4: Multiscale Hierarchies Demand Depth L >= 3
abbrev theorem_4_1_shallow_leakage_vs_deep_clamp :=
  @Paper.DepthNecessity.theorem_4_1_shallow_leakage_vs_deep_clamp

abbrev theorem_4_2_head_block_gating_compression :=
  @Paper.DepthNecessity.theorem_4_2_head_block_gating_compression

-- Section 5: Diagonal Blindness at Depth L >= 3
abbrev theorem_5_1_diagonal_blindness_and_joint_schur :=
  @Paper.HingePoincare.theorem_5_1_diagonal_blindness_and_joint_schur

end
end Paper
