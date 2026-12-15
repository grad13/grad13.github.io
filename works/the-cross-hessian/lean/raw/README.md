# Standalone Lean 4 Formalization (`Paper`)

Machine-checked Lean 4 formalization for:

> **The Cross-Hessian: Data Laplacians and Diagonal Blindness**
> Takuo Hamaguchi (2026)

- **Toolchain**: `leanprover/lean4:v4.35.0`
- **Dependencies**: `Mathlib` `v4.35.0` **only** (zero external local dependencies)
- **Verification Status**: **0 `sorry`**, **0 `admit`**, **0 warnings**, standard foundational axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Quick Build Instructions

With [`elan` / Lean 4](https://leanprover-community.github.io/get_started.html) installed:

```bash
lake exe cache get
LEAN_NUM_THREADS=1 lake --fail-fast build Paper
```

## Module & Theorem Inventory (1:1 with Paper Table 2)

| Paper Result | Module | Public Declaration (`Paper.*`) |
|---|---|---|
| Theorem 2.1(1) | `Paper/HingePoincare.lean` | `Paper.theorem_2_1_poincare_cross_hessian_bound` |
| Theorem 2.1(2) | `Paper/HingePoincare.lean` | `Paper.theorem_2_1_psd_range_containment` |
| Theorem 2.1(3) | `Paper/HingePoincare.lean` | `Paper.theorem_2_1_block_kron_schur` |
| Theorem 3.1 | `Paper/FeatureAndOrbitNoGo.lean` | `Paper.theorem_3_1_linear_fixed_kernel_nogo` |
| Proposition 3.2 | `Paper/FeatureAndOrbitNoGo.lean` | `Paper.proposition_3_2_disjoint_partition_tradeoff` |
| Theorem 3.3 | `Paper/FeatureAndOrbitNoGo.lean` | `Paper.theorem_3_3_macro_orbit_equivariance` |
| Theorem 4.1 | `Paper/DepthNecessity.lean` | `Paper.theorem_4_1_shallow_leakage_vs_deep_clamp` |
| Theorem 4.2 | `Paper/DepthNecessity.lean` | `Paper.theorem_4_2_head_block_gating_compression` |
| Theorem 5.1 | `Paper/HingePoincare.lean` | `Paper.theorem_5_1_diagonal_blindness_and_joint_schur` |
