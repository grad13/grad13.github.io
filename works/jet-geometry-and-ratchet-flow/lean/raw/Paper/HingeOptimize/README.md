# `Paper/HingeOptimize/` — Cross-Hessian Hinge Geometry, Feature/Orbit No-Go, and Depth Necessity

Integrated from `publish/12-hinge-optimize/`:
- `HingeShared.lean`: Discrete graph Dirichlet energy, geometric edge energy, empirical/weighted mean & variance, and Cross-Hessian `M = M_GN + M_mix`.
- `HingePoincare.lean`: Poincaré cross-Hessian bound, PSD range containment, block Kron Schur complement, and diagonal blindness & joint Schur complement.
- `OrbitEquivarianceNoGo.lean`: Linear/fixed-kernel no-go, disjoint partition tradeoff, and macro orbit equivariance.
- `DepthNecessity.lean`: Depth `L ≥ 3` shallow leakage vs. deep clamp and head-block gating compression.
- `MultilayerDepthCeiling.lean`: Laplacian distortion accumulation & finite depth ceiling `L_max` (MLP vs. CNN vs. ResNet), bottom-up partial-alignment permeability cascade, and exact trunk-cancelling sensitivity ratio law.
- `FeedbackAlignmentTransition.lean`: Initial random Feedback-Alignment sign preservation & constructive FA-to-BP crossover (`theorem_15_4`), plus BatchNorm common-mode reset & antipodal contrast restoration (`theorem_15_5`).
