# `Paper/Library/HingeOptimize/` — Reusable Cross-Hessian Hinge, Equivariance & Multilayer Primitives

Reusable library lemmas supporting Monograph Chapters 12 and 13 (built on `Paper.Definition.HingeShared`):

- `HingePoincare.lean`: `ℓ₁`-tent bounds, 3-layer Dinh AM–GM bound, joint Schur quadratic minimum, graph Dirichlet-to-geometric energy bounds, PSD Cauchy–Schwarz annihilation, and block Schur completion-of-squares.
- `OrbitEquivarianceNoGo.lean`: Orthogonal-leaf weighted variance identities, chain-rule Fréchet-derivative equivariance, and quotient-tube geometric energy compression.
- `DepthNecessity.lean`: Exact `HasDerivAt` verification for `L = 2` exponential and `L ≥ 3` blowup ODEs, uniform `O(u_init)` deep clamp bound, and per-sample contractive head-block energy bound.
- `MultilayerDepthCeiling.lean`: Laplacian distortion accumulation & finite depth ceiling `L_max` (MLP vs. CNN vs. ResNet), bottom-up partial-alignment permeability cascade, and exact trunk-cancelling sensitivity ratio law (`theorem_15_1`–`theorem_15_3`, supporting Ch13).
- `FeedbackAlignmentTransition.lean`: Initial random Feedback-Alignment sign preservation & constructive FA-to-BP crossover (`theorem_15_4`), plus BatchNorm common-mode reset & antipodal contrast restoration (`theorem_15_5`, supporting Ch13).
