# `Paper/Library/JetFiltration/` — Singular Filtration, Pitchfork Step, and Info-Geo Primitives

Reusable definitions and step lemmas backing Chapters 3, 4, and 5:

- `SingularFiltration.lean`: Porteous kernels (`porteousKernel`, `strongPorteousKernel`), inclusion lemmas, and coercive/kernel disjointness (`disjoint_of_coercive_ker`).
- `PitchforkNormalForm.lean`: Quadratic-jet pitchfork GD step (`pitchforkStep`) and single-step invariance / local contraction helpers (`pitchforkStep_invariant`, `pitchforkStep_local_contraction`).
- `InfoGeo.lean`: Exponential-family pullback forms (`expFamilyKLLoss`, `fisherPullback`, `mResidualSecondForm`, `expFamilyHessian`), first-kind dual connections (`eConnectionFirstKind`, `mConnectionFirstKind`), and discrete Bregman primitives (`bregmanDiv`, `expLoss`, `bregman_expLoss_decomp`).
