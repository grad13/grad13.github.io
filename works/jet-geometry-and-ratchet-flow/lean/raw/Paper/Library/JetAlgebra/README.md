# `Paper/Library/JetAlgebra/` — Reusable Jet-Algebra, Transport, and Metric-Curve Primitives

Reusable definitions and helper lemmas backing Part I (Chapters 2, 4, and 5):

- `DiscreteDifferences.lean`: Smoothness-free higher-order discrete differences (`delta3`, `y110`..`y111_2`, `Phi_def`) and `y11_tilde` algebraic identities.
- `Jet2Monoid.lean`: 2-jet composition monoid (`Jet2`, `idJet2`, `compJet2`, `chainJet2`, `linSeg`), Half-Adder step-2 tensor algebra (`HalfAdder`, `mulHA`, `commHA`, `symPart`, `skewPart`, `frobInner`), and Part A/B second-order Hessian forms (`partA`, `partB`, `totalHessian`).
- `Jet3Monoid.lean`: 3-jet composition monoid (`Jet3`, `idJet3`, `compJet3`), depth-`L` composite 3-jet (`chainJet3`), prefix/suffix 1-jet propagators (`jet1Below`, `jet1Above`), and `jet3ChannelCount`.
- `TransportBounds.lean`: Continuous linear transport segments (`cLinSeg`), plain-MLP exponential contraction bounds, and residual `id + A m` perturbation / channel-preservation bounds.
- `MetricCurves.lean`: Linearized pullback metrics (`linearizedFirstJet`, `partAMetricAt`) and differentiable bilinear-form metric evolution helpers (`metric_curve_hasDerivAt`, `weighted_metric_curve_hasDerivAt`, `bilinear_family_metric_hasDerivAt`).
