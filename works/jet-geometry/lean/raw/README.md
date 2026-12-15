# `publish/11-jet/lean/` — Standalone Lean 4 Formalization

Mathlib `v4.35.0` formalization of all theorems, propositions, and corollaries in
*Jet Geometry: Where Manifold Theory Goes Blind and Neural Networks Live* (`publish/11-jet`).

- Entrypoint: `Paper.lean` (public 1:1 aliases matching Appendix A, Table 3)
- Modules: `Paper/` (`Shared`, `SingularFiltration`, `ThirdJetCascade`, `MetricBirth`, `PitchforkNormalForm`, `InfoGeo`, `FlatMinima`)
- Verification: `./hammer/code/hammer check --strict publish/11-jet` (0 `sorry`, 0 warnings, standard three axioms)
