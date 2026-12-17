# `Paper/Library/AntiLazy/` — `(M2)` Nonlinearity Defect, Box-Free AM–GM Boost & Ratchet Metric Core

Reusable library modules backing Chapter 14 Part 1 (Sec 14.1–14.3). Numbered monograph theorems
are assembled in `Paper/Chapters/Ch14_RatchetMetricFlow/Part1_FlowAndRelativity/`.

| File | Responsibility |
|---|---|
| `WaveletNonlinearityDefect.lean` | Finite-width `L⁶` moment bound and `(M2)` discrete Euler conservation defect Cauchy–Schwarz lemmas. |
| `AntiLazyBoost.lean` | Depth-3 AM–GM specialization, `C = 3` orthonormal contrast basis, softmax-nullspace common-mode invariance, Phase-0 unit readout alignment, and GD displacement telescoping. |
| `GaussNewtonResidualContraction.lean` | Spectral-theorem-free Hilbert-space self-adjoint Gauss–Newton contraction (`gauss_newton_self_adjoint_contraction`). |
| `UniversalTwoJetSecant.lean` | Pure-`(M2)` 1-jet chord secant, centered even 2-jet, divided 2-jet, primal–dual area pairing, Binet–Cauchy / Area Cauchy–Schwarz, and 1-step sibling pushforward split. |
| `RatchetMetric.lean` | `Sym2Metric` core invariants (`det`, `trace`, `schurFine`, `quad`, `IsPD`), Gram realization `ofVectors`, Lagrange wedge-area identity, and congruence / shear entry laws. |
| `RatchetMetricContraction.lean` | Relative Loewner ordering `RelLowerBound`, congruence + additive leak stability, `ratchet_metric_induction`, and relative private-to-clean contraction laws. |
