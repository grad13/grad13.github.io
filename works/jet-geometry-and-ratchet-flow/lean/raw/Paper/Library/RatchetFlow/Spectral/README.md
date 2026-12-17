# `Paper/Library/RatchetFlow/Spectral/` — Spectral Determinant Transfer, Cholesky Pullback & PSD Trace-Det Core

| File | Responsibility |
|---|---|
| `RelLowerSpectrum.lean` | General-`C` softmax nullspace & Phase-0 alignment, arbitrary-rank `RelLower` induction, and spectral determinant / log-volume transfer. |
| `RankBirthCholesky.lean` | Two-stage rank-birth -> open SPD cone handoff, Cholesky pullback equivalence, and general `C > 3` sequential Schur shear-invariance. |
| `MatrixTraceDetAMGM.lean` | `2 × 2` and general `r × r` PSD trace-determinant AM–GM inequalities, spectral Cholesky factor, and `det(A + B) ≥ det(A)`. |
