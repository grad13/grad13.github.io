# `Paper/Library/RatchetFlow/` — General-Dimensional Ratchet Flow, Matrix AM–GM Floor & Lorentzian Balance

Reusable library modules backing Chapter 14 Part 1 (Sec 14.4). Numbered monograph theorems are
assembled in `Paper/Chapters/Ch14_RatchetMetricFlow/Part1_FlowAndRelativity/GrassmannianMatrixAMGM.lean`.

## Top-level modules

| File | Responsibility |
|---|---|
| `CocycleRankHandoff.lean` | 1-step CE-SGD contrast-Gram cocycle assembly and 2-jet residual assembly. |
| `GeneralDimCocycle.lean` | General-rank `r` Gram/pairing/areaDet/Grassmannian alignment, Area Cauchy–Schwarz, degree stratification scaling; re-exports `Spectral/RelLowerSpectrum.lean`. |
| `LorentzBoostBalance.lean` | Inter-layer matrix balance conservation and Dinh-invariant trace alignment defect. |
| `MatrixAMGMFloor.lean` | Gram-matrix Area Cauchy–Schwarz, arbitrary-depth/rank matrix AM–GM floor, and `L = 3, r = 2` specialization; re-exports `Spectral/MatrixTraceDetAMGM.lean`. |
| `WaveletKurtosisPinching.lean` | Radially-damped `L^{2p}`-kurtosis pinching and discrete IPR contraction. |

## Subdirectories

- `Spectral/` — Spectral determinant transfer (`RelLowerSpectrum.lean`), rank-birth cone handoff & Cholesky pullback (`RankBirthCholesky.lean`), and PSD trace-determinant AM–GM core (`MatrixTraceDetAMGM.lean`).
