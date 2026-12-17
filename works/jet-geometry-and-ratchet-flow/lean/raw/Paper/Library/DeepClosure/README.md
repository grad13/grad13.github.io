# `Paper/Library/DeepClosure/` — Finite-Width Bulk Ratchet, Conditioning & Deep-Closure Toolkit

Reusable library modules backing Chapter 14 Part 1 (Sec 14.5). Numbered monograph theorems are
assembled in `Paper/Chapters/Ch14_RatchetMetricFlow/Part1_FlowAndRelativity/BulkOutlierDeepClosure.lean`.

| File | Responsibility |
|---|---|
| `BulkUnsaturationAMGM.lean` | Box-free `L²` Markov outlier cardinality ceiling, `trace_gram_mul_gram_nonneg`, and `2 × 2` Gram–Schmidt outlier stability. |
| `DepthOneClosureToolkit.lean` | Active-neuron cubic AM–GM constant, probability-simplex variance bounds (`prob_var_le_half_sum_sq`, `prob_var_le_two_one_sub_pmax`), softmax quadratic remainder, and discrete Bernoulli cubic comparison. |
| `FiniteGaussianConditioning.lean` | Two-sided orthogonal projection algebra (`colOrthProj`, `colOrthProjPerp`, `twoSidedCondMat`) and Gram–Schmidt Onsager cancellation. |
| `RMSNormBulkTransfer.lean` | Pre-Layer RMSNorm step secant, single-sample Euler orthogonality, and planted-row no-go (`rmsnorm_planted_row_nogo`). |
| `SecantBregmanRidge.lean` | Ridge master bound & unit ceiling, `(M2)` secant-Bregman sandwich, self-referential adjoint PSD, and Prop P4 Bregman dissipation ceiling. |
