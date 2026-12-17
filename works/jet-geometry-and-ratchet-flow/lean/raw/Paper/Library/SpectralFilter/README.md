# `Paper/Library/SpectralFilter/` — Dual-Frequency Band Filter, Spectrogram Grid & Flat-Minima Primitives

Reusable library definitions and helper lemmas extracted from `Ch4SpectralFilter` and `Ch6FlatMinima`:

- `BandFilterPrimitives.lean`: Cross-entropy residual/Fisher margin damping, orthogonal projection contraction, Kronecker band-projector linearity/idempotence, symmetry vanishing, and Parseval high-frequency tail leakage bounds.
- `FinitePoolStopband.lean`: First-principles uniform finite-pool mini-batch pairwise expectation orthogonality, band-stopband variance suppression, discrete holonomy tube commutator gate, and quadratic/homogeneous-ReLU ASGD primitives.
- `SpectrogramGrid.lean`: Cumulative discrete-time stage-hitting staircase `stageHittingTime`, 2D `(s, r)` spectrogram quadrant energy partitions (`offDiagEnergySum`, `quadILowSum`, `quadIIIHighDataSum`, `quadIVHighParamSum`), and coarse-stage completion counter.
- `FlatMinimaPrimitives.lean`: Gauss–Newton (`partAForm`) and Carry (`partBForm`) Hessian bilinear forms, Dinh gauge trace `dinhTrace`, mini-batch Carry cycle-averaging, PSD local-minimum kernel inclusion (`theorem_5_1b`), pullback scaling (`theorem_5_2b`), and general `K`-batch AM-GM suppression (`theorem_5_3c`).
