# `Paper/Library/RedundantEnergy/`

Reusable readout mean–variance decomposition and finite-horizon temporal SNR filter primitives:

- `RedundantEnergyCore.lean`: `blockNet`, `blockMean`, `redundantEnergy`, `excessTension`, exact Pythagorean mean–variance split, Kronecker zero-energy characterization, aligned-fiber SGD invariance, and excess-tension dilution (backing `Ch08_Uncertainty/RedundantEnergyDilution.lean` and `HingeOptimize/MultilayerDepthCeiling.lean`).
- `MomentumFilterCore.lean`: Finite-horizon geometric sum `geom_sum_mul_one_sub` and two-sided momentum temporal low-pass SNR boost `momentum_finite_horizon_snr_boost` (backing `Ch15_DepthModelsOptimizers/MomentumAdamPermeability.lean`).
