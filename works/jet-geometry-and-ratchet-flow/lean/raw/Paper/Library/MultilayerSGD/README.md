# `Paper/MultilayerSGD/` — Arbitrary-Depth Vanilla Mini-Batch CE-SGD Ratio Law

Connects `Theorem 15.3` directly to an actual `L`-hidden-layer vanilla MLP (`(M2)`
`OrderKJetMotherWavelet`, arbitrary widths, arbitrary biases, arbitrary finite `η > 0`, arbitrary
mini-batch sequences):
- `VanillaModel.lean`: Pure definitions (0 lemmas) for arbitrary-depth `MLPArch`
  (`act : OrderKJetMotherWavelet`), `forwardActs`, `ceLogitResidual`, `backpropSens` (via
  `symSecant`), `firstLayerSGDStep`, and `firstLayerStepAction`.
- `MultilayerRatioLaw.lean`: Exact 1-step (`theorem_15_6_vanilla_multilayer_one_step_ratio`) and
  `T`-step trajectory (`theorem_15_7_vanilla_multilayer_trajectory_ratio`) trunk-cancelling ratio
  laws, eliminating `η`, `m_b`, and the grown trunk norm `‖δ̄_0‖` identically with zero `L`-th power
  blowup and zero `hw_step` assumption.
- `RatioDischarge.lean`: Complete discharge of all three trajectory premises (`hdisp`, `halign`,
  `hdraw`) on an arbitrary-depth vanilla `(M2)` `OrderKJetMotherWavelet` MLP under binary CE and
  `E`-epoch Random Reshuffling (`theorem_15_8_discharged_multilayer_rr_ratio`), yielding
  `(κ_ep / (K * m_b)) * (r_* / β_c) * (exp Δ / (2 - exp Δ))` at probability 1 with zero `L`-th
  power or weight-norm dependence.
- `MultilayerJetBundle.lean`: Universal Dinh-invariant interface mean–variance law, shear
  dilution, and simultaneous `L`-layer K-tension lower bound
  (`theorem_15_9_dinh_invariant_interface_mean_variance_law`), together with the multilayer
  2-jet/3-jet cascade, data-Laplacian distortion split (CNN vs. MLP), and ResNet identity-jet
  `ε`-perturbation law (`theorem_15_10_multilayer_jet_cascade_and_architectures`).
- `MarginLockStep.lean`: Euler kernel–area–gain identity `K_k = (F² + A_{k+1}²) / G_k`,
  multilayer chain identity, path-independent margin-forced gain floor
  `G_k ≥ G_k(θ₀) + m_*(F) - ℓ⁺ - ℓ_k⁻`, and `T`-independent loss-budget lock-step leak bound
  (`theorem_15_11_margin_forced_gain_floor_and_lockstep`), plus the activation-independent
  two-class Gram permeability ceiling `p_V ≤ 1 - cos² α` (`tan² θ ≥ cot² α` functional contrast
  tension floor) and even-jet rectification (`ReLU`) vs. odd-jet saturation (`tanh`) dichotomy
  (`theorem_15_14_two_class_gram_ceiling_and_parity_jet_dichotomy`), and the exact 3-term
  regression split `tan² θ = cot² α + E_λ + E_⊥`, shared-gate `cot²(α/2)` tightening, exact
  in-plane dilution `E_⊥⁺ = E_⊥ F² / (F⁺)²`, and depth-`V` floor scaling
  (`theorem_15_15_two_class_gram_three_term_split_and_dilution`).
- `BatchNormGaugePinning.lean`: Two-stage Dynamic/Static BatchNorm on the jet bundle: dynamic
  scale/shift invariance and Pythagorean auto-annealing `η / ‖w⁺‖² ≤ η / ‖w‖²`, DC annihilation
  and unit variance pinning, orthogonal static–dynamic energy split `β² + γ² Var/(Var+ε)`, and
  dynamic backward double-orthogonal projection `P_{ {1, ẑ}⊥ }` contraction
  (`theorem_15_12_batchnorm_dynamic_static_gauge_pinning`), plus exact `O(1/b)` 1-sample
  cross-sample perturbation, train/eval distribution-shift gap, `O(1/T)` trajectory
  auto-annealing, and minimum batch-size preservation of coherent-vs-private ordering
  (`theorem_15_13_batchnorm_cross_sample_train_eval_and_annealing`).
