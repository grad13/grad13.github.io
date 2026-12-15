module

public import Paper.Shared
public import Paper.Ch0JetAlgebra
public import Paper.Ch0JetDynamics
public import Paper.Ch2MetricJetCoupling
public import Paper.Ch2ThirdJetCascade
public import Paper.Ch1DualPlancherel
public import Paper.Ch2JetWavelets
public import Paper.Ch3Uncertainty
public import Paper.Ch3RedundantEnergy
public import Paper.Ch4SpectralFilter
public import Paper.Ch5PeriodicElements
public import Paper.Ch6FlatMinima
public import Paper.Ch7HighDimPackets
public import Paper.Ch8FaberSchauderScaling
public import Paper.Ch10DataDAGBundling
public import Paper.Ch11DiscreteUpgrades
public import Paper.Ch12DiscreteSeparation
public import Paper.Ch13EmergentLimitPurged
public import Paper.Ch14StructuralResolutions
public import Paper.JetFiltration.SingularFiltration
public import Paper.JetFiltration.PitchforkNormalForm
public import Paper.JetFiltration.InfoGeo
public import Paper.HingeOptimize.HingeShared
public import Paper.HingeOptimize.HingePoincare
public import Paper.HingeOptimize.OrbitEquivarianceNoGo
public import Paper.HingeOptimize.DepthNecessity
public import Paper.HingeOptimize.MultilayerDepthCeiling
public import Paper.HingeOptimize.FeedbackAlignmentTransition
public import Paper.MultilayerSGD.VanillaModel
public import Paper.MultilayerSGD.MultilayerRatioLaw
public import Paper.MultilayerSGD.RatioDischarge
public import Paper.MultilayerSGD.MultilayerJetBundle
public import Paper.MultilayerSGD.MarginLockStep
public import Paper.MultilayerSGD.BatchNormGaugePinning
public import Paper.AntiLazy.TanhNonlinearityFloor
public import Paper.AntiLazy.TanhTwoJetOriginBonus
public import Paper.AntiLazy.AntiLazyBoost
public import Paper.AntiLazy.RatchetMetric
public import Paper.AntiLazy.UniversalTwoJetSecant
public import Paper.AntiLazy.NonGronwallLOO
public import Paper.RatchetFlow.GeneralDimCocycle
public import Paper.RatchetFlow.MatrixAMGMFloor
public import Paper.RatchetFlow.LorentzBoostBalance
public import Paper.RatchetFlow.CocycleRankHandoff
public import Paper.RatchetFlow.TanhKurtosisPinching
public import Paper.JetRelativity.DiscreteADMFoliation
public import Paper.JetRelativity.DiscreteRaychaudhuri
public import Paper.JetRelativity.TrappedSurfaceHorizon
public import Paper.JetRelativity.MemorizationEventHorizon
public import Paper.JetRelativity.DiscreteRicciWeyl
public import Paper.JetRelativity.CoherentPrivateMetricSplit

/-!
# Paper — Jet Geometry and Ratchet Flow (Standalone Lean 4 Package, 51 Modules)

Self-contained Lean 4 (`v4.35.0`) formalization depending solely on Mathlib `v4.35.0`
(`0` `sorry`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only):
- `Paper.Shared`: activation derivatives (`relu`, `Real.tanh`), CE Fisher attenuation,
  plain SGD steps & commutators, Cancellation-Copy tension (`ccTension`), and orthogonal
  subspace band projections (`bandProj`, Parseval & orthogonality).
- `Paper.Ch1DualPlancherel`: Pillar 1 — Exact Dual Kronecker–Laplacian Plancherel Identity,
  symmetry selection rules, and two-sided Littlewood–Paley tight-frame equivalences.
- `Paper.Ch2JetWavelets`: Pillar 2 — First-Order Symmetric Vanishing Theorem, quartic
  `O(‖Π_s θ‖⁴)` squared truncation accuracy (+ non-symmetric converse), `Real.tanh`
  second-jet differential mother wavelets, and `relu` ramp & hat wavelets.
- `Paper.Ch3Uncertainty`: Pillar 3 — Universal Lipschitz and smooth Heisenberg excess-tension
  uncertainty principles, neural Bernstein–Dirichlet gate, and 2-unit dipole tightness witness.
- `Paper.Ch4SpectralFilter`: Pillar 4 — Four-Quadrant Dual-Frequency `(s, r)` Filter Law
  and 2D Spectrogram Propagation Dichotomy (diagonal staircase vs. memorization corner).
- `Paper.Ch10DataDAGBundling`: Chapter 10 — Tree-like Data DAGs, Continuous Laplacian
  Representation, Near-Leaf Label Bundling Quotient Dirichlet Form, SSL vs. Supervised
  Transfer Error, Augmentation Commutation, and Concrete 4-Leaf Binary Tree Witness.
- `Paper.Ch11DiscreteUpgrades`: Chapter 5 — Finite-Step Discrete Metric Evolution & 1-Step EoS,
  Finite-Step Discrete Bregman Part A/B Information Geometry, and Discrete Graph-DAG Uncertainty.
- `Paper.Ch12DiscreteSeparation`: Chapter 5 — The Three Laws of Contagion of Infinity,
  Signed-Polarity Cycle Holonomy, 1-Bit Dyadic Synthesis, and Discrete–Continuous Separation.
- `Paper.Ch13EmergentLimitPurged`: Chapter 5 — Emergent Finite-Only Phenomena of Limit-Purged
  Calculus: Discrete Lévy Area / Epoch Permutation Holonomy and Finite-Step ReLU Kink-Crossing
  Secant Gate & Hat Switching Carry.
- `Paper.AntiLazy.*` (6 modules), `Paper.RatchetFlow.*` (5 modules), & `Paper.JetRelativity.*`
  (6 modules): Chapter 14 — Box-free `tanh` cubic-rational & origin-bonus 2-jet floors, AM–GM
  self-boosting, `2×2` and arbitrary-rank `r = C - 1` Ratchet Metric Flow cocycle, Grassmannian
  alignment `ρ_align`, PSD Matrix AM–GM floor, signature-`(r,r)` boost balance, two-stage
  rank-birth handoff, `tanh` `L^{2p}`/IPR pinching, horizon-free Gauss–Newton Leave-One-Out
  stability, discrete ADM 3+1 Borel foliation, discrete Raychaudhuri kinematics & Riccati/dyadic
  arrival times, bilateral anti-trapped cones & denominator-`C` memorization horizons, and
  orthogonal coherent–private Ricci–Weyl curvature decomposition.
-/
