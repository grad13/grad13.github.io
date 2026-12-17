# `Paper` — Standalone 3-Layer Lean 4 Formalization

Standalone pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms `propext`, `Classical.choice`, and `Quot.sound` only; `214` modules, `2,568` audited `Paper.*` kernel declarations) Lean 4 formalization for *Jet Geometry and Ratchet Flow: Where Neural Networks Live and How They Act* (Takuo Hamaguchi, 2026), organized into a strict one-way 3-layer DAG (`Paper.Definition` → `Paper.Library` → `Paper.Chapters`):

## Quick Verification

```bash
lake exe cache get
LEAN_NUM_THREADS=1 lake --fail-fast build Paper
```

## Layer 1 — `Paper/Definition/` (9 modules)
Pure monograph axioms (Chapter 1) and concrete vanilla model settings (`0` monograph theorem closures):
- `ModelAxioms/`: `M1_RedundantJetFiber.lean`, `M1_HingePrimitives.lean`, `M2_OrderKJetMotherWavelet.lean`
- `TrainingAxioms/`: `T1_DataLaplacian.lean`, `T2_BregmanMarginLoss.lean`, `T2_CrossEntropyLosses.lean`
- `VanillaModels/`: `VanillaModel.lean`, `TwoLayerM2Model.lean`, `BareRandomModel.lean`

## Layer 2 — `Paper/Library/` (137 modules)
Shared mathematical utilities (`Common/LinearAlgebra.lean`) and reusable domain libraries across 19 domain directories (`AntiLazy`, `AutonomousM2SGD`, `BareRandomInit`, `DeepClosure`, `HarmonicFrames`, `HingeOptimize`, `JetAlgebra`, `JetFiltration`, `JetRelativity`, `JetWaveletClosure`, `LimitPurged`, `MultilayerSGD`, `RatchetFlow`, `RedundantEnergy`, `SelfAlignmentClosure`, `SpectralFilter`, `StructuralGenerality`, `TrajectoryDischarge`, `UnifiedClosure`).

## Layer 3 — `Paper/Chapters/` (68 modules across 15 chapters)
Chapter-by-chapter monograph proof directories in exact `paper/main.tex` order (`Ch01`, `Ch16`, and `Ch18` have no Lean theorems): 100% of numbered monograph theorems, propositions, corollaries, converses, and concrete non-vacuity witnesses live here (`Ch02_JetAlgebra/` through `Ch17_LimitPurgedCalculus/`).
