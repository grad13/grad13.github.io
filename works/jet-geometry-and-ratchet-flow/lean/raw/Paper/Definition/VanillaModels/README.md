# `Paper.Definition.VanillaModels` — Concrete Vanilla / Bare Model & SGD Settings

| Module | Responsibility |
|---|---|
| `VanillaModel.lean` | Arbitrary-depth Vanilla MLP & mini-batch first-layer SGD setting. |
| `TwoLayerM2Model.lean` | Overlapping-init 2-layer `(M2)` MLP (`TwoLayerFullParam`) and bare relay network (`BareMultilayerParam`). |
| `BareRandomModel.lean` | Unnormalized bare `(L = k + 2)`-layer MLP (`BareMultilayerRandomParam`), stack assembly, forward channel logit, and multi-valley CE loss. |
