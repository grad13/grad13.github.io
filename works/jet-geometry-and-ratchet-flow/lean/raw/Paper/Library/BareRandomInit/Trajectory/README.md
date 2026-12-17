# `Paper.BareRandomInit.Trajectory` — Low-Rank Bare Multilayer Random-Init Trajectory Invariants

Pure-Mathlib (`v4.35.0`), limit-purged (`0` `sorry`, `0` `admit`, `0` calculus / limits / `MeasureTheory`, `0` concrete activation tokens, `0` Gronwall / Leave-One-Out) internal trajectory modules supporting `Paper.BareRandomInit.BareMultilayerTrajectoryClosure`:

| Module | Responsibility |
|---|---|
| `BareRandomModel.lean` | Bare `(L = k + 2)`-hidden-layer parameter structure (`BareMultilayerRandomParam`), pure data-blind i.i.d. Rademacher initialization (`barePureRandomInit`), random-signed antipodal cohort feedback frame (`bareAntipodalFAFrame`), simultaneous all-layer FA CE-SGD step & `Nat`-recursive trajectory (`bareRandomFACESGDStep`, `bareRandomFACESGDTraj`), and `(T, η, N, ε_goal)`-free critical width / hidden scale budgets (`bareCriticalWidth`, `bareLayerRMSBound`, `bareHiddenScaleCap`). |
| `BareLowRankRMS.lean` | Parametric low-rank valley-shear state (`bareBuildParam`), orthogonal coordinate projections (`bareAlphaCoord`, `bareGammaCoord`, `bareVCoord`), and layerwise `(T, m, N)`-free RMS hidden-deviation propagation (`bareBuildParam_rms_bound`). |
| `BarePeelingTriggers.lean` | Layer-1 and upper-square-layer `(3 / 4) Δ_*` peeling contrast triggers (`bareBuildParam_peel_layer0`, `bareBuildParam_peel_upper`) and active-bulk unsaturation (`bareBuildParam_active_bulk_unsaturation`). |
| `BareStepCoordinates.lean` | Non-circular `Nat`-inductive coordinate decomposition (`bareTraj_coords_ind`) proving `traj t = bareBuildParam ...` with uniform `(T, η)`-free coordinate caps (`bareReadoutCap`) and exact 1-step coordinate recurrences. |
| `BarePeelingState.lean` | Uniform positive Cross-Entropy residual floor (`bareResidualFloor`) and non-circular `Nat`-inductive trajectory representation, uniform caps, and exact 1-step recurrences (`bareTraj_state_and_step`). |
| `BarePeelingFreeze.lean` | Stage-1 bottom-up peeling & post-peeling hidden freeze (`bareTraj_peel_and_freeze`) and Stage-2 frozen-hidden readout arrival across all valleys (`bareTraj_peel_freeze_and_arrive`). |
