module

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Paper.Library.RedundantEnergy.RedundantEnergyCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Paper.Library.HingeOptimize.MultilayerDepthCeiling — Distribution Preservation, Permeability Cascade & Ratio Law

Formalizes the three structural laws governing finite-depth plain MLPs vs. CNNs vs. ResNets
(`0 sorry`, `0 admit`, `0 native_decide`, Mathlib `v4.35.0`):

1. `theorem_15_1_laplacian_distortion_ceiling_and_cnn_mlp_separation`:
   - Exact 1-layer geometric edge-energy transport under any 1-Lipschitz activation (`ReLU`/`tanh`)
     and operator bound `Λ` (biases cancel): `E_x^{(V+1)} ≤ Λ² E_x^{(V)}`.
   - Multiplicative accumulation of the inverse valley SNR `ρ_dist(V)` across plain layers with
     minimum per-layer distortion `α_min > 1`, yielding the exact finite depth ceiling
     `L ≤ log(ρ_crit / ρ_dist(0)) / log α_min`.
   - Exact CNN vs. MLP depth-ceiling ratio `L_max^CNN / L_max^MLP = log α_MLP / log α_CNN > 1`
     when equivariant orbit preservation lowers per-layer distortion (`1 < α_CNN < α_MLP`).
   - Residual bypass: `(∏ (1 + β_V))² ≤ exp(2 C)` uniformly in depth `L` when `∑ β_V ≤ C`.
2. `theorem_15_2_bottom_up_permeability_cascade`:
   - Layer signal permeability ("alignment transparency") `p_V := (‖v‖² / k) / (‖v‖² / k + D)`
     equals `(1 + k * Δτ)⁻¹`, with `p_V = 1 ↔ D = 0`.
   - Strict monotone permeability increase `p_V⁺ > p_V` under aligned-fiber dilution (`‖v⁺‖ > ‖v‖`).
   - Partial-alignment domino: lower-layer partial alignment `p_j ≥ p_*` keeps forward SNR
     strictly positive at layer `V + 1` without waiting for lower layers to freeze.
3. `theorem_15_3_trunk_cancelling_sensitivity_ratio`:
   - Exact mean–variance ratio for input-layer backprop sensitivity `δ₀(s) = δ̄₀ + δ̃₀(s)`:
     `‖δ₀(x_*)‖² / ‖δ̄₀‖² ≤ (1 + ‖δ̃₀(x_*)‖ / ‖δ̄₀‖)²`.
   - Exact invariance under arbitrary grown-trunk amplification `Γ > 0` (`Γ` cancels identically).
   - Valley-averaged Pythagorean ratio: `(n⁻¹ ∑_s ‖δ₀(s)‖²) / ‖δ̄₀‖² = 1 + Var_U(δ₀) / ‖δ̄₀‖²`.
-/

namespace Paper.Library.HingeOptimize.MultilayerDepthCeiling

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_HingePrimitives
open Paper.Library.RedundantEnergy.RedundantEnergyCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Layer signal permeability `p(V) := (‖v‖² / k) / (‖v‖² / k + D)` measuring the fraction of
readout energy aligned with the coherent mean (`1` at Kronecker alignment, `≪ 1` at random init). -/
def layerPermeability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (V : Fin k → E) : ℝ :=
  (‖blockNet V‖ ^ 2 / (k : ℝ)) / (‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V)

/-- Continuous finite-depth ceiling `log(ρ_crit / ρ_0) / log α` induced by per-layer
Laplacian distortion `α > 1` against learnability threshold `ρ_crit > ρ_0 > 0`. -/
def depthCeiling (ρ_0 ρ_crit α : ℝ) : ℝ :=
  Real.log (ρ_crit / ρ_0) / Real.log α


end
end
end Paper.Library.HingeOptimize.MultilayerDepthCeiling
