module

public import Paper.Library.RedundantEnergy.RedundantEnergyCore
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch08_Uncertainty.RedundantEnergyDilution — Mean–Variance Readout Decomposition & Dilution

Chapter 8 theorem establishing the exact orthogonal mean–variance decomposition of readout energy
for a `k`-copy expansion block, Kronecker minimizer characterization, one-step aligned-fiber SGD
invariance, and exact excess-tension dilution.
-/

namespace Paper.Chapters.Ch08_Uncertainty.RedundantEnergyDilution

open scoped BigOperators
open Paper.Library.RedundantEnergy.RedundantEnergyCore

@[expose] public section
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 3.5 (Mean–Variance Redundant-Energy Decomposition, Fiber Invariance & Dilution)**:
For any `k`-copy block `V : Fin k → E` (`1 ≤ k`), any step size `η : ℝ`, and any shared
readout gradient `g_v : E` on an aligned fiber (`V⁺ j := V j - η • g_v`):
1. `∑ j, ‖V j‖² = ‖blockNet V‖² / k + redundantEnergy V` and `0 ≤ redundantEnergy V`.
2. `redundantEnergy V = 0 ↔ ∀ j, V j = blockMean V`.
3. `blockNet V⁺ = blockNet V - (k * η) • g_v` and `redundantEnergy V⁺ = redundantEnergy V`.
4. Whenever `blockNet V ≠ 0` and `blockNet V⁺ ≠ 0`,
   `excessTension V⁺ = excessTension V * (‖blockNet V‖² / ‖blockNet V⁺‖²)`. -/
theorem theorem_3_5_redundant_energy_mean_variance_and_dilution
    {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E) :
    let V' : Fin k → E := fun j => V j - η • g_v
    (∑ j : Fin k, ‖V j‖ ^ 2 = ‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V ∧
      0 ≤ redundantEnergy V) ∧
    (redundantEnergy V = 0 ↔ ∀ j : Fin k, V j = blockMean V) ∧
    (blockNet V' = blockNet V - ((k : ℝ) * η) • g_v ∧
      redundantEnergy V' = redundantEnergy V) ∧
    (blockNet V ≠ 0 → blockNet V' ≠ 0 →
      excessTension V' = excessTension V * (‖blockNet V‖ ^ 2 / ‖blockNet V'‖ ^ 2)) :=
  ⟨⟨redundantEnergy_pythagorean_split hk V, redundantEnergy_nonneg V⟩,
   redundantEnergy_eq_zero_iff V,
   ⟨blockNet_fiber_step V η g_v, redundantEnergy_fiber_invariant hk V η g_v⟩,
   excessTension_fiber_dilution hk V η g_v⟩

end
end
end Paper.Chapters.Ch08_Uncertainty.RedundantEnergyDilution
