module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Paper.Shared — Shared ReLU and Matrix Frobenius-Norm Primitives

Minimal shared primitives used across the `Paper.*` formalization modules:
- `relu`: standard rectified linear unit `max x 0`.
- `frobNormSq`: squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` for real matrices.
-/

namespace Paper.Shared

open Matrix
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Rectified linear unit `relu x = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, A i j ^ 2`. -/
def frobNormSq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, A i j ^ 2

end
end
end Paper.Shared
