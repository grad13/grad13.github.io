module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# `Paper.Library.Common.LinearAlgebra` — Unified Matrix & Vector Norm Primitives

Single canonical definitions of matrix squared Frobenius norm (`frobSq`) and finite-dimensional
Euclidean vector norms (`vecNormSq`, `vecNorm`) shared across `Paper.Library.*` and
`Paper.Chapters.*`, eliminating duplicate cross-domain norm definitions.
-/

@[expose] public section
namespace Paper.Library.Common.LinearAlgebra

open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-- Squared Frobenius norm `∑_i ∑_j M_{ij}²` on real `m × n` matrices. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

/-- Squared Euclidean norm `∑_i v_i²` on `Fin p → ℝ`. -/
def vecNormSq {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, (v i) ^ 2

/-- Euclidean norm `√(∑_i v_i²)` on `Fin p → ℝ`. -/
def vecNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

end
end Paper.Library.Common.LinearAlgebra
