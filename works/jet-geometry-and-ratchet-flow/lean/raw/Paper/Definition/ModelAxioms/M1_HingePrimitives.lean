module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Paper.Definition.ModelAxioms.M1_HingePrimitives — Core Definitions for Cross-Hessian Hinge Geometry (`12-hinge-optimize`)

Defines:
- `dirichletEnergy`: discrete graph Dirichlet energy `(1/2) ∑_i ∑_j W i j * ‖g i - g j‖^2`
- `geomEnergy`: geometric edge energy `(1/2) ∑_i ∑_j W i j * (d i j)^2` (`E_x`)
- `empMean`, `empVar`: uniform empirical mean & variance on `Fin n`
- `weightedMean`, `weightedVar`: general probability-weighted mean & variance on `Fin m`
- `crossHessianGN`, `crossHessianMix`, `crossHessian`: exact fixed-`y` Cross-Hessian
  `M(θ, x, y) = M_GN + M_mix`.
-/

namespace Paper.Definition.ModelAxioms.M1_HingePrimitives

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Discrete graph Dirichlet energy `(1/2) ∑_i ∑_j W i j * ‖g i - g j‖^2` on `Fin n`. -/
def dirichletEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (W : Fin n → Fin n → ℝ) (g : Fin n → E) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * ‖g i - g j‖ ^ 2

/-- Geometric edge energy `E_x := (1/2) ∑_i ∑_j W i j * (d i j)^2` on `Fin n`. -/
def geomEnergy {n : ℕ} (W : Fin n → Fin n → ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2

/-- Uniform empirical mean `(1/n) ∑_i g i` on `Fin n`. -/
def empMean {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin n → E) : E :=
  ((1 : ℝ) / (n : ℝ)) • ∑ i : Fin n, g i

/-- Uniform empirical variance `(1/n) ∑_i ‖g i - empMean g‖^2` on `Fin n`. -/
def empVar {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin n → E) : ℝ :=
  ((1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, ‖g i - empMean g‖ ^ 2

/-- Probability-weighted mean `∑_k p k • g k` on `Fin m`. -/
def weightedMean {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Fin m → ℝ) (g : Fin m → E) : E :=
  ∑ k : Fin m, p k • g k

/-- Probability-weighted variance `∑_k p k * ‖g k - weightedMean p g‖^2` on `Fin m`. -/
def weightedVar {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin m → ℝ) (g : Fin m → E) : ℝ :=
  ∑ k : Fin m, p k * ‖g k - weightedMean p g‖ ^ 2

/-- Gauss–Newton Cross-Hessian `M_GN(u, v) = D²ℓ(D_θΦ u, D_xΦ v)` (at fixed label `y`). -/
def crossHessianGN {E X F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    (DthetaPhi : E →ₗ[ℝ] F) (DxPhi : X →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (u : E) (v : X) : ℝ :=
  D2l (DthetaPhi u) (DxPhi v)

/-- Mixed 2-jet Cross-Hessian `M_mix(u, v) = Dℓ(D_x D_θΦ(u, v))` (at fixed label `y`). -/
def crossHessianMix {E X F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    (D2mix : E →ₗ[ℝ] X →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ)
    (u : E) (v : X) : ℝ :=
  Dl (D2mix u v)

/-- Full Cross-Hessian `M(u, v) = M_GN(u, v) + M_mix(u, v)` (at fixed label `y`). -/
def crossHessian {E X F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    (DthetaPhi : E →ₗ[ℝ] F) (DxPhi : X →ₗ[ℝ] F)
    (D2mix : E →ₗ[ℝ] X →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Dl : F →ₗ[ℝ] ℝ)
    (u : E) (v : X) : ℝ :=
  crossHessianGN DthetaPhi DxPhi D2l u v + crossHessianMix D2mix Dl u v

end
end
end Paper.Definition.ModelAxioms.M1_HingePrimitives
