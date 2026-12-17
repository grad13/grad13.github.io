module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.JetAlgebra.MetricCurves — Linearized Pullback Metrics & Bilinear Curve Derivatives

Reusable definitions and derivative helpers shared across Chapters 4 and 5:
- `linearizedFirstJet` and `partAMetricAt` for Metric Birth expansions;
- `metric_curve_hasDerivAt`, `weighted_metric_curve_hasDerivAt`, and
  `bilinear_family_metric_hasDerivAt` for differentiable bilinear metric evolution.
-/

namespace Paper.Library.JetAlgebra.MetricCurves

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Linearized first jet along a path `θ(t) = θ₀ + t • u` with first-order differential
`DPhi0 : U →ₗ[ℝ] F`, second-order jet `D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F`, and remainder
`R : ℝ → U → F`: `DPhi_t(t)(v) = DPhi0 v + t • D2Phi0 u v + R t v`. -/
def linearizedFirstJet {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (R : ℝ → U → F)
    (u : U) (t : ℝ) (v : U) : F :=
  DPhi0 v + t • D2Phi0 u v + R t v

/-- Time-dependent Part A pullback metric induced by `linearizedFirstJet` and a bilinear loss
Hessian `D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ`: `g_A(t)(v, v) = D²ℓ(DΦ_t(v), DΦ_t(v))`. -/
def partAMetricAt {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (R : ℝ → U → F) (u : U) (t : ℝ) (v : U) : ℝ :=
  D2l (linearizedFirstJet DPhi0 D2Phi0 R u t v) (linearizedFirstJet DPhi0 D2Phi0 R u t v)

/-- Exact derivative of a quadratic metric curve `s ↦ B (φ s) (φ s)` for a constant symmetric
continuous bilinear form `B` along a curve `φ` with `HasDerivAt φ q 0`. -/
lemma metric_curve_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B (φ s) (φ s)) (2 * B q (φ 0)) 0 := by
  have hB_left : HasDerivAt (fun s : ℝ => B (φ s)) (B q) 0 :=
    (B.hasFDerivAt : HasFDerivAt B B (φ 0)).comp_hasDerivAt 0 hφ
  refine (hB_left.clm_apply hφ).congr_deriv ?_
  rw [hB_symm (φ 0) q]
  ring

/-- Exact derivative of `s ↦ c s * B (φ s) (φ s)` combining a loss-side cubic curvature term
`c'` and the second-jet coupling term `2 * c 0 * B q (φ 0)`. -/
lemma weighted_metric_curve_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun s : ℝ => c s * B (φ s) (φ s))
      (c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) 0 := by
  have hB := metric_curve_hasDerivAt B hB_symm φ q hφ
  refine (hc.mul hB).congr_deriv ?_
  ring

/-- Exact derivative of a differentiable bilinear family `s ↦ B s (φ s) (φ s)` with symmetric `B 0`. -/
lemma bilinear_family_metric_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (B' : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : HasDerivAt B B' 0) (hB0_symm : ∀ x y : F, B 0 x y = B 0 y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B s (φ s) (φ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0 := by
  have h1 := hB.clm_apply hφ
  have h2 := h1.clm_apply hφ
  refine h2.congr_deriv ?_
  simp only [add_apply, hB0_symm (φ 0) q]
  ring

end
end
end Paper.Library.JetAlgebra.MetricCurves
