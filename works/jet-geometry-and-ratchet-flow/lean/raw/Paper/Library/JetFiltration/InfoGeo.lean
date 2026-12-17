module

public import Paper.Library.JetAlgebra.MetricCurves
import Mathlib.Tactic

/-!
# Paper.Library.JetFiltration.InfoGeo — Exponential-Family Pullback, Dual Connections & Bregman Primitives

Reusable definitions for Chapter 5 (Information Geometry Duality):
- `expFamilyKLLoss`, `fisherPullback`, `mResidualSecondForm`, `expFamilyHessian`;
- `eConnectionFirstKind`, `mConnectionFirstKind`;
- `bregmanDiv`, `expLoss`, and the finite-step Bregman decomposition lemma `bregman_expLoss_decomp`.

The numbered monograph theorems are proved in `Paper.Chapters.Ch05_InfoGeoDuality.*`.
-/

namespace Paper.Library.JetFiltration.InfoGeo

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Exponential-family cross-entropy / KL loss (up to target-only entropy constant):
`ℓ(η) = ψ(η) - ⟨η, μ*⟩` on a real inner-product natural-parameter space `F`. -/
def expFamilyKLLoss {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : F → ℝ) (μ_star : F) (η : F) : ℝ :=
  ψ η - inner ℝ η μ_star

/-- Pullback Fisher metric `G_F(u, v) = I_η(DΦ u, DΦ v)` for an exponential-family Fisher
bilinear form `I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def fisherPullback {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u v : U) : ℝ :=
  I_eta (DPhi u) (DPhi v)

/-- Part B `m`-residual pairing `r(D²Φ(u, v))` where `r = ⟨μ(η) - μ*, ·⟩ : F →ₗ[ℝ] ℝ`. -/
def mResidualSecondForm {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F) (m_res : F →ₗ[ℝ] ℝ) (u v : U) : ℝ :=
  m_res (D2Phi u v)

/-- Full exponential-family pullback Hessian `H_L(u, v) = G_F(u, v) + r(D²Φ(u, v))`. -/
def expFamilyHessian {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (m_res : F →ₗ[ℝ] ℝ) (u v : U) : ℝ :=
  fisherPullback DPhi I_eta u v + mResidualSecondForm D2Phi m_res u v

/-- Covariant (first-kind) `e`-connection Christoffel form
`Γ^(e)_{wuv} := I_η(D²Φ(w, u), DΦ v)`. -/
def eConnectionFirstKind {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (w u v : U) : ℝ :=
  I_eta (D2Phi w u) (DPhi v)

/-- Covariant (first-kind) `m`-connection Christoffel form
`Γ^(m)_{wvu} := I_η(DΦ u, D²Φ(w, v)) + T_AC(DΦ w, DΦ u, DΦ v)`. -/
def mConnectionFirstKind {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T_AC : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (w v u : U) : ℝ :=
  I_eta (DPhi u) (D2Phi w v) + T_AC (DPhi w) (DPhi u) (DPhi v)

/-- Bregman divergence of `ψ : Z → ℝ` relative to dual mean parameter `p0` at `φ0`:
`bregmanDiv ψ p0 φ0 φ1 = ψ φ1 - ψ φ0 - inner ℝ p0 (φ1 - φ0)`. -/
def bregmanDiv {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) (p0 φ0 φ1 : Z) : ℝ :=
  ψ φ1 - ψ φ0 - inner ℝ p0 (φ1 - φ0)

/-- Exponential-family / cross-entropy loss `expLoss ψ y φ = ψ φ - inner ℝ y φ`. -/
def expLoss {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) (y φ : Z) : ℝ :=
  ψ φ - inner ℝ y φ

/-- Exact finite-step Bregman Part A / dual-residual identity (zero derivatives). -/
lemma bregman_expLoss_decomp {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) (p0 y φ0 φ : Z) :
    expLoss ψ y φ - expLoss ψ y φ0 =
      bregmanDiv ψ p0 φ0 φ + inner ℝ (p0 - y) (φ - φ0) := by
  unfold expLoss bregmanDiv
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  ring

end
end
end Paper.Library.JetFiltration.InfoGeo
