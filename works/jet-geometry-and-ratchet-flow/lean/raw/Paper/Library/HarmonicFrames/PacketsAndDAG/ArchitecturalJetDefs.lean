module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicFrames.PacketsAndDAG.ArchitecturalJetDefs

Architectural jet and normalization primitives: RMSNorm tangential projection, softmax attention 1st/2nd-jet covariances, BatchNorm data-axis tangential projection, SwiGLU 2nd-jet blocks, and RP-Muon spectral filter.
-/

namespace Paper.Library.HarmonicFrames.PacketsAndDAG.ArchitecturalJetDefs

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Orthogonal tangential projection `P_{h^\perp}(v) = v - (⟨h, v⟩ / ‖h‖²) • h` appearing in the
exact Jacobian of RMSNorm / LayerNorm. -/
def rmsTangentialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h v : E) : E :=
  v - (inner ℝ h v / ‖h‖ ^ 2) • h

/-- Softmax 1st-jet covariance `Cov_p(δs, v) = ∑_t p_t (δs_t - E_p[δs]) • v_t`. -/
def attnFirstJetCov {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    (p δs : Fin T → ℝ) (v : Fin T → E) : E :=
  let μ := ∑ t : Fin T, p t * δs t
  ∑ t : Fin T, (p t * (δs t - μ)) • v t

/-- Softmax 2nd-jet mother wavelet `Cov_p((δs - E_p[δs])², v) = ∑_t p_t ((δs_t - μ)² - Var_p) • v_t`. -/
def attnSecondJetCov {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    (p δs : Fin T → ℝ) (v : Fin T → E) : E :=
  let μ := ∑ t : Fin T, p t * δs t
  let var := ∑ t : Fin T, p t * (δs t - μ) ^ 2
  ∑ t : Fin T, (p t * ((δs t - μ) ^ 2 - var)) • v t

/-- BatchNorm data-axis tangential projection on a mini-batch of size `m`:
`P_BN(v)_i = v_i - ((∑_j v_j) / m) - ((∑_j zhat_j v_j) / m) * zhat_i`,
which is the exact data-axis (`r`-axis) dual of `rmsTangentialProj` (`s`-axis). -/
def bnDataTangentialProj {m : ℕ} (zhat v : Fin m → ℝ) : Fin m → ℝ :=
  let mR : ℝ := (m : ℝ)
  let mean_v : ℝ := (∑ j : Fin m, v j) / mR
  let dot_zv : ℝ := (∑ j : Fin m, zhat j * v j) / mR
  fun i => v i - mean_v - dot_zv * zhat i

/-- Coarse parent gated unit `v_bar * σ(⟨w₁, x⟩) * ⟨w₂, x⟩`. -/
def gluCoarseUnit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (σ : ℝ → ℝ) (v_bar : ℝ) (w₁ w₂ x : X) : ℝ :=
  v_bar * σ (inner ℝ w₁ x) * inner ℝ w₂ x

/-- Split `k`-unit gated FFN block (`SwiGLU / GeGLU`) with frozen symmetric readout `v_bar / k`
and zero-sum gate/value splits `δw₁, δw₂`. -/
def gluSplitBlock {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_bar : ℝ) (w₁ w₂ : X)
    (δw₁ δw₂ : Fin k → X) (x : X) : ℝ :=
  ∑ j : Fin k, (v_bar / (k : ℝ)) *
    σ (inner ℝ (w₁ + δw₁ j) x) * inner ℝ (w₂ + δw₂ j) x

/-- Exact single-layer 2nd-jet mother wavelet of a gated FFN block:
pure bilinear gate-value cross-term `(v_bar / k) * σ'(z₁) * ∑ h₁ h₂` plus gate curvature
`(v_bar / (2 k)) * z₂ * σ''(z₁) * ∑ h₁²`. -/
def gluSecondJet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ' σ'' : ℝ → ℝ) (v_bar : ℝ) (w₁ w₂ : X)
    (δw₁ δw₂ : Fin k → X) (x : X) : ℝ :=
  (v_bar / (k : ℝ)) * σ' (inner ℝ w₁ x) *
      (∑ j : Fin k, inner ℝ (δw₁ j) x * inner ℝ (δw₂ j) x) +
    (v_bar / (2 * (k : ℝ))) * inner ℝ w₂ x * σ'' (inner ℝ w₁ x) *
      (∑ j : Fin k, (inner ℝ (δw₁ j) x) ^ 2)

/-- Thresholded polar filter for Empty Cell E2 (`RP-Muon`): `ϕ_ε(σ) = σ / √(σ² + ε²)`. -/
def rpMuonFilter (ε σ : ℝ) : ℝ :=
  σ / Real.sqrt (σ ^ 2 + ε ^ 2)

end
end
end Paper.Library.HarmonicFrames.PacketsAndDAG.ArchitecturalJetDefs
