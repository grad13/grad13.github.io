module

public import Paper.Library.RedundantEnergy.MomentumFilterCore
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch15_DepthModelsOptimizers.MomentumAdamPermeability — Momentum SNR & Adam Permeability Gate

Chapter 15 theorem unifying Momentum temporal low-pass SNR boost, Adam's coordinate permeability
gate and positive-scale invariance, and Adam's flattening of coarse-vs-fine amplitude separation.
-/

namespace Paper.Chapters.Ch15_DepthModelsOptimizers.MomentumAdamPermeability

open scoped BigOperators
open Paper.Library.RedundantEnergy.MomentumFilterCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 15.16 (Momentum Temporal SNR Boost & Adam Coordinate Permeability Gate)**:
Unifies Momentum and Adam directly inside the mean–variance permeability framework
(zero `sorry`, zero Taylor remainders, zero P10):
1. **Momentum Temporal Low-Pass SNR Boost**:
   For `μ ∈ [0, 1)` and horizon `T ≥ 1`, let `S₁ := ∑_{k < T} μ^k` (coherent signal gain) and
   `S₂ := ∑_{k < T} μ^(2k)` (uncorrelated variance gain). Then
   - `S₁² / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ^T) / (1 + μ^T))`,
   - `1 ≤ S₁² / S₂` and `S₁² / S₂ ≤ (1 + μ) / (1 - μ)`.
2. **Adam Coordinate Permeability Gate & Gradient-Side Dinh Quotient**:
   For any coordinate with EMA mean `m_hat` and EMA variance `var_g ≥ 0`, setting
   `v_hat := m_hat² + var_g > 0` and `ε ≥ 0`:
   - `(m_hat / √v_hat)² = m_hat² / (m_hat² + var_g)` (and `= (1 + var_g / m_hat²)⁻¹` when
     `m_hat ≠ 0`, i.e. the exact coordinate permeability `p_j`),
   - `0 ≤ (m_hat / (√v_hat + ε))² ≤ 1`,
   - Positive gradient rescaling `λ > 0` (`m_hat ↦ λ m_hat`, `var_g ↦ λ² var_g`) leaves
     `m_hat / √v_hat` strictly invariant.
3. **Adam's Stage-Ordering Side Effect (Flattening Coarse-vs-Fine Amplitude Separation)**:
   For consistent signals `0 < A_f < A_c` (`var = 0`, `η > 0`), unmodified SGD preserves the
   strict separation ratio `(η * A_f) / (η * A_c) = A_f / A_c < 1`, whereas Adam (`ε = 0`)
   flattens the step-size ratio to `(η * (A_f / √(A_f²))) / (η * (A_c / √(A_c²))) = 1`. -/
theorem theorem_15_16_momentum_snr_and_adam_permeability_gate
    {μ : ℝ} (hμ_nn : 0 ≤ μ) (hμ_lt : μ < 1) {T : ℕ} (hT : 1 ≤ T)
    {m_hat var_g ε lam η A_f A_c : ℝ}
    (hvar_nn : 0 ≤ var_g) (hv_pos : 0 < m_hat ^ 2 + var_g) (hε_nn : 0 ≤ ε)
    (hlam_pos : 0 < lam) (hη_pos : 0 < η) (hAf_pos : 0 < A_f) (hAf_lt : A_f < A_c) :
    let S₁ : ℝ := ∑ k ∈ Finset.range T, μ ^ k
    let S₂ : ℝ := ∑ k ∈ Finset.range T, (μ ^ 2) ^ k
    let v_hat : ℝ := m_hat ^ 2 + var_g
    -- (1) Momentum finite-horizon SNR boost
    (S₁ ^ 2 / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) ∧
      1 ≤ S₁ ^ 2 / S₂ ∧ S₁ ^ 2 / S₂ ≤ (1 + μ) / (1 - μ)) ∧
    -- (2) Adam permeability gate & scale invariance
    ((m_hat / Real.sqrt v_hat) ^ 2 = m_hat ^ 2 / (m_hat ^ 2 + var_g) ∧
      (m_hat ≠ 0 → (m_hat / Real.sqrt v_hat) ^ 2 = (1 + var_g / m_hat ^ 2)⁻¹) ∧
      0 ≤ (m_hat / (Real.sqrt v_hat + ε)) ^ 2 ∧
      (m_hat / (Real.sqrt v_hat + ε)) ^ 2 ≤ 1 ∧
      (lam * m_hat) / Real.sqrt ((lam * m_hat) ^ 2 + lam ^ 2 * var_g) =
        m_hat / Real.sqrt v_hat) ∧
    -- (3) Unmodified SGD vs Adam coarse-to-fine step ratio
    ((η * A_f) / (η * A_c) = A_f / A_c ∧ (η * A_f) / (η * A_c) < 1 ∧
      (η * (A_f / Real.sqrt (A_f ^ 2))) / (η * (A_c / Real.sqrt (A_c ^ 2))) = 1) := by
  intro S₁ S₂ v_hat
  -- (1) Momentum SNR boost
  have hmom := momentum_finite_horizon_snr_boost hμ_nn hμ_lt hT
  -- (2) Adam permeability gate & scale invariance
  have hsqv : Real.sqrt v_hat ^ 2 = v_hat := Real.sq_sqrt hv_pos.le
  have hsqv_pos : 0 < Real.sqrt v_hat := Real.sqrt_pos.mpr hv_pos
  have hadam_sq : (m_hat / Real.sqrt v_hat) ^ 2 = m_hat ^ 2 / (m_hat ^ 2 + var_g) := by
    rw [div_pow, hsqv]
  have hadam_perm : m_hat ≠ 0 → (m_hat / Real.sqrt v_hat) ^ 2 = (1 + var_g / m_hat ^ 2)⁻¹ := by
    intro hm
    have hm2 : m_hat ^ 2 ≠ 0 := pow_ne_zero 2 hm
    rw [hadam_sq]
    have hden : m_hat ^ 2 + var_g ≠ 0 := hv_pos.ne'
    field_simp [hm2, hden]
  have hadam_le1 : (m_hat / (Real.sqrt v_hat + ε)) ^ 2 ≤ 1 := by
    have hden_pos : 0 < Real.sqrt v_hat + ε := by linarith
    rw [div_pow, div_le_one (sq_pos_of_pos hden_pos)]
    have h1 : m_hat ^ 2 ≤ v_hat := by dsimp [v_hat]; linarith
    have h2 : v_hat ≤ (Real.sqrt v_hat + ε) ^ 2 := by nlinarith [hsqv]
    linarith
  have hadam_inv :
      (lam * m_hat) / Real.sqrt ((lam * m_hat) ^ 2 + lam ^ 2 * var_g) =
        m_hat / Real.sqrt v_hat := by
    have hfac : (lam * m_hat) ^ 2 + lam ^ 2 * var_g = lam ^ 2 * v_hat := by dsimp [v_hat]; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam_pos.le,
      mul_div_mul_left _ _ hlam_pos.ne']
  -- (3) Unmodified SGD vs Adam coarse-to-fine step ratio
  have hAc_pos : 0 < A_c := lt_trans hAf_pos hAf_lt
  have hsgd_eq : (η * A_f) / (η * A_c) = A_f / A_c := mul_div_mul_left _ _ hη_pos.ne'
  have hsgd_lt : (η * A_f) / (η * A_c) < 1 := by
    rw [hsgd_eq, div_lt_one hAc_pos]; exact hAf_lt
  have hadam_flat :
      (η * (A_f / Real.sqrt (A_f ^ 2))) / (η * (A_c / Real.sqrt (A_c ^ 2))) = 1 := by
    rw [Real.sqrt_sq hAf_pos.le, Real.sqrt_sq hAc_pos.le,
      div_self hAf_pos.ne', div_self hAc_pos.ne', mul_one, div_self hη_pos.ne']
  exact ⟨hmom,
    ⟨hadam_sq, hadam_perm, sq_nonneg _, hadam_le1, hadam_inv⟩,
    ⟨hsgd_eq, hsgd_lt, hadam_flat⟩⟩

end
end
end Paper.Chapters.Ch15_DepthModelsOptimizers.MomentumAdamPermeability
