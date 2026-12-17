module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Paper.Library.RedundantEnergy.MomentumFilterCore — Finite-Horizon Geometric SNR Filter

Reusable geometric-sum and finite-horizon momentum SNR filter identities supporting the
mean–variance optimizer permeability analysis in Chapter 15.
-/

namespace Paper.Library.RedundantEnergy.MomentumFilterCore

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Exact finite-horizon geometric sum `(∑_{k < T} r^k) * (1 - r) = 1 - r^T`. -/
lemma geom_sum_mul_one_sub (r : ℝ) (T : ℕ) :
    (∑ k ∈ Finset.range T, r ^ k) * (1 - r) = 1 - r ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- Finite-horizon momentum temporal low-pass SNR boost `S₁² / S₂` and two-sided bracket
`1 ≤ S₁² / S₂ ≤ (1 + μ) / (1 - μ)` for `μ ∈ [0, 1)` and `T ≥ 1`. -/
lemma momentum_finite_horizon_snr_boost {μ : ℝ} (hμ_nn : 0 ≤ μ) (hμ_lt : μ < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let S₁ : ℝ := ∑ k ∈ Finset.range T, μ ^ k
    let S₂ : ℝ := ∑ k ∈ Finset.range T, (μ ^ 2) ^ k
    S₁ ^ 2 / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) ∧
      1 ≤ S₁ ^ 2 / S₂ ∧ S₁ ^ 2 / S₂ ≤ (1 + μ) / (1 - μ) := by
  intro S₁ S₂
  have h1mμ : 0 < 1 - μ := by linarith
  have h1pμ : 0 < 1 + μ := by linarith
  have h1mμ2 : 0 < 1 - μ ^ 2 := by nlinarith
  have hμT_lt : μ ^ T < 1 := pow_lt_one₀ hμ_nn hμ_lt (by omega)
  have hμT_nn : 0 ≤ μ ^ T := pow_nonneg hμ_nn T
  have h1mμT : 0 < 1 - μ ^ T := by linarith
  have h1pμT : 0 < 1 + μ ^ T := by linarith
  have hS1 : S₁ = (1 - μ ^ T) / (1 - μ) := by
    rw [eq_div_iff h1mμ.ne']
    exact geom_sum_mul_one_sub μ T
  have hS2 : S₂ = (1 - (μ ^ 2) ^ T) / (1 - μ ^ 2) := by
    rw [eq_div_iff h1mμ2.ne']
    exact geom_sum_mul_one_sub (μ ^ 2) T
  have hsnr_eq : S₁ ^ 2 / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) := by
    rw [hS1, hS2]
    have hpow2 : (μ ^ 2) ^ T = (μ ^ T) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow2]
    have h1mμ2_eq : 1 - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
    have h1mμT2_eq : 1 - (μ ^ T) ^ 2 = (1 - μ ^ T) * (1 + μ ^ T) := by ring
    rw [h1mμ2_eq, h1mμT2_eq]
    field_simp [h1mμ.ne', h1pμ.ne', h1mμT.ne', h1pμT.ne']
  have hsnr_ge1 : 1 ≤ S₁ ^ 2 / S₂ := by
    rw [hsnr_eq]
    have hμT_le : μ ^ T ≤ μ := by
      calc μ ^ T ≤ μ ^ 1 := pow_le_pow_of_le_one hμ_nn hμ_lt.le hT
        _ = μ := pow_one μ
    have hnum : (1 - μ) * (1 + μ ^ T) ≤ (1 + μ) * (1 - μ ^ T) := by nlinarith
    have hden : 0 < (1 - μ) * (1 + μ ^ T) := mul_pos h1mμ h1pμT
    have hrew : ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) =
        ((1 + μ) * (1 - μ ^ T)) / ((1 - μ) * (1 + μ ^ T)) := div_mul_div_comm _ _ _ _
    rw [hrew, one_le_div hden]
    exact hnum
  have hsnr_le : S₁ ^ 2 / S₂ ≤ (1 + μ) / (1 - μ) := by
    rw [hsnr_eq]
    have hfrac : (1 - μ ^ T) / (1 + μ ^ T) ≤ 1 := by
      rw [div_le_one h1pμT]; linarith
    have h1 : ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) ≤ ((1 + μ) / (1 - μ)) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (div_nonneg h1pμ.le h1mμ.le)
    linarith
  exact ⟨hsnr_eq, hsnr_ge1, hsnr_le⟩

end
end
end Paper.Library.RedundantEnergy.MomentumFilterCore
