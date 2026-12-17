module

public import Paper.Library.LimitPurged.ContinuumSeparationCore
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch17_LimitPurgedCalculus.DiscreteContinuousSeparation — Continuum Contamination & Separation

Chapter 17 theorem establishing single-link continuum contamination, ReLU kink zero-radius
collapse, `d`-link exponential blowup, `M = 0` discrete-core scale invariance, and a concrete
`O(1)` separation witness.
-/

namespace Paper.Chapters.Ch17_LimitPurgedCalculus.DiscreteContinuousSeparation

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.LimitPurged.ContinuumSeparationCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.2 (Single-Link Continuum Contamination and Discrete–Continuous Separation)**. -/
theorem theorem_3_6_discrete_continuous_separation :
    (∀ (a M δ : ℝ), 0 ≤ M → 0 < δ →
      ∃ z : ℝ, |z| ≤ δ ∧ |relu z - a * z| > M * z ^ 2) ∧
    ((∀ (α M Δ r T : ℝ), 0 < α → 0 < M → 0 < Δ → 0 < r →
      α * r ^ 2 - M * r ^ 3 > 0 → Δ / (α * r ^ 2) ≤ T →
      r < α / M ∧ Δ * M ^ 2 / α ^ 3 < T) ∧
     (∀ (α M Δ r0 rd Td : ℝ) (d : ℕ), 0 < α → 0 < M → 0 < Δ → 0 < r0 → 0 < rd →
      rd ≤ (α / M) ^ d * r0 → Δ / (α * rd ^ 2) ≤ Td →
      Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) ≤ Td)) ∧
    (∀ (α Δ r0 : ℝ), 0 < α → 0 < Δ → 0 < r0 →
      (∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
      (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T)) :=
  ⟨relu_kink_zero_radius_collapse,
    ⟨single_link_cubic_blowup, d_link_exponential_cascade⟩,
    closed_discrete_core_scale_invariance⟩

/-- Concrete `O(1)` separation witness at `α = 1`, `M = 100`, `Δ = 1`, `r0 = 1`, `d = 3`. -/
theorem concrete_separation_contamination_witness :
    (∀ r T : ℝ, 0 < r → 1 * r ^ 2 - 100 * r ^ 3 > 0 → 1 / (1 * r ^ 2) ≤ T →
      r < 1 / 100 ∧ 10000 < T) ∧
    (∀ r3 T3 : ℝ, 0 < r3 → r3 ≤ (1 / 100 : ℝ) ^ 3 * 1 → 1 / (1 * r3 ^ 2) ≤ T3 →
      (10 : ℝ) ^ 12 ≤ T3) ∧
    ((1 : ℝ) / (1 * (1 : ℝ) ^ 2) = 1 ∧
      ∀ r : ℝ, 0 < r → 0 < (1 : ℝ) * r ^ 2 - 0 * r ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r T hr hnet hT
    have ⟨hr_lt, hT_lt⟩ := single_link_cubic_blowup 1 100 1 r T
      (by norm_num) (by norm_num) (by norm_num) hr hnet hT
    have hval : (1 : ℝ) * 100 ^ 2 / 1 ^ 3 = 10000 := by norm_num
    rw [hval] at hT_lt
    exact ⟨hr_lt, hT_lt⟩
  · intro r3 T3 hr3 hred hT3
    have hT3_le := d_link_exponential_cascade 1 100 1 1 r3 T3 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr3 hred hT3
    have hval : (1 : ℝ) / (1 * (1 : ℝ) ^ 2) * (100 / 1) ^ (2 * 3) = (10 : ℝ) ^ 12 := by norm_num
    rw [hval] at hT3_le
    exact hT3_le
  · refine ⟨by norm_num, ?_⟩
    exact (closed_discrete_core_scale_invariance 1 1 1
      (by norm_num) (by norm_num) (by norm_num)).1

end
end
end Paper.Chapters.Ch17_LimitPurgedCalculus.DiscreteContinuousSeparation
