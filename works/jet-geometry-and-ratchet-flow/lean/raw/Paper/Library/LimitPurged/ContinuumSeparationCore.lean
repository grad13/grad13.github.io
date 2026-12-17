module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.ContinuumSeparationCore — Kink Collapse & Cubic Remainder Cascade

Reusable lemmas for single-link continuum contamination, ReLU kink zero-radius collapse,
exponential cascade across `d` continuum links, and `M = 0` discrete-core scale invariance.
-/

namespace Paper.Library.LimitPurged.ContinuumSeparationCore

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Part (1): For `relu z = max z 0`, no finite quadratic smoothness bound `M * z ^ 2`
around `0` can hold across `[-δ, δ]` for any candidate slope `a : ℝ` and radius `δ > 0`. -/
lemma relu_kink_zero_radius_collapse (a M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ z : ℝ, |z| ≤ δ ∧ |relu z - a * z| > M * z ^ 2 := by
  let r : ℝ := min δ (1 / (4 * (M + 1)))
  have hM1_pos : (0 : ℝ) < 4 * (M + 1) := by linarith
  have hr_pos : 0 < r := lt_min hδ (div_pos zero_lt_one hM1_pos)
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_le_frac : r ≤ 1 / (4 * (M + 1)) := min_le_right _ _
  have hr_mul : r * (4 * (M + 1)) ≤ 1 := (le_div_iff₀ hM1_pos).mp hr_le_frac
  have hMr : M * r < 1 / 2 := by
    linarith [hr_pos, hr_mul, show 4 * (M * r) + 4 * r = r * (4 * (M + 1)) by ring]
  have hMr2 : M * r ^ 2 < (1 / 2) * r := by
    have hmul : (M * r) * r < (1 / 2) * r := mul_lt_mul_of_pos_right hMr hr_pos
    linarith [show (M * r) * r = M * r ^ 2 by ring]
  by_cases ha : a ≤ 1 / 2
  · refine ⟨r, ?_, ?_⟩
    · rw [abs_of_pos hr_pos]
      exact hr_le_δ
    · unfold relu
      rw [max_eq_left hr_pos.le]
      have hmul : (1 / 2 : ℝ) * r ≤ (1 - a) * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      have hge : (1 / 2) * r ≤ r - a * r := by
        linarith [hmul, show (1 - a) * r = r - a * r by ring]
      have hnn : 0 ≤ r - a * r := by linarith
      rw [abs_of_nonneg hnn]
      linarith
  · have ha' : 1 / 2 < a := lt_of_not_ge ha
    refine ⟨-r, ?_, ?_⟩
    · rw [abs_neg, abs_of_pos hr_pos]
      exact hr_le_δ
    · unfold relu
      rw [max_eq_right (by linarith)]
      have hmul : (1 / 2) * r < a * r := mul_lt_mul_of_pos_right ha' hr_pos
      have hgt : (1 / 2) * r < 0 - a * (-r) := by
        linarith [hmul, show a * r = 0 - a * (-r) by ring]
      have hnn : 0 ≤ 0 - a * (-r) := by linarith
      have hsq : (-r) ^ 2 = r ^ 2 := by ring
      rw [abs_of_nonneg hnn, hsq]
      linarith

/-- Part (2a): A single continuous cubic remainder `M * r ^ 3` against quadratic gain
`α * r ^ 2` strictly caps `r < α / M` and forces cubic step-count blowup. -/
lemma single_link_cubic_blowup (α M Δ r T : ℝ)
    (hα : 0 < α) (hM : 0 < M) (hΔ : 0 < Δ) (hr : 0 < r)
    (hnet : α * r ^ 2 - M * r ^ 3 > 0) (hT : Δ / (α * r ^ 2) ≤ T) :
    r < α / M ∧ Δ * M ^ 2 / α ^ 3 < T := by
  have hfact : α * r ^ 2 - M * r ^ 3 = r ^ 2 * (α - M * r) := by ring
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [hfact] at hnet
  have hsub_pos : 0 < α - M * r := (mul_pos_iff_of_pos_left hr2_pos).mp hnet
  have hr_lt : r < α / M := (lt_div_iff₀ hM).mpr (by linarith)
  have hMr_pos : 0 < M * r := mul_pos hM hr
  have hsq_lt : M ^ 2 * r ^ 2 < α ^ 2 := by
    have hpos : 0 < (α - M * r) * (α + M * r) := mul_pos hsub_pos (by linarith)
    linarith [show (α - M * r) * (α + M * r) = α ^ 2 - M ^ 2 * r ^ 2 by ring]
  have hden1 : 0 < α ^ 3 := pow_pos hα 3
  have hden2 : 0 < α * r ^ 2 := mul_pos hα hr2_pos
  have hprod_lt : Δ * M ^ 2 * (α * r ^ 2) < Δ * α ^ 3 := by
    have hΔα : 0 < Δ * α := mul_pos hΔ hα
    have hdiff : Δ * α ^ 3 - Δ * M ^ 2 * (α * r ^ 2) =
        (Δ * α) * (α ^ 2 - M ^ 2 * r ^ 2) := by ring
    have hpos : 0 < (Δ * α) * (α ^ 2 - M ^ 2 * r ^ 2) := mul_pos hΔα (by linarith)
    linarith
  have hlt_T : Δ * M ^ 2 / α ^ 3 < Δ / (α * r ^ 2) :=
    (div_lt_div_iff₀ hden1 hden2).mpr hprod_lt
  exact ⟨hr_lt, lt_of_lt_of_le hlt_T hT⟩

/-- Part (2b): Across `d` sequential links inheriting `rd ≤ (α / M) ^ d * r0`, any
downstream step bound `Td ≥ Δ / (α * rd ^ 2)` incurs exponential blowup. -/
lemma d_link_exponential_cascade (α M Δ r0 rd Td : ℝ) (d : ℕ)
    (hα : 0 < α) (hM : 0 < M) (hΔ : 0 < Δ) (hr0 : 0 < r0) (hrd : 0 < rd)
    (hred : rd ≤ (α / M) ^ d * r0) (hTd : Δ / (α * rd ^ 2) ≤ Td) :
    Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) ≤ Td := by
  have hαM_pos : 0 < α / M := div_pos hα hM
  have hpow_αM_pos : 0 < (α / M) ^ (2 * d) := pow_pos hαM_pos (2 * d)
  have hsq_bound : rd ^ 2 ≤ (α / M) ^ (2 * d) * r0 ^ 2 := by
    have h0 : 0 ≤ ((α / M) ^ d * r0 - rd) * ((α / M) ^ d * r0 + rd) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 : rd ^ 2 ≤ ((α / M) ^ d * r0) ^ 2 := by
      linarith [show ((α / M) ^ d * r0 - rd) * ((α / M) ^ d * r0 + rd) =
        ((α / M) ^ d * r0) ^ 2 - rd ^ 2 by ring]
    have h2 : ((α / M) ^ d * r0) ^ 2 = (α / M) ^ (2 * d) * r0 ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]
    linarith
  have hden_le : α * rd ^ 2 ≤ α * ((α / M) ^ (2 * d) * r0 ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_bound hα.le
  have hdiv_le : Δ / (α * ((α / M) ^ (2 * d) * r0 ^ 2)) ≤ Δ / (α * rd ^ 2) :=
    div_le_div_of_nonneg_left hΔ.le (mul_pos hα (sq_pos_of_pos hrd)) hden_le
  have hinv : (M / α) ^ (2 * d) * (α / M) ^ (2 * d) = 1 := by
    rw [← mul_pow]
    have h1 : (M / α) * (α / M) = 1 := by field_simp
    rw [h1, one_pow]
  have hr02_pos : 0 < r0 ^ 2 := sq_pos_of_pos hr0
  have heq : Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) =
      Δ / (α * ((α / M) ^ (2 * d) * r0 ^ 2)) := by
    have hdenA : α * r0 ^ 2 ≠ 0 := (mul_pos hα hr02_pos).ne'
    have hdenB : α * ((α / M) ^ (2 * d) * r0 ^ 2) ≠ 0 :=
      (mul_pos hα (mul_pos hpow_αM_pos hr02_pos)).ne'
    rw [eq_div_iff hdenB]
    calc
      Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) * (α * ((α / M) ^ (2 * d) * r0 ^ 2))
        = (Δ / (α * r0 ^ 2) * (α * r0 ^ 2)) *
            ((M / α) ^ (2 * d) * (α / M) ^ (2 * d)) := by ring
      _ = Δ * 1 := by rw [div_mul_cancel₀ _ hdenA, hinv]
      _ = Δ := mul_one Δ
  rw [heq]
  exact le_trans hdiv_le hTd

/-- Part (3): Closed discrete algebraic core (`M = 0`) preserves `O(1)` scale invariance. -/
lemma closed_discrete_core_scale_invariance (α Δ r0 : ℝ)
    (hα : 0 < α) (hΔ : 0 < Δ) (hr0 : 0 < r0) :
    (∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
      (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T) := by
  refine ⟨fun r hr => ?_, Δ / (α * r0 ^ 2), rfl, div_pos hΔ (mul_pos hα (sq_pos_of_pos hr0))⟩
  rw [zero_mul, sub_zero]
  exact mul_pos hα (sq_pos_of_pos hr)

end
end
end Paper.Library.LimitPurged.ContinuumSeparationCore
