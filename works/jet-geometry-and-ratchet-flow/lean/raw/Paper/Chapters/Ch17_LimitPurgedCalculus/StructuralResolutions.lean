module

public import Paper.Library.LimitPurged.PolarityContagion
public import Paper.Library.LimitPurged.DiscreteLevyArea
public import Paper.Library.LimitPurged.FiniteDifferenceCore
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch17_LimitPurgedCalculus.StructuralResolutions — Cut-and-Slack & Symmetry-Fiber Pruning

Chapter 17 structural resolution propositions:
1. `proposition_3_1_cut_and_slack_closure`: Inter-block isolation across a dimensionless cut
   and intra-block log-slack budget preserving 1-bit dyadic realizability.
2. `proposition_5_1_symmetry_fiber_pruning`: All-order annihilation of iterated finite differences
   containing a symmetry-fiber vector and quotient reduction.
3. `proposition_5_2_end_to_end_two_layer_relu_witness`: End-to-end finite-step `O(1)` witness
   on a 2-layer `k`-copy ReLU network.
-/

namespace Paper.Chapters.Ch17_LimitPurgedCalculus.StructuralResolutions

open Paper.Library.LimitPurged.PolarityContagion
open Paper.Library.LimitPurged.DiscreteLevyArea
open Paper.Library.LimitPurged.FiniteDifferenceCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Proposition 3.1 (Cut-and-Slack Finite Constant Closure)**:
(1) Across a dimensionless cut (`a = 0`), arbitrary external scales `u_ext` coexist with any
finite core bound `B ≥ 0` without back-propagation.
(2) Inside a coupled block with cycle log-slack `log_beta ≤ -μ` (`μ > 0`), inflating an edge
constant by `log_c < μ` preserves strict cycle feasibility (`log_beta + log_c < 0`); if
moreover `log_c < μ - Real.log 2`, any positive lower bound `lo > 0` with upper bound
`hi = lo * Real.exp (-(log_beta + log_c))` satisfies `2 * lo < hi` and admits an exact `1`-bit
dyadic witness `2 ^ p ∈ (lo, hi)`. -/
theorem proposition_3_1_cut_and_slack_closure :
    (∀ (b B : ℝ), 0 ≤ B → ∀ (K : ℝ), ∃ u_ext : ℝ, K ≤ |u_ext| ∧ |0 * u_ext + b * 0| ≤ B) ∧
    (∀ (μ log_beta log_c : ℝ),
      0 < μ → log_beta ≤ -μ → log_c < μ → log_beta + log_c < 0) ∧
    (∀ (μ log_beta log_c lo : ℝ),
      0 < μ → log_beta ≤ -μ → log_c < μ - Real.log 2 → 0 < lo →
      let hi := lo * Real.exp (-(log_beta + log_c))
      2 * lo < hi ∧ ∃ p : ℤ, lo < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < hi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b B hB K
    exact ⟨max K 0, le_trans (le_max_left K 0) (le_abs_self _), by simpa using hB⟩
  · intro μ log_beta log_c _hμ hβ hc
    linarith
  · intro μ log_beta log_c lo _hμ hβ hc hlo
    have hgap : Real.log 2 < -(log_beta + log_c) := by linarith
    have hexp : (2 : ℝ) < Real.exp (-(log_beta + log_c)) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp (-(log_beta + log_c)) := Real.exp_lt_exp.mpr hgap
    have h2lo : 2 * lo < lo * Real.exp (-(log_beta + log_c)) := by
      nlinarith
    exact ⟨h2lo, one_bit_window_contains_zpow_two hlo h2lo⟩

/-- **Proposition 5.1 (Symmetry-Fiber Pruning for `n ≥ 3`)**:
If `d_par` lies in an exact finite symmetry fiber of `f` (`∀ y, f (y + d_par) = f y`), then:
(1) Every iterated finite difference `iterDiff vs (g ∘ f)` containing `d_par` vanishes identically
    at all orders `n ≥ 1`.
(2) The composite jump `(g ∘ f) (x + d_par + d_perp) - (g ∘ f) x` depends solely on the
    transverse quotient displacement `d_perp`. -/
theorem proposition_5_1_symmetry_fiber_pruning
    {V U W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → U) (g : U → W) (d_par : V)
    (hfiber : ∀ y : V, f (y + d_par) = f y) :
    (∀ (vs : List V), d_par ∈ vs → ∀ x : V, iterDiff vs (fun z => g (f z)) x = 0) ∧
    (∀ (x d_perp : V),
      g (f (x + d_par + d_perp)) - g (f x) = g (f (x + d_perp)) - g (f x)) := by
  have hdiff0 : ∀ y : V, fwdDiff d_par (fun z => g (f z)) y = 0 := by
    intro y
    simp [fwdDiff, hfiber y]
  refine ⟨?_, ?_⟩
  · intro vs hmem
    induction vs with
    | nil => cases hmem
    | cons v vs ih =>
      intro x
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · simp only [iterDiff]
        rw [← iterDiff_fwdDiff_comm]
        have hfun : fwdDiff d_par (fun z => g (f z)) = fun _ => (0 : W) := funext hdiff0
        rw [hfun]
        exact iterDiff_zero_fun vs x
      · simp only [iterDiff, fwdDiff, ih htail, sub_self]
  · intro x d_perp
    rw [add_right_comm x d_par d_perp, hfiber (x + d_perp)]

/-- **Proposition 5.2 (End-to-End Finite-Step `O(1)` Witness on a 2-Layer `k`-Copy ReLU Network)**:
Combines Proposition 5.1, Theorem 4.1(1), Theorem 4.4, and Theorem 2.2(3) (`M = 0`) on
`F(v, z) = ∑ j, v j * relu z`:
(1) Every zero-sum output-weight shift `∑ j, dv_par j = 0` is an exact global additive symmetry
    fiber `∀ v z, F (v + dv_par) z = F v z`, even across the ReLU kink `z = 0`.
(2) For any arbitrary displacement `dv : Fin k → ℝ` (decomposed into fiber + transverse sum
    `∑ j, dv j`) and any `z₀ ≠ z₁`, the exact secant slope
    `s = (relu z₁ - relu z₀) / (z₁ - z₀)` satisfies `0 ≤ s ≤ 1` globally on `ℝ` and
    `F (v + dv) z₁ - F v z₀ = (∑ j, v j) * s * (z₁ - z₀) + (∑ j, dv j) * relu z₁`,
    yielding `|F (v + dv) z₁ - F v z₀| ≤ |∑ j, v j| * |z₁ - z₀| + |∑ j, dv j| * |relu z₁|`
    with zero Taylor remainder (`M = 0`) and no kink radius cap `r < α / M`.
(3) Concrete `O(1)` dyadic non-vacuity instance (`k = 2`, `v = (1/2, 1/2)`, `dv = (1, -1)`,
    `z₀ = -1/2`, `z₁ = 1/2`, `δ = 1 = 2^0`): kink-crossing secant `S_relu(-1/2, 1/2) = 1/2`,
    hat Carry `δ²_1 relu(-1/2) = 1/2`, and quadratic target loss `ℓ(y) = (y - 1)^2 / 2`
    strictly drops from `1/2` to `1/8` in `T = 1` step. -/
theorem proposition_5_2_end_to_end_two_layer_relu_witness :
    (∀ (k : ℕ) (v dv_par : Fin k → ℝ) (z : ℝ),
      (∑ j : Fin k, dv_par j) = 0 →
      twoLayerCopyRelu (v + dv_par) z = twoLayerCopyRelu v z) ∧
    (∀ (k : ℕ) (v dv : Fin k → ℝ) (z₀ z₁ : ℝ),
      z₀ ≠ z₁ →
      let s := (Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)
      (0 ≤ s ∧ s ≤ 1) ∧
      twoLayerCopyRelu (v + dv) z₁ - twoLayerCopyRelu v z₀ =
        (∑ j : Fin k, v j) * s * (z₁ - z₀) + (∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ ∧
      |twoLayerCopyRelu (v + dv) z₁ - twoLayerCopyRelu v z₀| ≤
        |∑ j : Fin k, v j| * |z₁ - z₀| + |∑ j : Fin k, dv j| * |Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁|) ∧
    (let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let dv : Fin 2 → ℝ := ![1, -1]
     let z₀ : ℝ := -1 / 2
     let z₁ : ℝ := 1 / 2
     (∑ j : Fin 2, dv j) = 0 ∧
     (Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀) = 1 / 2 ∧
     reluSecondDiff z₀ 1 = 1 / 2 ∧
     ((twoLayerCopyRelu v z₀ - 1) ^ 2 / 2 = 1 / 2) ∧
     ((twoLayerCopyRelu (v + dv) z₁ - 1) ^ 2 / 2 = 1 / 8)) := by
  have hfiber : ∀ (k : ℕ) (v dv_par : Fin k → ℝ) (z : ℝ),
      (∑ j : Fin k, dv_par j) = 0 →
      twoLayerCopyRelu (v + dv_par) z = twoLayerCopyRelu v z := by
    intro k v dv_par z hsum
    unfold twoLayerCopyRelu
    have hsplit : (∑ j : Fin k, (v + dv_par) j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z) =
        (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z) + (∑ j : Fin k, dv_par j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.add_apply, add_mul]
    have hdv : (∑ j : Fin k, dv_par j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z) = 0 := by
      rw [← Finset.sum_mul, hsum, zero_mul]
    rw [hsplit, hdv, add_zero]
  refine ⟨hfiber, ?_, ?_⟩
  · intro k v dv z₀ z₁ hne
    have hlip : ∀ a b : ℝ, 0 ≤ (Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu b - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu a) / (b - a) ∧
        (Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu b - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu a) / (b - a) ≤ 1 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · unfold Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hpos : 0 < b - a := sub_pos.mpr hlt
          rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
          constructor
          · simp only [zero_mul, sub_nonneg]
            exact max_le_max (le_of_lt hlt) (le_refl 0)
          · rw [one_mul, sub_le_iff_le_add]
            rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
            · simp [max_eq_left ha, max_eq_left hb]
            · linarith
            · simp [max_eq_right (le_of_lt ha), max_eq_left hb]; linarith
            · simp [max_eq_right (le_of_lt ha), max_eq_right (le_of_lt hb)]; linarith
        · have hneg : b - a < 0 := sub_neg.mpr hgt
          rw [le_div_iff_of_neg hneg, div_le_iff_of_neg hneg]
          constructor
          · simp only [zero_mul, sub_nonpos]
            exact max_le_max (le_of_lt hgt) (le_refl 0)
          · rw [one_mul, sub_le_iff_le_add]
            rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
            · simp [max_eq_left ha, max_eq_left hb]
            · simp [max_eq_left ha, max_eq_right (le_of_lt hb)]; linarith
            · linarith
            · simp [max_eq_right (le_of_lt ha), max_eq_right (le_of_lt hb)]; linarith
    have hs := hlip z₀ z₁
    have hdiff_ne : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hexact : twoLayerCopyRelu (v + dv) z₁ - twoLayerCopyRelu v z₀ =
        (∑ j : Fin k, v j) * ((Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)) * (z₁ - z₀) +
        (∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ := by
      unfold twoLayerCopyRelu
      have hsplit : (∑ j : Fin k, (v + dv) j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) =
          (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) + (∑ j : Fin k, dv j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Pi.add_apply, add_mul]
      rw [hsplit]
      have h1 : (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) -
          (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) =
          (∑ j : Fin k, v j) * (Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_sub]
      have h2 : (∑ j : Fin k, dv j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) =
          (∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ := by
        rw [← Finset.sum_mul]
      calc (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) + (∑ j : Fin k, dv j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) -
            (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀)
          = ((∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) - (∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀)) +
            (∑ j : Fin k, dv j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁) := by ring
        _ = (∑ j : Fin k, v j) * (Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) +
            (∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ := by rw [h1, h2]
        _ = (∑ j : Fin k, v j) *
            ((Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)) * (z₁ - z₀) +
            (∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ := by field_simp [hdiff_ne]
    refine ⟨hs, hexact, ?_⟩
    rw [hexact]
    have habs_s : |(Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)| ≤ 1 := by
      rw [abs_of_nonneg hs.1]; exact hs.2
    have htri := abs_add_le
      ((∑ j : Fin k, v j) * ((Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)) * (z₁ - z₀))
      ((∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁)
    have hterm1 : |(∑ j : Fin k, v j) * ((Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)) * (z₁ - z₀)| ≤
        |∑ j : Fin k, v j| * |z₁ - z₀| := by
      rw [abs_mul, abs_mul]
      calc |∑ j : Fin k, v j| * |(Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁ - Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₀) / (z₁ - z₀)| * |z₁ - z₀|
          ≤ |∑ j : Fin k, v j| * 1 * |z₁ - z₀| := by gcongr
        _ = |∑ j : Fin k, v j| * |z₁ - z₀| := by ring
    have hterm2 : |(∑ j : Fin k, dv j) * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁| =
        |∑ j : Fin k, dv j| * |Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z₁| := abs_mul _ _
    linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two]
    · unfold Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu
      norm_num
    · unfold reluSecondDiff Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu
      norm_num
    · unfold twoLayerCopyRelu Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu
      simp [Fin.sum_univ_two]
      norm_num
    · unfold twoLayerCopyRelu Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu
      simp [Fin.sum_univ_two]
      norm_num

end
end
end Paper.Chapters.Ch17_LimitPurgedCalculus.StructuralResolutions
