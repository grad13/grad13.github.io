module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
public import Paper.Library.HarmonicFrames.Uncertainty.TensionSplitBounds
public import Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch08_Uncertainty.DipoleSaturationWitness

Chapter 8 constructive dipole uncertainty saturation witness (`theorem_3_4_dipole_uncertainty_saturation_witness`).
-/

namespace Paper.Chapters.Ch08_Uncertainty.DipoleSaturationWitness

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
open Paper.Library.HarmonicFrames.Uncertainty.TensionSplitBounds
open Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 3.4 (Antisymmetric 2-Unit Dipole Uncertainty Saturation Witness)**:
For the 2-unit (`k = 2`) antisymmetric dipole `a = (1/2 + α, 1/2 - α)` (`dipoleAlloc α`),
`w = (δ, -δ)` (`dipoleWeights δ`) on `x = (-1, 1)` with uniform measure `p = (1/2, 1/2)` and
high-frequency Rademacher target `Y(x_i) = η_high * x_i`:
1. **Exact Dipole Product Identity & Tangent-Jet (`tanhSlope 0 = 1`) Equality**:
   `IsCCAlloc (dipoleAlloc α)`, `blockCentroid (dipoleWeights δ) = 0`, and
   `(ccTension (dipoleAlloc α) - 1 / 2) * ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = 4 * α ^ 2 * δ ^ 2`.
   At the tangent-slope (`tanhSlope 0 = 1`) boundary fit amplitude `2 * α * v_out * δ = η_high / 2`
   (`v_out ≠ 0`), this equals **`η_high ^ 2 / (4 * v_out ^ 2)`** with exact equality.
2. **Nonlinear `Real.tanh` Small-Split Dipole Saturation (`0 < δ ≤ 1/2`)**:
   Setting `α = η_high / (4 * v_out * Real.tanh δ)` (`0 < η_high`, `v_out ≠ 0`), `f_coarse = 0`
   achieves `∑ i, p i * (Y i - f_coarse (x i)) ^ 2 = η_high ^ 2`, `expansionBlock Real.tanh`
   achieves exact boundary fit `∑ i, p i * (f_θ (x i) - Y i) ^ 2 = (η_high / 2) ^ 2`, and
   `η_high ^ 2 / (4 * v_out ^ 2) ≤ (ccTension a - 1 / 2) * (w₀ ^ 2 + w₁ ^ 2) ≤ η_high ^ 2 / v_out ^ 2`
   (with exact formula `(η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2`).
3. **Nonlinear `relu` Dipole Saturation**:
   For `0 < η_high` and `0 < v_out`, setting `α = 1` and `δ = 3 * η_high / (5 * v_out)` achieves
   `∑ i, p i * (Y i - f_coarse (x i)) ^ 2 = η_high ^ 2`, exact boundary fit
   `∑ i, p i * (f_θ (x i) - Y i) ^ 2 = (η_high / 2) ^ 2`, and exact `Θ(η_high ^ 2 / v_out ^ 2)`
   scaling `(ccTension a - 1 / 2) * (w₀ ^ 2 + w₁ ^ 2) = (36 / 25) * (η_high ^ 2 / v_out ^ 2)`. -/
theorem theorem_3_4_dipole_uncertainty_saturation_witness :
    -- (1) Exact dipole excess-tension × split algebraic identity & tangent-slope equality
    (∀ α δ : ℝ,
      IsCCAlloc (dipoleAlloc α) ∧
      blockCentroid (dipoleWeights δ) = 0 ∧
      (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = 4 * α ^ 2 * δ ^ 2 ∧
      (∀ v_out η_high : ℝ, v_out ≠ 0 →
        2 * α * v_out * (tanhSlope 0 * δ) = η_high / 2 →
        (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
            η_high ^ 2 / (4 * v_out ^ 2))) ∧
    -- (2) Nonlinear `Real.tanh` small-split dipole witness attaining Θ(η_high² / v_out²)
    (∀ η_high v_out δ : ℝ, 0 < η_high → v_out ≠ 0 → 0 < δ → δ ≤ 1 / 2 →
      let α : ℝ := η_high / (4 * v_out * Real.tanh δ)
      let a := dipoleAlloc α
      let w := dipoleWeights δ
      let p := dipoleWeightsProb
      let x := dipoleInputs
      let Y : Fin 2 → ℝ := fun i => η_high * x i
      ∑ i : Fin 2, p i * (Y i - coarsePredictor Real.tanh v_out w (x i)) ^ 2 = η_high ^ 2 ∧
      ∑ i : Fin 2, p i * (expansionBlock Real.tanh v_out a w (x i) - Y i) ^ 2 =
        (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 ∧
      η_high ^ 2 / (4 * v_out ^ 2) ≤ (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) ≤ η_high ^ 2 / v_out ^ 2) ∧
    -- (3) Nonlinear `relu` dipole witness attaining exact boundary fit & Θ(η_high² / v_out²)
    (∀ η_high v_out : ℝ, 0 < η_high → 0 < v_out →
      let δ : ℝ := 3 * η_high / (5 * v_out)
      let a := dipoleAlloc 1
      let w := dipoleWeights δ
      let p := dipoleWeightsProb
      let x := dipoleInputs
      let Y : Fin 2 → ℝ := fun i => η_high * x i
      ∑ i : Fin 2, p i * (Y i - coarsePredictor relu v_out w (x i)) ^ 2 = η_high ^ 2 ∧
      ∑ i : Fin 2, p i * (expansionBlock relu v_out a w (x i) - Y i) ^ 2 =
        (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) =
        (36 / 25) * (η_high ^ 2 / v_out ^ 2)) := by
  have hinner_real : ∀ u v : ℝ, inner ℝ u v = u * v := fun u v => by simp [mul_comm]
  have halloc : ∀ α : ℝ, IsCCAlloc (dipoleAlloc α) := by
    intro α
    unfold IsCCAlloc dipoleAlloc
    rw [Fin.sum_univ_two]
    simp
    ring
  have hcent : ∀ δ : ℝ, blockCentroid (dipoleWeights δ) = 0 := by
    intro δ
    unfold blockCentroid dipoleWeights
    rw [Fin.sum_univ_two]
    simp
  have hprod : ∀ α δ : ℝ,
      (ccTension (dipoleAlloc α) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = 4 * α ^ 2 * δ ^ 2 := by
    intro α δ
    unfold ccTension dipoleAlloc dipoleWeights
    rw [Fin.sum_univ_two]
    simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Exact algebraic identity & tangent-slope equality
    intro α δ
    refine ⟨halloc α, hcent δ, hprod α δ, ?_⟩
    intro v_out η_high hv hmatch
    have hslope0 : tanhSlope 0 = 1 := by
      unfold tanhSlope
      simp [Real.tanh_zero]
    rw [hslope0, one_mul] at hmatch
    rw [hprod α δ]
    have hsq : (2 * α * v_out * δ) ^ 2 = (η_high / 2) ^ 2 := by rw [hmatch]
    have hv_sq : v_out ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp
    nlinarith [hsq]
  · -- Part (2): Genuine nonlinear `Real.tanh` small-split witness
    intro η_high v_out δ hη hv hδ_pos hδ_le
    dsimp only
    -- Show `δ / 2 ≤ Real.tanh δ ≤ δ` on `(0, 1/2]` via `tanh_quadratic_remainder_le 0 δ` and `tanh_one_lipschitz`
    have htanh_quad := tanh_quadratic_remainder_le 0 δ
    have hslope0 : tanhSlope 0 = 1 := by unfold tanhSlope; simp [Real.tanh_zero]
    rw [zero_add, Real.tanh_zero, hslope0, sub_zero, one_mul] at htanh_quad
    have htanh_ge : δ / 2 ≤ Real.tanh δ := by
      have hlow := (abs_le.mp htanh_quad).1
      nlinarith
    have htanh_pos : 0 < Real.tanh δ := by linarith
    have htanh_ne : Real.tanh δ ≠ 0 := htanh_pos.ne'
    have htanh_le : Real.tanh δ ≤ δ := by
      have hlip := tanh_one_lipschitz δ 0
      rw [Real.tanh_zero, sub_zero, sub_zero, one_mul, abs_of_pos htanh_pos,
        abs_of_pos hδ_pos] at hlip
      exact hlip
    -- Coarse separation = η_high ^ 2
    have hsep : ∑ i : Fin 2, dipoleWeightsProb i *
        (η_high * dipoleInputs i -
          coarsePredictor Real.tanh v_out (dipoleWeights δ) (dipoleInputs i)) ^ 2 =
        η_high ^ 2 := by
      unfold coarsePredictor dipoleWeightsProb dipoleInputs
      rw [hcent δ, Fin.sum_univ_two]
      simp [Real.tanh_zero]
      ring
    -- Expansion-block evaluation at x = -1 and x = 1
    set α : ℝ := η_high / (4 * v_out * Real.tanh δ)
    have hfit : ∑ i : Fin 2, dipoleWeightsProb i *
        (expansionBlock Real.tanh v_out (dipoleAlloc α) (dipoleWeights δ) (dipoleInputs i) -
          η_high * dipoleInputs i) ^ 2 = (η_high / 2) ^ 2 := by
      unfold expansionBlock dipoleAlloc dipoleWeights dipoleWeightsProb dipoleInputs
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hinner_real, mul_neg, mul_one, Real.tanh_neg]
      dsimp [α]
      field_simp
      ring
    have hexact : (ccTension (dipoleAlloc α) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 := by
      rw [hprod α δ]
      dsimp [α]
      field_simp
    have hratio_ge : (1 : ℝ) ≤ (δ / Real.tanh δ) ^ 2 := by
      have h1 : 1 ≤ δ / Real.tanh δ := (one_le_div htanh_pos).mpr htanh_le
      nlinarith
    have hratio_le : (δ / Real.tanh δ) ^ 2 ≤ 4 := by
      have h2 : δ / Real.tanh δ ≤ 2 := (div_le_iff₀ htanh_pos).mpr (by linarith)
      have h0 : 0 ≤ δ / Real.tanh δ := by positivity
      nlinarith
    have hbase_nn : 0 ≤ η_high ^ 2 / (4 * v_out ^ 2) := by positivity
    have hlow : η_high ^ 2 / (4 * v_out ^ 2) ≤
        (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) := by
      rw [hexact]
      nlinarith
    have hhigh : (ccTension (dipoleAlloc α) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) ≤ η_high ^ 2 / v_out ^ 2 := by
      rw [hexact]
      have h4 : (η_high ^ 2 / (4 * v_out ^ 2)) * 4 = η_high ^ 2 / v_out ^ 2 := by ring
      nlinarith
    exact ⟨hsep, hfit, hexact, hlow, hhigh⟩
  · -- Part (3): Genuine nonlinear `relu` witness with exact rational 3-4-5 boundary fit
    intro η_high v_out hη hv
    dsimp only
    set δ : ℝ := 3 * η_high / (5 * v_out)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hv_ne : v_out ≠ 0 := hv.ne'
    have hrelu0 : relu 0 = 0 := by unfold relu; simp
    have hrelu_pos : relu δ = δ := by unfold relu; exact max_eq_left hδ_pos.le
    have hrelu_neg : relu (-δ) = 0 := by
      unfold relu
      exact max_eq_right (by linarith)
    have hsep : ∑ i : Fin 2, dipoleWeightsProb i *
        (η_high * dipoleInputs i -
          coarsePredictor relu v_out (dipoleWeights δ) (dipoleInputs i)) ^ 2 =
        η_high ^ 2 := by
      unfold coarsePredictor dipoleWeightsProb dipoleInputs
      rw [hcent δ, Fin.sum_univ_two]
      simp [hrelu0]
      ring
    have hfit : ∑ i : Fin 2, dipoleWeightsProb i *
        (expansionBlock relu v_out (dipoleAlloc 1) (dipoleWeights δ) (dipoleInputs i) -
          η_high * dipoleInputs i) ^ 2 = (η_high / 2) ^ 2 := by
      unfold expansionBlock dipoleAlloc dipoleWeights dipoleWeightsProb dipoleInputs
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hinner_real, mul_neg, mul_one, neg_neg, hrelu_pos, hrelu_neg]
      dsimp [δ]
      field_simp
      ring
    have hscale : (ccTension (dipoleAlloc 1) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        (36 / 25) * (η_high ^ 2 / v_out ^ 2) := by
      rw [hprod 1 δ]
      dsimp [δ]
      field_simp
      ring
    exact ⟨hsep, hfit, hscale⟩

/-! ## 7. Theorem 3.5 — Relative-Dimension `D₂ / D₁` Tension Degeneration & Renormalization -/

end
end
end Paper.Chapters.Ch08_Uncertainty.DipoleSaturationWitness
