module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.SpectralFilter.FlatMinimaPrimitives
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch11_SpectralFilterFlatMinima.FlatMinimaGaugeCarry

Monograph Chapter 11 theorems deconstructing flat minima (Theorems 6.3–6.5):
1. `theorem_6_3_unfired_kernel_nullity_and_carry_trace_jump`: Part A vanishes on `ker DPhi`,
   `ker DPhi ≤ ker H_L` when Part B vanishes on `ker DPhi`, and fired directions strictly jump Part A trace.
2. `theorem_6_4_dinh_gauge_trace_amgm_and_divergence` & `theorem_6_4b_dinh_parameter_step_distortion`:
   `2 √(h1 h2) ≤ dinhTrace h1 h2 α` with equality iff `α⁴ = h1 / h2`, divergence as `α → 0⁺, +∞`, and
   exact finite-step SGD parameter-product distortion under `w̃₁ = α w₁, w̃₂ = α⁻¹ w₂`.
3. `theorem_6_5_nyquist_ceiling_and_coherent_carry_gating`: Nyquist `|1 - η lam| < 1 ↔ lam < 2 / η`
   and cycle-averaged Carry cancellation of zero-mean noise vs. coherent survival.
-/

namespace Paper.Chapters.Ch11_SpectralFilterFlatMinima.FlatMinimaGaugeCarry

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.SpectralFilter.FlatMinimaPrimitives
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 6.3 (Unfired Kernel Nullity & Carry Trace Jump)**:
1. `H_B = 0` on `ker DPhi` implies `H_L u u = 0` on `ker DPhi` and `ker DPhi ≤ ker H_L`.
2. Firing `r ≥ 1` directions `DPhi (u j) ≠ 0` under positive-definite `D2l` strictly raises Part A trace. -/
theorem theorem_6_3_unfired_kernel_nullity_and_carry_trace_jump
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) :
    ((∀ u ∈ LinearMap.ker DPhi, partBForm D2Phi Dl u u = 0) →
      ∀ u ∈ LinearMap.ker DPhi, hessianForm DPhi D2Phi Dl D2l u u = 0) ∧
    ((∀ u ∈ LinearMap.ker DPhi, ∀ v : E, partBForm D2Phi Dl u v = 0) →
      LinearMap.ker DPhi ≤ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l) ∧
      Module.finrank ℝ (LinearMap.ker DPhi) ≤
        Module.finrank ℝ (LinearMap.ker (hessianForm DPhi D2Phi Dl D2l))) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (u : Fin r → E),
      (∀ j : Fin r, DPhi (u j) ≠ 0) →
      (∀ y : F, y ≠ 0 → 0 < D2l y y) →
      0 < ∑ j : Fin r, D2l (DPhi (u j)) (DPhi (u j))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hB_diag u hu
    rw [hessianForm_apply]
    have hA : D2l (DPhi u) (DPhi u) = 0 := partAForm_ker_eq_zero DPhi D2l hu u
    have hB : Dl (D2Phi u u) = 0 := hB_diag u hu
    rw [hA, hB, add_zero]
  · intro hB_ker
    have hle : LinearMap.ker DPhi ≤ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l) := by
      intro u hu
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro v
      rw [LinearMap.zero_apply, hessianForm_apply]
      have hA : D2l (DPhi u) (DPhi v) = 0 := partAForm_ker_eq_zero DPhi D2l hu v
      have hB : Dl (D2Phi u v) = 0 := hB_ker u hu v
      rw [hA, hB, add_zero]
    exact ⟨hle, Submodule.finrank_mono hle⟩
  · intro r hr u h_fired hpos
    exact Finset.sum_pos
      (fun j _ => hpos (DPhi (u j)) (h_fired j))
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩, Finset.mem_univ _⟩

/-- **Theorem 6.4 (Dinh Gauge-Trace AM-GM, Unique Minimum, and Divergence)**:
For positive layerwise trace weights `h1 > 0` and `h2 > 0`:
1. `2 * Real.sqrt (h1 * h2) ≤ dinhTrace h1 h2 α` for every `α > 0`.
2. Equality holds if and only if `α ^ 4 = h1 / h2` (the balanced gauge).
3. For every bound `M : ℝ`, there exist `α_small > 0` and `α_large > 0` with
   `M < dinhTrace h1 h2 α_small` and `M < dinhTrace h1 h2 α_large`. -/
theorem theorem_6_4_dinh_gauge_trace_amgm_and_divergence
    {h1 h2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) :
    (∀ α : ℝ, 0 < α → 2 * Real.sqrt (h1 * h2) ≤ dinhTrace h1 h2 α) ∧
    (∀ α : ℝ, 0 < α → (dinhTrace h1 h2 α = 2 * Real.sqrt (h1 * h2) ↔ α ^ 4 = h1 / h2)) ∧
    (∀ M : ℝ, ∃ α_small : ℝ, 0 < α_small ∧ ∃ α_large : ℝ, 0 < α_large ∧
      M < dinhTrace h1 h2 α_small ∧ M < dinhTrace h1 h2 α_large) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    have hsq : 0 ≤ dinhTrace h1 h2 α - 2 * Real.sqrt (h1 * h2) := by
      rw [dinhTrace_sub_amgm hh1.le hh2.le hα.ne']
      exact sq_nonneg _
    linarith
  · intro α hα
    constructor
    · intro h_eq
      have hdiff : (α⁻¹ * Real.sqrt h1 - α * Real.sqrt h2) ^ 2 = 0 := by
        rw [← dinhTrace_sub_amgm hh1.le hh2.le hα.ne', h_eq, sub_self]
      have hlin : α⁻¹ * Real.sqrt h1 = α * Real.sqrt h2 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
      have hsq : (α⁻¹ * Real.sqrt h1) ^ 2 = (α * Real.sqrt h2) ^ 2 :=
        congrArg (· ^ 2) hlin
      rw [mul_pow, mul_pow, Real.sq_sqrt hh1.le, Real.sq_sqrt hh2.le] at hsq
      have hmul : α ^ 2 * (α⁻¹ ^ 2 * h1) = α ^ 2 * (α ^ 2 * h2) :=
        congrArg (α ^ 2 * ·) hsq
      have hlhs : α ^ 2 * (α⁻¹ ^ 2 * h1) = h1 := by
        calc
          α ^ 2 * (α⁻¹ ^ 2 * h1) = (α * α⁻¹) ^ 2 * h1 := by ring
          _ = h1 := by rw [mul_inv_cancel₀ hα.ne', one_pow, one_mul]
      have hrhs : α ^ 2 * (α ^ 2 * h2) = α ^ 4 * h2 := by ring
      rw [hlhs, hrhs] at hmul
      exact (eq_div_iff hh2.ne').mpr hmul.symm
    · intro hα4
      have h1_eq : h1 = α ^ 4 * h2 := ((eq_div_iff hh2.ne').mp hα4).symm
      have hprod : h1 * h2 = (α ^ 2 * h2) ^ 2 := by
        rw [h1_eq]
        ring
      rw [hprod, Real.sqrt_sq (by positivity)]
      unfold dinhTrace
      calc
        α⁻¹ ^ 2 * h1 + α ^ 2 * h2
            = α⁻¹ ^ 2 * (α ^ 4 * h2) + α ^ 2 * h2 := by rw [h1_eq]
        _ = (α⁻¹ * α) ^ 2 * (α ^ 2 * h2) + α ^ 2 * h2 := by ring
        _ = 2 * (α ^ 2 * h2) := by
          rw [inv_mul_cancel₀ hα.ne', one_pow, one_mul]
          ring
  · intro M
    let B : ℝ := max M 0 + 1
    have hMB : M < B := by
      have hle : M ≤ max M 0 := le_max_left M 0
      linarith
    have hB_pos : 0 < B := by
      have hle : 0 ≤ max M 0 := le_max_right M 0
      linarith
    let t₁ : ℝ := max (B / h1) 1
    have ht₁_ge1 : 1 ≤ t₁ := le_max_right (B / h1) 1
    have ht₁_pos : 0 < t₁ := by linarith
    have ht₁_sq : B / h1 ≤ t₁ ^ 2 := by
      have hle : B / h1 ≤ t₁ := le_max_left (B / h1) 1
      nlinarith
    have hB_le₁ : B ≤ t₁ ^ 2 * h1 := by
      calc
        B = (B / h1) * h1 := (div_mul_cancel₀ B hh1.ne').symm
        _ ≤ t₁ ^ 2 * h1 := mul_le_mul_of_nonneg_right ht₁_sq hh1.le
    let t₂ : ℝ := max (B / h2) 1
    have ht₂_ge1 : 1 ≤ t₂ := le_max_right (B / h2) 1
    have ht₂_pos : 0 < t₂ := by linarith
    have ht₂_sq : B / h2 ≤ t₂ ^ 2 := by
      have hle : B / h2 ≤ t₂ := le_max_left (B / h2) 1
      nlinarith
    have hB_le₂ : B ≤ t₂ ^ 2 * h2 := by
      calc
        B = (B / h2) * h2 := (div_mul_cancel₀ B hh2.ne').symm
        _ ≤ t₂ ^ 2 * h2 := mul_le_mul_of_nonneg_right ht₂_sq hh2.le
    refine ⟨t₁⁻¹, inv_pos.mpr ht₁_pos, t₂, ht₂_pos, ?_, ?_⟩
    · unfold dinhTrace
      rw [inv_inv]
      have hpos2 : 0 < (t₁⁻¹) ^ 2 * h2 := by positivity
      linarith
    · unfold dinhTrace
      have hpos1 : 0 < t₂⁻¹ ^ 2 * h1 := by positivity
      linarith

/-- **Theorem 6.4b (Dinh Parameter-Space Finite-Step SGD Distortion)**:
Under 2-layer positive-homogeneity rescaling `w1_tilde = α * w1`, `w2_tilde = α⁻¹ * w2` (`α ≠ 0`)
with covector gradients `g1_tilde = α⁻¹ * g1`, `g2_tilde = α * g2`, one finite Euclidean SGD step
updates the composite product with first-order distortion `dinhTrace (w2 * g1) (g2 * w1) α`,
obeying the scale-envelope lower bound and diverging as `α → 0⁺` and `α → +∞`. -/
theorem theorem_6_4b_dinh_parameter_step_distortion
    {w1 w2 g1 g2 η : ℝ} :
    (∀ α : ℝ, α ≠ 0 →
      let w1_tilde_plus := α * w1 - η * (α⁻¹ * g1)
      let w2_tilde_plus := α⁻¹ * w2 - η * (α * g2)
      w2_tilde_plus * w1_tilde_plus =
        w2 * w1 - η * (α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1)) + η ^ 2 * g2 * g1) ∧
    (0 < w1 → 0 < w2 → 0 < g1 → 0 < g2 →
      (∀ α : ℝ, α ≠ 0 →
        max (α ^ 2) (α⁻¹ ^ 2) * min (w2 * g1) (g2 * w1) ≤
          α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1)) ∧
      (∀ M : ℝ, ∃ α_small : ℝ, 0 < α_small ∧ ∃ α_large : ℝ, 0 < α_large ∧
        M < α_small⁻¹ ^ 2 * (w2 * g1) + α_small ^ 2 * (g2 * w1) ∧
        M < α_large⁻¹ ^ 2 * (w2 * g1) + α_large ^ 2 * (g2 * w1))) := by
  refine ⟨fun α hα => ?_, fun hw1 hw2 hg1 hg2 => ⟨fun α _ => ?_, ?_⟩⟩
  · dsimp only
    calc (α⁻¹ * w2 - η * (α * g2)) * (α * w1 - η * (α⁻¹ * g1))
        = (α⁻¹ * α) * (w2 * w1) - η * (α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1)) +
            η ^ 2 * (α * α⁻¹) * (g2 * g1) := by ring
      _ = w2 * w1 - η * (α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1)) + η ^ 2 * g2 * g1 := by
            rw [inv_mul_cancel₀ hα, mul_inv_cancel₀ hα]; ring
  · set m := min (w2 * g1) (g2 * w1)
    have hm_pos : 0 < m := lt_min (mul_pos hw2 hg1) (mul_pos hg2 hw1)
    have hmax : max (α ^ 2) (α⁻¹ ^ 2) ≤ α⁻¹ ^ 2 + α ^ 2 :=
      max_le (by linarith [sq_nonneg α⁻¹]) (by linarith [sq_nonneg α])
    calc max (α ^ 2) (α⁻¹ ^ 2) * m ≤ (α⁻¹ ^ 2 + α ^ 2) * m :=
          mul_le_mul_of_nonneg_right hmax hm_pos.le
      _ = α⁻¹ ^ 2 * m + α ^ 2 * m := by ring
      _ ≤ α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1) :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg α⁻¹))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg α))
  · simpa only [dinhTrace] using
      (theorem_6_4_dinh_gauge_trace_amgm_and_divergence (mul_pos hw2 hg1) (mul_pos hg2 hw1)).2.2

/-- **Theorem 6.5 (Nyquist Ceiling & Coherent vs. Incoherent Carry Gating)**:
1. **Part A Nyquist ceiling**: For step size `η > 0` and curvature `lam > 0`,
   `|1 - η * lam| < 1 ↔ lam < 2 / η`.
2. **Part B Coherent Carry gating**: For `M ≥ 1` mini-batches `r m = r_bar + r_tilde m` with
   `∑ m, r_tilde m = 0`, the cycle-averaged Carry `(1 / M) * ∑ m, r m q` equals `r_bar q`.
   In particular, pure incoherent noise (`r_bar q = 0`) cancels identically (`= 0`), whereas
   coherent signal (`r_bar q < 0`) survives with strictly negative average (`< 0`). -/
theorem theorem_6_5_nyquist_ceiling_and_coherent_carry_gating
    {F : Type*} [AddCommGroup F] [Module ℝ F] :
    (∀ η lam : ℝ, 0 < η → 0 < lam → (|1 - η * lam| < 1 ↔ lam < 2 / η)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ (r r_tilde : Fin M → (F →ₗ[ℝ] ℝ)) (r_bar : F →ₗ[ℝ] ℝ),
      (∀ m : Fin M, r m = r_bar + r_tilde m) →
      (∑ m : Fin M, r_tilde m = 0) →
      ∀ q : F,
        (1 / (M : ℝ)) * ∑ m : Fin M, r m q = r_bar q ∧
        (r_bar q = 0 → (1 / (M : ℝ)) * ∑ m : Fin M, r m q = 0) ∧
        (r_bar q < 0 → (1 / (M : ℝ)) * ∑ m : Fin M, r m q < 0)) := by
  refine ⟨?_, ?_⟩
  · intro η lam hη hlam
    rw [abs_lt, lt_div_iff₀ hη]
    constructor
    · intro ⟨hlo, _⟩
      rw [mul_comm]
      linarith
    · intro hlt
      have hmul : 0 < η * lam := mul_pos hη hlam
      rw [mul_comm] at hlt
      constructor <;> linarith
  · intro M hM r r_tilde r_bar h_decomp h_zero_mean q
    have havg : (1 / (M : ℝ)) * ∑ m : Fin M, r m q = r_bar q :=
      carry_cycle_average hM r r_tilde r_bar h_decomp h_zero_mean q
    refine ⟨havg, ?_, ?_⟩
    · intro h0
      rw [havg, h0]
    · intro hneg
      rw [havg]
      exact hneg

end
end
end Paper.Chapters.Ch11_SpectralFilterFlatMinima.FlatMinimaGaugeCarry
