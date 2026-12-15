module

public import Paper.Shared
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Paper.Ch6FlatMinima — Deconstructing Flat Minima (Theorems 6.3–6.5)

Formalizes Section 6 (Deconstructing Flat Minima) under Jet Harmonic Analysis (`0 sorry`):
1. `theorem_6_3_unfired_kernel_nullity_and_carry_trace_jump`: Part A vanishes on `ker DPhi`,
   `ker DPhi ≤ ker H_L` when Part B vanishes on `ker DPhi`, and fired directions strictly jump Part A trace.
2. `theorem_6_4_dinh_gauge_trace_amgm_and_divergence` & `theorem_6_4b_dinh_parameter_step_distortion`:
   `2 √(h1 h2) ≤ dinhTrace h1 h2 α` with equality iff `α⁴ = h1 / h2`, divergence as `α → 0⁺, +∞`, and
   exact finite-step SGD parameter-product distortion under `w̃₁ = α w₁, w̃₂ = α⁻¹ w₂`.
3. `theorem_6_5_nyquist_ceiling_and_coherent_carry_gating`: Nyquist `|1 - η lam| < 1 ↔ lam < 2 / η`
   and cycle-averaged Carry cancellation of zero-mean noise vs. coherent survival.
-/

namespace Paper.Ch6FlatMinima

open Paper.Shared
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Unfired Kernel Nullity & Carry Trace Jump (Theorem 6.3) -/

/-- Part A (covariant Gauss–Newton / pullback metric) bilinear form
`(u, v) ↦ D2l (DPhi u) (DPhi v)`. -/
def partAForm {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (D2l (DPhi u)).comp DPhi
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      smul_eq_mul]

@[simp]
lemma partAForm_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u v : E) :
    partAForm DPhi D2l u v = D2l (DPhi u) (DPhi v) := rfl

/-- Part B (singular Carry / second-jet connection) bilinear form
`(u, v) ↦ Dl (D2Phi u v)`. -/
def partBForm {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := Dl.comp (D2Phi u)
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      smul_eq_mul]

@[simp]
lemma partBForm_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ) (u v : E) :
    partBForm D2Phi Dl u v = Dl (D2Phi u v) := rfl

/-- Full second-order Hessian bilinear form `H_L := H_A + H_B`. -/
def hessianForm {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  partAForm DPhi D2l + partBForm D2Phi Dl

@[simp]
lemma hessianForm_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u v : E) :
    hessianForm DPhi D2Phi Dl D2l u v = D2l (DPhi u) (DPhi v) + Dl (D2Phi u v) := by
  simp only [hessianForm, LinearMap.add_apply, partAForm_apply, partBForm_apply]

/-- Part A vanishes identically whenever the left argument lies in `LinearMap.ker DPhi`. -/
lemma partAForm_ker_eq_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {u : E} (hu : u ∈ LinearMap.ker DPhi) (v : E) :
    partAForm DPhi D2l u v = 0 := by
  rw [partAForm_apply, LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]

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

/-! ## Section 2: Dinh Gauge-Trace AM-GM & Divergence (Theorem 6.4) -/

/-- Layerwise scale-rescaled parameter-space Hessian trace `α⁻¹ ^ 2 * h1 + α ^ 2 * h2`. -/
def dinhTrace (h1 h2 α : ℝ) : ℝ := α⁻¹ ^ 2 * h1 + α ^ 2 * h2

/-- Exact completing-the-square identity for `dinhTrace h1 h2 α - 2 * Real.sqrt (h1 * h2)`. -/
lemma dinhTrace_sub_amgm {h1 h2 α : ℝ} (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hα : α ≠ 0) :
    dinhTrace h1 h2 α - 2 * Real.sqrt (h1 * h2) =
      (α⁻¹ * Real.sqrt h1 - α * Real.sqrt h2) ^ 2 := by
  unfold dinhTrace
  rw [Real.sqrt_mul hh1]
  have h1sq : Real.sqrt h1 ^ 2 = h1 := Real.sq_sqrt hh1
  have h2sq : Real.sqrt h2 ^ 2 = h2 := Real.sq_sqrt hh2
  calc
    α⁻¹ ^ 2 * h1 + α ^ 2 * h2 - 2 * (Real.sqrt h1 * Real.sqrt h2)
        = α⁻¹ ^ 2 * Real.sqrt h1 ^ 2 + α ^ 2 * Real.sqrt h2 ^ 2 -
            2 * (α⁻¹ * α) * (Real.sqrt h1 * Real.sqrt h2) := by
          rw [h1sq, h2sq, inv_mul_cancel₀ hα, mul_one]
    _ = (α⁻¹ * Real.sqrt h1 - α * Real.sqrt h2) ^ 2 := by ring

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
`w1_tilde_plus = w1_tilde - η * g1_tilde`, `w2_tilde_plus = w2_tilde - η * g2_tilde` updates the
composite product by `w2 * w1 - η * (α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1)) + η ^ 2 * g2 * g1`,
whose first-order step distortion `dinhTrace (w2 * g1) (g2 * w1) α` obeys the scale-envelope lower
bound `max (α ^ 2) (α⁻¹ ^ 2) * min (w2 * g1) (g2 * w1) ≤ α⁻¹ ^ 2 * (w2 * g1) + α ^ 2 * (g2 * w1)`
and diverges as `α → 0⁺` and `α → +∞` whenever `w1, w2, g1, g2 > 0`. -/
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

/-! ## Section 3: Nyquist Ceiling & Coherent Carry Gating (Theorem 6.5) -/

/-- Cycle-average of mini-batch Carry residuals decomposed into coherent mean `r_bar` and
zero-sum fluctuations `r_tilde`. -/
lemma carry_cycle_average {F : Type*} [AddCommGroup F] [Module ℝ F]
    {M : ℕ} (hM : 1 ≤ M) (r r_tilde : Fin M → (F →ₗ[ℝ] ℝ)) (r_bar : F →ₗ[ℝ] ℝ)
    (h_decomp : ∀ m : Fin M, r m = r_bar + r_tilde m)
    (h_zero_mean : ∑ m : Fin M, r_tilde m = 0) (q : F) :
    (1 / (M : ℝ)) * ∑ m : Fin M, r m q = r_bar q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hpt : ∀ m : Fin M, r m q = r_bar q + r_tilde m q := fun m => by
    rw [h_decomp m, LinearMap.add_apply]
  have htilde_zero : ∑ m : Fin M, r_tilde m q = 0 := by
    have h0 : (∑ m : Fin M, r_tilde m) q = 0 := by
      rw [h_zero_mean, LinearMap.zero_apply]
    simpa only [LinearMap.sum_apply] using h0
  have hsum_eq : ∑ m : Fin M, r m q = (M : ℝ) * r_bar q := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, htilde_zero, add_zero]
  rw [hsum_eq, ← mul_assoc, one_div_mul_cancel hM_ne, one_mul]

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

/-! ## Section 4: PSD Automatic Kernel Inclusion & Pullback Scale-Gauge Transformation -/

/-- **Theorem 5.1b (Pointwise PSD Kernel Inclusion & `K₂ ⊆ K₁⁰ ⊆ ker H_L` at Local Minima)**:
Under `H_L` symmetric PSD, `u ∈ ker DPhi` with `H_B(u, u) = 0` lies in `ker H_L`, and at `Dl ∘ DPhi = 0`
every Porteous vector (`D2Phi z u ∈ range DPhi`) obeys `H_B(u, u) = 0` and `u ∈ ker H_L`. -/
theorem theorem_5_1b_psd_local_min_kernel_inclusion
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hH_symm : ∀ u v : E,
      hessianForm DPhi D2Phi Dl D2l u v = hessianForm DPhi D2Phi Dl D2l v u)
    (hH_psd : ∀ w : E, 0 ≤ hessianForm DPhi D2Phi Dl D2l w w) :
    (∀ u ∈ LinearMap.ker DPhi, partBForm D2Phi Dl u u = 0 →
      u ∈ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l)) ∧
    ((∀ w : E, Dl (DPhi w) = 0) →
      ∀ u ∈ LinearMap.ker DPhi, (∀ z ∈ LinearMap.ker DPhi, D2Phi z u ∈ LinearMap.range DPhi) →
        partBForm D2Phi Dl u u = 0 ∧ u ∈ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l)) := by
  have hpt : ∀ u ∈ LinearMap.ker DPhi, partBForm D2Phi Dl u u = 0 →
      u ∈ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l) := by
    intro u hu hBu
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply]
    set H := hessianForm DPhi D2Phi Dl D2l
    have hHu : H u u = 0 := by
      change hessianForm DPhi D2Phi Dl D2l u u = 0
      rw [hessianForm_apply]
      have hA : D2l (DPhi u) (DPhi u) = 0 := partAForm_ker_eq_zero DPhi D2l hu u
      have hB : Dl (D2Phi u u) = 0 := hBu
      rw [hA, hB, add_zero]
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * H u v + t ^ 2 * H v v := by
      intro t
      have h0 := hH_psd (u + t • v)
      have hexp : H (u + t • v) (u + t • v) = H u u + 2 * t * H u v + t ^ 2 * H v v := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hH_symm v u]
        ring
      rw [hexp, hHu, zero_add] at h0
      exact h0
    by_contra hne
    set a := H v v
    set b := H u v
    have htest := hquad (-b / (a + 1))
    have ha_nonneg : 0 ≤ a := hH_psd v
    have hden_pos : 0 < a + 1 := by linarith
    have hcalc : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
        -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      field_simp [hden_pos.ne']
      ring
    rw [hcalc] at htest
    have hnum_pos : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
    have hneg : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hden_pos.ne')
    linarith
  refine ⟨hpt, ?_⟩
  intro hstat u hu hK2
  rcases hK2 u hu with ⟨z, hz⟩
  have hBu : partBForm D2Phi Dl u u = 0 := by
    rw [partBForm_apply, ← hz, hstat z]
  exact ⟨hBu, hpt u hu hBu⟩

/-- **Theorem 5.2b (Pullback Hessian Scaling under Positively Homogeneous Reparameterization)**:
For a two-layer positively homogeneous reparameterization `ψ_α(w₁, w₂) = (α • w₁, α⁻¹ • w₂)`
(`α > 0`), pulling back a block-diagonal quadratic form `H₁(u₁, u₁) + H₂(u₂, u₂)` along
`D(ψ_α⁻¹)(u₁, u₂) = (α⁻¹ • u₁, α • u₂)` transforms its value to `dinhTrace (H₁ u₁ u₁) (H₂ u₂ u₂) α`. -/
theorem theorem_5_2b_scale_pullback_hessian
    {E1 E2 : Type*} [AddCommGroup E1] [Module ℝ E1] [AddCommGroup E2] [Module ℝ E2]
    (H1 : E1 →ₗ[ℝ] E1 →ₗ[ℝ] ℝ) (H2 : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ)
    (u1 : E1) (u2 : E2) (α : ℝ) :
    H1 (α⁻¹ • u1) (α⁻¹ • u1) + H2 (α • u2) (α • u2) =
      dinhTrace (H1 u1 u1) (H2 u2 u2) α := by
  unfold dinhTrace
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 5.3b (Sequential 2-Batch Mini-Batch SGD Singular-Fiber Freezing vs. Full-Batch GD)**:
Two-step identity `(1 + η(μ_B + σ))(1 + η(μ_B - σ)) = (1 + η μ_B)² - η² σ²`, full-batch GD escape
`1 < (1 + η μ_B)²`, and 2-batch SGD contraction `< 1` on `2 μ_B / η + μ_B² < σ² < 2 / η² + 2 μ_B / η + μ_B²`. -/
theorem theorem_5_3b_minibatch_singular_freezing
    {η μ_B σ : ℝ} (hη : 0 < η) (hμ : 0 < μ_B) :
    ((1 + η * (μ_B + σ)) * (1 + η * (μ_B - σ)) = (1 + η * μ_B) ^ 2 - η ^ 2 * σ ^ 2) ∧
    (1 < (1 + η * μ_B) ^ 2) ∧
    ((2 * μ_B / η + μ_B ^ 2 < σ ^ 2 ∧ σ ^ 2 < 2 / η ^ 2 + 2 * μ_B / η + μ_B ^ 2) →
      |(1 + η * (μ_B + σ)) * (1 + η * (μ_B - σ))| < 1) := by
  have hid : (1 + η * (μ_B + σ)) * (1 + η * (μ_B - σ)) =
      (1 + η * μ_B) ^ 2 - η ^ 2 * σ ^ 2 := by ring
  have hgd : 1 < (1 + η * μ_B) ^ 2 := by
    have hprod : 0 < η * μ_B := mul_pos hη hμ
    nlinarith
  refine ⟨hid, hgd, ?_⟩
  rintro ⟨hlo, hhi⟩
  rw [hid, abs_lt]
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have h1 : 2 * η * μ_B + η ^ 2 * μ_B ^ 2 < η ^ 2 * σ ^ 2 := by
    have := mul_lt_mul_of_pos_left hlo hη2
    have hmul : η ^ 2 * (2 * μ_B / η + μ_B ^ 2) = 2 * η * μ_B + η ^ 2 * μ_B ^ 2 := by
      field_simp [hη.ne']
    linarith
  have h2 : η ^ 2 * σ ^ 2 < 2 + 2 * η * μ_B + η ^ 2 * μ_B ^ 2 := by
    have := mul_lt_mul_of_pos_left hhi hη2
    have hmul : η ^ 2 * (2 / η ^ 2 + 2 * μ_B / η + μ_B ^ 2) =
        2 + 2 * η * μ_B + η ^ 2 * μ_B ^ 2 := by
      field_simp [hη.ne']
    linarith
  constructor <;> nlinarith

/-- **General `K`-Batch Product vs. Full-Batch GD Inequality**:
For `K ≥ 1` mini-batches with singular curvatures `μ : Fin K → ℝ`, mean `μ_B = (1/K) ∑ μ_i`,
and step size `η > 0` satisfying `0 ≤ 1 + η * μ_i` for every batch:
1. By AM-GM, the 1-epoch sequential product never exceeds full-batch GD:
   `∏ i, (1 + η * μ i) ≤ (1 + η * μ_B) ^ K`.
2. Whenever the mini-batch curvatures are non-constant (`∃ i j, μ i ≠ μ j`), the inequality
   is **strict**: `∏ i, (1 + η * μ i) < (1 + η * μ_B) ^ K`, showing that mini-batch variance
   strictly suppresses singular-fiber growth relative to full-batch GD for any `K ≥ 2`. -/
theorem theorem_5_3c_K_batch_amgm_suppression
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) (μ : Fin K → ℝ)
    (hnn : ∀ i : Fin K, 0 ≤ 1 + η * μ i) :
    let μ_B : ℝ := (1 / (K : ℝ)) * ∑ i : Fin K, μ i
    (∏ i : Fin K, (1 + η * μ i) ≤ (1 + η * μ_B) ^ K) ∧
    ((∃ i j : Fin K, μ i ≠ μ j) →
      ∏ i : Fin K, (1 + η * μ i) < (1 + η * μ_B) ^ K) := by
  intro μ_B
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hsum_eq : (1 / (K : ℝ)) * ∑ i : Fin K, (1 + η * μ i) = 1 + η * μ_B := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    dsimp [μ_B]
    field_simp [hK_ne]
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) ≤ 1 / (K : ℝ) := fun _ _ =>
    div_nonneg zero_le_one hK_pos.le
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin K)), (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hK_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin K))
    (fun _ => (1 / (K : ℝ))) (fun i => 1 + η * μ i) hw_nn hw_sum (fun i _ => hnn i)
  have hmean_eq : ∑ i : Fin K, (1 / (K : ℝ)) * (1 + η * μ i) = 1 + η * μ_B := by
    rw [← Finset.mul_sum, hsum_eq]
  have hprod_rpow : ∏ i : Fin K, (1 + η * μ i) ^ (1 / (K : ℝ)) =
      (∏ i : Fin K, (1 + η * μ i)) ^ (1 / (K : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => hnn i)]
  rw [hmean_eq, hprod_rpow] at hamgm
  have hprod_nn : 0 ≤ ∏ i : Fin K, (1 + η * μ i) := Finset.prod_nonneg (fun i _ => hnn i)
  have hle : ∏ i : Fin K, (1 + η * μ i) ≤ (1 + η * μ_B) ^ K := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm K
    have hlhs : ((∏ i : Fin K, (1 + η * μ i)) ^ (1 / (K : ℝ))) ^ K =
        ∏ i : Fin K, (1 + η * μ i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, one_div_mul_cancel hK_ne,
        Real.rpow_one]
    rwa [hlhs] at hpow
  refine ⟨hle, ?_⟩
  rintro ⟨i₀, j₀, hne⟩
  apply lt_of_le_of_ne hle
  intro heq
  have hmean_nn : 0 ≤ 1 + η * μ_B := by
    rw [← hmean_eq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg zero_le_one hK_pos.le) (hnn i))
  have hgeom_eq : ∏ i : Fin K, (1 + η * μ i) ^ (1 / (K : ℝ)) = 1 + η * μ_B := by
    rw [hprod_rpow, heq, ← Real.rpow_natCast, ← Real.rpow_mul hmean_nn,
      mul_one_div_cancel hK_ne, Real.rpow_one]
  have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' (Finset.univ : Finset (Fin K))
    (fun _ => (1 / (K : ℝ))) (fun i => 1 + η * μ i) hw_nn hw_sum (fun i _ => hnn i)).mp
    (by rw [hmean_eq]; exact hgeom_eq)
  have hi := hall i₀ (Finset.mem_univ i₀) (div_pos zero_lt_one hK_pos).ne'
  have hj := hall j₀ (Finset.mem_univ j₀) (div_pos zero_lt_one hK_pos).ne'
  have h1 : 1 + η * μ i₀ = 1 + η * μ j₀ := by linarith
  have h2 : η * μ i₀ = η * μ j₀ := by linarith
  exact hne (mul_left_cancel₀ hη.ne' h2)

/-- **Multidimensional Singular-Fiber Freezing Effective-Rank Threshold (`d_eff(Σ_X) < 4`)**:
1. Top-eigenvector `O(η²)` Lyapunov coefficient equals `σ² λ₁² (tr_Σ / λ₁ - 4) < 0 ↔ tr_Σ / λ₁ < 4`.
2. When `4 < tr_Σ / λ₁`, `σ² (q_u (tr_Σ - 4 q_u) + 2 (nrm2 - q_u²)) > 0` uniformly over `S^{d-1}`. -/
theorem theorem_5_3d_multidim_effective_rank_threshold
    {σ lam1 tr_Sigma : ℝ} (hσ : 0 < σ) (hlam : 0 < lam1) :
    (σ ^ 2 * lam1 * (tr_Sigma - lam1) - 3 * σ ^ 2 * lam1 ^ 2 =
      σ ^ 2 * lam1 ^ 2 * (tr_Sigma / lam1 - 4)) ∧
    (σ ^ 2 * lam1 * (tr_Sigma - lam1) - 3 * σ ^ 2 * lam1 ^ 2 < 0 ↔
      tr_Sigma / lam1 < 4) ∧
    (∀ q_u nrm2 : ℝ, 0 < q_u → q_u ≤ lam1 → q_u ^ 2 ≤ nrm2 → 4 < tr_Sigma / lam1 →
      0 < σ ^ 2 * (q_u * (tr_Sigma - 4 * q_u) + 2 * (nrm2 - q_u ^ 2))) := by
  have hfac : σ ^ 2 * lam1 * (tr_Sigma - lam1) - 3 * σ ^ 2 * lam1 ^ 2 =
      σ ^ 2 * lam1 ^ 2 * (tr_Sigma / lam1 - 4) := by
    field_simp [hlam.ne']
    ring
  refine ⟨hfac, ?_, ?_⟩
  · rw [hfac]
    have hpos : 0 < σ ^ 2 * lam1 ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hlam)
    constructor
    · intro hlt
      have : tr_Sigma / lam1 - 4 < 0 := by nlinarith
      linarith
    · intro hlt
      have : tr_Sigma / lam1 - 4 < 0 := by linarith
      exact mul_neg_of_pos_of_neg hpos this
  · intro q_u nrm2 hq hq_le hcs hdeff
    have htr : 4 * lam1 < tr_Sigma := (lt_div_iff₀ hlam).mp hdeff
    have h1 : 0 < q_u * (tr_Sigma - 4 * q_u) := mul_pos hq (by linarith)
    have h2 : 0 ≤ 2 * (nrm2 - q_u ^ 2) := by linarith
    exact mul_pos (sq_pos_of_pos hσ) (by linarith)

end
end
end Paper.Ch6FlatMinima
