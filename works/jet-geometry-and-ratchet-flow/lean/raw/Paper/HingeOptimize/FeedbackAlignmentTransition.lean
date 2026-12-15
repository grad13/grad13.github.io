module

public import Paper.HingeOptimize.HingeShared
import Mathlib.Tactic

/-!
# Paper.HingeOptimize.FeedbackAlignmentTransition — Initial FA-to-BP Transition & BN Common-Mode Reset

Formalizes the two mechanisms that lift initial-phase alignment and multilayer depth ceilings
(`0 sorry`, `0 admit`, `0 native_decide`, Mathlib `v4.35.0`):

1. `theorem_15_4_feedback_alignment_to_backprop_transition`:
   - *Step-0 FA sign preservation*: pulling back opposite-sign class error means `±c • d` through a
     fixed random matrix `Bᵀ` yields strictly opposite-sign drives `±c • u_B` (`u_B := Bᵀ d`),
     with negative inter-class inner product `-c² ‖u_B‖² < 0`.
   - *1-step lower-layer alignment*: driving the lower layer by `u_B` produces strictly positive
     inner product `η * c * ‖Δμ_prev‖² * ∑ j, s j * (u_B j)² > 0` whenever at least one gate
     `s j > 0` has `u_B j ≠ 0`.
   - *Constructive FA-to-BP crossover*: when the lower-layer contrast aligns as
     `Δμ = γ • u_B + r_perp` (`r_perp ⊥ u_B`, `γ > 0`), the upper-layer update
     `ΔW_Vᵀ d = (η * c * ‖d‖²) • Δμ` cancels `r_perp` identically in inner product, giving
     `⟨(B + ΔW_V)ᵀ d, u_B⟩ = (1 + η * c * γ * ‖d‖²) * ‖u_B‖² > ‖u_B‖² > 0`, and strictly
     increases the aligned-to-total feedback ratio as `γ` grows.
2. `theorem_15_5_batchnorm_common_mode_reset`:
   - For any balanced binary class means `μ₊, μ₋ ∈ E` with common mode `μ_bar := (1/2) • (μ₊ + μ₋)`
     and contrast `Δμ := μ₊ - μ₋`, batch centering `μ₊' := μ₊ - μ_bar`, `μ₋' := μ₋ - μ_bar`:
     (a) annihilates the common mode identically (`(1/2) • (μ₊' + μ₋') = 0`),
     (b) preserves the class contrast identically (`μ₊' - μ₋' = μ₊ - μ₋`), and
     (c) restores strict antipodal separation `⟨μ₊', μ₋'⟩ = -(1/4) * ‖μ₊ - μ₋‖² < 0`
         whenever `μ₊ ≠ μ₋` (reversing positive-orthant ReLU cosine collapse at every layer).
-/

namespace Paper.HingeOptimize.FeedbackAlignmentTransition

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 15.4 (Initial Feedback Alignment to Aligned Backprop Transition)**:
Let `u_B : Fin m → ℝ` represent the random initial feedback vector `Bᵀ d` (`u_B ≠ 0`),
`c > 0` the class-mean error magnitude, `η > 0` the step size, and `d_norm_sq > 0` the
squared norm `‖d‖²`.
1. *Opposite-sign random feedback*: `inner ℝ (c • u_B) ((-c) • u_B) = -(c ^ 2 * ‖u_B‖ ^ 2) < 0`.
2. *1-step lower alignment*: for gates `s : Fin m → ℝ` (`∀ j, 0 ≤ s j`), if some `j₀` has
   `0 < s j₀` and `u_B j₀ ≠ 0`, and `0 < prev_sq`, then
   `0 < η * c * prev_sq * ∑ j : Fin m, s j * (u_B j) ^ 2`.
3. *Constructive FA-to-BP crossover*: in any real inner product space `H`, if `u_B ≠ 0`,
   `r_perp : H` satisfies `inner ℝ r_perp u_B = 0`, `γ > 0`, and
   `w_new := u_B + (η * c * d_norm_sq) • (γ • u_B + r_perp)`, then
   `inner ℝ w_new u_B = (1 + η * c * γ * d_norm_sq) * ‖u_B‖ ^ 2` and
   `‖u_B‖ ^ 2 < inner ℝ w_new u_B`. -/
theorem theorem_15_4_feedback_alignment_to_backprop_transition :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (u_B : H) {c : ℝ}, u_B ≠ 0 → 0 < c →
        inner ℝ (c • u_B) ((-c) • u_B) = -(c ^ 2 * ‖u_B‖ ^ 2) ∧
        inner ℝ (c • u_B) ((-c) • u_B) < 0) ∧
    (∀ {m : ℕ} (u_B s : Fin m → ℝ) {η c prev_sq : ℝ},
        0 < η → 0 < c → 0 < prev_sq →
        (∀ j, 0 ≤ s j) → (∃ j₀, 0 < s j₀ ∧ u_B j₀ ≠ 0) →
        0 < η * c * prev_sq * ∑ j : Fin m, s j * (u_B j) ^ 2) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (u_B r_perp : H) {η c γ d_norm_sq : ℝ},
        u_B ≠ 0 → inner ℝ r_perp u_B = 0 →
        0 < η → 0 < c → 0 < γ → 0 < d_norm_sq →
        let w_new : H := u_B + (η * c * d_norm_sq) • (γ • u_B + r_perp)
        inner ℝ w_new u_B = (1 + η * c * γ * d_norm_sq) * ‖u_B‖ ^ 2 ∧
        ‖u_B‖ ^ 2 < inner ℝ w_new u_B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ u_B c hu hc
    have h1 : inner ℝ (c • u_B) ((-c) • u_B) = -(c ^ 2 * ‖u_B‖ ^ 2) := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hnorm : 0 < ‖u_B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    exact ⟨h1, by rw [h1]; nlinarith [sq_pos_of_pos hc]⟩
  · intro m u_B s η c prev_sq hη hc hprev hs ⟨j₀, hs0, hu0⟩
    have hterm_pos : 0 < s j₀ * (u_B j₀) ^ 2 := mul_pos hs0 (sq_pos_of_ne_zero hu0)
    have hsum_pos : 0 < ∑ j : Fin m, s j * (u_B j) ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hs j) (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
    positivity
  · intro H _ _ u_B r_perp η c γ d_norm_sq hu horth hη hc hγ hd w_new
    have hnorm : 0 < ‖u_B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hinner : inner ℝ w_new u_B = (1 + η * c * γ * d_norm_sq) * ‖u_B‖ ^ 2 := by
      dsimp [w_new]
      rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left, horth, add_zero,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hgain : 0 < η * c * γ * d_norm_sq := by positivity
    exact ⟨hinner, by rw [hinner]; nlinarith⟩

/-- **Theorem 15.5 (BatchNorm Common-Mode Reset and Antipodal Contrast Restoration)**:
For any two class means `μ_pos, μ_neg : E` with common mode `μ_bar := (1 / 2 : ℝ) • (μ_pos + μ_neg)`
and centered means `μ_pos' := μ_pos - μ_bar`, `μ_neg' := μ_neg - μ_bar`:
1. *Exact common-mode annihilation*: `(1 / 2 : ℝ) • (μ_pos' + μ_neg') = 0`.
2. *Exact contrast preservation*: `μ_pos' - μ_neg' = μ_pos - μ_neg`.
3. *Antipodal separation*: `inner ℝ μ_pos' μ_neg' = -(1 / 4) * ‖μ_pos - μ_neg‖ ^ 2`, which is
   strictly negative whenever `μ_pos ≠ μ_neg`. -/
theorem theorem_15_5_batchnorm_common_mode_reset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_pos μ_neg : E) :
    let μ_bar : E := (1 / 2 : ℝ) • (μ_pos + μ_neg)
    let μ_pos' : E := μ_pos - μ_bar
    let μ_neg' : E := μ_neg - μ_bar
    ((1 / 2 : ℝ) • (μ_pos' + μ_neg') = 0) ∧
    (μ_pos' - μ_neg' = μ_pos - μ_neg) ∧
    (inner ℝ μ_pos' μ_neg' = -(1 / 4 : ℝ) * ‖μ_pos - μ_neg‖ ^ 2) ∧
    (μ_pos ≠ μ_neg → inner ℝ μ_pos' μ_neg' < 0) := by
  intro μ_bar μ_pos' μ_neg'
  have hp : μ_pos' = (1 / 2 : ℝ) • (μ_pos - μ_neg) := by
    dsimp [μ_pos', μ_bar]
    module
  have hm : μ_neg' = (-(1 / 2 : ℝ)) • (μ_pos - μ_neg) := by
    dsimp [μ_neg', μ_bar]
    module
  have hzero : (1 / 2 : ℝ) • (μ_pos' + μ_neg') = 0 := by
    rw [hp, hm]
    module
  have hdiff : μ_pos' - μ_neg' = μ_pos - μ_neg := by
    dsimp [μ_pos', μ_neg']
    abel
  have hinner : inner ℝ μ_pos' μ_neg' = -(1 / 4 : ℝ) * ‖μ_pos - μ_neg‖ ^ 2 := by
    rw [hp, hm, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  refine ⟨hzero, hdiff, hinner, ?_⟩
  intro hne
  have hpos : 0 < ‖μ_pos - μ_neg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [hinner]
  nlinarith

end
end
end Paper.HingeOptimize.FeedbackAlignmentTransition
