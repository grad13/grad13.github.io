module

public import Paper.Library.HingeOptimize.MultilayerDepthCeiling
public import Paper.Library.HingeOptimize.FeedbackAlignmentTransition

/-!
# Chapter 13: Laplacian Distortion Ceiling, Permeability Cascade & Initial Alignment Transition

Monograph theorems `15.1`–`15.5` assembled from `Paper.Library.HingeOptimize`.
-/

@[expose] public section
namespace Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.DepthCeilingFATransition

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_HingePrimitives
open Paper.Library.RedundantEnergy.RedundantEnergyCore
open Paper.Library.HingeOptimize.MultilayerDepthCeiling
open Paper.Library.HingeOptimize.FeedbackAlignmentTransition

noncomputable section
set_option autoImplicit false

/-- **Theorem 15.1 (Laplacian Distortion Accumulation, Finite Depth Ceiling & CNN/ResNet Separation)**:
1. *1-layer edge-energy transport*: under any 1-Lipschitz layer map `h'` with `‖h' i - h' j‖ ≤ Λ * d i j`
   (`Λ ≥ 0`, `W i j ≥ 0`), `dirichletEnergy W h' ≤ Λ ^ 2 * geomEnergy W d`.
2. *Finite depth ceiling*: if `ρ : ℕ → ℝ` satisfies `0 < ρ 0`, `ρ L ≤ ρ_crit`, and
   `α_min * ρ t ≤ ρ (t + 1)` for all `t < L` (`1 < α_min`), then `L ≤ depthCeiling (ρ 0) ρ_crit α_min`.
3. *CNN vs. MLP depth-ceiling ratio*: for `0 < ρ_0 < ρ_crit` and `1 < α_CNN < α_MLP`,
   `depthCeiling ρ_0 ρ_crit α_CNN / depthCeiling ρ_0 ρ_crit α_MLP = Real.log α_MLP / Real.log α_CNN`
   and `depthCeiling ρ_0 ρ_crit α_MLP < depthCeiling ρ_0 ρ_crit α_CNN`.
4. *Residual bypass*: for any `β : Fin L → ℝ` with `0 ≤ β t` and `∑ t, β t ≤ C`,
   `(∏ t : Fin L, (1 + β t)) ^ 2 ≤ Real.exp (2 * C)` uniformly in `L`. -/
theorem theorem_15_1_laplacian_distortion_ceiling_and_cnn_mlp_separation :
    (∀ {n : ℕ} {E : Type*} [NormedAddCommGroup E]
        (W : Fin n → Fin n → ℝ) (_hW : ∀ i j, 0 ≤ W i j)
        (d : Fin n → Fin n → ℝ) (h' : Fin n → E) {Λ : ℝ} (_hΛ : 0 ≤ Λ)
        (_hLip : ∀ i j, ‖h' i - h' j‖ ≤ Λ * d i j),
        dirichletEnergy W h' ≤ Λ ^ 2 * geomEnergy W d) ∧
    (∀ {L : ℕ} {ρ : ℕ → ℝ} {ρ_crit α_min : ℝ},
        0 < ρ 0 → ρ L ≤ ρ_crit → 1 < α_min →
        (∀ t < L, α_min * ρ t ≤ ρ (t + 1)) →
        (L : ℝ) ≤ depthCeiling (ρ 0) ρ_crit α_min) ∧
    (∀ {ρ_0 ρ_crit α_CNN α_MLP : ℝ},
        0 < ρ_0 → ρ_0 < ρ_crit → 1 < α_CNN → α_CNN < α_MLP →
        depthCeiling ρ_0 ρ_crit α_CNN / depthCeiling ρ_0 ρ_crit α_MLP =
          Real.log α_MLP / Real.log α_CNN ∧
        depthCeiling ρ_0 ρ_crit α_MLP < depthCeiling ρ_0 ρ_crit α_CNN) ∧
    (∀ {L : ℕ} (β : Fin L → ℝ) {C : ℝ},
        (∀ t, 0 ≤ β t) → (∑ t : Fin L, β t) ≤ C →
        (∏ t : Fin L, (1 + β t)) ^ 2 ≤ Real.exp (2 * C)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n E _ W hW d h' Λ hΛ hLip
    dsimp [dirichletEnergy, geomEnergy]
    rw [← mul_assoc, mul_comm (Λ ^ 2) (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : ‖h' i - h' j‖ ^ 2 ≤ (Λ * d i j) ^ 2 := by
      have h1 : ‖h' i - h' j‖ ≤ Λ * d i j := hLip i j
      have h0 : 0 ≤ ‖h' i - h' j‖ := norm_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (hW i j)
    calc W i j * ‖h' i - h' j‖ ^ 2
        ≤ W i j * (Λ * d i j) ^ 2 := hmul
      _ = Λ ^ 2 * (W i j * (d i j) ^ 2) := by ring
  · intro L ρ ρ_crit α_min hρ0 hρL hα hstep
    have hpow : ∀ k ≤ L, α_min ^ k * ρ 0 ≤ ρ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hih := ih (Nat.le_of_succ_le hk)
        have hm := hstep m (Nat.lt_of_succ_le hk)
        have hα0 : 0 ≤ α_min := by linarith
        calc α_min ^ (m + 1) * ρ 0
            = α_min * (α_min ^ m * ρ 0) := by ring
          _ ≤ α_min * ρ m := mul_le_mul_of_nonneg_left hih hα0
          _ ≤ ρ (m + 1) := hm
    have hpowL := hpow L le_rfl
    have hratio : α_min ^ L ≤ ρ_crit / ρ 0 := by
      rw [le_div_iff₀ hρ0]
      exact le_trans hpowL hρL
    have hα_pos : 0 < α_min := by linarith
    have hlogα_pos : 0 < Real.log α_min := Real.log_pos hα
    have hlog_le : Real.log (α_min ^ L) ≤ Real.log (ρ_crit / ρ 0) :=
      Real.log_le_log (pow_pos hα_pos L) hratio
    rw [Real.log_pow] at hlog_le
    dsimp [depthCeiling]
    exact (le_div_iff₀ hlogα_pos).mpr hlog_le
  · intro ρ_0 ρ_crit α_CNN α_MLP hρ0 hlt hαC hαCM
    have hratio_gt : 1 < ρ_crit / ρ_0 := (one_lt_div hρ0).mpr hlt
    have hlog_num : 0 < Real.log (ρ_crit / ρ_0) := Real.log_pos hratio_gt
    have hlogC : 0 < Real.log α_CNN := Real.log_pos hαC
    have hlogM : 0 < Real.log α_MLP := Real.log_pos (lt_trans hαC hαCM)
    have hlog_lt : Real.log α_CNN < Real.log α_MLP :=
      Real.log_lt_log (by linarith) hαCM
    dsimp [depthCeiling]
    constructor
    · field_simp
    · exact div_lt_div_of_pos_left hlog_num hlogC hlog_lt
  · intro L β C hβ hsum
    have hprod_le : ∏ t : Fin L, (1 + β t) ≤ Real.exp (∑ t : Fin L, β t) := by
      rw [Real.exp_sum]
      have hgen : ∀ s : Finset (Fin L),
          ∏ t ∈ s, (1 + β t) ≤ ∏ t ∈ s, Real.exp (β t) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul ?_ ih ?_ (le_of_lt (Real.exp_pos _))
          · linarith [Real.add_one_le_exp (β a)]
          · exact Finset.prod_nonneg fun t _ => by linarith [hβ t]
      exact hgen Finset.univ
    have hprod_nn : 0 ≤ ∏ t : Fin L, (1 + β t) :=
      Finset.prod_nonneg fun t _ => by linarith [hβ t]
    calc (∏ t : Fin L, (1 + β t)) ^ 2
        ≤ (Real.exp (∑ t : Fin L, β t)) ^ 2 := by
          nlinarith [Real.exp_pos (∑ t : Fin L, β t)]
      _ = Real.exp (2 * ∑ t : Fin L, β t) := by
          rw [sq, ← Real.exp_add, two_mul]
      _ ≤ Real.exp (2 * C) := Real.exp_le_exp.mpr (by linarith)

/-- **Theorem 15.2 (Bottom-Up Partial Alignment & Permeability Cascade)**:
1. *Exact permeability formula*: for `1 ≤ k` and `blockNet V ≠ 0`,
   `layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹`, and `layerPermeability V = 1 ↔ redundantEnergy V = 0`.
2. *Strict monotone opening under aligned-fiber dilution*: if `V' j := V j - η • g_v` satisfies
   `0 < ‖blockNet V‖ < ‖blockNet V'‖` and `0 < redundantEnergy V`, then `layerPermeability V < layerPermeability V'`.
3. *Partial-alignment domino*: if `p_j ≥ p_* > 0` and `0 < α_j ≤ α_max` for all `j : Fin L`,
   then `(∏ j, p_j) / (∏ j, α_j) ≥ (p_* / α_max) ^ L > 0`. -/
theorem theorem_15_2_bottom_up_permeability_cascade :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {k : ℕ} (_hk : 1 ≤ k) (V : Fin k → E) (_hv : blockNet V ≠ 0),
        layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹ ∧
        (layerPermeability V = 1 ↔ redundantEnergy V = 0)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {k : ℕ} (_hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E),
        let V' : Fin k → E := fun j => V j - η • g_v
        0 < ‖blockNet V‖ → ‖blockNet V‖ < ‖blockNet V'‖ → 0 < redundantEnergy V →
        layerPermeability V < layerPermeability V') ∧
    (∀ {L : ℕ} (p α : Fin L → ℝ) {p_star α_max : ℝ},
        0 < p_star → 0 < α_max →
        (∀ j, p_star ≤ p j) → (∀ j, 0 < α j ∧ α j ≤ α_max) →
        0 < (p_star / α_max) ^ L ∧
        (p_star / α_max) ^ L ≤ (∏ j : Fin L, p j) / (∏ j : Fin L, α j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ k hk V hv
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnv : 0 < ‖blockNet V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hD_nn : 0 ≤ redundantEnergy V := redundantEnergy_nonneg V
    have hden_pos : 0 < ‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V := by positivity
    have hform : layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹ := by
      dsimp [layerPermeability, excessTension]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hnv0 : ‖blockNet V‖ ^ 2 ≠ 0 := ne_of_gt hnv
      have h1 : 1 + (k : ℝ) * (redundantEnergy V / ‖blockNet V‖ ^ 2) ≠ 0 := by positivity
      field_simp
    refine ⟨hform, ?_⟩
    constructor
    · intro h1
      dsimp [layerPermeability] at h1
      rw [div_eq_one_iff_eq (ne_of_gt hden_pos)] at h1
      linarith
    · intro h0
      dsimp [layerPermeability]
      rw [h0, add_zero, div_self (ne_of_gt (div_pos hnv hk_pos))]
  · intro E _ _ k hk V η g_v V' hv_pos hv_lt hD_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_eq : redundantEnergy V' = redundantEnergy V := redundantEnergy_fiber_invariant hk V η g_v
    have hnv : 0 < ‖blockNet V‖ ^ 2 := sq_pos_of_pos hv_pos
    have hnv' : ‖blockNet V‖ ^ 2 < ‖blockNet V'‖ ^ 2 := by nlinarith
    have hv_ne : blockNet V ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hv_pos)
    have hv'_ne : blockNet V' ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hv_pos hv_lt))
    have hτ_lt : excessTension V' < excessTension V := by
      dsimp [excessTension]
      rw [hD_eq]
      exact div_lt_div_of_pos_left hD_pos hnv hnv'
    have hf1 := redundantEnergy_nonneg V
    have hf2 := redundantEnergy_nonneg V'
    have hpos1 : 0 < 1 + (k : ℝ) * excessTension V := by
      dsimp [excessTension]; positivity
    have hpos2 : 0 < 1 + (k : ℝ) * excessTension V' := by
      dsimp [excessTension]; positivity
    have hform1 : layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹ := by
      dsimp [layerPermeability, excessTension]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hnv0 : ‖blockNet V‖ ^ 2 ≠ 0 := ne_of_gt hnv
      field_simp
    have hform2 : layerPermeability V' = (1 + (k : ℝ) * excessTension V')⁻¹ := by
      dsimp [layerPermeability, excessTension]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hnv0' : ‖blockNet V'‖ ^ 2 ≠ 0 := ne_of_gt (lt_trans hnv hnv')
      field_simp
    rw [hform1, hform2]
    exact inv_strictAnti₀ hpos2 (by nlinarith)
  · intro L p α p_star α_max hp_pos hα_pos hp hα
    have hbase_pos : 0 < p_star / α_max := div_pos hp_pos hα_pos
    refine ⟨pow_pos hbase_pos L, ?_⟩
    have h_eq : (p_star / α_max) ^ L = ∏ _j : Fin L, (p_star / α_max) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_div : (∏ j : Fin L, p j) / (∏ j : Fin L, α j) = ∏ j : Fin L, (p j / α j) := by
      rw [Finset.prod_div_distrib]
    rw [h_eq, h_div]
    have hgen : ∀ s : Finset (Fin L),
        ∏ _j ∈ s, (p_star / α_max) ≤ ∏ j ∈ s, (p j / α j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hstep_a : p_star / α_max ≤ p a / α a := by
          have hαa_pos : 0 < α a := (hα a).1
          calc p_star / α_max
              ≤ p_star / α a := div_le_div_of_nonneg_left (le_of_lt hp_pos) hαa_pos (hα a).2
            _ ≤ p a / α a := div_le_div_of_nonneg_right (hp a) (le_of_lt hαa_pos)
        exact mul_le_mul hstep_a ih (Finset.prod_nonneg fun _ _ => le_of_lt hbase_pos)
          (le_trans (le_of_lt hbase_pos) hstep_a)
    exact hgen Finset.univ

/-- **Theorem 15.3 (Trunk-Cancelling Sensitivity Ratio Law)**:
For input-layer backpropagated sensitivities `δ₀ : Fin n → E` on a valley (`1 ≤ n`) with
valley mean `δ̄₀ := empMean δ₀ ≠ 0` and fluctuation `δ̃₀ s := δ₀ s - δ̄₀`:
1. *Pointwise ratio bound*: for any `s : Fin n`,
   `‖δ₀ s‖² / ‖δ̄₀‖² ≤ (1 + ‖δ̃₀ s‖ / ‖δ̄₀‖)²`.
2. *Exact trunk-amplification cancellation*: for any grown trunk factor `Γ > 0`,
   `‖Γ • δ₀ s‖² / ‖Γ • δ̄₀‖² = ‖δ₀ s‖² / ‖δ̄₀‖²`.
3. *Exact valley-averaged Pythagorean ratio*:
   `((n : ℝ)⁻¹ * ∑ s, ‖δ₀ s‖²) / ‖δ̄₀‖² = 1 + empVar δ₀ / ‖δ̄₀‖²`. -/
theorem theorem_15_3_trunk_cancelling_sensitivity_ratio
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (δ₀ : Fin n → E) (hmean : empMean δ₀ ≠ 0) :
    (∀ s : Fin n,
      ‖δ₀ s‖ ^ 2 / ‖empMean δ₀‖ ^ 2 ≤ (1 + ‖δ₀ s - empMean δ₀‖ / ‖empMean δ₀‖) ^ 2) ∧
    (∀ (s : Fin n) {Γ : ℝ}, 0 < Γ →
      ‖Γ • δ₀ s‖ ^ 2 / ‖Γ • empMean δ₀‖ ^ 2 = ‖δ₀ s‖ ^ 2 / ‖empMean δ₀‖ ^ 2) ∧
    (((n : ℝ)⁻¹ * ∑ s : Fin n, ‖δ₀ s‖ ^ 2) / ‖empMean δ₀‖ ^ 2 =
      1 + empVar δ₀ / ‖empMean δ₀‖ ^ 2) := by
  have hm_pos : 0 < ‖empMean δ₀‖ := norm_pos_iff.mpr hmean
  have hm_sq : 0 < ‖empMean δ₀‖ ^ 2 := sq_pos_of_pos hm_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have htri : ‖δ₀ s‖ ≤ ‖empMean δ₀‖ + ‖δ₀ s - empMean δ₀‖ := by
      have h1 := norm_add_le (empMean δ₀) (δ₀ s - empMean δ₀)
      rwa [add_sub_cancel] at h1
    have hdiv : ‖δ₀ s‖ / ‖empMean δ₀‖ ≤ 1 + ‖δ₀ s - empMean δ₀‖ / ‖empMean δ₀‖ := by
      calc ‖δ₀ s‖ / ‖empMean δ₀‖
          ≤ (‖empMean δ₀‖ + ‖δ₀ s - empMean δ₀‖) / ‖empMean δ₀‖ :=
            div_le_div_of_nonneg_right htri (le_of_lt hm_pos)
        _ = 1 + ‖δ₀ s - empMean δ₀‖ / ‖empMean δ₀‖ := by
            rw [add_div, div_self (ne_of_gt hm_pos)]
    have hnn : 0 ≤ ‖δ₀ s‖ / ‖empMean δ₀‖ := by positivity
    rw [← div_pow]
    nlinarith
  · intro s Γ hΓ
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hΓ, mul_pow, mul_pow]
    have hΓ2 : Γ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hΓ)
    field_simp
  · have hsum_zero : ∑ s : Fin n, (δ₀ s - empMean δ₀) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [empMean, smul_smul, one_div, mul_inv_cancel₀ hn0, one_smul, sub_self]
    have hpyth : (n : ℝ)⁻¹ * ∑ s : Fin n, ‖δ₀ s‖ ^ 2 = ‖empMean δ₀‖ ^ 2 + empVar δ₀ := by
      have h1 : ∀ s : Fin n,
          ‖δ₀ s‖ ^ 2 = ‖δ₀ s - empMean δ₀‖ ^ 2 +
            2 * inner ℝ (δ₀ s - empMean δ₀) (empMean δ₀) + ‖empMean δ₀‖ ^ 2 := by
        intro s
        have hd : δ₀ s = (δ₀ s - empMean δ₀) + empMean δ₀ := (sub_add_cancel _ _).symm
        conv_lhs => rw [hd]
        rw [norm_add_sq_real]
      simp_rw [h1, Finset.sum_add_distrib]
      have hcross : ∑ s : Fin n, 2 * inner ℝ (δ₀ s - empMean δ₀) (empMean δ₀) = 0 := by
        rw [← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero]
      have hconst : ∑ _s : Fin n, ‖empMean δ₀‖ ^ 2 = (n : ℝ) * ‖empMean δ₀‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hcross, add_zero, hconst, mul_add]
      dsimp [empVar]
      have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * ‖empMean δ₀‖ ^ 2) = ‖empMean δ₀‖ ^ 2 := by
        field_simp
      rw [hcancel, add_comm, one_div]
    rw [hpyth, add_div, div_self (ne_of_gt hm_sq)]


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
end Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.DepthCeilingFATransition
