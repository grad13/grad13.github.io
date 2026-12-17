module

public import Paper.Library.StructuralGenerality.CoupledQKHolonomyCore
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch15_DepthModelsOptimizers.BilinearAttentionHolonomy — QK & LoRA Saddle Escape

Chapter 15 theorems for unpaired two-batch (`S₁ ≠ S₂`, `(S₁ + S₂).PosDef`) discrete holonomy
strict-saddle escape in Self-Attention (`L = R = X`) and LoRA (`L = R = 1`).
-/

namespace Paper.Chapters.Ch15_DepthModelsOptimizers.BilinearAttentionHolonomy

open Matrix
open scoped BigOperators Matrix
open Paper.Library.StructuralGenerality.CoupledQKAttentionAlignment
open Paper.Library.StructuralGenerality.CoupledQKHolonomyCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Self-Attention Unpaired Two-Batch Token-Holonomy Query-Key Saddle Escape (`L = R = X`)**. -/
theorem two_batch_token_holonomy_qk_saddle_escape {T_tok d_model d_k : ℕ} {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (X : Matrix (Fin T_tok) (Fin d_model) ℝ) (G_S₁ G_S₂ : Matrix (Fin T_tok) (Fin T_tok) ℝ)
    {S₁ S₂ K_m : Matrix (Fin d_model) (Fin d_model) ℝ}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hS12 : (S₁ + S₂).PosDef) (hK : K_mᵀ = -K_m) (hKne : K_m ≠ 0)
    (hB₁ : Xᵀ * G_S₁ * X = S₁ + K_m) (hB₂ : Xᵀ * G_S₂ * X = S₂ - K_m)
    (W_Q W_K : Matrix (Fin d_model) (Fin d_k) ℝ) (hdead : qkBonding (W_Q, W_K) = 0) :
    let G_bar := (1 / 2 : ℝ) • (G_S₁ + G_S₂)
    let QK_12 := qkWeightStep η s X G_S₂ (qkWeightStep η s X G_S₁ (W_Q, W_K))
    let QK_21 := qkWeightStep η s X G_S₁ (qkWeightStep η s X G_S₂ (W_Q, W_K))
    (∀ t : ℕ, qkBonding (Nat.iterate (qkWeightStep η s X G_bar) t (W_Q, W_K)) = 0) ∧
      qkBonding QK_12 = -(2 * (η * s) ^ 2) • ((S₂ * K_m + K_m * S₁) * W_Q) ∧
      qkBonding QK_21 = (2 * (η * s) ^ 2) • ((S₁ * K_m + K_m * S₂) * W_Q) ∧
      ((S₂ * K_m + K_m * S₁).det ≠ 0 →
        (W_Q ≠ 0 → qkBonding QK_12 ≠ 0) ∧ ((gram W_Q).PosDef → (gram (qkBonding QK_12)).PosDef)) ∧
      ((gram W_Qᵀ).PosDef → qkBonding QK_12 ≠ 0) := by
  intro G_bar QK_12 QK_21
  have hbar_symm : (Xᵀ * G_bar * X)ᵀ = Xᵀ * G_bar * X := by
    have hbar : Xᵀ * G_bar * X = (1 / 2 : ℝ) • (S₁ + S₂) := by
      simp only [G_bar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hB₁, hB₂]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hbar, Matrix.transpose_smul, Matrix.transpose_add, hS₁, hS₂]
  exact ⟨fun t => (bilinear_full_batch_saddle_trapped_forever η s X X G_bar hbar_symm (W_Q, W_K) hdead t).1,
    bilinear_unpaired_two_batch_holonomy_saddle_escape hη hs X X G_S₁ X X G_S₂
      hS₁ hS₂ hS12 hK hKne hB₁ hB₂ W_Q W_K hdead⟩

/-- **LoRA (`L = R = 1`) Unpaired Two-Batch Holonomy Saddle Escape**. -/
theorem lora_unpaired_two_batch_saddle_escape {d r : ℕ} {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    {S₁ S₂ K_m : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hS12 : (S₁ + S₂).PosDef)
    (hK : K_mᵀ = -K_m) (hKne : K_m ≠ 0) (A B : Matrix (Fin d) (Fin r) ℝ) (hdead : qkBonding (A, B) = 0) :
    let AB_12 := loraStep η s (S₂ - K_m) (loraStep η s (S₁ + K_m) (A, B))
    qkBonding AB_12 = -(2 * (η * s) ^ 2) • ((S₂ * K_m + K_m * S₁) * A) ∧
      ((S₂ * K_m + K_m * S₁).det ≠ 0 →
        (A ≠ 0 → qkBonding AB_12 ≠ 0) ∧ ((gram A).PosDef → (gram (qkBonding AB_12)).PosDef)) ∧
      ((gram Aᵀ).PosDef → qkBonding AB_12 ≠ 0) := by
  have h := bilinear_unpaired_two_batch_holonomy_saddle_escape hη hs
    (1 : Matrix (Fin d) (Fin d) ℝ) 1 (S₁ + K_m) (1 : Matrix (Fin d) (Fin d) ℝ) 1 (S₂ - K_m)
    hS₁ hS₂ hS12 hK hKne (by simp) (by simp) A B hdead
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end
end
end Paper.Chapters.Ch15_DepthModelsOptimizers.BilinearAttentionHolonomy
