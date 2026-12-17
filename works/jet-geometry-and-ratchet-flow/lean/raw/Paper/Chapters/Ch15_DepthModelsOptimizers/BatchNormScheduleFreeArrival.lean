module

public import Paper.Library.TrajectoryDischarge.BatchNormScheduleFreeArrival
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch15_DepthModelsOptimizers.BatchNormScheduleFreeArrival — Schedule-Free BatchNorm Arrival

Chapter 15 trajectory theorems for `0`-homogeneous BatchNorm SGD:
1. `batchnorm_schedule_free_finite_horizon_arrival`: Schedule-free finite-horizon arrival at
   arbitrary learning rate `η > 0` after auto-annealing cooling step `T_cool`.
2. `batchnorm_post_saturation_floor_impossibility`: No strictly positive global spherical
   gradient floor can persist forever under nonnegative loss.
-/

namespace Paper.Chapters.Ch15_DepthModelsOptimizers.BatchNormScheduleFreeArrival
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open scoped BigOperators
open Paper.Library.MultilayerSGD.MultilayerJetBundle
open Paper.Library.UnifiedClosure.JetBaseSimplicityClosure
open Paper.Library.TrajectoryDischarge.BatchNormScheduleFreeArrival

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Schedule-Free BatchNorm Finite-Horizon Arrival Theorem** (for arbitrary `η > 0`). -/
theorem batchnorm_schedule_free_finite_horizon_arrival {d b C : ℕ}
    (hb : 1 ≤ b) (hC : 2 ≤ C) (Φ : (Fin d → ℝ) → LogitSpace b C)
    (J : (Fin d → ℝ) → ((Fin d → ℝ) →ₗ[ℝ] LogitSpace b C))
    (Jstar : (Fin d → ℝ) → (LogitSpace b C →ₗ[ℝ] (Fin d → ℝ)))
    (y : Fin b → Fin C) (w₀ : Fin d → ℝ) (T_cool : ℕ)
    {η ε_goal g_min_sq g_max_sq Λ₁_tilde K₂_tilde L_cool : ℝ}
    (hu₀ : 0 < vecSqNorm w₀) (hη : 0 < η) (_hε : 0 < ε_goal)
    (hg_min : 0 < g_min_sq) (hg_le : g_min_sq ≤ g_max_sq) (hΛ1 : 0 ≤ Λ₁_tilde) (hK2 : 0 ≤ K₂_tilde)
    (hadj : ∀ w : Fin d → ℝ, 0 < vecSqNorm w →
      ∀ (v : Fin d → ℝ) (W : LogitSpace b C), baseInner (J w v) W = vecDot v (Jstar w W))
    (hJ_rad : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → J w w = 0)
    (hop_hom : ∀ w : Fin d → ℝ, 0 < vecSqNorm w →
      ∀ v : Fin d → ℝ, baseNormSq (J w v) ≤ (Λ₁_tilde / vecSqNorm w) * vecSqNorm v)
    (hdef_hom : ∀ w : Fin d → ℝ, 0 < vecSqNorm w →
      baseNorm (Φ (fun j => w j - η * bnCEGrad Φ Jstar y w j) - Φ w -
        η • J w (-(bnCEGrad Φ Jstar y w))) ≤
        (1 / 2) * (K₂_tilde / vecSqNorm w) * η ^ 2 * vecSqNorm (bnCEGrad Φ Jstar y w))
    (hceil : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm w * vecSqNorm (bnCEGrad Φ Jstar y w) ≤ g_max_sq)
    (hfloor : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → ε_goal < empiricalCELoss (Φ w) y →
      g_min_sq ≤ vecSqNorm w * vecSqNorm (bnCEGrad Φ Jstar y w))
    (hcool_step : (max ((8 * η * Λ₁_tilde) / (b : ℝ)) (2 * η * K₂_tilde * Real.sqrt (2 / (b : ℝ)))) ^ 2 ≤
      (vecSqNorm w₀) ^ 2 + 2 * (T_cool : ℝ) * η ^ 2 * g_min_sq)
    (hL_cool : empiricalCELoss (Φ (bnTraj η (bnCEGrad Φ Jstar y) w₀ T_cool)) y ≤ L_cool) :
    let T_star := bnArrivalHorizon η (vecSqNorm w₀) g_min_sq g_max_sq L_cool ε_goal T_cool
    ∃ t ≤ T_star, empiricalCELoss (Φ (bnTraj η (bnCEGrad Φ Jstar y) w₀ t)) y ≤ ε_goal := by
  intro T_star; set grad := bnCEGrad Φ Jstar y
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have horth : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecDot w (grad w) = 0 := fun w hw => by
    dsimp [grad, bnCEGrad]; rw [← hadj w hw w _, hJ_rad w hw]; simp [baseInner]
  have hall := bnTraj_norm_mono_and_upper η grad w₀ hu₀ (lt_of_lt_of_le hg_min hg_le).le horth hceil
  by_contra hnot; push Not at hnot
  refine post_cooling_telescoping_contradiction (fun w => empiricalCELoss (Φ w) y) grad w₀ T_cool
    hu₀ hη hg_min hg_le (le_trans (by positivity) (le_max_left _ _)) horth hceil hcool_step hL_cool
    (fun t ht => hfloor _ (lt_of_lt_of_le hu₀ (hall t).1) (hnot t ht)) (hnot T_star le_rfl)
    fun t _ _ hcool_t => ?_
  set wt := bnTraj η grad w₀ t; have hut : 0 < vecSqNorm wt := lt_of_lt_of_le hu₀ (hall t).1
  have hlin : η * (Λ₁_tilde / vecSqNorm wt) ≤ (b : ℝ) / 8 := by
    rw [show η * (Λ₁_tilde / vecSqNorm wt) = (η * Λ₁_tilde) / vecSqNorm wt by ring, div_le_iff₀ hut]
    have h2 := (div_le_iff₀ hb_pos).mp ((le_max_left _ _).trans hcool_t); linarith
  have hcurv : η * (K₂_tilde / vecSqNorm wt) * Real.sqrt (2 / (b : ℝ)) ≤ 1 / 2 := by
    rw [show η * (K₂_tilde / vecSqNorm wt) * Real.sqrt (2 / (b : ℝ)) =
      (η * K₂_tilde * Real.sqrt (2 / (b : ℝ))) / vecSqNorm wt by ring, div_le_iff₀ hut]
    linarith [(le_max_right _ _).trans hcool_t]
  exact euclid_one_step_ce_descent hb hC Φ J Jstar y wt hη (div_nonneg hΛ1 hut.le)
    (div_nonneg hK2 hut.le) (hadj wt hut) (hop_hom wt hut) hlin hcurv (hdef_hom wt hut)

/-- **Post-Saturation Global Spherical Gradient Floor Impossibility**. -/
theorem batchnorm_post_saturation_floor_impossibility {d : ℕ}
    (loss : (Fin d → ℝ) → ℝ) (grad g_tilde : (Fin d → ℝ) → (Fin d → ℝ))
    (w₀ : Fin d → ℝ) (T_cool : ℕ) {η g_min g_max_sq L_cool u_cool : ℝ}
    (hu₀ : 0 < vecSqNorm w₀) (hη : 0 < η) (hg_min : 0 < g_min)
    (hg_le : g_min ^ 2 ≤ g_max_sq) (hu_cool_nn : 0 ≤ u_cool) (hloss_nn : ∀ w : Fin d → ℝ, 0 ≤ loss w)
    (horth : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecDot w (grad w) = 0)
    (hsph_eq : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm w * vecSqNorm (grad w) = vecSqNorm (g_tilde w))
    (hceil : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm (g_tilde w) ≤ g_max_sq)
    (hcool_step : u_cool ^ 2 ≤ (vecSqNorm w₀) ^ 2 + 2 * (T_cool : ℝ) * η ^ 2 * g_min ^ 2)
    (hL_cool : loss (bnTraj η grad w₀ T_cool) ≤ L_cool)
    (hdesc : ∀ w : Fin d → ℝ, u_cool ≤ vecSqNorm w →
      loss (fun j => w j - η * grad w j) - loss w ≤ -(η / 2) * vecSqNorm (grad w)) :
    (∃ t : ℕ, Real.sqrt (vecSqNorm (g_tilde (bnTraj η grad w₀ t))) < g_min) ∧
      ¬ (∀ t : ℕ, g_min ≤ Real.sqrt (vecSqNorm (g_tilde (bnTraj η grad w₀ t)))) := by
  have hceil' : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm w * vecSqNorm (grad w) ≤ g_max_sq :=
    fun w hw => (hsph_eq w hw).trans_le (hceil w hw)
  have hall := bnTraj_norm_mono_and_upper η grad w₀ hu₀ (lt_of_lt_of_le (sq_pos_of_pos hg_min) hg_le).le horth hceil'
  have hnot_all : ¬ (∀ t : ℕ, g_min ≤ Real.sqrt (vecSqNorm (g_tilde (bnTraj η grad w₀ t)))) := fun hglob =>
    post_cooling_telescoping_contradiction loss grad w₀ T_cool hu₀ hη (sq_pos_of_pos hg_min) hg_le
      hu_cool_nn horth hceil' hcool_step hL_cool
      (fun t _ => by
        rw [hsph_eq _ (lt_of_lt_of_le hu₀ (hall t).1)]
        simpa [Real.sq_sqrt (vecSqNorm_nonneg _)] using pow_le_pow_left₀ hg_min.le (hglob t) 2)
      (ε_lb := -1) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (hloss_nn _))
      (fun t _ _ hcool_t => hdesc _ hcool_t)
  exact ⟨by by_contra hno; push Not at hno; exact hnot_all hno, hnot_all⟩

end
end
end Paper.Chapters.Ch15_DepthModelsOptimizers.BatchNormScheduleFreeArrival
