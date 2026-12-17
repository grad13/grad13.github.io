module

public import Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers

/-!
# BareRandomInit.Trajectory.Core: One-Step Parameter Build & Readout Cap
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze (logisticResidual_bounds residual_and_logit_of_sym_loss_gt)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers

noncomputable section
set_option autoImplicit false

lemma bareStep_buildParam (W : OrderKJetMotherWavelet) (z_2 ε_goal : ℝ)
    {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) (μ : Fin r_task → Fin d → ℝ)
    (η : ℝ) (θ_0 : BareMultilayerRandomParam k m d r_task)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ) :
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let θ := bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v
    bareRandomFACESGDStep W z_2 ε_goal hKm μ η θ_0 θ =
      bareBuildParam W z_2 hKm μ θ_0 true
        (fun a => α a + if bareCProjOf W hKm θ_0 μ θ 0 a < (3 / 4) * Δ_star then
          η * bareQOf W μ θ a * symSecant W.σ W.h z_2 else 0)
        (fun l a => γ l a + if (∀ j : Fin (k + 2), j ≤ l.castSucc →
              (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ j a) ∧
            bareCProjOf W hKm θ_0 μ θ l.succ a < (3 / 4) * Δ_star then
          η * bareQOf W μ θ a * symSecant W.σ W.h z_2 *
            bareCProjOf W hKm θ_0 μ θ l.castSucc a else 0)
        (fun a => v a + if (∀ j : Fin (k + 2),
              (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ j a) ∧
            ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W θ a (μ a))
              (bareChannelLogit W θ a (-μ a)) then
          η * bareQOf W μ θ a * bareCProjOf W hKm θ_0 μ θ (Fin.last (k + 1)) a else 0) := by
  intro Δ_star θ
  have hW1 : θ.W₁ + ∑ a : Fin r_task,
        (if bareCProjOf W hKm θ_0 μ θ 0 a < (3 / 4) * Δ_star then
          η * bareQOf W μ θ a * symSecant W.σ W.h z_2 else 0) •
          Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a i * μ a j) =
      θ_0.W₁ + ∑ a : Fin r_task, (α a + if bareCProjOf W hKm θ_0 μ θ 0 a < (3 / 4) * Δ_star then
          η * bareQOf W μ θ a * symSecant W.σ W.h z_2 else 0) •
        Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a i * μ a j) := by
    have h0 : θ.W₁ = θ_0.W₁ + ∑ a : Fin r_task, α a •
        Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a i * μ a j) := rfl
    rw [h0, add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun _ _ => (add_smul _ _ _).symm
  have hWh : (fun l : Fin (k + 1) => θ.W_hid l + ∑ a : Fin r_task,
        (if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ j a) ∧
            bareCProjOf W hKm θ_0 μ θ l.succ a < (3 / 4) * Δ_star then
          (η / (2 * (K : ℝ))) * bareQOf W μ θ a * symSecant W.σ W.h z_2 *
            bareCProjOf W hKm θ_0 μ θ l.castSucc a else 0) •
          Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 l.succ a i *
            bareAntipodalFAFrame hKm θ_0 l.castSucc a j)) =
      (fun l : Fin (k + 1) => θ_0.W_hid l + ∑ a : Fin r_task,
        ((γ l a + if (∀ j : Fin (k + 2), j ≤ l.castSucc →
              (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ j a) ∧
            bareCProjOf W hKm θ_0 μ θ l.succ a < (3 / 4) * Δ_star then
          η * bareQOf W μ θ a * symSecant W.σ W.h z_2 *
            bareCProjOf W hKm θ_0 μ θ l.castSucc a else 0) / (2 * (K : ℝ))) •
          Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 l.succ a i *
            bareAntipodalFAFrame hKm θ_0 l.castSucc a j)) := by
    funext l
    have h0 : θ.W_hid l = θ_0.W_hid l + ∑ a : Fin r_task, (γ l a / (2 * (K : ℝ))) •
        Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 l.succ a i *
          bareAntipodalFAFrame hKm θ_0 l.castSucc a j) := rfl
    rw [h0, add_assoc, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [add_div, add_smul]; congr 2; split_ifs <;> ring
  have hWo : Matrix.of (fun a j => θ.W_out a j +
        (if (∀ j' : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ j' a) ∧
            ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W θ a (μ a))
              (bareChannelLogit W θ a (-μ a)) then
          (η / (2 * (K : ℝ))) * bareQOf W μ θ a *
            bareCProjOf W hKm θ_0 μ θ (Fin.last (k + 1)) a *
            bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a j else 0)) =
      Matrix.of (fun a j => θ_0.W_out a j +
        ((v a + if (∀ j' : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ j' a) ∧
            ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W θ a (μ a))
              (bareChannelLogit W θ a (-μ a)) then
          η * bareQOf W μ θ a * bareCProjOf W hKm θ_0 μ θ (Fin.last (k + 1)) a else 0) /
            (2 * (K : ℝ))) * bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a j) := by
    ext a j
    have h0 : θ.W_out a j = θ_0.W_out a j +
        (v a / (2 * (K : ℝ))) * bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a j := rfl
    simp only [Matrix.of_apply, h0]; split_ifs <;> ring
  let mkStep (W₁_m : Matrix (Fin m) (Fin d) ℝ)
      (Wh_m : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ)
      (Wo_m : Matrix (Fin r_task) (Fin m) ℝ) : BareMultilayerRandomParam k m d r_task :=
    let h1p : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W₁_m *ᵥ μ a) i + z_2)
    let h1n : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W₁_m *ᵥ (-μ a)) i + z_2)
    let bh_m := recenterUpperBiases W z_2 hKm Wh_m h1p h1n
    let top := Fin.last (k + 1)
    let θ_m : BareMultilayerRandomParam k m d r_task :=
      { W₁ := W₁_m, b₁ := fun _ => z_2, W_hid := Wh_m, b_hid := bh_m, W_out := Wo_m, b_out := 0 }
    { θ_m with b_out := fun a => -(1 / 2) * ∑ j : Fin m, Wo_m a j *
        (bareHiddenTrace W θ_m (μ a) top j + bareHiddenTrace W θ_m (-μ a) top j) }
  change mkStep _ _ _ = mkStep _ _ _
  rw [hW1, hWh, hWo]

/-- Readout ceiling `V_cap` under Cross-Entropy self-attenuation. -/
def bareReadoutCap (W : OrderKJetMotherWavelet) (k r_task m : ℕ)
    (R_mu σ_1 σ_out ρ_out ε_goal c_lr : ℝ) : ℝ :=
  let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
  let B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  (2 / ε_goal + σ_out * Real.sqrt (m : ℝ) * B_tot) / ((3 / 4) * Δ_star) +
    c_lr * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) * B_tot)

end
end Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates
