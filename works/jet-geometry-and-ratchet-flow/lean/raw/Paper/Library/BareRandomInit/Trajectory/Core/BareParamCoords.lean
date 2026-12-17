module

public import Paper.Library.BareRandomInit.Trajectory.BareRandomModel

/-!
# BareRandomInit.Trajectory.Core: Parameter Coordinates & Norm Primitives
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel

noncomputable section
set_option autoImplicit false

/-- Parametric low-rank valley-shear parameter state around `θ_0`. -/
def bareBuildParam (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ) : BareMultilayerRandomParam k m d r_task :=
  let W₁_p := θ_0.W₁ + ∑ a : Fin r_task,
    α a • Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a i * μ a j)
  let Wh_p : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ := fun l =>
    θ_0.W_hid l + ∑ a : Fin r_task, (γ l a / (2 * (K : ℝ))) •
      Matrix.of (fun i j =>
        bareAntipodalFAFrame hKm θ_0 l.succ a i * bareAntipodalFAFrame hKm θ_0 l.castSucc a j)
  let h1p : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W₁_p *ᵥ μ a) i + z_2)
  let h1n : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W₁_p *ᵥ (-μ a)) i + z_2)
  let bh_p := if t_pos then recenterUpperBiases W z_2 hKm Wh_p h1p h1n else θ_0.b_hid
  let top := Fin.last (k + 1)
  let Wo_p : Matrix (Fin r_task) (Fin m) ℝ := Matrix.of fun a j =>
    θ_0.W_out a j + (v a / (2 * (K : ℝ))) * bareAntipodalFAFrame hKm θ_0 top a j
  let θ_m : BareMultilayerRandomParam k m d r_task :=
    { W₁ := W₁_p, b₁ := fun _ => z_2, W_hid := Wh_p, b_hid := bh_p, W_out := Wo_p, b_out := 0 }
  let bo_p : Fin r_task → ℝ := if t_pos then
    fun a => -(1 / 2) * ∑ j : Fin m, Wo_p a j *
      (bareHiddenTrace W θ_m (μ a) top j + bareHiddenTrace W θ_m (-μ a) top j)
  else θ_0.b_out
  { θ_m with b_out := bo_p }

/-- Layer-1 valley-`a` orthogonal shear coordinate `α_a(θ)`. -/
def bareAlphaCoord {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) (R_mu : ℝ)
    (μ : Fin r_task → Fin d → ℝ)
    (θ_0 θ : BareMultilayerRandomParam k m d r_task) (a : Fin r_task) : ℝ :=
  (1 / (2 * (K : ℝ) * R_mu ^ 2)) *
    (bareAntipodalFAFrame hKm θ_0 0 a ⬝ᵥ ((θ.W₁ - θ_0.W₁) *ᵥ μ a))

/-- Upper square layer-`l` valley-`a` orthogonal shear coordinate `γ_{l, a}(θ)`. -/
def bareGammaCoord {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (θ_0 θ : BareMultilayerRandomParam k m d r_task)
    (l : Fin (k + 1)) (a : Fin r_task) : ℝ :=
  (1 / (2 * (K : ℝ))) *
    (bareAntipodalFAFrame hKm θ_0 l.succ a ⬝ᵥ
      ((θ.W_hid l - θ_0.W_hid l) *ᵥ bareAntipodalFAFrame hKm θ_0 l.castSucc a))

/-- Readout valley-`a` orthogonal coordinate `v_a(θ)`. -/
def bareVCoord {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (θ_0 θ : BareMultilayerRandomParam k m d r_task) (a : Fin r_task) : ℝ :=
  (θ.W_out a - θ_0.W_out a) ⬝ᵥ bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a

lemma bareLayerRMSBound_pos (W : OrderKJetMotherWavelet) (r_task : ℕ)
    {R_mu σ_1 ρ_out c_lr : ℝ} (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1)
    (_hρ0 : 0 < ρ_out) (hc_lr : 0 < c_lr) :
    ∀ n : ℕ, 0 < bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  | 0 => by simp only [bareLayerRMSBound]; have := W.hh_pos; have := W.hL_pos; positivity
  | n + 1 => by
      have ih := bareLayerRMSBound_pos W r_task hR_mu hσ_1 _hρ0 hc_lr n
      have h1 : 0 < Real.sqrt (1 + 4 * (r_task : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 ≤ 2 * (4 * W.h / (3 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1))) +
          c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
            bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n)) *
          (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
            bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n) := by
        have := W.hh_pos; have := W.hL_pos; have := W.hκ_pos; positivity
      simp only [bareLayerRMSBound]; exact mul_pos W.hL_pos (add_pos_of_pos_of_nonneg (mul_pos h1 ih) h2)

lemma bareAntipodalFAFrame_abs_le_one {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (l : Fin (k + 2)) (a : Fin r_task) (i : Fin m) :
    |bareAntipodalFAFrame hKm θ_0 l a i| ≤ 1 := by
  classical
  by_cases hm_c : i ∈ cohortFinset hKm
  · obtain ⟨⟨a₀, q₀, b₀⟩, _, rfl⟩ := Finset.mem_map.mp hm_c
    unfold bareAntipodalFAFrame; rw [antipodalCohortVec_apply_emb]
    by_cases ha0 : a₀ = a
    · subst ha0
      have h1 := sq_eq_one_iff.mp (bareRandomPairSign_sq hKm θ_0 l a₀ q₀)
      cases b₀ <;> (rcases h1 with h2 | h2 <;> simp [h2])
    · simp [ha0]
  · unfold bareAntipodalFAFrame
    rw [antipodalCohortVec_eq_zero_of_not_mem hKm _ _ hm_c]; norm_num

lemma barePureRandomInit_W1_dot_le (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task : ℕ} (hd : 0 < d) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (ω : BareRandomEnsemble k m d r_task) (i : Fin m) (a : Fin r_task) :
    |((barePureRandomInit W z_2 σ_1 σ_hid σ_out ω).W₁ *ᵥ μ a) i| ≤ σ_1 * R_mu := by
  let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
  have hrn : vecNorm (θ_0.W₁ i) = σ_1 := by
    unfold vecNorm; change Real.sqrt (vecNormSq (radRow σ_1 (ω.1 i))) = σ_1
    rw [radRow_normSq hd, Real.sqrt_sq hσ_1.le]
  have hμn : vecNorm (μ a) = R_mu := by
    have hsq : vecNormSq (μ a) = R_mu ^ 2 := by
      simpa [vecNormSq, dotProduct, sq] using hμ_orth a a
    unfold vecNorm; rw [hsq, Real.sqrt_sq hR_mu.le]
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have hn := dotProduct_le_vecNorm_mul (-θ_0.W₁ i) (μ a)
    have hvn : vecNorm (-θ_0.W₁ i) = vecNorm (θ_0.W₁ i) := by unfold vecNorm vecNormSq; simp
    rw [neg_dotProduct, hvn, hrn, hμn] at hn
    simpa [Matrix.mulVec] using (by linarith : -(σ_1 * R_mu) ≤ θ_0.W₁ i ⬝ᵥ μ a)
  · have hp := dotProduct_le_vecNorm_mul (θ_0.W₁ i) (μ a)
    rwa [hrn, hμn] at hp

lemma vecNorm_smul_real {m : ℕ} (c : ℝ) (w : Fin m → ℝ) :
    vecNorm (c • w) = |c| * vecNorm w := by
  have hsq : vecNormSq (c • w) = c ^ 2 * vecNormSq w := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    simp [Pi.smul_apply]; ring
  unfold vecNorm; rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end
end Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
