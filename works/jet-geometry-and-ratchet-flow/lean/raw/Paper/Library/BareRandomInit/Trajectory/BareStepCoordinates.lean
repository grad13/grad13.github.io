module

public import Paper.Library.BareRandomInit.Trajectory.Core.BareStepBuildParam

/-!
# `Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates` — Coordinate Representation & Step Caps

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0` concrete activation tokens, `0` Gronwall/LONO)
`Nat`-inductive coordinate decomposition `bareTraj_coords_ind` proving that at every step `t : ℕ`,
`bareRandomFACESGDTraj` equals `bareBuildParam` with `(T, η)`-free coordinate caps and exact
1-step recurrences.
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
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.SquareOperatorNorm
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
noncomputable section
set_option autoImplicit false
/-- **Inductive Trajectory Coordinates, Uniform Caps & 1-Step Recurrences**. -/
theorem bareTraj_coords_ind (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active)
    {k m d r_task K : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : 1 ≤ K)
    (hKm : r_task * (K * 2) ≤ m) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out ε_goal c_lr η : ℝ}
    (hR_mu : 0 < R_mu)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (hσ_1 : 0 < σ_1)
    (hσ_1_small : W.L_σ * σ_1 * R_mu ≤ W.κ_wave / (2 : ℝ) ^ (W.k_star + 1))
    (hσ_hid : 0 < σ_hid)
    (hσ_hid_cap : σ_hid ≤ bareHiddenScaleCap W k r_task R_mu σ_1 ρ_out c_lr)
    (hσ_out : 0 < σ_out) (hρ0 : 0 < ρ_out)
    (hm_div_2K : (m : ℝ) / (2 * (K : ℝ)) ≤ 4 * (r_task : ℝ) / ρ_out)
    (hε0 : 0 < ε_goal) (hc_lr : 0 < c_lr) (hη0 : 0 < η) (hη_max : η ≤ c_lr)
    (ω : BareRandomEnsemble k m d r_task) (hω : bareRandomGoodEvent σ_hid ω)
    (t : ℕ) :
    let z_2 := m2ActiveCenter W hz_star
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    let traj := bareRandomFACESGDTraj W z_2 ε_goal hKm μ η θ_0
    let α_t := bareAlphaCoord hKm R_mu μ θ_0 (traj t)
    let γ_t := bareGammaCoord hKm θ_0 (traj t)
    let v_t := bareVCoord hKm θ_0 (traj t)
    (∀ a : Fin r_task, bareCProjOf W hKm θ_0 μ θ_0 0 a < (3 / 4) * Δ_star) ∧
    traj t = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t)) α_t γ_t v_t ∧
    (∀ a, 0 ≤ α_t a ∧ α_t a ≤ W.h / R_mu ^ 2 + c_lr * W.L_σ) ∧
    (∀ l a, 0 ≤ γ_t l a ∧
      γ_t l a ≤ 4 * W.h / (3 * Δ_star) +
        c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val)) ∧
    (∀ a, 0 ≤ v_t a ∧ v_t a ≤ bareReadoutCap W k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr) ∧
    (t = 0 → (∀ a, α_t a = 0) ∧ (∀ l a, γ_t l a = 0) ∧ (∀ a, v_t a = 0)) ∧
    (∀ a, bareAlphaCoord hKm R_mu μ θ_0 (traj (t + 1)) a = α_t a +
      if bareCProjOf W hKm θ_0 μ (traj t) 0 a < (3 / 4) * Δ_star then
        η * bareQOf W μ (traj t) a * symSecant W.σ W.h z_2 else 0) ∧
    (∀ l a, bareGammaCoord hKm θ_0 (traj (t + 1)) l a = γ_t l a +
      if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t) j a) ∧
          bareCProjOf W hKm θ_0 μ (traj t) l.succ a < (3 / 4) * Δ_star then
        η * bareQOf W μ (traj t) a * symSecant W.σ W.h z_2 *
          bareCProjOf W hKm θ_0 μ (traj t) l.castSucc a else 0) ∧
    (∀ a, bareVCoord hKm θ_0 (traj (t + 1)) a = v_t a +
      if (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t) j a) ∧
          ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W (traj t) a (μ a))
            (bareChannelLogit W (traj t) a (-μ a)) then
        η * bareQOf W μ (traj t) a * bareCProjOf W hKm θ_0 μ (traj t) (Fin.last (k + 1)) a else 0) := by
  classical
  intro z_2 Δ_star θ_0 traj α_t γ_t v_t
  obtain ⟨hΔ_pos, _, _, _, hgap, _, _⟩ := m2ActiveCenter_spec W hz_star
  change Δ_star ≤ (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2 at hgap
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  set B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  have hB_le_tot : ∀ n < k + 2, bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n ≤ B_tot :=
    fun n hn => Finset.single_le_sum
      (fun j _ => (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr j).le)
      (Finset.mem_range.mpr hn)
  have hBtot_pos : 0 < B_tot :=
    lt_of_lt_of_le (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr 0) (hB_le_tot 0 (by omega))
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := by
    have h1 : 0 < 4 * (r_task : ℝ) / ρ_out := lt_of_lt_of_le (div_pos hm_pos h2K_pos) hm_div_2K
    have h2 : 0 < 4 * (r_task : ℝ) := by
      have := mul_pos h1 hρ0; rwa [div_mul_cancel₀ _ hρ0.ne'] at this
    linarith
  have h10σ : 10 * σ_hid ≤ 1 := by
    have := hσ_hid_cap.trans (min_le_left _ _); linarith
  have hσ_peel : 20 * W.L_σ * σ_hid * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out) ≤ Δ_star / 4 := by
    have h1 := hσ_hid_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : 0 < 80 * W.L_σ * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out) := by
      have := W.hL_pos; positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith [show 4 * (20 * W.L_σ * σ_hid * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out)) =
      σ_hid * (80 * W.L_σ * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out)) by ring]
  have hΔ4 : W.κ_wave / (2 : ℝ) ^ (W.k_star + 1) = Δ_star / 4 := by
    dsimp [Δ_star]; have hk1 : W.k_star + 1 = (W.k_star - 1) + 2 := by have := W.hk_ge_two; omega
    rw [hk1, pow_add]; norm_num; ring
  have hσ_1_q : W.L_σ * σ_1 * R_mu ≤ Δ_star / 4 := hσ_1_small.trans_eq hΔ4
  have hWo0_vn : ∀ a : Fin r_task, vecNorm (θ_0.W_out a) = σ_out := fun a => by
    unfold vecNorm; change Real.sqrt (vecNormSq (radRow σ_out (ω.2.2 a))) = σ_out
    rw [radRow_normSq hm, Real.sqrt_sq hσ_out.le]
  have hc0_lt : ∀ a : Fin r_task, bareCProjOf W hKm θ_0 μ θ_0 0 a < (3 / 4) * Δ_star :=
    bareInit_cproj_lt W hz_star hd hK hKm μ hR_mu hσ_1 hσ_1_small hμ_orth ω
  set α_cap := W.h / R_mu ^ 2 + c_lr * W.L_σ
  let C_p_of (n : ℕ) := 2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
    bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  let γ_cap_of (n : ℕ) := 4 * W.h / (3 * Δ_star) + c_lr * W.L_σ * C_p_of n
  set V_cap := bareReadoutCap W k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr
  have hV_nn : 0 ≤ V_cap := by
    dsimp [V_cap, bareReadoutCap]
    have h1 : 0 ≤ (2 / ε_goal + σ_out * Real.sqrt (m : ℝ) * B_tot) / ((3 / 4) * Δ_star) :=
      div_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hBtot_pos.le)) (by positivity)
    have h2 : 0 ≤ c_lr * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) * B_tot) :=
      mul_nonneg hc_lr.le (mul_nonneg (by positivity) hBtot_pos.le)
    exact add_nonneg h1 h2
  have hind : ∀ n : ℕ,
      let αn := bareAlphaCoord hKm R_mu μ θ_0 (traj n)
      let γn := bareGammaCoord hKm θ_0 (traj n)
      let vn := bareVCoord hKm θ_0 (traj n)
      traj n = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ n)) αn γn vn ∧
      (∀ a, 0 ≤ αn a ∧ αn a ≤ α_cap) ∧
      (∀ l a, 0 ≤ γn l a ∧ γn l a ≤ γ_cap_of l.val) ∧
      (∀ a, 0 ≤ vn a ∧ vn a ≤ V_cap) ∧
      (n = 0 → (∀ a, αn a = 0) ∧ (∀ l a, γn l a = 0) ∧ (∀ a, vn a = 0)) ∧
      (∀ a, bareAlphaCoord hKm R_mu μ θ_0 (traj (n + 1)) a = αn a +
        if bareCProjOf W hKm θ_0 μ (traj n) 0 a < (3 / 4) * Δ_star then
          η * bareQOf W μ (traj n) a * symSecant W.σ W.h z_2 else 0) ∧
      (∀ l a, bareGammaCoord hKm θ_0 (traj (n + 1)) l a = γn l a +
        if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj n) j a) ∧
            bareCProjOf W hKm θ_0 μ (traj n) l.succ a < (3 / 4) * Δ_star then
          η * bareQOf W μ (traj n) a * symSecant W.σ W.h z_2 *
            bareCProjOf W hKm θ_0 μ (traj n) l.castSucc a else 0) ∧
      (∀ a, bareVCoord hKm θ_0 (traj (n + 1)) a = vn a +
        if (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj n) j a) ∧
            ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W (traj n) a (μ a))
              (bareChannelLogit W (traj n) a (-μ a)) then
          η * bareQOf W μ (traj n) a * bareCProjOf W hKm θ_0 μ (traj n) (Fin.last (k + 1)) a else 0) := by
    intro n; induction n with
    | zero =>
      dsimp only
      have hα0 : ∀ a, bareAlphaCoord hKm R_mu μ θ_0 (traj 0) a = 0 := fun a => by
        unfold bareAlphaCoord; simp [traj, bareRandomFACESGDTraj]
      have hγ0 : ∀ l a, bareGammaCoord hKm θ_0 (traj 0) l a = 0 := fun l a => by
        unfold bareGammaCoord; simp [traj, bareRandomFACESGDTraj]
      have hv0 : ∀ a, bareVCoord hKm θ_0 (traj 0) a = 0 := fun a => by
        unfold bareVCoord; simp [traj, bareRandomFACESGDTraj]
      have h0_build : traj 0 = bareBuildParam W z_2 hKm μ θ_0 false 0 0 0 := by
        dsimp [traj, bareRandomFACESGDTraj, bareBuildParam, θ_0, barePureRandomInit]; simp; rfl
      have hrep0 : traj 0 = bareBuildParam W z_2 hKm μ θ_0 false
          (bareAlphaCoord hKm R_mu μ θ_0 (traj 0))
          (bareGammaCoord hKm θ_0 (traj 0))
          (bareVCoord hKm θ_0 (traj 0)) := by
        rw [show bareAlphaCoord hKm R_mu μ θ_0 (traj 0) = 0 from funext hα0,
          show bareGammaCoord hKm θ_0 (traj 0) = 0 from funext fun l => funext (hγ0 l),
          show bareVCoord hKm θ_0 (traj 0) = 0 from funext hv0]
        exact h0_build
      have hstep0 : traj 1 = bareBuildParam W z_2 hKm μ θ_0 true
          (fun a => if bareCProjOf W hKm θ_0 μ (traj 0) 0 a < (3 / 4) * Δ_star then
            η * bareQOf W μ (traj 0) a * symSecant W.σ W.h z_2 else 0)
          (fun l a => if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj 0) j a) ∧
              bareCProjOf W hKm θ_0 μ (traj 0) l.succ a < (3 / 4) * Δ_star then
            η * bareQOf W μ (traj 0) a * symSecant W.σ W.h z_2 *
              bareCProjOf W hKm θ_0 μ (traj 0) l.castSucc a else 0)
          (fun a => if (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj 0) j a) ∧
              ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W (traj 0) a (μ a))
                (bareChannelLogit W (traj 0) a (-μ a)) then
            η * bareQOf W μ (traj 0) a * bareCProjOf W hKm θ_0 μ (traj 0) (Fin.last (k + 1)) a else 0) := by
        change bareRandomFACESGDStep W z_2 ε_goal hKm μ η θ_0 (traj 0) = _
        rw [h0_build]
        simpa using bareStep_buildParam W z_2 ε_goal hKm μ η θ_0 false 0 0 0
      refine ⟨hrep0,
        fun a => ⟨by rw [hα0], by rw [hα0]; dsimp [α_cap]; have := W.hh_pos; have := W.hL_pos; positivity⟩,
        fun l a => ⟨by rw [hγ0], by
          rw [hγ0]; dsimp [γ_cap_of, C_p_of]
          have := (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr l.val).le
          have := W.hh_pos; have := W.hL_pos; positivity⟩,
        fun a => ⟨by rw [hv0], by rw [hv0]; exact hV_nn⟩,
        fun _ => ⟨hα0, hγ0, hv0⟩,
        fun a => by rw [Nat.zero_add, hα0 a, zero_add, hstep0]; exact bareAlphaCoord_buildParam W z_2 hK hKm μ hR_mu hμ_orth θ_0 true _ _ _ a,
        fun l a => by rw [Nat.zero_add, hγ0 l a, zero_add, hstep0]; exact bareGammaCoord_buildParam W z_2 hK hKm μ θ_0 true _ _ _ l a,
        fun a => by rw [Nat.zero_add, hv0 a, zero_add, hstep0]; exact bareVCoord_buildParam W z_2 hK hKm μ θ_0 true _ _ _ a⟩
    | succ n ih =>
      dsimp only at ih ⊢
      obtain ⟨hrep_n, hα_n, hγ_n, hv_n, h0_n, hα_s, hγ_s, hv_s⟩ := ih
      let θn := traj n
      let α1 := bareAlphaCoord hKm R_mu μ θ_0 (traj (n + 1))
      let γ1 := bareGammaCoord hKm θ_0 (traj (n + 1))
      let v1 := bareVCoord hKm θ_0 (traj (n + 1))
      have hrep1 : traj (n + 1) = bareBuildParam W z_2 hKm μ θ_0 true α1 γ1 v1 := by
        change bareRandomFACESGDStep W z_2 ε_goal hKm μ η θ_0 (traj n) = _
        have hstep_n := bareStep_buildParam W z_2 ε_goal hKm μ η θ_0 (decide (1 ≤ n))
          (bareAlphaCoord hKm R_mu μ θ_0 (traj n))
          (bareGammaCoord hKm θ_0 (traj n))
          (bareVCoord hKm θ_0 (traj n))
        dsimp only at hstep_n
        rw [← hrep_n] at hstep_n
        rw [hstep_n]
        have heq_α : (fun a => bareAlphaCoord hKm R_mu μ θ_0 (traj n) a +
            if bareCProjOf W hKm θ_0 μ (traj n) 0 a < (3 / 4) * Δ_star then
              η * bareQOf W μ (traj n) a * symSecant W.σ W.h z_2 else 0) = α1 := by
          ext a; dsimp [α1]; rw [hα_s a]
        have heq_γ : (fun l a => bareGammaCoord hKm θ_0 (traj n) l a +
            if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj n) j a) ∧
                bareCProjOf W hKm θ_0 μ (traj n) l.succ a < (3 / 4) * Δ_star then
              η * bareQOf W μ (traj n) a * symSecant W.σ W.h z_2 *
                bareCProjOf W hKm θ_0 μ (traj n) l.castSucc a else 0) = γ1 := by
          ext l a; dsimp [γ1]; rw [hγ_s l a]
        have heq_v : (fun a => bareVCoord hKm θ_0 (traj n) a +
            if (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj n) j a) ∧
                ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W (traj n) a (μ a))
                  (bareChannelLogit W (traj n) a (-μ a)) then
              η * bareQOf W μ (traj n) a * bareCProjOf W hKm θ_0 μ (traj n) (Fin.last (k + 1)) a else 0) = v1 := by
          ext a; dsimp [v1]; rw [hv_s a]
        rw [heq_α, heq_γ, heq_v]
      let θ1 := traj (n + 1)
      have hstep1 : traj (n + 2) = bareBuildParam W z_2 hKm μ θ_0 true
          (fun a => α1 a + if bareCProjOf W hKm θ_0 μ θ1 0 a < (3 / 4) * Δ_star then
            η * bareQOf W μ θ1 a * symSecant W.σ W.h z_2 else 0)
          (fun l a => γ1 l a + if (∀ j : Fin (k + 2), j ≤ l.castSucc →
                (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ1 j a) ∧
              bareCProjOf W hKm θ_0 μ θ1 l.succ a < (3 / 4) * Δ_star then
            η * bareQOf W μ θ1 a * symSecant W.σ W.h z_2 *
              bareCProjOf W hKm θ_0 μ θ1 l.castSucc a else 0)
          (fun a => v1 a + if (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ1 j a) ∧
              ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W θ1 a (μ a))
                (bareChannelLogit W θ1 a (-μ a)) then
            η * bareQOf W μ θ1 a * bareCProjOf W hKm θ_0 μ θ1 (Fin.last (k + 1)) a else 0) := by
        have hstep1' := bareStep_buildParam W z_2 ε_goal hKm μ η θ_0 true α1 γ1 v1
        dsimp only at hstep1'
        rw [← hrep1] at hstep1'
        exact hstep1'
      have hq_bds : ∀ a, 0 < bareQOf W μ θn a ∧ bareQOf W μ θn a < 1 := fun a => by
        unfold bareQOf
        have b1 := logisticResidual_bounds (bareChannelLogit W θn a (μ a))
        have b2 := logisticResidual_bounds (-bareChannelLogit W θn a (-μ a))
        exact ⟨by linarith, by linarith⟩
      have hsec_bds := (W.symSecant_regularity z_2 z_2).1
      have hrms_n := bareBuildParam_rms_bound W z_2 hd hm hK hKm μ (σ_out := σ_out) hR_mu hσ_1 hσ_hid h10σ
        hρ0 hc_lr hm_div_2K hμ_orth ω hω (decide (1 ≤ n))
        (bareAlphaCoord hKm R_mu μ θ_0 θn) (bareGammaCoord hKm θ_0 θn) (bareVCoord hKm θ_0 θn) hα_n hγ_n
        (fun hnt => (h0_n (by simp at hnt; omega)).2.1)
      have hc_ub_n : ∀ (l : Fin (k + 2)) (a : Fin r_task),
          |bareCProjOf W hKm θ_0 μ θn l a| ≤ C_p_of l.val := fun l a => by
        have hr := hrms_n l a; rw [← hrep_n] at hr
        unfold bareCProjOf; dsimp [C_p_of]
        let Δh_l : Fin m → ℝ := fun j =>
          (bareHiddenTrace W θn (μ a) l j - bareHiddenTrace W θn (-μ a) l j) / 2
        have hΔh_vn : vecNorm Δh_l ≤
            bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val * Real.sqrt (m : ℝ) := by
          have hrew : Δh_l = (1 / 2 : ℝ) • (bareHiddenTrace W θn (μ a) l - fun _ => W.σ z_2) +
              (-(1 / 2 : ℝ)) • (bareHiddenTrace W θn (-μ a) l - fun _ => W.σ z_2) := by
            ext j; simp [Δh_l]; ring
          rw [hrew]
          have ht := vecNorm_add_le
            ((1 / 2 : ℝ) • (bareHiddenTrace W θn (μ a) l - fun _ => W.σ z_2))
            ((-(1 / 2 : ℝ)) • (bareHiddenTrace W θn (-μ a) l - fun _ => W.σ z_2))
          rw [vecNorm_smul_real, vecNorm_smul_real, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          linarith [hr.1, hr.2]
        have hs_vn : vecNorm (bareAntipodalFAFrame hKm θ_0 l a) = Real.sqrt (2 * (K : ℝ)) := by
          unfold vecNorm bareAntipodalFAFrame; congr 1
          simpa [vecNormSq, dotProduct, sq] using
            antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 l) a a
        have hdot : |bareAntipodalFAFrame hKm θ_0 l a ⬝ᵥ Δh_l| ≤
            Real.sqrt (2 * (K : ℝ)) *
              (bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val * Real.sqrt (m : ℝ)) := by
          have hcs1 : |bareAntipodalFAFrame hKm θ_0 l a ⬝ᵥ Δh_l| ≤
              vecNorm (bareAntipodalFAFrame hKm θ_0 l a) * vecNorm Δh_l := by
            rw [abs_le]; refine ⟨?_, dotProduct_le_vecNorm_mul _ _⟩
            have hn := dotProduct_le_vecNorm_mul (-bareAntipodalFAFrame hKm θ_0 l a) Δh_l
            have hvn : vecNorm (-bareAntipodalFAFrame hKm θ_0 l a) =
                vecNorm (bareAntipodalFAFrame hKm θ_0 l a) := by unfold vecNorm vecNormSq; simp
            rw [neg_dotProduct, hvn] at hn; linarith
          rw [hs_vn] at hcs1
          exact hcs1.trans (mul_le_mul_of_nonneg_left hΔh_vn (Real.sqrt_nonneg _))
        rw [abs_mul, abs_of_pos (one_div_pos.mpr h2K_pos)]
        change (1 / (2 * (K : ℝ))) * |bareAntipodalFAFrame hKm θ_0 l a ⬝ᵥ Δh_l| ≤ _
        have hsqrt2K : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr h2K_pos
        have hrt_ratio : Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)) ≤
            2 * Real.sqrt ((r_task : ℝ) / ρ_out) := by
          rw [← Real.sqrt_div hm_pos.le]; refine (Real.sqrt_le_sqrt hm_div_2K).trans_eq ?_
          rw [show 4 * (r_task : ℝ) / ρ_out = (2 : ℝ) ^ 2 * ((r_task : ℝ) / ρ_out) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
        calc (1 / (2 * (K : ℝ))) * |bareAntipodalFAFrame hKm θ_0 l a ⬝ᵥ Δh_l|
            ≤ (1 / (2 * (K : ℝ))) * (Real.sqrt (2 * (K : ℝ)) *
                (bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val * Real.sqrt (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hdot (by positivity)
          _ = (Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) *
                bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val := by
              nth_rw 1 [← Real.sq_sqrt h2K_pos.le]
              field_simp [hsqrt2K.ne']
          _ ≤ 2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
                bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val :=
              mul_le_mul_of_nonneg_right hrt_ratio
                (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr l.val).le
      refine ⟨hrep1, ?_, ?_, ?_, fun h => absurd h (Nat.succ_ne_zero n),
        fun a => by rw [hstep1]; exact bareAlphaCoord_buildParam W z_2 hK hKm μ hR_mu hμ_orth θ_0 true _ _ _ a,
        fun l a => by rw [hstep1]; exact bareGammaCoord_buildParam W z_2 hK hKm μ θ_0 true _ _ _ l a,
        fun a => by rw [hstep1]; exact bareVCoord_buildParam W z_2 hK hKm μ θ_0 true _ _ _ a⟩
      · intro a; rw [hα_s a]; split_ifs with hlt
        · refine ⟨add_nonneg (hα_n a).1 (mul_nonneg (mul_nonneg hη0.le (hq_bds a).1.le) hsec_bds.1), ?_⟩
          have hα_lt : bareAlphaCoord hKm R_mu μ θ_0 θn a < W.h / R_mu ^ 2 := by
            by_contra hge; push Not at hge
            have hge_c := bareBuildParam_peel_layer0 W z_2 hd hK hKm μ (σ_hid := σ_hid) (σ_out := σ_out)
              hR_mu hσ_1 hμ_orth ω (decide (1 ≤ n))
              (bareAlphaCoord hKm R_mu μ θ_0 θn) (bareGammaCoord hKm θ_0 θn) (bareVCoord hKm θ_0 θn) a hge
            dsimp only [θn] at hge_c; rw [← hrep_n] at hge_c; linarith [hgap, hσ_1_q]
          have h1 : η * bareQOf W μ θn a ≤ c_lr :=
            (mul_le_mul hη_max (hq_bds a).2.le (hq_bds a).1.le hc_lr.le).trans_eq (mul_one c_lr)
          have hst : (η * bareQOf W μ θn a) * symSecant W.σ W.h z_2 ≤ c_lr * W.L_σ :=
            mul_le_mul h1 hsec_bds.2 hsec_bds.1 hc_lr.le
          dsimp [α_cap]; linarith
        · exact ⟨by linarith [(hα_n a).1], by linarith [(hα_n a).2]⟩
      · intro l a; rw [hγ_s l a]; split_ifs with hg
        · have hc_nn : 0 ≤ bareCProjOf W hKm θ_0 μ θn l.castSucc a := by
            linarith [hg.1 l.castSucc le_rfl, hΔ_pos]
          refine ⟨add_nonneg (hγ_n l a).1 (mul_nonneg (mul_nonneg
            (mul_nonneg hη0.le (hq_bds a).1.le) hsec_bds.1) hc_nn), ?_⟩
          have hγ_lt : bareGammaCoord hKm θ_0 θn l a ≤ 4 * W.h / (3 * Δ_star) := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · rw [(h0_n rfl).2.1 l a]; have := W.hh_pos; positivity
            · by_contra hgt; push Not at hgt
              have hdec : decide (1 ≤ n) = true := decide_eq_true hn_pos
              have hc_prev_b : (3 / 4) * Δ_star ≤
                  bareCProjOf W hKm θ_0 μ (bareBuildParam W z_2 hKm μ θ_0 true
                    (bareAlphaCoord hKm R_mu μ θ_0 θn) (bareGammaCoord hKm θ_0 θn)
                    (bareVCoord hKm θ_0 θn)) l.castSucc a := by
                rw [← hdec, ← hrep_n]; exact hg.1 l.castSucc le_rfl
              have hge_next := bareBuildParam_peel_upper W z_2 hd hm hK hKm μ (σ_out := σ_out) hR_mu hσ_1
                hσ_hid h10σ hρ0 hc_lr hm_div_2K hμ_orth ω hω
                (bareAlphaCoord hKm R_mu μ θ_0 θn) (bareGammaCoord hKm θ_0 θn) (bareVCoord hKm θ_0 θn)
                hα_n hγ_n l a hc_prev_b hgt.le
              dsimp only [θn] at hge_next; rw [← hdec, ← hrep_n] at hge_next
              linarith [hg.2, hgap, hσ_peel]
          have hq1 : η * bareQOf W μ θn a ≤ c_lr :=
            (mul_le_mul hη_max (hq_bds a).2.le (hq_bds a).1.le hc_lr.le).trans_eq (mul_one c_lr)
          have h1 : (η * bareQOf W μ θn a) * symSecant W.σ W.h z_2 ≤ c_lr * W.L_σ :=
            mul_le_mul hq1 hsec_bds.2 hsec_bds.1 hc_lr.le
          have hst := mul_le_mul h1 ((le_abs_self _).trans (hc_ub_n l.castSucc a)) hc_nn
            (by have := W.hL_pos; positivity)
          exact add_le_add hγ_lt hst
        · exact ⟨by linarith [(hγ_n l a).1], by linarith [(hγ_n l a).2]⟩
      · intro a; rw [hv_s a]; split_ifs with hg
        · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · exfalso; exact not_le_of_gt (hc0_lt a) (hg.1 0)
          · let top := Fin.last (k + 1)
            have hc_top_ge := hg.1 top
            have hc_top_nn : 0 ≤ bareCProjOf W hKm θ_0 μ θn top a := by linarith
            refine ⟨add_nonneg (hv_n a).1 (mul_nonneg (mul_nonneg hη0.le (hq_bds a).1.le) hc_top_nn), ?_⟩
            have hdec : decide (1 ≤ n) = true := decide_eq_true hn_pos
            let Δh_top : Fin m → ℝ := fun j =>
              (bareHiddenTrace W θn (μ a) top j - bareHiddenTrace W θn (-μ a) top j) / 2
            have htop_eval : ∀ x : Fin d → ℝ,
                evalM2Hidden W.σ (bareFullHiddenStack θn) x = bareHiddenTrace W θn x top := fun x => by
              unfold bareHiddenTrace bareFullHiddenStack; simp only [evalM2Hidden]
              exact (bareUpperTrace_last_eq_evalM2Hidden W θn.W_hid θn.b_hid _).symm
            have hbo_eq : θn.b_out a = -(1 / 2) * ∑ j : Fin m, θn.W_out a j *
                (bareHiddenTrace W θn (μ a) top j + bareHiddenTrace W θn (-μ a) top j) := by
              dsimp [θn]; rw [hrep_n, hdec]; rfl
            have hwo_eq : ∀ j : Fin m, θn.W_out a j = θ_0.W_out a j +
                (bareVCoord hKm θ_0 θn a / (2 * (K : ℝ))) * bareAntipodalFAFrame hKm θ_0 top a j := by
              intro j; dsimp [θn]; nth_rw 1 [hrep_n]; rfl
            have hdot_fp : bareChannelLogit W θn a (μ a) = θn.W_out a ⬝ᵥ Δh_top := by
              unfold bareChannelLogit evalM2MLP; rw [htop_eval, hbo_eq]
              simp only [dotProduct, Δh_top]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            have hfp : bareChannelLogit W θn a (μ a) =
                (θ_0.W_out a ⬝ᵥ Δh_top) + bareVCoord hKm θ_0 θn a * bareCProjOf W hKm θ_0 μ θn top a := by
              rw [hdot_fp]; simp only [dotProduct, hwo_eq, add_mul, Finset.sum_add_distrib]; congr 1
              unfold bareCProjOf; simp only [Finset.mul_sum, Δh_top]
              exact Finset.sum_congr rfl fun _ _ => by ring
            have hfn : bareChannelLogit W θn a (-μ a) = -bareChannelLogit W θn a (μ a) := by
              have h2 : bareChannelLogit W θn a (-μ a) = -(θn.W_out a ⬝ᵥ Δh_top) := by
                unfold bareChannelLogit evalM2MLP; rw [htop_eval, hbo_eq]
                simp only [dotProduct, Δh_top]; rw [Finset.mul_sum, ← Finset.sum_add_distrib,
                  ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [hdot_fp, h2]
            have hloss_sym := hg.2; rw [hfn] at hloss_sym
            have hf_lt := (residual_and_logit_of_sym_loss_gt (half_pos hε0) hloss_sym).2
            rw [show 1 / (ε_goal / 2) = 2 / ε_goal by field_simp [hε0.ne']] at hf_lt
            have hr_top := hrms_n top a; rw [← hrep_n] at hr_top
            have hBtop := hB_le_tot top.val (by dsimp [top]; omega)
            have hΔh_vn : vecNorm Δh_top ≤ B_tot * Real.sqrt (m : ℝ) := by
              have hrew : Δh_top = (1 / 2 : ℝ) • (bareHiddenTrace W θn (μ a) top - fun _ => W.σ z_2) +
                  (-(1 / 2 : ℝ)) • (bareHiddenTrace W θn (-μ a) top - fun _ => W.σ z_2) := by
                ext j; simp [Δh_top]; ring
              rw [hrew]
              have ht := vecNorm_add_le
                ((1 / 2 : ℝ) • (bareHiddenTrace W θn (μ a) top - fun _ => W.σ z_2))
                ((-(1 / 2 : ℝ)) • (bareHiddenTrace W θn (-μ a) top - fun _ => W.σ z_2))
              rw [vecNorm_smul_real, vecNorm_smul_real, abs_neg,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
              nlinarith [hr_top.1, hr_top.2, hBtop, Real.sqrt_nonneg (m : ℝ)]
            have hwo0_lb : -(σ_out * Real.sqrt (m : ℝ) * B_tot) ≤ θ_0.W_out a ⬝ᵥ Δh_top := by
              have hn := dotProduct_le_vecNorm_mul (-θ_0.W_out a) Δh_top
              have hvn : vecNorm (-θ_0.W_out a) = σ_out := by
                rw [show vecNorm (-θ_0.W_out a) = vecNorm (θ_0.W_out a) by unfold vecNorm vecNormSq; simp,
                  hWo0_vn a]
              rw [neg_dotProduct, hvn] at hn
              have hm_wo : σ_out * vecNorm Δh_top ≤ σ_out * Real.sqrt (m : ℝ) * B_tot :=
                (mul_le_mul_of_nonneg_left hΔh_vn hσ_out.le).trans_eq (by ring)
              linarith
            have hv_ub : bareVCoord hKm θ_0 θn a ≤
                (2 / ε_goal + σ_out * Real.sqrt (m : ℝ) * B_tot) / ((3 / 4) * Δ_star) := by
              rw [le_div_iff₀ (by positivity)]
              linarith [mul_le_mul_of_nonneg_left hc_top_ge (hv_n a).1, hfp, hf_lt, hwo0_lb]
            have hc_top_ub : bareCProjOf W hKm θ_0 μ θn top a ≤
                2 * Real.sqrt ((r_task : ℝ) / ρ_out) * B_tot :=
              ((le_abs_self _).trans (hc_ub_n top a)).trans
                (mul_le_mul_of_nonneg_left hBtop (by positivity))
            have hq1 : η * bareQOf W μ θn a ≤ c_lr :=
              (mul_le_mul hη_max (hq_bds a).2.le (hq_bds a).1.le hc_lr.le).trans_eq (mul_one c_lr)
            have hstep_v : (η * bareQOf W μ θn a) * bareCProjOf W hKm θ_0 μ θn top a ≤
                c_lr * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) * B_tot) :=
              mul_le_mul hq1 hc_top_ub hc_top_nn hc_lr.le
            dsimp [V_cap, bareReadoutCap]; exact add_le_add hv_ub hstep_v
        · exact ⟨by linarith [(hv_n a).1], by linarith [(hv_n a).2]⟩
  obtain ⟨hrep_t, hα_t, hγ_t, hv_t, h0_t, hα_st, hγ_st, hv_st⟩ := hind t
  exact ⟨hc0_lt, hrep_t, hα_t, hγ_t, hv_t, h0_t, hα_st, hγ_st, hv_st⟩

end
end Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates
