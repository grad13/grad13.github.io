module

public import Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates

/-!
# `Paper.Library.BareRandomInit.Trajectory.BarePeelingState` — Residual Floor & Non-Circular Trajectory State

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0` concrete activation tokens, `0` Gronwall/LONO)
uniform Cross-Entropy residual floor (`bareResidualFloor`) and non-circular `Nat`-inductive trajectory
representation, uniform coordinate caps, and exact 1-step recurrences (`bareTraj_state_and_step`).
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BarePeelingState
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual binaryLogisticLoss)
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze (logisticResidual_bounds logisticResidual_anti)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates

noncomputable section
set_option autoImplicit false

/-- Uniform positive Cross-Entropy residual floor `q_floor > 0` across the entire trajectory. -/
def bareResidualFloor (W : OrderKJetMotherWavelet) (_z_2 : ℝ) (k r_task m : ℕ)
    (R_mu σ_1 σ_out ρ_out ε_goal c_lr : ℝ) : ℝ :=
  let B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  let V_cap := bareReadoutCap W k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr
  logisticResidual ((σ_out + V_cap) * B_tot * Real.sqrt (m : ℝ))

/-- **Non-Circular `Nat`-Inductive Trajectory Representation, Caps & 1-Step Recurrences**. -/
theorem bareTraj_state_and_step (W : OrderKJetMotherWavelet) {z_star : ℝ}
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
    let q_fl := bareResidualFloor W z_2 k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr
    (∀ a : Fin r_task, bareCProjOf W hKm θ_0 μ θ_0 0 a < (3 / 4) * Δ_star) ∧
    traj t = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t)) α_t γ_t v_t ∧
    (∀ a, 0 ≤ α_t a ∧ α_t a ≤ W.h / R_mu ^ 2 + c_lr * W.L_σ) ∧
    (∀ l a, 0 ≤ γ_t l a ∧
      γ_t l a ≤ 4 * W.h / (3 * Δ_star) +
        c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val)) ∧
    (∀ a, 0 ≤ v_t a ∧ v_t a ≤ bareReadoutCap W k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr) ∧
    (0 < q_fl ∧ ∀ a, q_fl ≤ bareQOf W μ (traj t) a) ∧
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
  intro z_2 Δ_star θ_0 traj α_t γ_t v_t q_fl
  obtain ⟨hc0_lt, hrep_t, hα_t, hγ_t, hv_t, h0_t, hα_st, hγ_st, hv_st⟩ :=
    bareTraj_coords_ind W hz_star hd hm hK hKm μ hR_mu hμ_orth hσ_1 hσ_1_small hσ_hid hσ_hid_cap
      hσ_out hρ0 hm_div_2K hε0 hc_lr hη0 hη_max ω hω t
  have hrep_t' : traj t = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t)) α_t γ_t v_t := hrep_t
  have hv_t' : ∀ a, 0 ≤ v_t a ∧
      v_t a ≤ bareReadoutCap W k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr := hv_t
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  set B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  have hB_le_tot : ∀ n < k + 2, bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n ≤ B_tot :=
    fun n hn => Finset.single_le_sum
      (fun j _ => (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr j).le)
      (Finset.mem_range.mpr hn)
  have hBtot_pos : 0 < B_tot := lt_of_lt_of_le
    (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr 0) (hB_le_tot 0 (by omega))
  have h10σ : 10 * σ_hid ≤ 1 := by
    have := hσ_hid_cap.trans (min_le_left _ _); linarith
  have hWo0_vn : ∀ a : Fin r_task, vecNorm (θ_0.W_out a) = σ_out := fun a => by
    unfold vecNorm; change Real.sqrt (vecNormSq (radRow σ_out (ω.2.2 a))) = σ_out
    rw [radRow_normSq hm, Real.sqrt_sq hσ_out.le]
  set V_cap := bareReadoutCap W k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr
  have hq_fl_pos : 0 < q_fl := (logisticResidual_bounds _).1
  have hq_fl_le : ∀ a : Fin r_task, q_fl ≤ bareQOf W μ (traj t) a := fun a => by
    have hrms_raw := bareBuildParam_rms_bound W z_2 hd hm hK hKm μ (σ_out := σ_out) hR_mu hσ_1
      hσ_hid h10σ hρ0 hc_lr hm_div_2K hμ_orth ω hω (decide (1 ≤ t)) α_t γ_t v_t hα_t hγ_t
      (fun hnt => (h0_t (by simp at hnt; omega)).2.1) (Fin.last (k + 1)) a
    have hrms : vecNorm (bareHiddenTrace W (traj t) (μ a) (Fin.last (k + 1)) - fun _ => W.σ z_2) ≤
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr (Fin.last (k + 1)).val * Real.sqrt (m : ℝ) ∧
        vecNorm (bareHiddenTrace W (traj t) (-μ a) (Fin.last (k + 1)) - fun _ => W.σ z_2) ≤
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr (Fin.last (k + 1)).val * Real.sqrt (m : ℝ) := by
      rw [hrep_t']; exact hrms_raw
    have hBl := hB_le_tot (Fin.last (k + 1)).val (by simp)
    have htop_ev : ∀ y : Fin d → ℝ,
        evalM2Hidden W.σ (bareFullHiddenStack (traj t)) y =
          bareHiddenTrace W (traj t) y (Fin.last (k + 1)) := fun y => by
      unfold bareHiddenTrace bareFullHiddenStack; simp only [evalM2Hidden]
      exact (bareUpperTrace_last_eq_evalM2Hidden W _ _ _).symm
    have hwo_vn : vecNorm ((traj t).W_out a) ≤ σ_out + V_cap := by
      have hrew : (traj t).W_out a = θ_0.W_out a +
          (v_t a / (2 * (K : ℝ))) • bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a := by
        ext j; nth_rw 1 [hrep_t']; rfl
      rw [hrew]; refine (vecNorm_add_le _ _).trans ?_; rw [hWo0_vn a]
      have hs_vn : vecNorm (bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a) =
          Real.sqrt (2 * (K : ℝ)) := by
        unfold vecNorm bareAntipodalFAFrame; congr 1
        simpa [vecNormSq, dotProduct, sq] using
          antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 (Fin.last (k + 1))) a a
      rw [vecNorm_smul_real, hs_vn, abs_of_nonneg (div_nonneg (hv_t' a).1 h2K_pos.le)]
      have h2K_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (K : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK])
      have h1 : (v_t a / (2 * (K : ℝ))) * Real.sqrt (2 * (K : ℝ)) =
          v_t a / Real.sqrt (2 * (K : ℝ)) := by
        have hsqrt2K : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr h2K_pos
        nth_rw 1 [← Real.sq_sqrt h2K_pos.le]; field_simp [hsqrt2K.ne']
      rw [h1]; linarith [div_le_self (hv_t' a).1 h2K_ge1, (hv_t' a).2]
    have hlog_bd : ∀ x ∈ ({μ a, -μ a} : Set (Fin d → ℝ)),
        |bareChannelLogit W (traj t) a x| ≤ (σ_out + V_cap) * B_tot * Real.sqrt (m : ℝ) := fun x hx => by
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · set δh0 : Fin m → ℝ := bareHiddenTrace W (traj 0) x (Fin.last (k + 1)) - fun _ => W.σ z_2
        have hrew : bareChannelLogit W (traj 0) a x = θ_0.W_out a ⬝ᵥ δh0 := by
          unfold bareChannelLogit evalM2MLP; rw [htop_ev]
          dsimp [δh0, traj, bareRandomFACESGDTraj, θ_0, barePureRandomInit, dotProduct]
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        have hx_vn : vecNorm δh0 ≤ B_tot * Real.sqrt (m : ℝ) := by
          rcases hx with rfl | rfl
          · exact hrms.1.trans (mul_le_mul_of_nonneg_right hBl (Real.sqrt_nonneg _))
          · exact hrms.2.trans (mul_le_mul_of_nonneg_right hBl (Real.sqrt_nonneg _))
        have hcs : |θ_0.W_out a ⬝ᵥ δh0| ≤ σ_out * (B_tot * Real.sqrt (m : ℝ)) := by
          rw [← hWo0_vn a, abs_le]
          refine ⟨?_, (dotProduct_le_vecNorm_mul (θ_0.W_out a) δh0).trans
            (mul_le_mul_of_nonneg_left hx_vn (vecNorm_nonneg _))⟩
          have hn := dotProduct_le_vecNorm_mul (-θ_0.W_out a) δh0
          have hvn : vecNorm (-θ_0.W_out a) = vecNorm (θ_0.W_out a) := by
            unfold vecNorm vecNormSq; simp
          rw [neg_dotProduct, hvn] at hn
          linarith [mul_le_mul_of_nonneg_left hx_vn (vecNorm_nonneg (θ_0.W_out a))]
        have hV_nn : 0 ≤ V_cap := (hv_t' a).1.trans (hv_t' a).2
        exact hcs.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV_nn)
          (mul_nonneg hBtot_pos.le (Real.sqrt_nonneg (m : ℝ)))).trans_eq (by ring))
      · have hdec : decide (1 ≤ t) = true := decide_eq_true ht_pos
        have hbo : (traj t).b_out a = -(1 / 2) * ∑ j : Fin m, (traj t).W_out a j *
            (bareHiddenTrace W (traj t) (μ a) (Fin.last (k + 1)) j +
             bareHiddenTrace W (traj t) (-μ a) (Fin.last (k + 1)) j) := by rw [hrep_t', hdec]; rfl
        let Δh_t : Fin m → ℝ := fun j =>
          (bareHiddenTrace W (traj t) (μ a) (Fin.last (k + 1)) j -
           bareHiddenTrace W (traj t) (-μ a) (Fin.last (k + 1)) j) / 2
        have habs_eq : |bareChannelLogit W (traj t) a x| = |(traj t).W_out a ⬝ᵥ Δh_t| := by
          rcases hx with rfl | rfl
          · congr 1; unfold bareChannelLogit evalM2MLP; rw [htop_ev, hbo]
            simp only [dotProduct, Δh_t]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          · rw [show bareChannelLogit W (traj t) a (-μ a) = -((traj t).W_out a ⬝ᵥ Δh_t) from by
              unfold bareChannelLogit evalM2MLP; rw [htop_ev, hbo]
              simp only [dotProduct, Δh_t]
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring, abs_neg]
        rw [habs_eq]
        have hΔh_vn : vecNorm Δh_t ≤ B_tot * Real.sqrt (m : ℝ) := by
          have hrew : Δh_t =
              (1 / 2 : ℝ) • (bareHiddenTrace W (traj t) (μ a) (Fin.last (k + 1)) - fun _ => W.σ z_2) +
              (-(1 / 2 : ℝ)) • (bareHiddenTrace W (traj t) (-μ a) (Fin.last (k + 1)) - fun _ => W.σ z_2) := by
            ext j; dsimp [Δh_t]; ring
          rw [hrew]
          have ht := vecNorm_add_le
            ((1 / 2 : ℝ) • (bareHiddenTrace W (traj t) (μ a) (Fin.last (k + 1)) - fun _ => W.σ z_2))
            ((-(1 / 2 : ℝ)) • (bareHiddenTrace W (traj t) (-μ a) (Fin.last (k + 1)) - fun _ => W.σ z_2))
          rw [vecNorm_smul_real, vecNorm_smul_real, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          linarith [hrms.1, hrms.2, mul_le_mul_of_nonneg_right hBl (Real.sqrt_nonneg (m : ℝ))]
        rw [abs_le]
        have hub := (dotProduct_le_vecNorm_mul ((traj t).W_out a) Δh_t).trans
          (mul_le_mul hwo_vn hΔh_vn (vecNorm_nonneg _) (by linarith [(hv_t' a).1, (hv_t' a).2]))
        refine ⟨?_, hub.trans_eq (by ring)⟩
        have hn := dotProduct_le_vecNorm_mul (-(traj t).W_out a) Δh_t
        have hvn : vecNorm (-(traj t).W_out a) = vecNorm ((traj t).W_out a) := by
          unfold vecNorm vecNormSq; simp
        rw [neg_dotProduct, hvn] at hn
        have hlb : vecNorm ((traj t).W_out a) * vecNorm Δh_t ≤
            (σ_out + V_cap) * B_tot * Real.sqrt (m : ℝ) :=
          (mul_le_mul hwo_vn hΔh_vn (vecNorm_nonneg _)
            (by linarith [(hv_t' a).1, (hv_t' a).2])).trans_eq (by ring)
        linarith
    have hqfl_eq : q_fl = logisticResidual ((σ_out + V_cap) * B_tot * Real.sqrt (m : ℝ)) := rfl
    unfold bareQOf; rw [hqfl_eq]
    have h1 := logisticResidual_anti
      ((le_abs_self (bareChannelLogit W (traj t) a (μ a))).trans (hlog_bd (μ a) (Or.inl rfl)))
    have h2 := logisticResidual_anti
      ((neg_le_abs (bareChannelLogit W (traj t) a (-μ a))).trans (hlog_bd (-μ a) (Or.inr rfl)))
    linarith
  exact ⟨hc0_lt, hrep_t, hα_t, hγ_t, hv_t, ⟨hq_fl_pos, hq_fl_le⟩, hα_st, hγ_st, hv_st⟩

end
end Paper.Library.BareRandomInit.Trajectory.BarePeelingState
