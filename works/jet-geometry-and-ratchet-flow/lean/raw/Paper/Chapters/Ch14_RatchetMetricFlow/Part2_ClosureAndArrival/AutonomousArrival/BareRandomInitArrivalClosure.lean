module

public import Paper.Library.BareRandomInit.BareMultilayerTrajectoryClosure
public import Paper.Library.BareRandomInit.BottomUpFAPeeling
public import Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade

/-!
# Chapter 14 (Part 2): Bare Random-Initialization Cone, Peeling & CE-SGD Arrival

Monograph theorems establishing bare multilayer random-initialization cone hitting and
CE-SGD arrival, frozen-layer-1 and affine parity barriers, and random-init bottom-up
FA peeling with automatic 2-jet parity escape.
-/

@[expose] public section

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.AutonomousArrival.BareRandomInitArrivalClosure
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

noncomputable section
set_option autoImplicit false

section BareRandomTrajectory
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade
open Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.KhintchineConeGram
open Paper.Library.BareRandomInit.SquareOperatorNorm
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.BottomUpFAPeeling
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
open Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates
open Paper.Library.BareRandomInit.Trajectory.BarePeelingState
open Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze
open Paper.Library.BareRandomInit.Closure.QuadrantHealing
open Paper.Library.BareRandomInit.Closure.RandomEnsembleUnion
open Paper.Library.BareRandomInit.BareMultilayerTrajectoryClosure

/-- **Flagship Bare Multilayer Random-Init Valley-Cone Peeling & CE-SGD Arrival (`L = k + 2 ≥ 2`)**:
From `(W : OrderKJetMotherWavelet)` and `hz_star : z_star ∈ W.S_active` alone (`0` extra hypotheses
on `W.σ`, `0` manual cone-seeding, `0` BatchNorm/RMSNorm/skips, `0` Gronwall/LONO), across any bare
hidden depth `L = k + 2 ≥ 2` (`k + 1 ≥ 1` genuine `m × m` square hidden matrices) at moderate
polynomial/logarithmic finite width `m ≥ bareCriticalWidth k r_task ρ_out δ`:
1. `1 - δ ≤ unifProb (bareRandomGoodEvent σ_hid)` (`0 < δ < 1`).
2. For every `ω ∈ bareRandomGoodEvent σ_hid` and every finite step size `0 < η ≤ c_lr` (including
   arbitrarily large macro-`η` past the lazy catapult ceiling), `bareRandomFACESGDTraj` from pure
   data-blind i.i.d. Rademacher `θ_0 = barePureRandomInit` reaches `bareMultiValleyCELoss ≤ ε_goal`
   in finite steps `τ ≥ 1`, preserves `(1 - ρ_out) m` active-bulk unsaturation (`symSecant ≥ w_min`)
   across all `k + 1` square `m × m` layers for all `t ≤ τ`, peels open all `k + 2` valley cones,
   and achieves `(η, T, N)`-free extensive non-NTK Layer-1 Frobenius movement
   `frobSq ((traj τ).W₁ - θ_0.W₁) ≥ (ρ_out / 4) * m * Δ_macro² > 0`. -/
theorem OrderKJetMotherWavelet.bare_multilayer_random_init_cone_and_cesgd_arrival
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d r_task : ℕ} (hd : 0 < d) (hr_task : 1 ≤ r_task)
    (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out δ ε_goal c_lr : ℝ}
    (hR_mu : 0 < R_mu)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (hσ_1 : 0 < σ_1)
    (hσ_1_small : W.L_σ * σ_1 * R_mu ≤ W.κ_wave / (2 : ℝ) ^ (W.k_star + 1))
    (hσ_hid : 0 < σ_hid)
    (hσ_hid_cap : σ_hid ≤ bareHiddenScaleCap W k r_task R_mu σ_1 ρ_out c_lr)
    (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε_goal) (hε1 : ε_goal < Real.log 2)
    (hc_lr : 0 < c_lr)
    (hm_width : bareCriticalWidth k r_task ρ_out δ ≤ m) :
    let z_2 : ℝ := m2ActiveCenter W hz_star
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let Δ_macro : ℝ := Δ_star / (2 * W.L_σ * R_mu)
    let K_coh : ℕ := Nat.floor (ρ_out * (m : ℝ) / (4 * (r_task : ℝ)))
    (1 - δ ≤ unifProb (bareRandomGoodEvent (k := k) (m := m) (d := d) (r_task := r_task) σ_hid)) ∧
    ∃ hKm : r_task * (K_coh * 2) ≤ m,
      1 ≤ K_coh ∧
      ∀ ω : BareRandomEnsemble k m d r_task, bareRandomGoodEvent σ_hid ω →
        let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
        (bareFullHiddenStack θ_0).stackDepth = k + 2 ∧
        ∀ η : ℝ, 0 < η → η ≤ c_lr →
          let traj := bareRandomFACESGDTraj W z_2 ε_goal hKm μ η θ_0
          ∃ τ : ℕ, 1 ≤ τ ∧
            bareMultiValleyCELoss W μ (traj τ) ≤ ε_goal ∧
            (0 < (ρ_out / 4) * (m : ℝ) * Δ_macro ^ 2 ∧
              (ρ_out / 4) * (m : ℝ) * Δ_macro ^ 2 ≤ frobSq ((traj τ).W₁ - θ_0.W₁)) ∧
            (∀ (l : Fin (k + 2)) (a : Fin r_task),
              (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj τ) l a) ∧
            (∀ t ≤ τ, ∀ (l : Fin (k + 1)) (a : Fin r_task),
              let z_vec : Fin m → ℝ := fun i =>
                ((traj t).W_hid l *ᵥ bareHiddenTrace W (traj t) (μ a) l.castSucc) i + (traj t).b_hid l i
              let U_act : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => |z_vec i - z_2| ≤ r_act)
              (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) ∧
                ∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z_vec i)) := by
  classical
  have _ := hε1
  intro z_2 Δ_star w_min r_act Δ_macro K_coh
  obtain ⟨hΔ_pos, _, _, _, _, _, _⟩ := m2ActiveCenter_spec W hz_star
  have hm_pos_nat : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm_width
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hm_ge_r : 8 * (r_task : ℝ) / ρ_out ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((Nat.le_succ _).trans hm_width))
  have hm_ge_log : Real.log (2 * ((k : ℝ) + 1) / δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((Nat.le_succ _).trans hm_width))
  have hprob_good := bareRandomGoodEvent_prob (d := d) (r_task := r_task)
    hm_pos_nat hσ_hid hδ0 hδ1 hm_ge_log
  set X_coh : ℝ := ρ_out * (m : ℝ) / (4 * (r_task : ℝ))
  have hX_ge2 : 2 ≤ X_coh := by
    dsimp [X_coh]; rw [le_div_iff₀ (by positivity)]; linarith [(div_le_iff₀ hρ0).mp hm_ge_r]
  have hK_gt : X_coh / 2 ≤ (K_coh : ℝ) := by
    dsimp [K_coh]; linarith [Nat.lt_floor_add_one X_coh, hX_ge2]
  have hK_le : (K_coh : ℝ) ≤ X_coh := Nat.floor_le (by linarith)
  have hK_ge1 : 1 ≤ K_coh := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K_coh : ℝ))
  have h2rK_le_ρ : 2 * (r_task : ℝ) * (K_coh : ℝ) ≤ (ρ_out / 2) * (m : ℝ) :=
    (mul_le_mul_of_nonneg_left hK_le (by positivity)).trans_eq (by dsimp [X_coh]; field_simp [hr_pos.ne']; ring)
  have hKm : r_task * (K_coh * 2) ≤ m := by
    exact_mod_cast (show ((r_task * (K_coh * 2) : ℕ) : ℝ) ≤ (m : ℝ) by push_cast; nlinarith [h2rK_le_ρ, hρ1, hm_pos])
  have h2K_pos : (0 : ℝ) < 2 * (K_coh : ℝ) := by
    have : (0 : ℝ) < (K_coh : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK_ge1); linarith
  have hm_div_2K : (m : ℝ) / (2 * (K_coh : ℝ)) ≤ 4 * (r_task : ℝ) / ρ_out := by
    rw [div_le_iff₀ h2K_pos]
    have h1 : ρ_out * (m : ℝ) / (4 * (r_task : ℝ)) ≤ 2 * (K_coh : ℝ) := by dsimp [X_coh] at hK_gt; linarith
    calc (m : ℝ)
        = (ρ_out * (m : ℝ) / (4 * (r_task : ℝ))) * (4 * (r_task : ℝ) / ρ_out) := by
            field_simp [hr_pos.ne', hρ0.ne']
      _ ≤ (2 * (K_coh : ℝ)) * (4 * (r_task : ℝ) / ρ_out) :=
          mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4 * (r_task : ℝ) / ρ_out)
      _ = 4 * (r_task : ℝ) / ρ_out * (2 * (K_coh : ℝ)) := by ring
  refine ⟨hprob_good, hKm, hK_ge1, fun ω hω => ?_⟩
  intro θ_0
  refine ⟨bareFullHiddenStack_depth θ_0, fun η hη0 hη_max => ?_⟩
  intro traj
  have hstep_all := bareTraj_state_and_step W hz_star hd hm_pos_nat hK_ge1 hKm μ hR_mu hμ_orth
    hσ_1 hσ_1_small hσ_hid hσ_hid_cap hσ_out hρ0 hm_div_2K hε0 hc_lr hη0 hη_max ω hω
  let α_at (t : ℕ) := bareAlphaCoord hKm R_mu μ θ_0 (traj t)
  let γ_at (t : ℕ) := bareGammaCoord hKm θ_0 (traj t)
  let v_at (t : ℕ) := bareVCoord hKm θ_0 (traj t)
  obtain ⟨τ, hτ_pos, hτ_loss, hτ_peeled⟩ :=
    bareTraj_peel_freeze_and_arrive W hz_star hd hm_pos_nat hr_task hK_ge1 hKm μ hR_mu hμ_orth
      hσ_1 hσ_1_small hσ_hid hσ_hid_cap hσ_out hρ0 hm_div_2K hε0 hc_lr hη0 hη_max ω hω
  refine ⟨τ, hτ_pos, hτ_loss, ?_, hτ_peeled, ?_⟩
  · have hΔm_pos : 0 < Δ_macro := by dsimp [Δ_macro]; have := W.hL_pos; positivity
    refine ⟨by positivity, bare_layer1_frob_movement_ge W hz_star hd hr_task hK_ge1 hKm μ
      hR_mu hμ_orth hσ_1 hσ_1_small hρ0 hK_gt ω (hstep_all τ).2.1
      (fun a => ((hstep_all τ).2.2.1 a).1) (fun a => hτ_peeled 0 a)⟩
  · intro t _ht l a
    have hst_t := hstep_all t
    have hrep_t : traj t = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t))
        (α_at t) (γ_at t) (v_at t) := hst_t.2.1
    rw [hrep_t]
    exact bareBuildParam_active_bulk_unsaturation W hz_star hd hm_pos_nat hK_ge1 hKm μ
      (σ_out := σ_out) hR_mu hσ_1 hσ_hid hσ_hid_cap hρ0 hc_lr hm_div_2K h2rK_le_ρ hμ_orth ω hω
      (decide (1 ≤ t)) (α_at t) (γ_at t) (v_at t) hst_t.2.2.1 hst_t.2.2.2.1 (fun hnt => by
        have hz : t = 0 := by simp at hnt; omega
        intro l' a'; subst hz; unfold γ_at bareGammaCoord; simp [traj, bareRandomFACESGDTraj])
      l a

/-- **Necessity Converses: Frozen Null-Signal Layer-1 & Affine-Jet (`k_* < 2`) Parity Barriers**. -/
theorem bare_frozen_layer1_and_affine_parity_barriers (W : OrderKJetMotherWavelet) :
    (∀ {k m d r_task : ℕ}, 1 ≤ r_task → ∀ (μ : Fin r_task → Fin d → ℝ)
      (θ : BareMultilayerRandomParam k m d r_task),
      (∀ a : Fin r_task, θ.W₁ *ᵥ μ a = 0) →
      Real.log 2 ≤ bareMultiValleyCELoss W μ θ) ∧
    (∀ {k m : ℕ} (α z_2 : ℝ) (θ : BareMultilayerRandomParam k m 2 1),
      Real.log 2 ≤ parityLogisticRisk
        (evalM2MLP (affineAct α z_2) (bareFullHiddenStack θ) (θ.W_out 0) (θ.b_out 0))) := by
  refine ⟨fun {k m d r_task} hr_task μ θ hW1_zero => ?_, fun {k m} α z_2 θ =>
    affineAct_mlp_parity_risk_ge_log_two α z_2 (bareFullHiddenStack θ) (θ.W_out 0) (θ.b_out 0)⟩
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  unfold bareMultiValleyCELoss
  have hterm : ∀ a : Fin r_task, Real.log 2 ≤
      binaryLogisticLoss (bareChannelLogit W θ a (μ a)) (bareChannelLogit W θ a (-μ a)) := fun a => by
    have heq : bareChannelLogit W θ a (μ a) = bareChannelLogit W θ a (-μ a) := by
      have hmv : θ.W₁ *ᵥ (-μ a) = θ.W₁ *ᵥ μ a := by rw [Matrix.mulVec_neg, hW1_zero a, neg_zero]
      have hl1 : (fun j => W.σ ((θ.W₁.mulVec (-μ a)) j + θ.b₁ j)) =
          (fun j => W.σ ((θ.W₁.mulVec (μ a)) j + θ.b₁ j)) := by
        ext j; rw [hmv]
      unfold bareChannelLogit bareFullHiddenStack evalM2MLP
      simp only [evalM2Hidden, hl1]
    exact binaryLogisticLoss_ge_log_two_of_le heq.le
  calc Real.log 2 = (1 / (r_task : ℝ)) * ∑ _a : Fin r_task, Real.log 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hr_pos.ne']
    _ ≤ (1 / (r_task : ℝ)) * ∑ a : Fin r_task,
          binaryLogisticLoss (bareChannelLogit W θ a (μ a)) (bareChannelLogit W θ a (-μ a)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)

end BareRandomTrajectory

section BottomUpPeeling
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade
open Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.KhintchineConeGram
open Paper.Library.BareRandomInit.BottomUpFAPeeling

/-- **Random-Init High-Probability Bottom-Up FA Peeling & `{±1}²` Parity 2-Jet Extraction**:
From `(W : OrderKJetMotherWavelet)` and `hz_star : z_star ∈ W.S_active` alone:
1. **(High-Probability Layer-1 Cone Hit → Full-Depth FA Peeling Cascade)**: For i.i.d. Rademacher
   Layer 1 `W_1(0) = radMatrix m d σ₁ ω` (`0 < d`, `0 < σ₁`) and any input contrast `u : Fin d → ℝ`
   with `0 < vecNormSq u` and `W.h ≤ (σ₁ / √(2 d)) * vecNorm u`, with probability
   `≥ 1 - exp (- m / 24)` there exists a Layer-1 neuron `i_hit` whose initial contrast
   `g_in := (W_1(0) *ᵥ u) i_hit ≥ W.h` drives `faPeelingTraj` across all `L` hidden layers past `W.h`
   with forward wavelet contrast `≥ W.κ_wave / 2^(W.k_star - 1)` in finite steps `τ_L`.
2. **(Deterministic All-Sign Random-Init `{±1}²` Parity 2-Jet Extraction)**: At active wavelet scale
   `σ₁ = W.h / √2`, **every** Rademacher vector `ω_row : RadVec 2` extracts the exact centered 2-jet
   `∑_{k : Fin 4} paritySign k * W.σ ((radRow (W.h / √2) ω_row ⬝ᵥ parityInput k) + z_2) =
    (radSign (ω_row 0) * radSign (ω_row 1)) * jet2 W.σ W.h z_2` with non-vanishing magnitude
   `≥ W.κ_wave / 2^(W.k_star - 2) > 0` (`0` manual cone-seeding). -/
theorem OrderKJetMotherWavelet.random_init_fa_peeling_and_parity_twoJet
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (L : ℕ) {m d : ℕ} (hd : 0 < d) {σ_1 η c_fa δ : ℝ}
    (hσ_1 : 0 < σ_1) (hη : 0 < η) (hc_fa : 0 < c_fa) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (u : Fin d → ℝ) (hu : 0 < vecNormSq u)
    (hscale : W.h ≤ (σ_1 / Real.sqrt (2 * (d : ℝ))) * vecNorm u)
    (hm_cone : 24 * Real.log (1 / δ) ≤ (m : ℝ)) :
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let HitEvent : (Fin m → RadVec d) → Prop := fun ω =>
      ∃ i : Fin m, W.h ≤ (radMatrix m d σ_1 ω *ᵥ u) i
    (1 - δ ≤ unifProb HitEvent) ∧
    (∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      (∀ ω : Fin m → RadVec d, HitEvent ω →
        ∃ (i_hit : Fin m) (τ_L : ℕ),
          let traj := faPeelingTraj W z_2 η c_fa
            (faPeelingZeroHiddenInit L ((radMatrix m d σ_1 ω *ᵥ u) i_hit))
          ∀ t : ℕ, τ_L ≤ t →
            (∀ k : Fin (L + 1), W.h ≤ traj t k) ∧
            (∀ l : Fin L, Δ_star ≤ faPeelingContrast W z_2 (traj t) l))) ∧
    (∃ r₂ ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r₂ : ℝ) + 1) * W.h
      ∀ ω_row : RadVec 2,
        ∑ k : Fin 4, paritySign k *
            W.σ ((radRow (W.h / Real.sqrt 2) ω_row ⬝ᵥ parityInput k) + z_2) =
          (radSign (ω_row 0) * radSign (ω_row 1)) * jet2 W.σ W.h z_2 ∧
        W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤
          |∑ k : Fin 4, paritySign k *
            W.σ ((radRow (W.h / Real.sqrt 2) ω_row ⬝ᵥ parityInput k) + z_2)|) := by
  classical
  intro Δ_star HitEvent
  have hprob : 1 - δ ≤ unifProb HitEvent :=
    ((radMatrix_exists_cone_hit_prob (m := m) hd hσ_1 hδ0 hδ1 u hu).2 hm_cone).trans
      (unifProb_mono fun ω ⟨i, hi⟩ => ⟨i, hscale.trans hi⟩)
  obtain ⟨r₀, hr₀, hpeel_h⟩ :=
    W.bottom_up_fa_peeling_cascade hz_star L (le_refl W.h) hη hc_fa
  refine ⟨hprob, ⟨r₀, hr₀, ?_⟩, ?_⟩
  · intro z_2 ω hhit
    obtain ⟨i_hit, hi_hit⟩ := hhit
    set g_in : ℝ := (radMatrix m d σ_1 ω *ᵥ u) i_hit
    obtain ⟨_, ⟨τ_L, hτ_L⟩, _⟩ := hpeel_h
    have hmono_step : ∀ {a b : Fin (L + 1) → ℝ},
        (∀ k, 0 ≤ a k) → (∀ k, a k ≤ b k) →
        ∀ k, faPeelingStep W z_2 η c_fa a k ≤ faPeelingStep W z_2 η c_fa b k :=
      fun {a b} _ hab k => by
        refine Fin.cases (hab 0) (fun l => ?_) k
        simp only [faPeelingStep, Fin.cases_succ]
        have hm : min (a l.castSucc) W.h ≤ min (b l.castSucc) W.h :=
          min_le_min_right W.h (hab l.castSucc)
        have hcon : faPeelingContrast W z_2 a l ≤ faPeelingContrast W z_2 b l := by
          unfold faPeelingContrast
          have h1 := W.hσ_mono _ _ (by linarith : z_2 + min (a l.castSucc) W.h ≤ z_2 + min (b l.castSucc) W.h)
          have h2 := W.hσ_mono _ _ (by linarith : z_2 - min (b l.castSucc) W.h ≤ z_2 - min (a l.castSucc) W.h)
          linarith
        have hcoeff : 0 ≤ η * c_fa * symSecant W.σ W.h z_2 :=
          mul_nonneg (mul_nonneg hη.le hc_fa.le) (W.symSecant_regularity z_2 z_2).1.1
        linarith [hab l.succ, mul_le_mul_of_nonneg_left hcon hcoeff]
    have hnn_h : ∀ (t : ℕ) (k : Fin (L + 1)),
        0 ≤ faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L W.h) t k := by
      intro t; induction t with
      | zero => exact fun k => Fin.cases W.hh_pos.le (fun _ => le_rfl) k
      | succ t ih =>
          intro k
          refine (ih k).trans ?_
          refine Fin.cases le_rfl (fun l => ?_) k
          simp only [faPeelingTraj, faPeelingStep, Fin.cases_succ]
          have hm : 0 ≤ min (faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L W.h) t l.castSucc) W.h :=
            le_min (ih l.castSucc) W.hh_pos.le
          have hcon : 0 ≤ faPeelingContrast W z_2
              (faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L W.h) t) l := by
            unfold faPeelingContrast
            exact div_nonneg (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))) zero_le_two
          exact le_add_of_nonneg_right (mul_nonneg
            (mul_nonneg (mul_nonneg hη.le hc_fa.le) (W.symSecant_regularity z_2 z_2).1.1) hcon)
    have htraj_le : ∀ (t : ℕ) (k : Fin (L + 1)),
        faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L W.h) t k ≤
          faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L g_in) t k := by
      intro t; induction t with
      | zero => exact fun k => Fin.cases hi_hit (fun _ => le_rfl) k
      | succ t ih => exact hmono_step (hnn_h t) ih
    refine ⟨i_hit, τ_L, fun t ht => ?_⟩
    have hbase := hτ_L t ht
    have hk_ge : ∀ k : Fin (L + 1),
        W.h ≤ faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L g_in) t k :=
      fun k => (hbase.1 k).trans (htraj_le t k)
    refine ⟨hk_ge, fun l => ?_⟩
    have hcon_eq : faPeelingContrast W z_2
        (faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L g_in) t) l =
        faPeelingContrast W z_2
          (faPeelingTraj W z_2 η c_fa (faPeelingZeroHiddenInit L W.h) t) l := by
      unfold faPeelingContrast
      rw [min_eq_right (hk_ge l.castSucc), min_eq_right (hbase.1 l.castSucc)]
    rw [hcon_eq]; exact hbase.2 l
  · obtain ⟨r₂, hr₂_mem, hr₂_bd⟩ :=
      jetK_le_pow_two_mul_exists_jet2 W.σ W.h (W.k_star - 2) z_star
    rw [Nat.sub_add_cancel W.hk_ge_two] at hr₂_bd
    have hr₂_le : r₂ ≤ W.k_star - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂_mem)
    refine ⟨r₂, hr₂_le, ?_⟩
    intro z_2 ω_row
    have hscale_half : (W.h / Real.sqrt 2) / Real.sqrt (2 : ℝ) = W.h / 2 := by
      rw [div_div, Real.mul_self_sqrt zero_le_two]
    have hparity_eq : ∑ k : Fin 4, paritySign k *
          W.σ ((radRow (W.h / Real.sqrt 2) ω_row ⬝ᵥ parityInput k) + z_2) =
        (radSign (ω_row 0) * radSign (ω_row 1)) * jet2 W.σ W.h z_2 := by
      simp only [Fin.sum_univ_four, dotProduct, Fin.sum_univ_two]
      dsimp [paritySign, parityInput, radRow]
      simp only [hscale_half]
      cases ω_row 0 <;> cases ω_row 1 <;> (dsimp [radSign]; unfold jet2; ring_nf)
    refine ⟨hparity_eq, ?_⟩
    rw [hparity_eq, abs_mul]
    have hsign_abs : |radSign (ω_row 0) * radSign (ω_row 1)| = 1 := by
      cases ω_row 0 <;> cases ω_row 1 <;> norm_num [radSign]
    rw [hsign_abs, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 2)), mul_comm]
    exact (W.hactive_floor z_star hz_star).trans hr₂_bd

end BottomUpPeeling

end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.AutonomousArrival.BareRandomInitArrivalClosure
