module

public import Paper.Library.BareRandomInit.Trajectory.BarePeelingState

/-!
# `Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze` — Stage-1 Peeling, Freeze & Stage-2 Arrival

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0` concrete activation tokens, `0` Gronwall/LONO)
finite-step bottom-up peeling and post-peeling hidden freeze (`bareTraj_peel_and_freeze`) and Stage-2
frozen-hidden readout arrival across all valleys (`bareTraj_peel_freeze_and_arrive`).
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze (binaryLogisticLoss_sym_anti first_hit_of_bounded_step)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates
open Paper.Library.BareRandomInit.Trajectory.BarePeelingState

noncomputable section
set_option autoImplicit false

/-- **Stage-1 Bottom-Up Peeling & Post-Peeling Hidden Freeze**. -/
theorem bareTraj_peel_and_freeze (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active)
    {k m d r_task K : ℕ} (hd : 0 < d) (hm : 0 < m) (hr_task : 1 ≤ r_task) (hK : 1 ≤ K)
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
    (ω : BareRandomEnsemble k m d r_task) (hω : bareRandomGoodEvent σ_hid ω) :
    let z_2 := m2ActiveCenter W hz_star
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    let traj := bareRandomFACESGDTraj W z_2 ε_goal hKm μ η θ_0
    let α_at (t : ℕ) := bareAlphaCoord hKm R_mu μ θ_0 (traj t)
    let γ_at (t : ℕ) := bareGammaCoord hKm θ_0 (traj t)
    ∃ t_peel : ℕ, 1 ≤ t_peel ∧
      (∀ (a : Fin r_task) (l : Fin (k + 2)),
        (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t_peel) l a) ∧
      (∀ _s : ℕ,
        α_at (t_peel + _s) = α_at t_peel ∧
        γ_at (t_peel + _s) = γ_at t_peel ∧
        (traj (t_peel + _s)).W₁ = (traj t_peel).W₁ ∧
        (traj (t_peel + _s)).b₁ = (traj t_peel).b₁ ∧
        (traj (t_peel + _s)).W_hid = (traj t_peel).W_hid ∧
        (traj (t_peel + _s)).b_hid = (traj t_peel).b_hid ∧
        (∀ (a : Fin r_task) (l : Fin (k + 2)),
          bareCProjOf W hKm θ_0 μ (traj (t_peel + _s)) l a =
            bareCProjOf W hKm θ_0 μ (traj t_peel) l a)) := by
  classical
  intro z_2 Δ_star θ_0 traj α_at γ_at
  obtain ⟨hΔ_pos, hw_pos, _, _, _, hsec_z2, _⟩ := m2ActiveCenter_spec W hz_star
  have hstep_all := bareTraj_state_and_step W hz_star hd hm hK hKm μ hR_mu hμ_orth
    hσ_1 hσ_1_small hσ_hid hσ_hid_cap hσ_out hρ0 hm_div_2K hε0 hc_lr hη0 hη_max ω hω
  set w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  have hw_min_pos : 0 < w_min := hw_pos
  have hsec_w : w_min ≤ symSecant W.σ W.h z_2 := hsec_z2
  set q_fl := bareResidualFloor W z_2 k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr
  have hq_fl_pos : 0 < q_fl := (hstep_all 0).2.2.2.2.2.1.1
  have hq_ge : ∀ (t : ℕ) (a : Fin r_task), q_fl ≤ bareQOf W μ (traj t) a :=
    fun t a => (hstep_all t).2.2.2.2.2.1.2 a
  have hα_step : ∀ (t : ℕ) (a : Fin r_task), α_at (t + 1) a = α_at t a +
      if bareCProjOf W hKm θ_0 μ (traj t) 0 a < (3 / 4) * Δ_star then
        η * bareQOf W μ (traj t) a * symSecant W.σ W.h z_2 else 0 :=
    fun t a => (hstep_all t).2.2.2.2.2.2.1 a
  have hγ_step : ∀ (t : ℕ) (l : Fin (k + 1)) (a : Fin r_task), γ_at (t + 1) l a = γ_at t l a +
      if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t) j a) ∧
          bareCProjOf W hKm θ_0 μ (traj t) l.succ a < (3 / 4) * Δ_star then
        η * bareQOf W μ (traj t) a * symSecant W.σ W.h z_2 *
          bareCProjOf W hKm θ_0 μ (traj t) l.castSucc a else 0 :=
    fun t l a => (hstep_all t).2.2.2.2.2.2.2.1 l a
  let PeelRem (t : ℕ) : Prop := ¬ ∀ (a : Fin r_task) (l : Fin (k + 2)),
    (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t) l a
  let Φ_peel (t : ℕ) : ℝ := ∑ a : Fin r_task, (α_at t a + ∑ l : Fin (k + 1), γ_at t l a)
  set δ_peel : ℝ := min (η * q_fl * w_min) (η * q_fl * w_min * ((3 / 4) * Δ_star))
  have hδ_peel_pos : 0 < δ_peel := lt_min (by positivity) (by positivity)
  have hΦ0 : 0 ≤ Φ_peel 0 := Finset.sum_nonneg fun a _ =>
    add_nonneg ((hstep_all 0).2.2.1 a).1 (Finset.sum_nonneg fun l _ => ((hstep_all 0).2.2.2.1 l a).1)
  set α_cap := W.h / R_mu ^ 2 + c_lr * W.L_σ
  let γ_cap_of (n : ℕ) := 4 * W.h / (3 * Δ_star) +
    c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
      bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n)
  set Φ_cap : ℝ := (r_task : ℝ) * (α_cap + ∑ l : Fin (k + 1), γ_cap_of l.val)
  obtain ⟨t_peel, ht_peel_done, _⟩ := first_hit_of_bounded_step PeelRem Φ_peel hΦ0 hδ_peel_pos
    (fun t hrem => by
      have hst := hstep_all t
      have hcap : Φ_peel t ≤ Φ_cap := by
        dsimp [Φ_peel, Φ_cap]
        calc ∑ a : Fin r_task, (α_at t a + ∑ l : Fin (k + 1), γ_at t l a)
            ≤ ∑ _a : Fin r_task, (α_cap + ∑ l : Fin (k + 1), γ_cap_of l.val) :=
              Finset.sum_le_sum fun a _ => add_le_add (hst.2.2.1 a).2
                (Finset.sum_le_sum fun l _ => (hst.2.2.2.1 l a).2)
          _ = (r_task : ℝ) * (α_cap + ∑ l : Fin (k + 1), γ_cap_of l.val) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine ⟨hcap, ?_⟩
      dsimp [PeelRem] at hrem; push Not at hrem; obtain ⟨a₀, l_bad, hl_bad⟩ := hrem
      have hfirst : (bareCProjOf W hKm θ_0 μ (traj t) 0 a₀ < (3 / 4) * Δ_star) ∨
          ∃ l : Fin (k + 1),
            (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t) j a₀) ∧
            bareCProjOf W hKm θ_0 μ (traj t) l.succ a₀ < (3 / 4) * Δ_star := by
        by_cases h0 : bareCProjOf W hKm θ_0 μ (traj t) 0 a₀ < (3 / 4) * Δ_star
        · exact Or.inl h0
        · right
          let P_bad (n : ℕ) : Prop := ∃ h : n < k + 2,
            bareCProjOf W hKm θ_0 μ (traj t) ⟨n, h⟩ a₀ < (3 / 4) * Δ_star
          have hex_n : ∃ n : ℕ, P_bad n := ⟨l_bad.val, l_bad.isLt, hl_bad⟩
          let n_min := Nat.find hex_n
          obtain ⟨hn_lt, hn_bad⟩ := Nat.find_spec hex_n
          have hn_pos : 0 < n_min := by
            by_contra hle0; have hz : n_min = 0 := by omega
            have hfin0 : (⟨n_min, hn_lt⟩ : Fin (k + 2)) = 0 := Fin.ext hz
            rw [hfin0] at hn_bad; exact h0 hn_bad
          refine ⟨⟨n_min - 1, by omega⟩, fun j hj => ?_, ?_⟩
          · by_contra hlt_j; push Not at hlt_j
            have hj_le : j.val ≤ n_min - 1 := hj
            exact Nat.find_min hex_n (by omega : j.val < n_min) ⟨j.isLt, hlt_j⟩
          · have hfin : (⟨n_min - 1, by omega⟩ : Fin (k + 1)).succ = ⟨n_min, hn_lt⟩ :=
              Fin.ext (by simp; omega)
            rw [hfin]; exact hn_bad
      have hα_mono : ∀ a, α_at t a ≤ α_at (t + 1) a := fun a => by
        rw [hα_step t a]; split_ifs
        · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hη0.le
            (hq_fl_pos.le.trans (hq_ge t a))) (W.symSecant_regularity z_2 z_2).1.1)
        · rw [add_zero]
      have hγ_mono : ∀ l a, γ_at t l a ≤ γ_at (t + 1) l a := fun l a => by
        rw [hγ_step t l a]; split_ifs with hg
        · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg hη0.le
            (hq_fl_pos.le.trans (hq_ge t a))) (W.symSecant_regularity z_2 z_2).1.1)
            (by linarith [hg.1 l.castSucc le_rfl, hΔ_pos]))
        · rw [add_zero]
      have hboost_a0 : (α_at t a₀ + ∑ l : Fin (k + 1), γ_at t l a₀) + δ_peel ≤
          α_at (t + 1) a₀ + ∑ l : Fin (k + 1), γ_at (t + 1) l a₀ := by
        have hq_a0_nn : 0 ≤ η * bareQOf W μ (traj t) a₀ :=
          mul_nonneg hη0.le (hq_fl_pos.le.trans (hq_ge t a₀))
        have hsec_nn : 0 ≤ symSecant W.σ W.h z_2 := (W.symSecant_regularity z_2 z_2).1.1
        rcases hfirst with h0_lt | ⟨l₀, hl₀⟩
        · have hα_inc : α_at t a₀ + δ_peel ≤ α_at (t + 1) a₀ := by
            rw [hα_step t a₀]; split_ifs
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (hq_ge t a₀) hη0.le)
              hsec_w hw_min_pos.le hq_a0_nn
            have hδ_le : δ_peel ≤ η * q_fl * w_min := min_le_left _ _
            linarith
          have hγ_sum_le : ∑ l : Fin (k + 1), γ_at t l a₀ ≤ ∑ l : Fin (k + 1), γ_at (t + 1) l a₀ :=
            Finset.sum_le_sum fun l _ => hγ_mono l a₀
          linarith
        · rw [← Finset.add_sum_erase Finset.univ (fun l => γ_at t l a₀) (Finset.mem_univ l₀),
            ← Finset.add_sum_erase Finset.univ (fun l => γ_at (t + 1) l a₀) (Finset.mem_univ l₀)]
          have hγ_inc : γ_at t l₀ a₀ + δ_peel ≤ γ_at (t + 1) l₀ a₀ := by
            rw [hγ_step t l₀ a₀]; split_ifs
            have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left (hq_ge t a₀) hη0.le)
              hsec_w hw_min_pos.le hq_a0_nn
            have hm2 := mul_le_mul hm1 (hl₀.1 l₀.castSucc le_rfl) (by positivity)
              (mul_nonneg hq_a0_nn hsec_nn)
            have hδ_le : δ_peel ≤ η * q_fl * w_min * ((3 / 4) * Δ_star) := min_le_right _ _
            linarith
          have hγ_erase_le : ∑ l ∈ Finset.univ.erase l₀, γ_at t l a₀ ≤
              ∑ l ∈ Finset.univ.erase l₀, γ_at (t + 1) l a₀ :=
            Finset.sum_le_sum fun l _ => hγ_mono l a₀
          linarith [hα_mono a₀]
      dsimp [Φ_peel]
      rw [← Finset.add_sum_erase Finset.univ (fun a => α_at t a + ∑ l, γ_at t l a) (Finset.mem_univ a₀),
        ← Finset.add_sum_erase Finset.univ (fun a => α_at (t + 1) a + ∑ l, γ_at (t + 1) l a) (Finset.mem_univ a₀)]
      have hrest : ∑ a ∈ Finset.univ.erase a₀, (α_at t a + ∑ l : Fin (k + 1), γ_at t l a) ≤
          ∑ a ∈ Finset.univ.erase a₀, (α_at (t + 1) a + ∑ l : Fin (k + 1), γ_at (t + 1) l a) :=
        Finset.sum_le_sum fun a _ => add_le_add (hα_mono a) (Finset.sum_le_sum fun l _ => hγ_mono l a)
      linarith [hboost_a0, hrest])
  have hall_peeled_at : ∀ (a : Fin r_task) (l : Fin (k + 2)),
      (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t_peel) l a := by
    dsimp [PeelRem] at ht_peel_done; push Not at ht_peel_done; exact ht_peel_done
  have ht_peel_pos : 1 ≤ t_peel := by
    rcases Nat.eq_zero_or_pos t_peel with rfl | hpos
    · exfalso; have a0 : Fin r_task := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hr_task⟩
      exact not_le_of_gt ((hstep_all 0).1 a0) (hall_peeled_at a0 0)
    · exact hpos
  let v_at (t : ℕ) := bareVCoord hKm θ_0 (traj t)
  refine ⟨t_peel, ht_peel_pos, hall_peeled_at, ?_⟩
  intro s; induction s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ s ih =>
    rw [← Nat.add_assoc]
    obtain ⟨hαs, hγs, hW1s, hb1s, hWhs, hbhs, hcs⟩ := ih
    have hc_ge : ∀ a l, (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj (t_peel + s)) l a :=
      fun a l => (hall_peeled_at a l).trans_eq (hcs a l).symm
    have hα_n : α_at (t_peel + s + 1) = α_at t_peel := by
      funext a; rw [hα_step (t_peel + s) a]; split_ifs with hg
      · exact absurd hg (not_lt_of_ge (hc_ge a 0))
      · rw [add_zero]; exact congrFun hαs a
    have hγ_n : γ_at (t_peel + s + 1) = γ_at t_peel := by
      funext l a; rw [hγ_step (t_peel + s) l a]; split_ifs with hg
      · exact absurd hg.2 (not_lt_of_ge (hc_ge a l.succ))
      · rw [add_zero]; exact congrFun (congrFun hγs l) a
    have hd1 : decide (1 ≤ t_peel + s + 1) = true := decide_eq_true (by omega)
    have hd0 : decide (1 ≤ t_peel) = true := decide_eq_true ht_peel_pos
    have hr1 : traj (t_peel + s + 1) = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t_peel + s + 1))
        (α_at (t_peel + s + 1)) (γ_at (t_peel + s + 1)) (v_at (t_peel + s + 1)) :=
      (hstep_all (t_peel + s + 1)).2.1
    have hr0 : traj t_peel = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t_peel))
        (α_at t_peel) (γ_at t_peel) (v_at t_peel) := (hstep_all t_peel).2.1
    rw [hd1, hα_n, hγ_n] at hr1; rw [hd0] at hr0
    have hW1_n : (traj (t_peel + s + 1)).W₁ = (traj t_peel).W₁ := by rw [hr1, hr0]; rfl
    have hb1_n : (traj (t_peel + s + 1)).b₁ = (traj t_peel).b₁ := by rw [hr1, hr0]; rfl
    have hWh_n : (traj (t_peel + s + 1)).W_hid = (traj t_peel).W_hid := by rw [hr1, hr0]; rfl
    have hbh_n : (traj (t_peel + s + 1)).b_hid = (traj t_peel).b_hid := by rw [hr1, hr0]; rfl
    have htr_n : ∀ x : Fin d → ℝ,
        bareHiddenTrace W (traj (t_peel + s + 1)) x = bareHiddenTrace W (traj t_peel) x := fun x => by
      unfold bareHiddenTrace; rw [hW1_n, hb1_n, hWh_n, hbh_n]
    exact ⟨hα_n, hγ_n, hW1_n, hb1_n, hWh_n, hbh_n,
      fun a l => by unfold bareCProjOf; rw [htr_n (μ a), htr_n (-μ a)]⟩

/-- **Stage-2 Frozen-Hidden Readout Arrival** across all valleys `a : Fin r_task`. -/
theorem bareTraj_peel_freeze_and_arrive (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active)
    {k m d r_task K : ℕ} (hd : 0 < d) (hm : 0 < m) (hr_task : 1 ≤ r_task) (hK : 1 ≤ K)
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
    (ω : BareRandomEnsemble k m d r_task) (hω : bareRandomGoodEvent σ_hid ω) :
    let z_2 := m2ActiveCenter W hz_star
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    let traj := bareRandomFACESGDTraj W z_2 ε_goal hKm μ η θ_0
    ∃ τ : ℕ, 1 ≤ τ ∧
      bareMultiValleyCELoss W μ (traj τ) ≤ ε_goal ∧
      (∀ (l : Fin (k + 2)) (a : Fin r_task),
        (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj τ) l a) := by
  classical
  intro z_2 Δ_star θ_0 traj
  obtain ⟨hΔ_pos, _, _, _, _, _, _⟩ := m2ActiveCenter_spec W hz_star
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hstep_all := bareTraj_state_and_step W hz_star hd hm hK hKm μ hR_mu hμ_orth
    hσ_1 hσ_1_small hσ_hid hσ_hid_cap hσ_out hρ0 hm_div_2K hε0 hc_lr hη0 hη_max ω hω
  set q_fl := bareResidualFloor W z_2 k r_task m R_mu σ_1 σ_out ρ_out ε_goal c_lr
  have hq_fl_pos : 0 < q_fl := (hstep_all 0).2.2.2.2.2.1.1
  obtain ⟨t_peel, ht_peel_pos, hall_peeled_at, hhid_frozen⟩ :=
    bareTraj_peel_and_freeze W hz_star hd hm hr_task hK hKm μ hR_mu hμ_orth hσ_1 hσ_1_small
      hσ_hid hσ_hid_cap hσ_out hρ0 hm_div_2K hε0 hc_lr hη0 hη_max ω hω
  let v_at (t : ℕ) := bareVCoord hKm θ_0 (traj t)
  let top := Fin.last (k + 1)
  let loss_at (t : ℕ) (a : Fin r_task) : ℝ :=
    binaryLogisticLoss (bareChannelLogit W (traj t) a (μ a)) (bareChannelLogit W (traj t) a (-μ a))
  have hall_peel : ∀ (a : Fin r_task) (l : Fin (k + 2)),
      (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t_peel) l a := hall_peeled_at
  have hrep_at : ∀ t : ℕ, traj t = bareBuildParam W z_2 hKm μ θ_0 (decide (1 ≤ t))
      (bareAlphaCoord hKm R_mu μ θ_0 (traj t)) (bareGammaCoord hKm θ_0 (traj t)) (v_at t) :=
    fun t => (hstep_all t).2.1
  have hv_step : ∀ (t : ℕ) (a : Fin r_task), v_at (t + 1) a = v_at t a +
      if (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj t) j a) ∧
          ε_goal / 2 < loss_at t a then
        η * bareQOf W μ (traj t) a * bareCProjOf W hKm θ_0 μ (traj t) top a else 0 :=
    fun t a => (hstep_all t).2.2.2.2.2.2.2.2 a
  have hq_ge : ∀ (t : ℕ) (a : Fin r_task), q_fl ≤ bareQOf W μ (traj t) a :=
    fun t a => (hstep_all t).2.2.2.2.2.1.2 a
  have hc_frozen : ∀ (s : ℕ) (a : Fin r_task) (l : Fin (k + 2)),
      bareCProjOf W hKm θ_0 μ (traj (t_peel + s)) l a =
        bareCProjOf W hKm θ_0 μ (traj t_peel) l a :=
    fun s a l => (hhid_frozen s).2.2.2.2.2.2 a l
  let Δh_f (a : Fin r_task) : Fin m → ℝ := fun j =>
    (bareHiddenTrace W (traj t_peel) (μ a) top j - bareHiddenTrace W (traj t_peel) (-μ a) top j) / 2
  have hlogit_frozen : ∀ (s : ℕ) (a : Fin r_task),
      bareChannelLogit W (traj (t_peel + s)) a (μ a) =
        (θ_0.W_out a ⬝ᵥ Δh_f a) + v_at (t_peel + s) a * bareCProjOf W hKm θ_0 μ (traj t_peel) top a ∧
      bareChannelLogit W (traj (t_peel + s)) a (-μ a) =
        -bareChannelLogit W (traj (t_peel + s)) a (μ a) := fun s a => by
    obtain ⟨_, _, hW1s, hb1s, hWhs, hbhs, _⟩ := hhid_frozen s
    have hW1s' : (traj (t_peel + s)).W₁ = (traj t_peel).W₁ := hW1s
    have hb1s' : (traj (t_peel + s)).b₁ = (traj t_peel).b₁ := hb1s
    have hWhs' : (traj (t_peel + s)).W_hid = (traj t_peel).W_hid := hWhs
    have hbhs' : (traj (t_peel + s)).b_hid = (traj t_peel).b_hid := hbhs
    have htr_s : ∀ x : Fin d → ℝ,
        bareHiddenTrace W (traj (t_peel + s)) x = bareHiddenTrace W (traj t_peel) x := fun x => by
      unfold bareHiddenTrace; rw [hW1s', hb1s', hWhs', hbhs']
    have htop_ev : ∀ y : Fin d → ℝ,
        evalM2Hidden W.σ (bareFullHiddenStack (traj (t_peel + s))) y =
          bareHiddenTrace W (traj t_peel) y top := fun y => by
      rw [← htr_s y]; unfold bareHiddenTrace bareFullHiddenStack; simp only [evalM2Hidden]
      exact (bareUpperTrace_last_eq_evalM2Hidden W _ _ _).symm
    have hd_s : decide (1 ≤ t_peel + s) = true := decide_eq_true (by omega)
    have hrep_s := hrep_at (t_peel + s)
    have hbo : (traj (t_peel + s)).b_out a = -(1 / 2) * ∑ j : Fin m,
        (traj (t_peel + s)).W_out a j *
          (bareHiddenTrace W (traj t_peel) (μ a) top j + bareHiddenTrace W (traj t_peel) (-μ a) top j) := by
      rw [← htr_s (μ a), ← htr_s (-μ a), hrep_s, hd_s]; rfl
    have hwo : ∀ j : Fin m, (traj (t_peel + s)).W_out a j = θ_0.W_out a j +
        (v_at (t_peel + s) a / (2 * (K : ℝ))) * bareAntipodalFAFrame hKm θ_0 top a j :=
      fun j => by nth_rw 1 [hrep_s]; rfl
    have hfp : bareChannelLogit W (traj (t_peel + s)) a (μ a) = (traj (t_peel + s)).W_out a ⬝ᵥ Δh_f a := by
      unfold bareChannelLogit evalM2MLP; rw [htop_ev, hbo]
      simp only [dotProduct, Δh_f]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hfn : bareChannelLogit W (traj (t_peel + s)) a (-μ a) = -((traj (t_peel + s)).W_out a ⬝ᵥ Δh_f a) := by
      unfold bareChannelLogit evalM2MLP; rw [htop_ev, hbo]
      simp only [dotProduct, Δh_f]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨?_, by rw [hfp, hfn]⟩
    rw [hfp]; simp only [dotProduct, hwo, add_mul, Finset.sum_add_distrib]; congr 1
    unfold bareCProjOf; simp only [Finset.mul_sum, Δh_f]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hv_mono_frozen : ∀ (s : ℕ) (a : Fin r_task),
      loss_at (t_peel + s + 1) a ≤ loss_at (t_peel + s) a := fun s a => by
    have hctop_nn : 0 ≤ bareCProjOf W hKm θ_0 μ (traj t_peel) top a :=
      by linarith [hall_peel a top, hΔ_pos]
    have hv_le : v_at (t_peel + s) a ≤ v_at (t_peel + s + 1) a := by
      rw [hv_step (t_peel + s) a]; split_ifs
      · exact le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg hη0.le (hq_fl_pos.le.trans (hq_ge (t_peel + s) a)))
          (by rw [hc_frozen s a top]; exact hctop_nn))
      · rw [add_zero]
    have hassoc : t_peel + s + 1 = t_peel + (s + 1) := by omega
    dsimp [loss_at]; rw [hassoc, (hlogit_frozen (s + 1) a).2, (hlogit_frozen s a).2]
    refine binaryLogisticLoss_sym_anti ?_
    rw [(hlogit_frozen (s + 1) a).1, (hlogit_frozen s a).1, ← hassoc]
    have hmul := mul_le_mul_of_nonneg_right hv_le hctop_nn
    linarith
  have hex_valley_hit : ∀ a : Fin r_task, ∃ s_a : ℕ, loss_at (t_peel + s_a) a ≤ ε_goal := fun a => by
    obtain ⟨s_a, hs_done, _⟩ := first_hit_of_bounded_step
      (fun s => ε_goal < loss_at (t_peel + s) a) (fun s => v_at (t_peel + s) a)
      ((hstep_all (t_peel + 0)).2.2.2.2.1 a).1 (by positivity : 0 < η * q_fl * ((3 / 4) * Δ_star))
      (fun s hgt => by
        refine ⟨((hstep_all (t_peel + s)).2.2.2.2.1 a).2, ?_⟩
        rw [← Nat.add_assoc, hv_step (t_peel + s) a]
        have hc_all : ∀ j : Fin (k + 2),
            (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj (t_peel + s)) j a :=
          fun j => (hall_peel a j).trans_eq (hc_frozen s a j).symm
        have hcond : (∀ j : Fin (k + 2), (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ (traj (t_peel + s)) j a) ∧
            ε_goal / 2 < loss_at (t_peel + s) a := ⟨hc_all, by linarith⟩
        split_ifs
        have hm1 := mul_le_mul_of_nonneg_left (hq_ge (t_peel + s) a) hη0.le
        have hm2 := mul_le_mul hm1 (hc_all top)
          (by positivity) (mul_nonneg hη0.le (hq_fl_pos.le.trans (hq_ge (t_peel + s) a)))
        linarith)
    exact ⟨s_a, not_lt.mp hs_done⟩
  set s_tot : ℕ := ∑ a : Fin r_task, (hex_valley_hit a).choose
  set τ : ℕ := t_peel + s_tot
  refine ⟨τ, by omega, ?_, fun l a => (hall_peel a l).trans_eq (hc_frozen s_tot a l).symm⟩
  have hloss_mono : ∀ (a : Fin r_task) {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      loss_at (t_peel + s₂) a ≤ loss_at (t_peel + s₁) a := by
    intro a s₁ s₂ hle; induction hle with
    | refl => exact le_rfl
    | @step m' _ ih => exact (hv_mono_frozen m' a).trans ih
  unfold bareMultiValleyCELoss
  calc (1 / (r_task : ℝ)) * ∑ a : Fin r_task, loss_at τ a
      ≤ (1 / (r_task : ℝ)) * ∑ _a : Fin r_task, ε_goal :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          (hloss_mono a (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))).trans
            (hex_valley_hit a).choose_spec) (by positivity)
    _ = ε_goal := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hr_pos.ne']

end
end Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze
