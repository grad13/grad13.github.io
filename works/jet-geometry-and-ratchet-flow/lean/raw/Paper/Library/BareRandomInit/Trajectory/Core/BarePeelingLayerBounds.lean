module

public import Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS

/-!
# BareRandomInit.Trajectory.Core: Layer-0 & Upper-Layer Peeling Triggers
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (sq_vecNorm vecNorm_nonneg vecNorm_add_le)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS

noncomputable section
set_option autoImplicit false

/-- **Layer-1 (`l = 0`) Antipodal Peeling Contrast Trigger on `bareBuildParam`**. -/
theorem bareBuildParam_peel_layer0 (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (ω : BareRandomEnsemble k m d r_task)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ) (a : Fin r_task) (hα_ge : W.h / R_mu ^ 2 ≤ α a) :
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2 - W.L_σ * σ_1 * R_mu ≤
      bareCProjOf W hKm θ_0 μ (bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v) 0 a := by
  intro θ_0
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  have hu_ge : W.h ≤ α a * R_mu ^ 2 := by
    have := mul_le_mul_of_nonneg_right hα_ge (sq_pos_of_pos hR_mu).le
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hR_mu).ne'] at this
  let ξ : Fin m → ℝ := fun i => (θ_0.W₁ *ᵥ μ a) i
  have hlb := antipodalCohortVec_contrast_lb W z_2 hKm hK
    (bareRandomPairSign hKm θ_0 0) (bareRandomPairSign_sq hKm θ_0 0) a hu_ge ξ
  let θ := bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v
  have htr_eq : ∀ i : Fin m,
      (bareHiddenTrace W θ (μ a) 0 i - bareHiddenTrace W θ (-μ a) 0 i) / 2 =
        (W.σ (z_2 + (α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i + ξ i)) -
         W.σ (z_2 - (α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i + ξ i))) / 2 := fun i => by
    have hm_pos_v : (θ.W₁ *ᵥ μ a) i = α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i + ξ i := by
      dsimp [θ, bareBuildParam, ξ]; rw [Matrix.add_mulVec, Pi.add_apply, add_comm]; congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
        Matrix.of_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      have horr : ∀ a' : Fin r_task,
          ∑ j : Fin d, α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j) * μ a j =
            if a' = a then α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i else 0 := fun a' => by
        have hd1 : ∑ j : Fin d, α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j) * μ a j =
            α a' * bareAntipodalFAFrame hKm θ_0 0 a' i * (μ a' ⬝ᵥ μ a) := by
          simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hd1, hμ_orth a' a]; split_ifs with h <;> [ (subst h; ring); ring ]
      simp [horr]
    have hm_neg_v : (θ.W₁ *ᵥ (-μ a)) i = -((θ.W₁ *ᵥ μ a) i) := by simp [Matrix.mulVec_neg]
    simp only [bareHiddenTrace_zero]
    have hb1 : θ.b₁ i = z_2 := rfl
    rw [hb1, hm_neg_v, hm_pos_v]; ring_nf
  unfold bareCProjOf; change _ ≤ (1 / (2 * (K : ℝ))) * ∑ i : Fin m,
    bareAntipodalFAFrame hKm θ_0 0 a i * ((bareHiddenTrace W θ (μ a) 0 i - bareHiddenTrace W θ (-μ a) 0 i) / 2)
  simp_rw [htr_eq]
  have hsum_ξ : ∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2 ≤ 2 * (K : ℝ) * (σ_1 * R_mu) ^ 2 := by
    calc ∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2
        ≤ ∑ _i ∈ cohortValleyFinset hKm a, (σ_1 * R_mu) ^ 2 := Finset.sum_le_sum fun i _ =>
          (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
            (barePureRandomInit_W1_dot_le W z_2 hd μ hR_mu hσ_1 hμ_orth ω i a) 2)
      _ = 2 * (K : ℝ) * (σ_1 * R_mu) ^ 2 := by
          simp [Finset.sum_const, cohortValleyFinset_card, nsmul_eq_mul]
  have hrt := Real.sqrt_le_sqrt hsum_ξ
  rw [Real.sqrt_mul h2K_pos.le, Real.sqrt_sq (by positivity : 0 ≤ σ_1 * R_mu)] at hrt
  have hsqrt2K : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr h2K_pos
  have hm1 := mul_le_mul_of_nonneg_left hrt (div_nonneg W.hL_pos.le hsqrt2K.le)
  rw [show (W.L_σ / Real.sqrt (2 * (K : ℝ))) * (Real.sqrt (2 * (K : ℝ)) * (σ_1 * R_mu)) =
    W.L_σ * σ_1 * R_mu by field_simp [hsqrt2K.ne']] at hm1
  unfold bareAntipodalFAFrame at *; linarith

/-- **Upper Square Layer (`l.succ`) Antipodal Peeling Contrast Trigger on `bareBuildParam`**. -/
theorem bareBuildParam_peel_upper (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task K : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out c_lr : ℝ}
    (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1) (hσ_hid : 0 < σ_hid)
    (h10σ : 10 * σ_hid ≤ 1) (hρ0 : 0 < ρ_out) (hc_lr : 0 < c_lr)
    (hm_div_2K : (m : ℝ) / (2 * (K : ℝ)) ≤ 4 * (r_task : ℝ) / ρ_out)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (ω : BareRandomEnsemble k m d r_task) (hω : bareRandomGoodEvent σ_hid ω)
    (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ) (v : Fin r_task → ℝ)
    (hα : ∀ a, 0 ≤ α a ∧ α a ≤ W.h / R_mu ^ 2 + c_lr * W.L_σ)
    (hγ : ∀ l a, 0 ≤ γ l a ∧
      γ l a ≤ 4 * W.h / (3 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1))) +
        c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val))
    (l : Fin (k + 1)) (a : Fin r_task)
    (hc_prev : (3 / 4) * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)) ≤
      bareCProjOf W hKm (barePureRandomInit W z_2 σ_1 σ_hid σ_out ω) μ
        (bareBuildParam W z_2 hKm μ (barePureRandomInit W z_2 σ_1 σ_hid σ_out ω) true α γ v) l.castSucc a)
    (hγ_ge : 4 * W.h / (3 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1))) ≤ γ l a) :
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    let B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
    (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2 -
      20 * W.L_σ * σ_hid * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out) ≤
      bareCProjOf W hKm θ_0 μ (bareBuildParam W z_2 hKm μ θ_0 true α γ v) l.succ a := by
  intro θ_0 B_tot
  set Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
  have hΔ_pos : 0 < Δ_star := by dsimp [Δ_star]; have := W.hκ_pos; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  let θ := bareBuildParam W z_2 hKm μ θ_0 true α γ v
  let c_prev := bareCProjOf W hKm θ_0 μ θ l.castSucc a
  have hu_ge : W.h ≤ γ l a * c_prev := by
    have hm1 := mul_le_mul hγ_ge hc_prev (by positivity)
      (by have := W.hh_pos; exact le_trans (by positivity) hγ_ge)
    rwa [show (4 * W.h / (3 * Δ_star)) * ((3 / 4) * Δ_star) = W.h by field_simp [hΔ_pos.ne']] at hm1
  let Δh_prev : Fin m → ℝ := fun j =>
    (bareHiddenTrace W θ (μ a) l.castSucc j - bareHiddenTrace W θ (-μ a) l.castSucc j) / 2
  let ξ : Fin m → ℝ := θ_0.W_hid l *ᵥ Δh_prev
  have hlb := antipodalCohortVec_contrast_lb W z_2 hKm hK
    (bareRandomPairSign hKm θ_0 l.succ) (bareRandomPairSign_sq hKm θ_0 l.succ) a hu_ge ξ
  have hcoh_eval : ∀ (q₀ : Fin K) (b₀ : Bool),
      let idx := cohortEmb hKm (a, q₀, b₀)
      (bareHiddenTrace W θ (μ a) l.succ idx - bareHiddenTrace W θ (-μ a) l.succ idx) / 2 =
        (W.σ (z_2 + (γ l a * c_prev * bareAntipodalFAFrame hKm θ_0 l.succ a idx + ξ idx)) -
         W.σ (z_2 - (γ l a * c_prev * bareAntipodalFAFrame hKm θ_0 l.succ a idx + ξ idx))) / 2 := by
    intro q₀ b₀ idx
    have hb_idx : θ.b_hid l idx = z_2 - ∑ j : Fin m, θ.W_hid l idx j *
        ((bareHiddenTrace W θ (μ a) l.castSucc j + bareHiddenTrace W θ (-μ a) l.castSucc j) / 2) := by
      have h1 := recenterUpperBiases_eq W z_2 hKm θ.W_hid
        (fun a' k' => W.σ ((θ.W₁ *ᵥ μ a') k' + z_2))
        (fun a' k' => W.σ ((θ.W₁ *ᵥ (-μ a')) k' + z_2)) l idx
      change θ.b_hid l idx = _ at h1; rw [h1]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(cohortRefVec_cases W z_2 hKm _ _).2]; rfl
    have hmv_diff : ∀ s : ℝ,
        (θ.W_hid l *ᵥ ((fun j => (bareHiddenTrace W θ (μ a) l.castSucc j +
            bareHiddenTrace W θ (-μ a) l.castSucc j) / 2 + s * Δh_prev j))) idx + θ.b_hid l idx =
          z_2 + s * (γ l a * c_prev * bareAntipodalFAFrame hKm θ_0 l.succ a idx + ξ idx) := fun s => by
      rw [hb_idx]; simp only [Matrix.mulVec, dotProduct]
      have hlin : (∑ j : Fin m, θ.W_hid l idx j *
            ((bareHiddenTrace W θ (μ a) l.castSucc j + bareHiddenTrace W θ (-μ a) l.castSucc j) / 2 + s * Δh_prev j)) +
          (z_2 - ∑ j : Fin m, θ.W_hid l idx j *
            ((bareHiddenTrace W θ (μ a) l.castSucc j + bareHiddenTrace W θ (-μ a) l.castSucc j) / 2)) =
          z_2 + s * ∑ j : Fin m, θ.W_hid l idx j * Δh_prev j := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ s, mul_assoc, ← Finset.mul_sum]; ring
      rw [hlin]; congr 2
      have hwh_exp : ∀ j : Fin m, θ.W_hid l idx j = θ_0.W_hid l idx j +
          ∑ a' : Fin r_task, (γ l a' / (2 * (K : ℝ))) *
            (bareAntipodalFAFrame hKm θ_0 l.succ a' idx *
              bareAntipodalFAFrame hKm θ_0 l.castSucc a' j) := fun j => by
        dsimp [θ, bareBuildParam]; rw [Matrix.sum_apply]; rfl
      simp_rw [hwh_exp, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have hxi : ∑ j : Fin m, θ_0.W_hid l idx j * Δh_prev j = ξ idx := rfl
      rw [hxi, add_comm]; congr 1
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · dsimp [c_prev, bareCProjOf, Δh_prev]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · intro a' _ hne
        have h0 : bareAntipodalFAFrame hKm θ_0 l.succ a' idx = 0 := by
          unfold bareAntipodalFAFrame; dsimp [idx]; rw [antipodalCohortVec_apply_emb]; simp [Ne.symm hne]
        exact Finset.sum_eq_zero fun _ _ => by rw [h0]; ring
      · intro h; exact absurd (Finset.mem_univ a) h
    have hp_eq : bareHiddenTrace W θ (μ a) l.castSucc = fun j =>
        (bareHiddenTrace W θ (μ a) l.castSucc j + bareHiddenTrace W θ (-μ a) l.castSucc j) / 2 + 1 * Δh_prev j := by
      ext j; dsimp [Δh_prev]; ring
    have hn_eq : bareHiddenTrace W θ (-μ a) l.castSucc = fun j =>
        (bareHiddenTrace W θ (μ a) l.castSucc j + bareHiddenTrace W θ (-μ a) l.castSucc j) / 2 + (-1) * Δh_prev j := by
      ext j; dsimp [Δh_prev]; ring
    have htr_p : bareHiddenTrace W θ (μ a) l.succ idx =
        W.σ ((θ.W_hid l *ᵥ bareHiddenTrace W θ (μ a) l.castSucc) idx + θ.b_hid l idx) := by
      unfold bareHiddenTrace; rw [bareUpperTrace_succ]
    have htr_n : bareHiddenTrace W θ (-μ a) l.succ idx =
        W.σ ((θ.W_hid l *ᵥ bareHiddenTrace W θ (-μ a) l.castSucc) idx + θ.b_hid l idx) := by
      unfold bareHiddenTrace; rw [bareUpperTrace_succ]
    rw [htr_p, htr_n, hp_eq, hmv_diff 1, hn_eq, hmv_diff (-1)]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
  have hsum_eq : ∑ i : Fin m, bareAntipodalFAFrame hKm θ_0 l.succ a i *
        ((bareHiddenTrace W θ (μ a) l.succ i - bareHiddenTrace W θ (-μ a) l.succ i) / 2) =
      ∑ i : Fin m, antipodalCohortVec hKm (bareRandomPairSign hKm θ_0 l.succ) a i *
        ((W.σ (z_2 + (γ l a * c_prev * antipodalCohortVec hKm (bareRandomPairSign hKm θ_0 l.succ) a i + ξ i)) -
          W.σ (z_2 - (γ l a * c_prev * antipodalCohortVec hKm (bareRandomPairSign hKm θ_0 l.succ) a i + ξ i))) / 2) := by
    unfold bareAntipodalFAFrame; rw [antipodalCohortVec_sum_mul, antipodalCohortVec_sum_mul]
    refine Finset.sum_congr rfl fun q_blk _ => ?_
    rw [hcoh_eval q_blk true, hcoh_eval q_blk false]; rfl
  unfold bareCProjOf; change _ ≤ (1 / (2 * (K : ℝ))) * ∑ i : Fin m,
    bareAntipodalFAFrame hKm θ_0 l.succ a i * ((bareHiddenTrace W θ (μ a) l.succ i - bareHiddenTrace W θ (-μ a) l.succ i) / 2)
  rw [hsum_eq]
  have hrms := bareBuildParam_rms_bound (σ_out := σ_out) W z_2 hd hm hK hKm μ hR_mu hσ_1 hσ_hid h10σ hρ0 hc_lr
    hm_div_2K hμ_orth ω hω true α γ v hα hγ (by simp) l.castSucc a
  have hBl_tot : bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.castSucc.val ≤ B_tot :=
    Finset.single_le_sum (fun n _ => (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr n).le)
      (Finset.mem_range.mpr (by omega))
  have hΔh_vn : vecNorm Δh_prev ≤ B_tot * Real.sqrt (m : ℝ) := by
    have hrew : Δh_prev = (1 / 2 : ℝ) • (bareHiddenTrace W θ (μ a) l.castSucc - fun _ => W.σ z_2) +
        (-(1 / 2 : ℝ)) • (bareHiddenTrace W θ (-μ a) l.castSucc - fun _ => W.σ z_2) := by
      ext j; simp [Δh_prev, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
    rw [hrew]
    have ht := vecNorm_add_le
      ((1 / 2 : ℝ) • (bareHiddenTrace W θ (μ a) l.castSucc - fun _ => W.σ z_2))
      ((-(1 / 2 : ℝ)) • (bareHiddenTrace W θ (-μ a) l.castSucc - fun _ => W.σ z_2))
    rw [vecNorm_smul_real, vecNorm_smul_real, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    nlinarith [hrms.1, hrms.2, hBl_tot, Real.sqrt_nonneg (m : ℝ)]
  have hξ_vn : Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) ≤
      10 * σ_hid * B_tot * Real.sqrt (m : ℝ) := by
    have h1 : Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) ≤ vecNorm ξ :=
      Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    refine h1.trans (((hω l).1 Δh_prev).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hΔh_vn (by positivity : 0 ≤ 10 * σ_hid)]
  have hrt_ratio : Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)) ≤ 2 * Real.sqrt ((r_task : ℝ) / ρ_out) := by
    rw [← Real.sqrt_div hm_pos.le]; refine (Real.sqrt_le_sqrt hm_div_2K).trans_eq ?_
    rw [show 4 * (r_task : ℝ) / ρ_out = (2 : ℝ) ^ 2 * ((r_task : ℝ) / ρ_out) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  have hBtot_pos : 0 < B_tot := lt_of_lt_of_le
    (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr 0)
    (Finset.single_le_sum (fun n _ => (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr n).le)
      (Finset.mem_range.mpr (by omega)))
  have hξ_ub : (W.L_σ / Real.sqrt (2 * (K : ℝ))) *
      Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) ≤
      20 * W.L_σ * σ_hid * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out) := by
    calc (W.L_σ / Real.sqrt (2 * (K : ℝ))) * Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2)
        ≤ (W.L_σ / Real.sqrt (2 * (K : ℝ))) * (10 * σ_hid * B_tot * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hξ_vn (div_nonneg W.hL_pos.le (Real.sqrt_nonneg _))
      _ = 10 * W.L_σ * σ_hid * B_tot * (Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) := by ring
      _ ≤ 10 * W.L_σ * σ_hid * B_tot * (2 * Real.sqrt ((r_task : ℝ) / ρ_out)) :=
          mul_le_mul_of_nonneg_left hrt_ratio (by have := W.hL_pos; positivity)
      _ = 20 * W.L_σ * σ_hid * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out) := by ring
  exact (sub_le_sub_left hξ_ub _).trans hlb

end
end Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
