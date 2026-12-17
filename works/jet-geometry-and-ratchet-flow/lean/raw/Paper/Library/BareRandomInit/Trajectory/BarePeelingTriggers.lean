module

public import Paper.Library.BareRandomInit.Trajectory.Core.BarePeelingLayerBounds

/-!
# `Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers` — Layer-1 & Upper-Square Peeling Triggers

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0` concrete activation tokens) deterministic
peeling contrast lower bounds on `bareBuildParam` for Layer 1 (`l = 0`) and all `k + 1` upper
`m × m` square hidden layers (`l.succ`).
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.SquareOperatorNorm
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
noncomputable section
set_option autoImplicit false
/-- **Active-Bulk Unsaturation on `bareBuildParam`** (`(1 - ρ_out) m` active neurons per square layer). -/
theorem bareBuildParam_active_bulk_unsaturation (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active)
    {k m d r_task K : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out c_lr : ℝ}
    (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1) (hσ_hid : 0 < σ_hid)
    (hσ_hid_cap : σ_hid ≤ bareHiddenScaleCap W k r_task R_mu σ_1 ρ_out c_lr)
    (hρ0 : 0 < ρ_out) (hc_lr : 0 < c_lr)
    (hm_div_2K : (m : ℝ) / (2 * (K : ℝ)) ≤ 4 * (r_task : ℝ) / ρ_out)
    (h2rK_le_ρ : 2 * (r_task : ℝ) * (K : ℝ) ≤ (ρ_out / 2) * (m : ℝ))
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (ω : BareRandomEnsemble k m d r_task) (hω : bareRandomGoodEvent σ_hid ω)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ)
    (hα : ∀ a, 0 ≤ α a ∧ α a ≤ W.h / R_mu ^ 2 + c_lr * W.L_σ)
    (hγ : ∀ l a, 0 ≤ γ l a ∧
      γ l a ≤ 4 * W.h / (3 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1))) +
        c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val))
    (hγ0 : ¬ t_pos → ∀ l a, γ l a = 0)
    (l : Fin (k + 1)) (a : Fin r_task) :
    let z_2 := m2ActiveCenter W hz_star
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    let θ := bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v
    let z_vec : Fin m → ℝ := fun i =>
      (θ.W_hid l *ᵥ bareHiddenTrace W θ (μ a) l.castSucc) i + θ.b_hid l i
    let U_act : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => |z_vec i - z_2| ≤ r_act)
    (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) ∧ ∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z_vec i) := by
  classical
  intro z_2 w_min r_act θ_0 θ z_vec U_act
  obtain ⟨_, _, hr_act_pos, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  have h10σ : 10 * σ_hid ≤ 1 := by have := hσ_hid_cap.trans (min_le_left _ _); linarith
  have hBtot_pos : 0 < B_tot := lt_of_lt_of_le
    (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr 0)
    (Finset.single_le_sum (fun n _ => (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr n).le)
      (Finset.mem_range.mpr (by omega)))
  have hσ_bulk : (10 * σ_hid * B_tot / r_act) ^ 2 ≤ ρ_out / 2 := by
    have h1 := hσ_hid_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm1 : 10 * σ_hid * B_tot / r_act ≤ Real.sqrt (ρ_out / 2) := by
      rw [div_le_iff₀ hr_act_pos]
      linarith [(le_div_iff₀ (by positivity : 0 < 10 * B_tot)).mp h1]
    exact (pow_le_pow_left₀ (by positivity) hm1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hrms_t := (bareBuildParam_rms_bound W z_2 hd hm hK hKm μ (σ_out := σ_out) hR_mu hσ_1 hσ_hid h10σ
    hρ0 hc_lr hm_div_2K hμ_orth ω hω t_pos α γ v hα hγ hγ0 l.castSucc a).1
  have hBl_le : bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.castSucc.val ≤ B_tot :=
    Finset.single_le_sum (fun n _ => (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr n).le)
      (Finset.mem_range.mpr (by omega))
  let δh : Fin m → ℝ := bareHiddenTrace W θ (μ a) l.castSucc - fun _ => W.σ z_2
  let w_bulk : Fin m → ℝ := θ_0.W_hid l *ᵥ δh
  have hw_bulk_sq : vecNormSq w_bulk ≤ (10 * σ_hid * B_tot) ^ 2 * (m : ℝ) := by
    rw [← sq_vecNorm]
    have h1 : vecNorm w_bulk ≤ 10 * σ_hid * (B_tot * Real.sqrt (m : ℝ)) :=
      ((hω l).1 δh).trans (mul_le_mul_of_nonneg_left
        (hrms_t.trans (mul_le_mul_of_nonneg_right hBl_le (Real.sqrt_nonneg _))) (by positivity))
    exact (pow_le_pow_left₀ (vecNorm_nonneg _) h1 2).trans_eq
      (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring)
  have hbulk_z : ∀ i : Fin m, i ∉ cohortFinset hKm → z_vec i - z_2 = w_bulk i := fun i hi => by
    have hwh_row : ∀ j : Fin m, θ.W_hid l i j = θ_0.W_hid l i j := fun j => by
      dsimp [θ, bareBuildParam]
      rw [Matrix.sum_apply, add_eq_left]; refine Finset.sum_eq_zero fun a' _ => ?_
      change (γ l a' / (2 * (K : ℝ))) *
        (bareAntipodalFAFrame hKm θ_0 l.succ a' i * bareAntipodalFAFrame hKm θ_0 l.castSucc a' j) = 0
      unfold bareAntipodalFAFrame; rw [antipodalCohortVec_eq_zero_of_not_mem hKm _ _ hi]; ring
    have hbh_row : θ.b_hid l i = z_2 - ∑ j : Fin m, θ_0.W_hid l i j * W.σ z_2 := by
      cases ht : t_pos
      · simp [θ, bareBuildParam, ht]; rfl
      · have h1 := recenterUpperBiases_eq W z_2 hKm θ.W_hid
          (fun a' k' => W.σ ((θ.W₁ *ᵥ μ a') k' + z_2))
          (fun a' k' => W.σ ((θ.W₁ *ᵥ (-μ a')) k' + z_2)) l i
        have hbh : θ.b_hid l i = recenterUpperBiases W z_2 hKm θ.W_hid
            (fun a' k' => W.σ ((θ.W₁ *ᵥ μ a') k' + z_2))
            (fun a' k' => W.σ ((θ.W₁ *ᵥ (-μ a')) k' + z_2)) l i := by
          simp [θ, bareBuildParam, ht]
        rw [hbh, h1]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [(cohortRefVec_cases W z_2 hKm _ _).1 hi, hwh_row j]
    dsimp [z_vec, w_bulk, δh]; rw [hbh_row]
    simp only [Matrix.mulVec, dotProduct, hwh_row, Pi.sub_apply]
    rw [show ∀ A B : ℝ, A + (z_2 - B) - z_2 = A - B from fun _ _ => by ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  let OutBulk : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => r_act < |w_bulk i|)
  have hOut_le : (OutBulk.card : ℝ) ≤ (ρ_out / 2) * (m : ℝ) := by
    have hmul : (OutBulk.card : ℝ) * r_act ^ 2 ≤ vecNormSq w_bulk := by
      calc (OutBulk.card : ℝ) * r_act ^ 2 = ∑ _i ∈ OutBulk, r_act ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ OutBulk, (w_bulk i) ^ 2 := Finset.sum_le_sum fun i hi =>
            (pow_le_pow_left₀ hr_act_pos.le (Finset.mem_filter.mp hi).2.le 2).trans_eq (sq_abs _)
        _ ≤ vecNormSq w_bulk := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hdiv : (OutBulk.card : ℝ) ≤ (10 * σ_hid * B_tot / r_act) ^ 2 * (m : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr_act_pos)]
      exact hmul.trans hw_bulk_sq
    exact hdiv.trans (mul_le_mul_of_nonneg_right hσ_bulk hm_pos.le)
  have hcompl_sub : Finset.univ \ U_act ⊆ cohortFinset hKm ∪ OutBulk := fun i hi => by
    by_cases hm_c : i ∈ cohortFinset hKm
    · exact Finset.mem_union_left _ hm_c
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hnot : ¬ (|z_vec i - z_2| ≤ r_act) := (Finset.mem_sdiff.mp hi).2 ∘
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hbulk_z i hm_c] at hnot; exact lt_of_not_ge hnot
  have hcompl_le : ((Finset.univ \ U_act).card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have hreal : ((Finset.univ \ U_act).card : ℝ) ≤
        ((cohortFinset hKm).card : ℝ) + (OutBulk.card : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hcompl_sub).trans (Finset.card_union_le _ _))).trans_eq
        (Nat.cast_add _ _)
    have hcoh_c : ((cohortFinset hKm).card : ℝ) ≤ (ρ_out / 2) * (m : ℝ) := by
      rw [cohortFinset_card]; push_cast; linarith [h2rK_le_ρ]
    linarith
  have hUS : (U_act.card : ℝ) + ((Finset.univ \ U_act).card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by simpa [Finset.compl_eq_univ_sdiff, Fintype.card_fin] using
      Finset.card_add_card_compl U_act : U_act.card + (Finset.univ \ U_act).card = m)
  exact ⟨by linarith, fun i hi => hball (z_vec i) (Finset.mem_filter.mp hi).2⟩

lemma bareAlphaCoord_buildParam (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task K : ℕ} (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ) {R_mu : ℝ} (hR_mu : 0 < R_mu)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ) (a : Fin r_task) :
    bareAlphaCoord hKm R_mu μ θ_0 (bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v) a = α a := by
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  unfold bareAlphaCoord; dsimp [bareBuildParam]; rw [add_sub_cancel_left]
  have hmv : ((∑ a' : Fin r_task, α a' •
      Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j)) *ᵥ μ a) =
      (α a * R_mu ^ 2) • bareAntipodalFAFrame hKm θ_0 0 a := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Pi.smul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have horr : ∀ a' : Fin r_task,
        ∑ j : Fin d, α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j) * μ a j =
          if a' = a then α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i else 0 := fun a' => by
      have hd1 : ∑ j : Fin d, α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j) * μ a j =
          α a' * bareAntipodalFAFrame hKm θ_0 0 a' i * (μ a' ⬝ᵥ μ a) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd1, hμ_orth a' a]; split_ifs with h <;> [ (subst h; ring); ring ]
    simp [horr]
  erw [hmv]; rw [dotProduct_smul, smul_eq_mul]
  have hdot := antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 0) a a
  simp only [↓reduceIte] at hdot
  change _ * (_ * (antipodalCohortVec hKm _ a ⬝ᵥ antipodalCohortVec hKm _ a)) = _
  rw [hdot]; field_simp [h2K_pos.ne', (sq_pos_of_pos hR_mu).ne']

lemma bareGammaCoord_buildParam (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task K : ℕ} (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ) (θ_0 : BareMultilayerRandomParam k m d r_task)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ) (l : Fin (k + 1)) (a : Fin r_task) :
    bareGammaCoord hKm θ_0 (bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v) l a = γ l a := by
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  unfold bareGammaCoord; dsimp [bareBuildParam]; rw [add_sub_cancel_left]
  have hmv : ((∑ a' : Fin r_task, (γ l a' / (2 * (K : ℝ))) •
      Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 l.succ a' i *
        bareAntipodalFAFrame hKm θ_0 l.castSucc a' j)) *ᵥ
        bareAntipodalFAFrame hKm θ_0 l.castSucc a) =
      γ l a • bareAntipodalFAFrame hKm θ_0 l.succ a := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Pi.smul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have horr : ∀ a' : Fin r_task,
        ∑ j : Fin m, (γ l a' / (2 * (K : ℝ))) *
            (bareAntipodalFAFrame hKm θ_0 l.succ a' i * bareAntipodalFAFrame hKm θ_0 l.castSucc a' j) *
            bareAntipodalFAFrame hKm θ_0 l.castSucc a j =
          if a' = a then γ l a * bareAntipodalFAFrame hKm θ_0 l.succ a i else 0 := fun a' => by
      have hd1 : ∑ j : Fin m, (γ l a' / (2 * (K : ℝ))) *
            (bareAntipodalFAFrame hKm θ_0 l.succ a' i * bareAntipodalFAFrame hKm θ_0 l.castSucc a' j) *
            bareAntipodalFAFrame hKm θ_0 l.castSucc a j =
          (γ l a' / (2 * (K : ℝ))) * bareAntipodalFAFrame hKm θ_0 l.succ a' i *
            (antipodalCohortVec hKm (bareRandomPairSign hKm θ_0 l.castSucc) a' ⬝ᵥ
             antipodalCohortVec hKm (bareRandomPairSign hKm θ_0 l.castSucc) a) := by
        unfold bareAntipodalFAFrame; simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd1, antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 l.castSucc) a' a]
      split_ifs with h <;> [ (subst h; field_simp [h2K_pos.ne']); ring ]
    simp [horr]
  erw [hmv]; rw [dotProduct_smul, smul_eq_mul]
  have hdot := antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 l.succ) a a
  simp only [↓reduceIte] at hdot
  change _ * (_ * (antipodalCohortVec hKm _ a ⬝ᵥ antipodalCohortVec hKm _ a)) = _
  rw [hdot]; field_simp [h2K_pos.ne']

lemma bareVCoord_buildParam (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task K : ℕ} (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ) (θ_0 : BareMultilayerRandomParam k m d r_task)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ) (a : Fin r_task) :
    bareVCoord hKm θ_0 (bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v) a = v a := by
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  unfold bareVCoord
  have hrow : (bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v).W_out a - θ_0.W_out a =
      (v a / (2 * (K : ℝ))) • bareAntipodalFAFrame hKm θ_0 (Fin.last (k + 1)) a := by
    ext j; dsimp [bareBuildParam]; simp
  rw [hrow, smul_dotProduct, smul_eq_mul]
  have hdot := antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 (Fin.last (k + 1))) a a
  simp only [↓reduceIte] at hdot
  change _ * (antipodalCohortVec hKm _ a ⬝ᵥ antipodalCohortVec hKm _ a) = _
  rw [hdot]; field_simp [h2K_pos.ne']

lemma bareInit_cproj_lt (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active)
    {k m d r_task K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out : ℝ}
    (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1)
    (hσ_1_small : W.L_σ * σ_1 * R_mu ≤ W.κ_wave / (2 : ℝ) ^ (W.k_star + 1))
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) :
    let z_2 := m2ActiveCenter W hz_star
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    bareCProjOf W hKm θ_0 μ θ_0 0 a < (3 / 4) * Δ_star := by
  intro z_2 Δ_star θ_0
  obtain ⟨hΔ_pos, _, _, _, _, _, _⟩ := m2ActiveCenter_spec W hz_star
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  have hΔ4 : W.κ_wave / (2 : ℝ) ^ (W.k_star + 1) = Δ_star / 4 := by
    dsimp [Δ_star]; have hk1 : W.k_star + 1 = (W.k_star - 1) + 2 := by have := W.hk_ge_two; omega
    rw [hk1, pow_add]; norm_num; ring
  unfold bareCProjOf bareAntipodalFAFrame; rw [antipodalCohortVec_sum_mul]
  have hpt : ∀ i : Fin m,
      |(bareHiddenTrace W θ_0 (μ a) 0 i - bareHiddenTrace W θ_0 (-μ a) 0 i) / 2| ≤
        W.L_σ * σ_1 * R_mu := fun i => by
    simp only [bareHiddenTrace_zero]
    have hl := W.hσ_lip ((θ_0.W₁ *ᵥ μ a) i + θ_0.b₁ i) ((θ_0.W₁ *ᵥ (-μ a)) i + θ_0.b₁ i)
    rw [show ((θ_0.W₁ *ᵥ μ a) i + θ_0.b₁ i) - ((θ_0.W₁ *ᵥ (-μ a)) i + θ_0.b₁ i) =
      2 * (θ_0.W₁ *ᵥ μ a) i by simp [Matrix.mulVec_neg]; ring, abs_mul, abs_two] at hl
    have h1 := (le_abs_self _).trans hl
    have h2 := barePureRandomInit_W1_dot_le W z_2 hd μ (σ_hid := σ_hid) (σ_out := σ_out)
      hR_mu hσ_1 hμ_orth ω i a
    rw [abs_div, abs_two]; nlinarith [W.hL_pos]
  have hpair : ∀ q_blk : Fin K,
      bareRandomPairSign hKm θ_0 0 a q_blk *
        (((bareHiddenTrace W θ_0 (μ a) 0 (cohortEmb hKm (a, q_blk, true)) -
           bareHiddenTrace W θ_0 (-μ a) 0 (cohortEmb hKm (a, q_blk, true))) / 2) -
         ((bareHiddenTrace W θ_0 (μ a) 0 (cohortEmb hKm (a, q_blk, false)) -
           bareHiddenTrace W θ_0 (-μ a) 0 (cohortEmb hKm (a, q_blk, false))) / 2)) ≤
        2 * (W.L_σ * σ_1 * R_mu) := fun q_blk => by
    have hs1 : |bareRandomPairSign hKm θ_0 0 a q_blk| = 1 := by
      rcases sq_eq_one_iff.mp (bareRandomPairSign_sq hKm θ_0 0 a q_blk) with h | h <;> simp [h]
    refine (le_abs_self _).trans ?_; rw [abs_mul, hs1, one_mul]
    have h1 := hpt (cohortEmb hKm (a, q_blk, true))
    have h2 := hpt (cohortEmb hKm (a, q_blk, false))
    exact (abs_sub _ _).trans (by linarith)
  have hsum := Finset.sum_le_sum fun q_blk (_ : q_blk ∈ Finset.univ) => hpair q_blk
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hub := (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * (K : ℝ)))).trans_eq
    (show (1 / (2 * (K : ℝ))) * ((K : ℝ) * (2 * (W.L_σ * σ_1 * R_mu))) =
      W.L_σ * σ_1 * R_mu by field_simp [h2K_pos.ne'])
  linarith

end
end Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
