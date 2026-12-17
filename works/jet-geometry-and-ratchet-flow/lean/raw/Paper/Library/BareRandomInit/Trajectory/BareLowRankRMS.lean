module

public import Paper.Library.BareRandomInit.Trajectory.Core.BareParamCoords

/-!
# `Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS` — Low-Rank Shear State & Layerwise RMS Propagation

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0` concrete activation tokens, `0` Gronwall/LONO)
parametric low-rank valley-shear state `bareBuildParam`, orthogonal coordinate projections
(`bareAlphaCoord`, `bareGammaCoord`, `bareVCoord`), and layerwise `(T, m, N)`-free RMS hidden
deviation propagation (`bareBuildParam_rms_bound`).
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
open Paper.Library.BareRandomInit.SquareOperatorNorm
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
noncomputable section
set_option autoImplicit false
/-- **Layerwise `(T, m, N)`-Free RMS Hidden-Deviation Propagation on `bareBuildParam`**. -/
theorem bareBuildParam_rms_bound (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d r_task K : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : 1 ≤ K)
    (hKm : r_task * (K * 2) ≤ m)
    (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out c_lr : ℝ}
    (hR_mu : 0 < R_mu) (hσ_1 : 0 < σ_1) (hσ_hid : 0 < σ_hid)
    (h10σ : 10 * σ_hid ≤ 1) (hρ0 : 0 < ρ_out) (hc_lr : 0 < c_lr)
    (hm_div_2K : (m : ℝ) / (2 * (K : ℝ)) ≤ 4 * (r_task : ℝ) / ρ_out)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (ω : BareRandomEnsemble k m d r_task) (hω : bareRandomGoodEvent σ_hid ω)
    (t_pos : Bool) (α : Fin r_task → ℝ) (γ : Fin (k + 1) → Fin r_task → ℝ)
    (v : Fin r_task → ℝ)
    (hα : ∀ a, 0 ≤ α a ∧ α a ≤ W.h / R_mu ^ 2 + c_lr * W.L_σ)
    (hγ : ∀ l a, 0 ≤ γ l a ∧
      γ l a ≤ 4 * W.h / (3 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1))) +
        c_lr * W.L_σ * (2 * Real.sqrt ((r_task : ℝ) / ρ_out) *
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val))
    (hγ0 : ¬ t_pos → ∀ l a, γ l a = 0) :
    let θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
    let θ := bareBuildParam W z_2 hKm μ θ_0 t_pos α γ v
    ∀ (l : Fin (k + 2)) (a : Fin r_task),
      vecNorm (bareHiddenTrace W θ (μ a) l - fun _ => W.σ z_2) ≤
        bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val * Real.sqrt (m : ℝ) ∧
      vecNorm (bareHiddenTrace W θ (-μ a) l - fun _ => W.σ z_2) ≤
        bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val * Real.sqrt (m : ℝ) := by
  classical
  have _ := hσ_hid
  intro θ_0 θ l
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  induction l using Fin.induction with
  | zero =>
    intro a
    have h1_bd : ∀ s : ℝ, s ^ 2 = 1 →
        vecNorm ((fun i => W.σ ((θ.W₁ *ᵥ (s • μ a)) i + z_2)) - fun _ => W.σ z_2) ≤
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr 0 * Real.sqrt (m : ℝ) := fun s hs2 => by
      set B0 := bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr 0
      have hB0_nn := (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr 0).le
      have hpt : ∀ i : Fin m, |W.σ ((θ.W₁ *ᵥ (s • μ a)) i + z_2) - W.σ z_2| ≤ B0 := fun i => by
        have hlip := W.hσ_lip ((θ.W₁ *ᵥ (s • μ a)) i + z_2) z_2
        rw [add_sub_cancel_right] at hlip
        refine hlip.trans (mul_le_mul_of_nonneg_left ?_ W.hL_pos.le)
        have hexp : (θ.W₁ *ᵥ (s • μ a)) i =
            s * (θ_0.W₁ *ᵥ μ a) i + s * α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i := by
          dsimp [θ, bareBuildParam]
          rw [Matrix.mulVec_smul, Matrix.add_mulVec, Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_add,
            show s * α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i =
              s * (α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i) by ring]
          congr 1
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
        rw [hexp]
        have hs_abs : |s| = 1 := by rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> norm_num
        have ht1 : |s * (θ_0.W₁ *ᵥ μ a) i| ≤ σ_1 * R_mu := by
          rw [abs_mul, hs_abs, one_mul]; exact barePureRandomInit_W1_dot_le W z_2 hd μ hR_mu hσ_1 hμ_orth ω i a
        have ht2 : |s * α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i| ≤
            (W.h / R_mu ^ 2 + c_lr * W.L_σ) * R_mu ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg (hα a).1,
            abs_of_pos (sq_pos_of_pos hR_mu)]
          calc α a * R_mu ^ 2 * |bareAntipodalFAFrame hKm θ_0 0 a i|
              ≤ α a * R_mu ^ 2 * 1 := mul_le_mul_of_nonneg_left
                  (bareAntipodalFAFrame_abs_le_one hKm θ_0 0 a i) (mul_nonneg (hα a).1 (sq_nonneg R_mu))
            _ ≤ (W.h / R_mu ^ 2 + c_lr * W.L_σ) * R_mu ^ 2 := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_right (hα a).2 (sq_nonneg R_mu)
        linarith [abs_add_le (s * (θ_0.W₁ *ᵥ μ a) i)
          (s * α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i)]
      have hsq : vecNormSq ((fun i => W.σ ((θ.W₁ *ᵥ (s • μ a)) i + z_2)) - fun _ => W.σ z_2) ≤
          B0 ^ 2 * (m : ℝ) := by
        calc vecNormSq _ ≤ ∑ _i : Fin m, B0 ^ 2 := Finset.sum_le_sum fun i _ =>
              (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2)
          _ = B0 ^ 2 * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul (sq_nonneg B0), Real.sqrt_sq hB0_nn] at hrt
    exact ⟨by simpa [bareHiddenTrace_zero, θ, bareBuildParam] using h1_bd 1 (by norm_num),
      by simpa [bareHiddenTrace_zero, θ, bareBuildParam, neg_one_smul] using h1_bd (-1) (by norm_num)⟩
  | succ l ih =>
    intro a
    set Bl := bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr l.val
    have hBl_nn := (bareLayerRMSBound_pos W r_task hR_mu hσ_1 hρ0 hc_lr l.val).le
    set C_pl := 2 * Real.sqrt ((r_task : ℝ) / ρ_out) * Bl
    set γ_cl := 4 * W.h / (3 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1))) + c_lr * W.L_σ * C_pl
    have hop_l := (hω l).1
    have hstep_x : ∀ x ∈ ({μ a, -μ a} : Set (Fin d → ℝ)),
        vecNorm (bareHiddenTrace W θ x l.succ - fun _ => W.σ z_2) ≤
          bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr (l.val + 1) * Real.sqrt (m : ℝ) := by
      intro x hx
      have hhx : vecNorm (bareHiddenTrace W θ x l.castSucc - fun _ => W.σ z_2) ≤
          Bl * Real.sqrt (m : ℝ) := by rcases hx with rfl | rfl <;> [exact (ih a).1; exact (ih a).2]
      let h_cur := bareHiddenTrace W θ x l.castSucc
      let H_pos : Fin r_task → Fin m → ℝ := fun a' => bareHiddenTrace W θ (μ a') l.castSucc
      let H_neg : Fin r_task → Fin m → ℝ := fun a' => bareHiddenTrace W θ (-μ a') l.castSucc
      let ref_of : Fin m → Fin m → ℝ := fun i j =>
        if t_pos then cohortRefVec W z_2 hKm H_pos H_neg i j else W.σ z_2
      have hb_eq : ∀ i : Fin m, θ.b_hid l i = z_2 - ∑ j : Fin m, θ.W_hid l i j * ref_of i j := by
        intro i; cases ht : t_pos
        · simp [θ, bareBuildParam, ht, ref_of, hγ0 (by simp [ht])]; rfl
        · dsimp [θ, bareBuildParam, H_pos, H_neg, bareHiddenTrace, ref_of]
          simp only [ht, ↓reduceIte]
          exact recenterUpperBiases_eq W z_2 hKm _
            (fun a' k' => W.σ (((θ_0.W₁ + ∑ a'', α a'' •
              Matrix.of (fun i' j' => bareAntipodalFAFrame hKm θ_0 0 a'' i' * μ a'' j')) *ᵥ μ a') k' + z_2))
            (fun a' k' => W.σ (((θ_0.W₁ + ∑ a'', α a'' •
              Matrix.of (fun i' j' => bareAntipodalFAFrame hKm θ_0 0 a'' i' * μ a'' j')) *ᵥ (-μ a')) k' + z_2))
            l i
      let z_base : Fin m → ℝ := fun i => (θ_0.W_hid l *ᵥ (h_cur - ref_of i)) i
      let z_coh : Fin m → ℝ := fun i => ∑ a' : Fin r_task,
        (γ l a' / (2 * (K : ℝ))) *
          (bareAntipodalFAFrame hKm θ_0 l.castSucc a' ⬝ᵥ (h_cur - ref_of i)) *
          bareAntipodalFAFrame hKm θ_0 l.succ a' i
      have hz_eq : ∀ i : Fin m,
          (θ.W_hid l *ᵥ h_cur) i + θ.b_hid l i - z_2 = z_base i + z_coh i := fun i => by
        rw [hb_eq i]; dsimp [θ, bareBuildParam, z_base, z_coh]
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sum_apply,
          Pi.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.sub_apply]
        rw [show ∀ A B : ℝ, A + (z_2 - B) - z_2 = A - B from fun _ _ => by ring, ← Finset.sum_sub_distrib]
        have h1 : ∑ j : Fin m, ((θ_0.W_hid l i j + ∑ a' : Fin r_task, (γ l a' / (2 * (K : ℝ))) *
              (bareAntipodalFAFrame hKm θ_0 l.succ a' i * bareAntipodalFAFrame hKm θ_0 l.castSucc a' j)) * h_cur j -
            (θ_0.W_hid l i j + ∑ a' : Fin r_task, (γ l a' / (2 * (K : ℝ))) *
              (bareAntipodalFAFrame hKm θ_0 l.succ a' i * bareAntipodalFAFrame hKm θ_0 l.castSucc a' j)) * ref_of i j) =
            ∑ j : Fin m, (θ_0.W_hid l i j * (h_cur j - ref_of i j) +
              ∑ a' : Fin r_task, (γ l a' / (2 * (K : ℝ))) *
                (bareAntipodalFAFrame hKm θ_0 l.castSucc a' j * (h_cur j - ref_of i j)) *
                bareAntipodalFAFrame hKm θ_0 l.succ a' i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [add_mul, Finset.sum_mul]
          rw [add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
      have href_diff_vn : ∀ a' : Fin r_task,
          vecNorm (h_cur - fun j => if t_pos then (H_pos a' j + H_neg a' j) / 2 else W.σ z_2) ≤
            2 * Bl * Real.sqrt (m : ℝ) := fun a' => by
        cases ht : t_pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hhx.trans (by nlinarith [Real.sqrt_nonneg (m : ℝ)])
        · simp only [↓reduceIte]
          have hrew : (h_cur - fun j => (H_pos a' j + H_neg a' j) / 2) =
              (h_cur - fun _ => W.σ z_2) +
              ((-(1 / 2 : ℝ)) • (H_pos a' - fun _ => W.σ z_2) +
               (-(1 / 2 : ℝ)) • (H_neg a' - fun _ => W.σ z_2)) := by
            ext j; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
          have ht2 := vecNorm_add_le ((-(1 / 2 : ℝ)) • (H_pos a' - fun _ => W.σ z_2))
            ((-(1 / 2 : ℝ)) • (H_neg a' - fun _ => W.σ z_2))
          rw [vecNorm_smul_real, vecNorm_smul_real, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht2
          have h_pos_bd : vecNorm (H_pos a' - fun _ => W.σ z_2) ≤ Bl * Real.sqrt (m : ℝ) := (ih a').1
          have h_neg_bd : vecNorm (H_neg a' - fun _ => W.σ z_2) ≤ Bl * Real.sqrt (m : ℝ) := (ih a').2
          calc vecNorm (h_cur - fun j => (H_pos a' j + H_neg a' j) / 2)
              = vecNorm ((h_cur - fun _ => W.σ z_2) +
                  ((-(1 / 2 : ℝ)) • (H_pos a' - fun _ => W.σ z_2) +
                   (-(1 / 2 : ℝ)) • (H_neg a' - fun _ => W.σ z_2))) := by rw [hrew]
            _ ≤ vecNorm (h_cur - fun _ => W.σ z_2) +
                  vecNorm ((-(1 / 2 : ℝ)) • (H_pos a' - fun _ => W.σ z_2) +
                   (-(1 / 2 : ℝ)) • (H_neg a' - fun _ => W.σ z_2)) := vecNorm_add_le _ _
            _ ≤ Bl * Real.sqrt (m : ℝ) + ((1 / 2 : ℝ) * (Bl * Real.sqrt (m : ℝ)) +
                  (1 / 2 : ℝ) * (Bl * Real.sqrt (m : ℝ))) :=
                  add_le_add hhx (ht2.trans (add_le_add
                    (mul_le_mul_of_nonneg_left h_pos_bd (by norm_num))
                    (mul_le_mul_of_nonneg_left h_neg_bd (by norm_num))))
            _ = 2 * Bl * Real.sqrt (m : ℝ) := by ring
      have hbase_vn : vecNorm z_base ≤
          Real.sqrt (1 + 4 * (r_task : ℝ)) * Bl * Real.sqrt (m : ℝ) := by
        have hsq : vecNormSq z_base ≤ (1 + 4 * (r_task : ℝ)) * Bl ^ 2 * (m : ℝ) := by
          have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin m => i ∉ cohortFinset hKm) (fun i => (z_base i) ^ 2)).symm
          change vecNormSq z_base = _ at hsplit; rw [hsplit]
          have hbulk : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ cohortFinset hKm),
              (z_base i) ^ 2 ≤ Bl ^ 2 * (m : ℝ) := by
            have href_b : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ cohortFinset hKm),
                z_base i = (θ_0.W_hid l *ᵥ (h_cur - fun _ => W.σ z_2)) i := fun i hi => by
              dsimp [z_base]; congr 2; ext j
              cases ht : t_pos <;> simp [ref_of, ht,
                (cohortRefVec_cases W z_2 hKm H_pos H_neg).1 (Finset.mem_filter.mp hi).2]
            calc ∑ i ∈ _, (z_base i) ^ 2
                = ∑ i ∈ _, ((θ_0.W_hid l *ᵥ (h_cur - fun _ => W.σ z_2)) i) ^ 2 :=
                  Finset.sum_congr rfl fun i hi => by rw [href_b i hi]
              _ ≤ vecNormSq (θ_0.W_hid l *ᵥ (h_cur - fun _ => W.σ z_2)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
              _ ≤ (10 * σ_hid * (Bl * Real.sqrt (m : ℝ))) ^ 2 := by
                  rw [← sq_vecNorm]; exact pow_le_pow_left₀ (vecNorm_nonneg _)
                    ((hop_l _).trans (mul_le_mul_of_nonneg_left hhx (by positivity))) 2
              _ ≤ (1 * (Bl * Real.sqrt (m : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h10σ (by positivity)) 2
              _ = Bl ^ 2 * (m : ℝ) := by rw [one_mul, mul_pow, Real.sq_sqrt hm_pos.le]
          have hcoh_eq : Finset.univ.filter (fun i : Fin m => ¬ (i ∉ cohortFinset hKm)) =
              cohortFinset hKm := by ext i; simp
          rw [hcoh_eq]
          have hcoh_ub : ∑ i ∈ cohortFinset hKm, (z_base i) ^ 2 ≤
              4 * (r_task : ℝ) * Bl ^ 2 * (m : ℝ) := by
            have hsum_eq : ∑ i ∈ cohortFinset hKm, (z_base i) ^ 2 =
                ∑ a' : Fin r_task, ∑ i ∈ cohortValleyFinset hKm a', (z_base i) ^ 2 := by
              simp only [cohortFinset, cohortValleyFinset, Finset.sum_map, Fintype.sum_prod_type]
              rfl
            rw [hsum_eq]
            have hva : ∀ a' : Fin r_task,
                ∑ i ∈ cohortValleyFinset hKm a', (z_base i) ^ 2 ≤ 4 * Bl ^ 2 * (m : ℝ) := fun a' => by
              let w_a := h_cur - fun j => if t_pos then (H_pos a' j + H_neg a' j) / 2 else W.σ z_2
              have heq_a : ∀ i ∈ cohortValleyFinset hKm a',
                  z_base i = (θ_0.W_hid l *ᵥ w_a) i := fun i hi => by
                obtain ⟨⟨q₀, b₀⟩, _, rfl⟩ := Finset.mem_map.mp hi
                dsimp [z_base, w_a]; congr 2; ext j
                cases ht : t_pos <;> simp [ref_of, ht, (cohortRefVec_cases W z_2 hKm H_pos H_neg).2]
              calc ∑ i ∈ cohortValleyFinset hKm a', (z_base i) ^ 2
                  = ∑ i ∈ cohortValleyFinset hKm a', ((θ_0.W_hid l *ᵥ w_a) i) ^ 2 :=
                    Finset.sum_congr rfl fun i hi => by rw [heq_a i hi]
                _ ≤ vecNormSq (θ_0.W_hid l *ᵥ w_a) := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
                _ ≤ (10 * σ_hid * (2 * Bl * Real.sqrt (m : ℝ))) ^ 2 := by
                    rw [← sq_vecNorm]; exact pow_le_pow_left₀ (vecNorm_nonneg _)
                      ((hop_l _).trans (mul_le_mul_of_nonneg_left (href_diff_vn a') (by positivity))) 2
                _ ≤ (1 * (2 * Bl * Real.sqrt (m : ℝ))) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h10σ (by positivity)) 2
                _ = 4 * Bl ^ 2 * (m : ℝ) := by rw [one_mul, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
            calc ∑ a' : Fin r_task, ∑ i ∈ cohortValleyFinset hKm a', (z_base i) ^ 2
                ≤ ∑ _a' : Fin r_task, (4 * Bl ^ 2 * (m : ℝ)) := Finset.sum_le_sum fun a' _ => hva a'
              _ = 4 * (r_task : ℝ) * Bl ^ 2 * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hBl_nn] at hrt
      have hcoh_vn : vecNorm z_coh ≤ 2 * γ_cl * C_pl * Real.sqrt (m : ℝ) := by
        have hγc_nn : 0 ≤ 2 * γ_cl * C_pl := by
          dsimp [γ_cl, C_pl]; have := W.hh_pos; have := W.hL_pos; have := W.hκ_pos; positivity
        have hpt : ∀ i : Fin m, |z_coh i| ≤ 2 * γ_cl * C_pl := fun i => by
          by_cases hm_c : i ∈ cohortFinset hKm
          · obtain ⟨⟨a₀, q₀, b₀⟩, _, rfl⟩ := Finset.mem_map.mp hm_c
            have hval : z_coh (cohortEmb hKm (a₀, q₀, b₀)) =
                (γ l a₀ / (2 * (K : ℝ))) *
                  (bareAntipodalFAFrame hKm θ_0 l.castSucc a₀ ⬝ᵥ
                    (h_cur - ref_of (cohortEmb hKm (a₀, q₀, b₀)))) *
                  (if b₀ then bareRandomPairSign hKm θ_0 l.succ a₀ q₀
                   else -bareRandomPairSign hKm θ_0 l.succ a₀ q₀) := by
              dsimp [z_coh]; unfold bareAntipodalFAFrame; simp only [antipodalCohortVec_apply_emb]
              rw [Finset.sum_eq_single a₀]
              · simp
              · intro a' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ a₀) h
            rw [hval, abs_mul, abs_mul]
            have hs1 : |if b₀ then bareRandomPairSign hKm θ_0 l.succ a₀ q₀
                else -bareRandomPairSign hKm θ_0 l.succ a₀ q₀| = 1 := by
              have h1 := sq_eq_one_iff.mp (bareRandomPairSign_sq hKm θ_0 l.succ a₀ q₀)
              cases b₀ <;> (rcases h1 with h2 | h2 <;> simp [h2])
            rw [hs1, mul_one, abs_of_nonneg (div_nonneg (hγ l a₀).1 h2K_pos.le)]
            let w₀ := h_cur - fun j => if t_pos then (H_pos a₀ j + H_neg a₀ j) / 2 else W.σ z_2
            have href_eq : (h_cur - ref_of (cohortEmb hKm (a₀, q₀, b₀))) = w₀ := by
              ext j; cases ht : t_pos <;> simp [w₀, ref_of, ht, (cohortRefVec_cases W z_2 hKm H_pos H_neg).2]
            rw [href_eq]
            have hs_vn : vecNorm (bareAntipodalFAFrame hKm θ_0 l.castSucc a₀) = Real.sqrt (2 * (K : ℝ)) := by
              unfold vecNorm bareAntipodalFAFrame; congr 1
              simpa [vecNormSq, dotProduct, sq] using
                antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 l.castSucc) a₀ a₀
            have hdot_ub : |bareAntipodalFAFrame hKm θ_0 l.castSucc a₀ ⬝ᵥ w₀| ≤
                Real.sqrt (2 * (K : ℝ)) * (2 * Bl * Real.sqrt (m : ℝ)) := by
              have hcs1 : |bareAntipodalFAFrame hKm θ_0 l.castSucc a₀ ⬝ᵥ w₀| ≤
                  vecNorm (bareAntipodalFAFrame hKm θ_0 l.castSucc a₀) * vecNorm w₀ := by
                rw [abs_le]; refine ⟨?_, dotProduct_le_vecNorm_mul _ _⟩
                have hn := dotProduct_le_vecNorm_mul (-bareAntipodalFAFrame hKm θ_0 l.castSucc a₀) w₀
                have hvn : vecNorm (-bareAntipodalFAFrame hKm θ_0 l.castSucc a₀) =
                    vecNorm (bareAntipodalFAFrame hKm θ_0 l.castSucc a₀) := by unfold vecNorm vecNormSq; simp
                rw [neg_dotProduct, hvn] at hn; linarith
              rw [hs_vn] at hcs1
              exact hcs1.trans (mul_le_mul_of_nonneg_left (href_diff_vn a₀) (Real.sqrt_nonneg _))
            have hrt_ratio : Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)) ≤
                2 * Real.sqrt ((r_task : ℝ) / ρ_out) := by
              rw [← Real.sqrt_div hm_pos.le]; refine (Real.sqrt_le_sqrt hm_div_2K).trans_eq ?_
              rw [show 4 * (r_task : ℝ) / ρ_out = (2 : ℝ) ^ 2 * ((r_task : ℝ) / ρ_out) by ring,
                Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
            have hsqrt2K : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr h2K_pos
            have hdiv_ub : (γ l a₀ / (2 * (K : ℝ))) *
                (Real.sqrt (2 * (K : ℝ)) * (2 * Bl * Real.sqrt (m : ℝ))) ≤ 2 * γ_cl * C_pl := by
              have hrew : (γ l a₀ / (2 * (K : ℝ))) *
                  (Real.sqrt (2 * (K : ℝ)) * (2 * Bl * Real.sqrt (m : ℝ))) =
                  2 * γ l a₀ * Bl * (Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) := by
                nth_rw 1 [← Real.sq_sqrt h2K_pos.le]
                field_simp [hsqrt2K.ne']
              rw [hrew]
              have hm1 := mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hγ l a₀).2 zero_le_two) hBl_nn)
                hrt_ratio (by positivity) (by have := W.hh_pos; have := W.hL_pos; have := W.hκ_pos; positivity)
              refine hm1.trans_eq ?_; dsimp [C_pl, γ_cl, Bl]; ring
            exact (mul_le_mul_of_nonneg_left hdot_ub (div_nonneg (hγ l a₀).1 h2K_pos.le)).trans hdiv_ub
          · have hz0 : z_coh i = 0 := by
              dsimp [z_coh]; refine Finset.sum_eq_zero fun a' _ => ?_
              unfold bareAntipodalFAFrame
              rw [antipodalCohortVec_eq_zero_of_not_mem hKm _ _ hm_c, mul_zero]
            rw [hz0, abs_zero]; exact hγc_nn
        have hsq : vecNormSq z_coh ≤ (2 * γ_cl * C_pl) ^ 2 * (m : ℝ) := by
          calc vecNormSq z_coh ≤ ∑ _i : Fin m, (2 * γ_cl * C_pl) ^ 2 :=
                Finset.sum_le_sum fun i _ => (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2)
            _ = (2 * γ_cl * C_pl) ^ 2 * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγc_nn] at hrt
      have hlip_h : vecNorm (bareHiddenTrace W θ x l.succ - fun _ => W.σ z_2) ≤
          W.L_σ * vecNorm (z_base + z_coh) := by
        have hsq : vecNormSq (bareHiddenTrace W θ x l.succ - fun _ => W.σ z_2) ≤
            W.L_σ ^ 2 * vecNormSq (z_base + z_coh) := by
          unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          have htr : bareHiddenTrace W θ x l.succ i = W.σ ((θ.W_hid l *ᵥ h_cur) i + θ.b_hid l i) := by
            unfold bareHiddenTrace; rw [bareUpperTrace_succ]; rfl
          simp only [Pi.sub_apply, Pi.add_apply, htr]
          have hl := W.hσ_lip ((θ.W_hid l *ᵥ h_cur) i + θ.b_hid l i) z_2
          rw [hz_eq i] at hl
          have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2
          rwa [sq_abs, mul_pow, sq_abs] at hp
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le] at hrt
      refine hlip_h.trans ?_
      have hsum_vn := (vecNorm_add_le z_base z_coh).trans (add_le_add hbase_vn hcoh_vn)
      refine (mul_le_mul_of_nonneg_left hsum_vn W.hL_pos.le).trans_eq ?_
      simp only [bareLayerRMSBound]; dsimp [Bl, γ_cl, C_pl]; ring
    exact ⟨hstep_x (μ a) (Or.inl rfl), hstep_x (-μ a) (Or.inr rfl)⟩

end
end Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
