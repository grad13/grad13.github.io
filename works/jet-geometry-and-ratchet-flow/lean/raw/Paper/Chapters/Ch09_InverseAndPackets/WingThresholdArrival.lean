module

public import Paper.Library.TrajectoryDischarge.WingThresholdTrapping

/-!
# Chapter 9: Conditional Dynamic Bias-Threshold Reachability (`discharged_ce_wing_threshold_arrival`)

Monograph theorem establishing autonomous finite-step CE wing-threshold arrival and
starvation/overshoot converses from the reusable step/localization bounds in
`Paper.Library.TrajectoryDischarge.WingThresholdTrapping`.
-/

@[expose] public section
namespace Paper.Chapters.Ch09_InverseAndPackets.WingThresholdArrival

open scoped BigOperators
open Paper.Library.TrajectoryDischarge.WingThresholdTrapping

noncomputable section
set_option autoImplicit false

/-- **Discharged Binary Cross-Entropy Wing-Threshold Arrival & Permanent Trapping**. -/
theorem discharged_ce_wing_threshold_arrival {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (hm : 1 ≤ m) (W W₀ C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ))
    (B : ℕ → Finset SampleIdx) {δ₁ r v₂ b_out η p_W_min b₀ : ℝ}
    (hb₀ : b₀ < ((m : ℝ) - 1) * δ₁) (hδ : 0 < δ₁) (hv₂ : 0 < v₂) (hη : 0 < η) (hp : 0 < p_W_min)
    (hstep_cap : η * v₂ < δ₁ - (m : ℝ) * r)
    (hdrift_pos : 0 < wingThresholdDrift v₂ p_W_min b_out (δ₁ - (m : ℝ) * r))
    (hdisj : Disjoint W C) (hW₀_sub : W₀ ⊆ W)
    (hW_wing : ∀ i ∈ W, ∃ j₀ : Fin m, δ₁ ≤ |u i j₀|)
    (hW₀_peak : ∀ i ∈ W₀, hatPacketSum δ₁ (u i) = ((m : ℝ) - 1) * δ₁)
    (hC_corner : ∀ i ∈ C, ∀ j : Fin m, |u i j| ≤ r)
    (hbatch : ∀ S ∈ Set.range B, S ⊆ W ∪ C ∧ S.Nonempty ∧ p_W_min * (S.card : ℝ) ≤ ((S ∩ W₀).card : ℝ)) :
    let Δ_drift := wingThresholdDrift v₂ p_W_min b_out (δ₁ - (m : ℝ) * r)
    ∃ t_star ≤ Nat.ceil ((((m : ℝ) - 1) * δ₁ - b₀) / (η * Δ_drift)) + 1,
      ((m : ℝ) - 1) * δ₁ ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t_star ∧
      biasTraj C u δ₁ v₂ b_out η B b₀ t_star < (m : ℝ) * δ₁ - (m : ℝ) * r ∧
      ∀ t : ℕ, t_star ≤ t → ((m : ℝ) - 1) * δ₁ - η * v₂ ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t ∧
        biasTraj C u δ₁ v₂ b_out η B b₀ t < (m : ℝ) * δ₁ - (m : ℝ) * r := by
  intro Δ_drift
  have hsub := (binary_ce_hat_bias_step_bounds hm W W₀ C u B b_out b₀ hδ hv₂ hη hp
    (lt_trans (mul_pos hη hv₂) hstep_cap) hdisj hW₀_sub hW₀_peak hC_corner hbatch).2
  set lo := ((m : ℝ) - 1) * δ₁; set T_max := Nat.ceil ((lo - b₀) / (η * Δ_drift)) + 1
  have hreach : ∃ t ≤ T_max, lo ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t := by
    by_contra hno; push Not at hno
    have hlin : ∀ t ≤ T_max, b₀ + (t : ℝ) * (η * Δ_drift) ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t := fun t ht => by
      induction t with
      | zero => simp [biasTraj]
      | succ t ih =>
        have ht' := Nat.le_of_succ_le ht
        rw [show b₀ + ((t + 1 : ℕ) : ℝ) * (η * Δ_drift) = b₀ + (t : ℝ) * (η * Δ_drift) + η * Δ_drift by push_cast; ring]
        linarith [(hsub t (hno t ht')).1, ih ht']
    have hceil : (lo - b₀) / (η * Δ_drift) < (T_max : ℝ) := by
      dsimp [T_max]; push_cast; linarith [Nat.le_ceil ((lo - b₀) / (η * Δ_drift))]
    linarith [(div_lt_iff₀ (mul_pos hη hdrift_pos)).mp hceil, hlin T_max le_rfl, hno T_max le_rfl]
  have hfirst : ∀ n : ℕ, (∃ t ≤ n, lo ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t) →
      ∃ s < n, biasTraj C u δ₁ v₂ b_out η B b₀ s < lo ∧ lo ≤ biasTraj C u δ₁ v₂ b_out η B b₀ (s + 1) := by
    intro n; induction n with
    | zero => rintro ⟨t, ht0, hlt⟩; rw [Nat.le_zero.mp ht0] at hlt; exact absurd hlt (not_le.mpr (by simpa [biasTraj, lo] using hb₀))
    | succ n ih =>
      intro hex; by_cases hex_n : ∃ t ≤ n, lo ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t
      · obtain ⟨s, hsn, hs1, hs2⟩ := ih hex_n; exact ⟨s, Nat.lt_succ_of_lt hsn, hs1, hs2⟩
      · push Not at hex_n; obtain ⟨t, htn1, hlot⟩ := hex
        have hteq : t = n + 1 := by
          by_contra hne; exact absurd hlot (not_le.mpr (hex_n t (Nat.lt_succ_iff.mp (lt_of_le_of_ne htn1 hne))))
        exact ⟨n, Nat.lt_succ_self n, hex_n n le_rfl, hteq ▸ hlot⟩
  obtain ⟨s, hsT, hbs_lt, hbs1_ge⟩ := hfirst T_max hreach
  have hbs1_hi : biasTraj C u δ₁ v₂ b_out η B b₀ (s + 1) < (m : ℝ) * δ₁ - (m : ℝ) * r := by
    have hup := (hsub s hbs_lt).2; dsimp [lo] at hbs_lt; linarith
  exact ⟨s + 1, hsT, hbs1_ge, hbs1_hi, localization_band_forward_invariance hm W W₀ C u B b₀ (s + 1)
    hδ hv₂ hη hp hstep_cap hdrift_pos hdisj hW₀_sub hW_wing hW₀_peak hC_corner hbatch
    ⟨by linarith [mul_pos hη hv₂], hbs1_hi⟩⟩

/-! ## Section 4 — Wing-Starvation & Large-Step Dead-Hat Overshoot Converses -/
/-- **Wing-Starvation & Large-Step Dead-Hat Overshoot Converses**. -/
theorem wing_starvation_and_overshoot_converses {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (hm : 1 ≤ m) (W W₀ C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ))
    {δ₁ v₂ η b₀ : ℝ} (hb₀ : b₀ < ((m : ℝ) - 1) * δ₁) (hδ : 0 < δ₁) (hv₂ : 0 < v₂) (hη : 0 < η)
    (hdisj : Disjoint W C) (hW₀_sub : W₀ ⊆ W)
    (hW₀_peak : ∀ i ∈ W₀, hatPacketSum δ₁ (u i) = ((m : ℝ) - 1) * δ₁) :
    (∀ (b_out : ℝ) (B_starv : ℕ → Finset SampleIdx), (∀ S ∈ Set.range B_starv, S ⊆ C) →
      ∀ t : ℕ, (B_starv t ∩ W₀).card = 0 ∧ biasTraj C u δ₁ v₂ b_out η B_starv b₀ t ≤ b₀ ∧
        biasTraj C u δ₁ v₂ b_out η B_starv b₀ t < ((m : ℝ) - 1) * δ₁) ∧
    (∀ B_over : ℕ → Finset SampleIdx,
      (B_over 0).Nonempty → B_over 0 ⊆ W₀ → 2 * ((m : ℝ) * δ₁ - b₀) < η * v₂ →
      (m : ℝ) * δ₁ < biasTraj C u δ₁ v₂ 0 η B_over b₀ 1 ∧ ∀ t : ℕ, 1 ≤ t →
        biasTraj C u δ₁ v₂ 0 η B_over b₀ t = biasTraj C u δ₁ v₂ 0 η B_over b₀ 1 ∧
          (m : ℝ) * δ₁ < biasTraj C u δ₁ v₂ 0 η B_over b₀ t) := by
  have hdisj_W₀C : Disjoint W₀ C := Disjoint.mono_left hW₀_sub hdisj
  refine ⟨fun b_out B_starv hstarv => ?_, fun B_over hne0 hsub0 hover => ?_⟩
  · have hmono : ∀ t : ℕ, biasTraj C u δ₁ v₂ b_out η B_starv b₀ t ≤ b₀ := fun t => by
      induction t with
      | zero => simp [biasTraj]
      | succ t ih =>
        have hstep_le : biasTraj C u δ₁ v₂ b_out η B_starv b₀ (t + 1) -
            biasTraj C u δ₁ v₂ b_out η B_starv b₀ t ≤ 0 := by
          rw [step_diff_eq]; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i hi => ?_)
          have hiC : i ∈ C := hstarv _ (Set.mem_range_self t) hi
          unfold hatBiasSampleGrad; split_ifs
          · nlinarith [(logisticProb_bounds (hatThresholdPred δ₁ v₂ b_out (u i)
              (biasTraj C u δ₁ v₂ b_out η B_starv b₀ t))).2]
          · norm_num
        linarith
    intro t
    have hemp : B_starv t ∩ W₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      Finset.disjoint_left.mp hdisj_W₀C (Finset.mem_inter.mp hi).2 (hstarv _ (Set.mem_range_self t) (Finset.mem_inter.mp hi).1)
    exact ⟨by simp [hemp], hmono t, (hmono t).trans_lt hb₀⟩
  · have hcard0 : (0 : ℝ) < ((B_over 0).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hne0)
    have hterm_gt : ∀ i ∈ B_over 0, v₂ / 2 < -hatBiasSampleGrad C u δ₁ v₂ 0 b₀ i := fun i hi0 => by
      have hiW₀ : i ∈ W₀ := hsub0 hi0
      have hi_not_C : i ∉ C := Finset.disjoint_left.mp hdisj_W₀C hiW₀
      have hSi : b₀ < hatPacketSum δ₁ (u i) := by rwa [hW₀_peak i hiW₀]
      have hpred_pos : 0 < hatThresholdPred δ₁ v₂ 0 (u i) b₀ := by
        unfold hatThresholdPred; rw [add_zero, max_eq_left (by linarith)]; exact mul_pos hv₂ (by linarith)
      have hprob_gt : 1 / 2 < logisticProb (hatThresholdPred δ₁ v₂ 0 (u i) b₀) := by
        unfold logisticProb
        have hexp_lt : Real.exp (-hatThresholdPred δ₁ v₂ 0 (u i) b₀) < 1 := by
          rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
        have hlt : 1 / (1 + 1) < 1 / (1 + Real.exp (-hatThresholdPred δ₁ v₂ 0 (u i) b₀)) :=
          (one_div_lt_one_div (by norm_num) (by positivity)).mpr (by linarith)
        linarith
      simp only [hatBiasSampleGrad, hSi, ↓reduceIte, hi_not_C, zero_sub]; nlinarith
    have hb1_gt : (m : ℝ) * δ₁ < biasTraj C u δ₁ v₂ 0 η B_over b₀ 1 := by
      have hdiff0 := step_diff_eq C u δ₁ v₂ 0 η B_over b₀ 0
      have hsum_gt : ((B_over 0).card : ℝ) * (v₂ / 2) < ∑ i ∈ B_over 0, -hatBiasSampleGrad C u δ₁ v₂ 0 b₀ i := by
        calc ((B_over 0).card : ℝ) * (v₂ / 2) = ∑ _i ∈ B_over 0, (v₂ / 2) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ i ∈ B_over 0, -hatBiasSampleGrad C u δ₁ v₂ 0 b₀ i := Finset.sum_lt_sum_of_nonempty hne0 hterm_gt
      have hstep_gt : (η * v₂) / 2 < biasTraj C u δ₁ v₂ 0 η B_over b₀ 1 - b₀ := by
        have hb0_eq : biasTraj C u δ₁ v₂ 0 η B_over b₀ 0 = b₀ := rfl
        rw [hb0_eq] at hdiff0; rw [hdiff0]
        exact (by field_simp [hcard0.ne'] : (η * v₂) / 2 = (η / ((B_over 0).card : ℝ)) *
          (((B_over 0).card : ℝ) * (v₂ / 2))).le.trans_lt (mul_lt_mul_of_pos_left hsum_gt (div_pos hη hcard0))
      linarith
    refine ⟨hb1_gt, fun t ht => ?_⟩; rcases Nat.exists_eq_add_of_le ht with ⟨k, rfl⟩; clear ht
    have heq : biasTraj C u δ₁ v₂ 0 η B_over b₀ (1 + k) = biasTraj C u δ₁ v₂ 0 η B_over b₀ 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hdead : ∀ i ∈ B_over (1 + k),
            hatBiasSampleGrad C u δ₁ v₂ 0 (biasTraj C u δ₁ v₂ 0 η B_over b₀ (1 + k)) i = 0 := fun i _ => by
          have hnot : ¬ biasTraj C u δ₁ v₂ 0 η B_over b₀ (1 + k) < hatPacketSum δ₁ (u i) :=
            not_lt.mpr (((hatPacketSum_envelope hm 0 hδ).1 (u i)).trans (ih ▸ hb1_gt.le))
          simp [hatBiasSampleGrad, hnot]
        have hd := step_diff_eq C u δ₁ v₂ 0 η B_over b₀ (1 + k)
        rw [Finset.sum_eq_zero (fun i hi => by simp [hdead i hi]), mul_zero] at hd
        rw [← Nat.add_assoc]; linarith
    exact ⟨heq, heq ▸ hb1_gt⟩

end
end Paper.Chapters.Ch09_InverseAndPackets.WingThresholdArrival
