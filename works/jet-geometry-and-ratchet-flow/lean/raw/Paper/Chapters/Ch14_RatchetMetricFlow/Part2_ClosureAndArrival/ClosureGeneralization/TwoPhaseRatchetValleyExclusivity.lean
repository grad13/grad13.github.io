module

public import Paper.Library.UnifiedClosure.TwoPhaseJetRatchetClosure
public import Paper.Library.TrajectoryDischarge.AntiMonopolyValleyIFF

/-!
# Chapter 14 (Part 2): Two-Phase Jet Ratchet Closure & Valley Exclusivity

Monograph theorems establishing the unified two-phase jet ratchet closure and the
single-neuron valley exclusivity iff characterization.
-/

@[expose] public section

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.ClosureGeneralization.TwoPhaseRatchetValleyExclusivity
open Paper.Library.Common.LinearAlgebra

noncomputable section
set_option autoImplicit false

section TwoPhaseRatchet
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.UnifiedClosure.TwoPhaseJetRatchetClosure

/-- **Theorem 4.3 (`0-P10` Pure-`(M2)` Unbundled Unified Two-Phase Jet-Ratchet Closure)**. -/
theorem unified_two_phase_jet_ratchet_closure (Act : OrderKJetMotherWavelet)
    {z_2 : ℝ} (hz2 : z_2 ∈ Act.S_active)
    {L r r_samp : ℕ} (m : Fin (L + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L, Fin r_samp → Fin (m l.succ) → ℝ)
    (K4_phase1 E_l2 : ℕ → Fin L → ℝ) (loss : ℕ → ℝ)
    {ρ₀ δ_G δ_D θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L → ℝ}
    (hρ₀ : 0 < ρ₀) (_hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hIgnite : ∀ l : Fin L, IsAntiTrappedGr (V T₁ l) (C T₁ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ))
    (hDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r_shift ≤ Act.k_star - 2,
        let z_c : ℝ := z_2 + ((r_shift : ℝ) + 1) * Act.h
        (∀ t ≤ T₁, ∀ l : Fin L,
          ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 4 ≤ K4_phase1 t l * (m l.succ : ℝ)) →
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L, ∀ u : Fin r → ℝ,
          ∑ i : Fin r, ((outlierPairing (V t l) (C t l.succ) (bulkNeurons (z t l) z_c r_act)).mulVec u i) ^ 2 ≤
            θ_out ^ 2 * ∑ i : Fin r, ((pairing (V t l) (C t l.succ)).mulVec u i) ^ 2) →
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
          ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 2 ≤ E_l2 t l) →
        (∀ t ≤ T₁, ∀ l : Fin L,
          let U₁ := bulkNeurons (z t l) z_c r_act
          ((Finset.univ \ U₁).card : ℝ) ≤ (K4_phase1 t l * (m l.succ : ℝ)) / r_act ^ 4 ∧
            ∀ j ∈ U₁, ∀ a : Fin r_samp, w_min ≤ symSecant Act.σ Act.h (z t l a j)) ∧
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
          let U := bulkNeurons (z t l) z_c r_act
          IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D ∧
            ((Finset.univ \ U).card : ℝ) ≤ E_l2 t l / r_act ^ 2 ∧
            (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) *
              (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤
              (pairing (V t l) (C t l.succ) - outlierPairing (V t l) (C t l.succ) U).det ^ 2) ∧
        ((∃ t ≤ T, loss t ≤ ε_goal) ∨
          ((∀ t ≤ T, ε_goal < loss t) ∧
            ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal)) ∧
        (loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal →
          ∃ t ≤ T, loss t ≤ ε_goal) := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r_shift, hr_le, _, _, hball⟩ := Act.derived_active_ball_secant_floor hz2
  refine ⟨hw_pos, hr_pos, r_shift, hr_le, ?_⟩
  intro z_c hPhase1_L4 hOutPair hEnergy
  have hP1 : ∀ t ≤ T₁, ∀ l : Fin L,
      let U₁ := bulkNeurons (z t l) z_c r_act
      ((Finset.univ \ U₁).card : ℝ) ≤ (K4_phase1 t l * (m l.succ : ℝ)) / r_act ^ 4 ∧
        ∀ j ∈ U₁, ∀ a : Fin r_samp, w_min ≤ symSecant Act.σ Act.h (z t l a j) := by
    intro t ht l U₁
    refine ⟨(le_div_iff₀ (pow_pos hr_pos 4)).mpr ?_, fun j hj a =>
      hball (z t l a j) ((Finset.mem_filter.mp hj).2 a)⟩
    refine (finset_markov_card_mul_le (fun j => ∑ a : Fin r_samp, (z t l a j - z_c) ^ 4) (Finset.univ \ U₁)
      (fun j => Finset.sum_nonneg fun b _ => pow_four_nonneg _) (fun j hj => ?_)).trans
      (by rw [Finset.sum_comm]; exact hPhase1_L4 t ht l)
    have hnot : ¬ ∀ a : Fin r_samp, |z t l a j - z_c| ≤ r_act := by
      simpa [U₁, bulkNeurons] using (Finset.mem_sdiff.mp hj).2
    push Not at hnot
    obtain ⟨a, ha⟩ := hnot
    exact (pow_four_le_of_le_abs hr_pos.le ha.le).trans
      (Finset.single_le_sum (fun b _ => pow_four_nonneg (z t l b j - z_c)) (Finset.mem_univ a))
  have hInv : ∀ d : ℕ, T₁ + d ≤ T → (∀ s < T₁ + d, ε_goal < loss s) → ∀ l : Fin L,
      IsAntiTrappedGr (V (T₁ + d) l) (C (T₁ + d) l.succ) ρ₀ δ_G δ_D ∧
      RelLower (gram (C T₁ l.succ)) (gram (C (T₁ + d) l.succ)) ((1 + κ_G l) ^ d) ∧
      RelLower (gram (V T₁ l)) (gram (V (T₁ + d) l)) ((1 + κ_D l) ^ d) := by
    intro d
    induction d with
    | zero => exact fun _ _ l => by simpa using ⟨hIgnite l, fun _ => by simp, fun _ => by simp⟩
    | succ d ih =>
      intro hdT hact l
      have hlt : T₁ + d < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdT
      have hloss_d : ε_goal < loss (T₁ + d) := hact (T₁ + d) (Nat.lt_succ_self _)
      obtain ⟨hA, hRG, hRD⟩ := ih (Nat.le_of_lt hlt) (fun s hs => hact s (Nat.lt_succ_of_lt hs)) l
      have hSG := hStepG (T₁ + d) (Nat.le_add_right T₁ d) hlt hloss_d l hA
      have hSD := hStepD (T₁ + d) (Nat.le_add_right T₁ d) hlt hloss_d l hA
      exact ⟨⟨relLower_posDef hA.1 (gram_isHermitian _) (by linarith [hκG l]) hSG,
          relLower_posDef hA.2.1 (gram_isHermitian _) (by linarith [hκD l]) hSD,
          hA.2.2.1.trans ((le_mul_of_one_le_left hA.1.det_pos.le (one_le_pow₀ (by linarith [hκG l]))).trans
            (relLower_det_transfer hA.1 (gram_isHermitian _) (by linarith [hκG l]) hSG)),
          hA.2.2.2.1.trans ((le_mul_of_one_le_left hA.2.1.det_pos.le (one_le_pow₀ (by linarith [hκD l]))).trans
            (relLower_det_transfer hA.2.1 (gram_isHermitian _) (by linarith [hκD l]) hSD)),
          hStepAlign (T₁ + d) (Nat.le_add_right T₁ d) hlt hloss_d l hA⟩,
        by rw [pow_succ]; exact relLower_trans hRG hSG (by linarith [hκG l]),
        by rw [pow_succ]; exact relLower_trans hRD hSD (by linarith [hκD l])⟩
  have hStop : (∃ t ≤ T, loss t ≤ ε_goal) ∨
      ((∀ t ≤ T, ε_goal < loss t) ∧
        ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal) := by
    by_cases hex : ∃ t ≤ T, loss t ≤ ε_goal
    · exact Or.inl hex
    · push Not at hex
      set K : ℕ := T - T₁
      have hTK : T₁ + K = T := Nat.add_sub_of_le hT
      have h1mε : 0 < 1 - Real.exp (-ε_goal) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hstep_le : ∀ k ∈ Finset.range K,
          c_step * (1 + κ_read) ^ k * (1 - Real.exp (-ε_goal)) ^ 2 ≤
            loss (T₁ + k) - loss (T₁ + (k + 1)) := fun k hk => by
        have hk_lt : T₁ + k < T := by rw [← hTK]; exact Nat.add_lt_add_left (Finset.mem_range.mp hk) T₁
        have hdesc := hDescent (T₁ + k) (Nat.le_add_right T₁ k) hk_lt (hex (T₁ + k) (Nat.le_of_lt hk_lt))
        rw [Nat.add_sub_cancel_left] at hdesc
        have hexp_le : 1 - Real.exp (-ε_goal) ≤ 1 - Real.exp (-loss (T₁ + k)) := by
          linarith [Real.exp_le_exp.mpr (by linarith [hex (T₁ + k) (Nat.le_of_lt hk_lt)] : -loss (T₁ + k) ≤ -ε_goal)]
        have hmul_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mε.le hexp_le 2)
          (mul_nonneg hc.le (pow_nonneg (by linarith : 0 ≤ 1 + κ_read) k))
        rw [show T₁ + (k + 1) = T₁ + k + 1 by omega]
        linarith
      have htele : ∑ k ∈ Finset.range K, (loss (T₁ + k) - loss (T₁ + (k + 1))) = loss T₁ - loss T := by
        refine (Finset.sum_congr rfl fun _ _ => by ring).trans
          ((Finset.sum_range_sub (fun k => -loss (T₁ + k)) K).trans ?_)
        rw [Nat.add_zero, hTK]; ring
      exact Or.inr ⟨hex, lt_of_le_of_lt ((Finset.sum_le_sum hstep_le).trans_eq htele) (by linarith [hex T le_rfl])⟩
  refine ⟨hP1, fun t ht1 htT hact l => ?_, hStop,
    fun hcap => hStop.elim id fun ⟨_, hlt⟩ => by linarith⟩
  let U := bulkNeurons (z t l) z_c r_act
  set d : ℕ := t - T₁
  have htd : T₁ + d = t := Nat.add_sub_of_le ht1
  obtain ⟨hA, hRG, hRD⟩ := hInv d (by rw [htd]; exact htT) (by rw [htd]; exact hact) l
  rw [htd] at hA hRG hRD
  have hGdet := relLower_pow_det_ge (hIgnite l).1 (hIgnite l).2.2.1 (by linarith [hκG l]) hRG
  have hDdet := relLower_pow_det_ge (hIgnite l).2.1 (hIgnite l).2.2.2.1 (by linarith [hκD l]) hRD
  have hArea : ρ₀ * ((1 + κ_G l) ^ (r * d) * δ_G) * ((1 + κ_D l) ^ (r * d) * δ_D) ≤
      (pairing (V t l) (C t l.succ)).det ^ 2 := by
    have hal := hA.2.2.2.2
    unfold grassmannAlign areaDet at hal
    rw [le_div_iff₀ (mul_pos hA.2.1.det_pos hA.1.det_pos)] at hal
    have hGD := (mul_le_mul hGdet hDdet (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) hδD.le)
      hA.1.det_pos.le).trans_eq (mul_comm _ _)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hGD hρ₀.le).trans hal
  have hOut_det := general_rank_outlier_det_lower (pairing (V t l) (C t l.succ))
    (outlierPairing (V t l) (C t l.succ) U) hθ0 hθ1.le (hOutPair t ht1 htT hact l)
  have hBulk_sq : (1 - θ_out) ^ (2 * r) * (pairing (V t l) (C t l.succ)).det ^ 2 ≤
      (pairing (V t l) (C t l.succ) - outlierPairing (V t l) (C t l.succ) U).det ^ 2 := by
    simpa [mul_pow, sq_abs, ← pow_mul, mul_comm r 2] using
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) r) (abs_nonneg _)) hOut_det 2
  have hCard : ((Finset.univ \ U).card : ℝ) ≤ E_l2 t l / r_act ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
    refine (finset_markov_card_mul_le (fun j => ∑ a : Fin r_samp, (z t l a j - z_c) ^ 2) (Finset.univ \ U)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun j hj => ?_)).trans
      (by rw [Finset.sum_comm]; exact hEnergy t ht1 htT hact l)
    have hnot : ¬ ∀ a : Fin r_samp, |z t l a j - z_c| ≤ r_act := by
      simpa [U, bulkNeurons] using (Finset.mem_sdiff.mp hj).2
    push Not at hnot
    obtain ⟨a, ha⟩ := hnot
    exact ((pow_le_pow_left₀ hr_pos.le ha.le 2).trans_eq (sq_abs _)).trans
      (Finset.single_le_sum (fun b _ => sq_nonneg (z t l b j - z_c)) (Finset.mem_univ a))
  exact ⟨hA, hCard, ((show (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * d) *
      (1 + κ_D l) ^ (r * d) * δ_G * δ_D = (1 - θ_out) ^ (2 * r) *
      (ρ₀ * ((1 + κ_G l) ^ (r * d) * δ_G) * ((1 + κ_D l) ^ (r * d) * δ_D)) by ring).le.trans
    (mul_le_mul_of_nonneg_left hArea (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) _))).trans hBulk_sq⟩

end TwoPhaseRatchet

section ValleyExclusivity
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.TrajectoryDischarge.AntiMonopolyValleyIFF

/-- **Universal `(M2)` Single-Neuron Valley Exclusivity `IFF`**:
Derived purely from `(W : OrderKJetMotherWavelet)` and `hz_star : z_star ∈ W.S_active` (`0` extra
hypotheses on `W.σ`; holds simultaneously for signed and unsigned activations across all `k_* ≥ 2`). -/
theorem OrderKJetMotherWavelet.single_neuron_valley_exclusivity_iff
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {ι : Type*} {d C : ℕ} (S S_opp : Finset ι) (hS : S.Nonempty) (hSopp : S_opp.Nonempty)
    (x : ι → (Fin d → ℝ)) (w : Fin d → ℝ)
    (y_pos y_neg : Fin C) (hy : y_pos ≠ y_neg) {γ : ℝ} (hγ : 0 < γ) :
    (∃ (α b₁ : ℝ) (v b_out : Fin C → ℝ), 0 < α ∧
      (∀ i ∈ S, γ ≤ singleNeuronLogit W w α b₁ v b_out (x i) y_pos -
                    singleNeuronLogit W w α b₁ v b_out (x i) y_neg) ∧
      (∀ j ∈ S_opp, γ ≤ singleNeuronLogit W w α b₁ v b_out (x j) y_neg -
                        singleNeuronLogit W w α b₁ v b_out (x j) y_pos)) ↔
    ((∀ i ∈ S, ∀ j ∈ S_opp, w ⬝ᵥ x j < w ⬝ᵥ x i) ∨
     (∀ i ∈ S, ∀ j ∈ S_opp, w ⬝ᵥ x i < w ⬝ᵥ x j)) := by
  constructor
  · rintro ⟨α, b₁, v, b_out, hα, hpos, hneg⟩
    have hpair : ∀ i ∈ S, ∀ j ∈ S_opp,
        2 * γ ≤ (v y_pos - v y_neg) *
          (W.σ (α * (w ⬝ᵥ x i) + b₁) - W.σ (α * (w ⬝ᵥ x j) + b₁)) := fun i hi j hj => by
      have h1 := hpos i hi; have h2 := hneg j hj
      rw [singleNeuronLogit_sub] at h1 h2; linarith
    obtain ⟨i₀, hi₀⟩ := hS; obtain ⟨j₀, hj₀⟩ := hSopp
    have hv_ne : v y_pos - v y_neg ≠ 0 := fun h0 => by
      have hp0 := hpair i₀ hi₀ j₀ hj₀; rw [h0, zero_mul] at hp0; linarith
    rcases lt_or_gt_of_ne hv_ne with hv_lt | hv_gt
    · refine Or.inr fun i hi j hj => ?_
      by_contra hnot; have hge : w ⬝ᵥ x j ≤ w ⬝ᵥ x i := le_of_not_gt hnot
      have hσ_ge := W.hσ_mono _ _ (by nlinarith : α * (w ⬝ᵥ x j) + b₁ ≤ α * (w ⬝ᵥ x i) + b₁)
      nlinarith [hpair i hi j hj]
    · refine Or.inl fun i hi j hj => ?_
      by_contra hnot; have hge : w ⬝ᵥ x i ≤ w ⬝ᵥ x j := le_of_not_gt hnot
      have hσ_le := W.hσ_mono _ _ (by nlinarith : α * (w ⬝ᵥ x i) + b₁ ≤ α * (w ⬝ᵥ x j) + b₁)
      nlinarith [hpair i hi j hj]
  · rintro (hsep₁ | hsep₂)
    · exact single_neuron_sep_construct W hz_star S S_opp hS hSopp x w y_pos y_neg hy hγ hsep₁
    · obtain ⟨α, b₁, v, b_out, hα, h1, h2⟩ :=
        single_neuron_sep_construct W hz_star S_opp S hSopp hS x w y_neg y_pos hy.symm hγ
          (fun j hj i hi => hsep₂ i hi j hj)
      exact ⟨α, b₁, v, b_out, hα, h2, h1⟩

end ValleyExclusivity

end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.ClosureGeneralization.TwoPhaseRatchetValleyExclusivity
