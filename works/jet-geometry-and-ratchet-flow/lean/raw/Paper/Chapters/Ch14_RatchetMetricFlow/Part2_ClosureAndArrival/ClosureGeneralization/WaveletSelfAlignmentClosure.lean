module

public import Paper.Library.SelfAlignmentClosure.WaveletAbsorbedRatchetClosure
public import Paper.Library.SelfAlignmentClosure.RMSNormWaveletSpikeImmunity
public import Paper.Library.SelfAlignmentClosure.CoupledOptimizerSelfAlignment
public import Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity

/-!
# Chapter 14 (Part 2): Wavelet Self-Alignment & Active Laplacian Shell Closure

Monograph theorems covering shear-free wavelet ratchet closure, RMSNorm spike-immune
pairing, coupled isotropic self-healing, two-batch holonomy saddle escape, multi-stage
ratchet growth, and active Laplacian shell descent.
-/

@[expose] public section

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.ClosureGeneralization.WaveletSelfAlignmentClosure
open Paper.Library.Common.LinearAlgebra

noncomputable section
set_option autoImplicit false

section WaveletAbsorbed
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.SelfAlignmentClosure.WaveletAbsorbedRatchetClosure

/-- **`0-P10` Pure-`(M2)` Shear-Free & `outlier_pairing`-Free Wavelet Jet-Ratchet Closure**. -/
theorem shear_free_wavelet_ratchet_closure (Act : OrderKJetMotherWavelet) {L r : ℕ}
    (m : Fin (L + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ) (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L, Fin (m l.succ) → ℝ) (loss : ℕ → ℝ) {Z0 ρ₀ δ_G δ_D M_V E_l2 θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L → ℝ}
    (hZ0 : 0 < Z0) (hZ_tail : Act.Z_tail ≤ Z0) (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hZ0_tail : ∀ l : Fin L,
      ((r : ℝ) * E_l2 / Z0 ^ 2) * (Act.φ_tail Z0) ^ 2 * M_V ^ 2 *
        ((m l.succ : ℝ) * (r : ℝ) * ((2 : ℝ) ^ (Act.k_star - 1) * (Act.L_σ * Act.h)) ^ 2 * M_V ^ 2) ^ (r - 1) ≤
        θ_out ^ 2 * (ρ₀ * δ_G * δ_D))
    (hIgnite : ∀ l : Fin L, IsWaveletAntiTrapped (waveletDual Act (V T₁ l) (z T₁ l)) (C T₁ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      IsWaveletAntiTrapped (waveletDual Act (V t l) (z t l)) (C t l.succ) ρ₀ δ_G δ_D →
      (1 + κ_G l) ^ r * (gram (C t l.succ)).det ≤ (gram (C (t + 1) l.succ)).det)
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      IsWaveletAntiTrapped (waveletDual Act (V t l) (z t l)) (C t l.succ) ρ₀ δ_G δ_D →
      (1 + κ_D l) ^ r * (gram (waveletDual Act (V t l) (z t l))).det ≤
        (gram (waveletDual Act (V (t + 1) l) (z (t + 1) l))).det)
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      IsWaveletAntiTrapped (waveletDual Act (V t l) (z t l)) (C t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (waveletDual Act (V (t + 1) l) (z (t + 1) l)) (C (t + 1) l.succ))
    (hContrast : ∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ (l : Fin L) j b, (C t l.succ j b) ^ 2 ≤ 1)
    (hDualFrob : ∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ (l : Fin L), frobSq (V t l) ≤ M_V ^ 2)
    (hPreactEnergy : ∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ (l : Fin L), ∑ j, (z t l j) ^ 2 ≤ E_l2)
    (hBaseDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
      let V_eff := waveletDual Act (V t l) (z t l)
      let S := tailOutliers (z t l) Z0
      let F_tilde := pairing V_eff (C t l.succ)
      let F_out := waveletOutlierPairing Act (V t l) (C t l.succ) (z t l) S
      IsWaveletAntiTrapped V_eff (C t l.succ) ρ₀ δ_G δ_D ∧ (S.card : ℝ) ≤ E_l2 / Z0 ^ 2 ∧
        (∀ u : Fin r → ℝ, ∑ i : Fin r, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i : Fin r, (F_tilde.mulVec u i) ^ 2) ∧
        ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) * (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤ F_tilde.det ^ 2 ∧
        (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) * (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤ (F_tilde - F_out).det ^ 2) ∧
    ((∃ t ≤ T, loss t ≤ ε_goal) ∨ ((∀ t ≤ T, ε_goal < loss t) ∧ ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal)) ∧
    (loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal → ∃ t ≤ T, loss t ≤ ε_goal) := by
  let B_jet : ℝ := (2 : ℝ) ^ (Act.k_star - 1) * (Act.L_σ * Act.h)
  have hB_nn : 0 ≤ B_jet := mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg Act.hL_pos.le Act.hh_pos.le)
  have hInv : ∀ d : ℕ, T₁ + d ≤ T → (∀ s < T₁ + d, ε_goal < loss s) → ∀ l : Fin L,
      IsWaveletAntiTrapped (waveletDual Act (V (T₁ + d) l) (z (T₁ + d) l)) (C (T₁ + d) l.succ) ρ₀ δ_G δ_D ∧
      (1 + κ_G l) ^ (r * d) * δ_G ≤ (gram (C (T₁ + d) l.succ)).det ∧
      (1 + κ_D l) ^ (r * d) * δ_D ≤ (gram (waveletDual Act (V (T₁ + d) l) (z (T₁ + d) l))).det := by
    intro d
    induction d with
    | zero => exact fun _ _ l => by simpa using ⟨hIgnite l, (hIgnite l).1, (hIgnite l).2.1⟩
    | succ d ih =>
      intro hdT hact l
      have hlt : T₁ + d < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdT
      have hld : ε_goal < loss (T₁ + d) := hact (T₁ + d) (Nat.lt_succ_self _)
      obtain ⟨hA, hGd, hDd⟩ := ih hlt.le (fun s hs => hact s (Nat.lt_succ_of_lt hs)) l
      have hGn : (1 + κ_G l) ^ (r * (d + 1)) * δ_G ≤ (gram (C (T₁ + (d + 1)) l.succ)).det := by
        rw [mul_add, mul_one, pow_add, mul_comm ((1 + κ_G l) ^ (r * d)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hGd (pow_nonneg (by linarith [hκG l]) r)).trans (hStepG (T₁ + d) (Nat.le_add_right T₁ d) hlt hld l hA)
      have hDn : (1 + κ_D l) ^ (r * (d + 1)) * δ_D ≤ (gram (waveletDual Act (V (T₁ + (d + 1)) l) (z (T₁ + (d + 1)) l))).det := by
        rw [mul_add, mul_one, pow_add, mul_comm ((1 + κ_D l) ^ (r * d)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hDd (pow_nonneg (by linarith [hκD l]) r)).trans (hStepD (T₁ + d) (Nat.le_add_right T₁ d) hlt hld l hA)
      exact ⟨⟨(le_mul_of_one_le_left hδG.le (one_le_pow₀ (by linarith [hκG l]))).trans hGn,
        (le_mul_of_one_le_left hδD.le (one_le_pow₀ (by linarith [hκD l]))).trans hDn,
        hStepAlign (T₁ + d) (Nat.le_add_right T₁ d) hlt hld l hA⟩, hGn, hDn⟩
  have hStop : (∃ t ≤ T, loss t ≤ ε_goal) ∨ ((∀ t ≤ T, ε_goal < loss t) ∧ ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal) := by
    by_cases hex : ∃ t ≤ T, loss t ≤ ε_goal
    · exact Or.inl hex
    · push Not at hex
      have hTK : T₁ + (T - T₁) = T := Nat.add_sub_of_le hT
      have h1mε : 0 < 1 - Real.exp (-ε_goal) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hstep : ∀ k ∈ Finset.range (T - T₁),
          c_step * (1 + κ_read) ^ k * (1 - Real.exp (-ε_goal)) ^ 2 ≤ loss (T₁ + k) - loss (T₁ + (k + 1)) := fun k hk => by
        have hk_lt : T₁ + k < T := hTK ▸ Nat.add_lt_add_left (Finset.mem_range.mp hk) T₁
        have hdesc := hBaseDescent (T₁ + k) (Nat.le_add_right T₁ k) hk_lt (hex (T₁ + k) hk_lt.le)
        rw [Nat.add_sub_cancel_left] at hdesc
        have hexp : 1 - Real.exp (-ε_goal) ≤ 1 - Real.exp (-loss (T₁ + k)) := by
          linarith [Real.exp_le_exp.mpr (by linarith [hex (T₁ + k) hk_lt.le] : -loss (T₁ + k) ≤ -ε_goal)]
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mε.le hexp 2) (mul_nonneg hc.le (pow_nonneg (by linarith : 0 ≤ 1 + κ_read) k))
        rw [show T₁ + (k + 1) = T₁ + k + 1 by omega]
        linarith
      have htele : ∑ k ∈ Finset.range (T - T₁), (loss (T₁ + k) - loss (T₁ + (k + 1))) = loss T₁ - loss T := by
        refine (Finset.sum_congr rfl fun _ _ => by ring).trans ((Finset.sum_range_sub (fun k => -loss (T₁ + k)) (T - T₁)).trans ?_)
        rw [Nat.add_zero, hTK]
        ring
      exact Or.inr ⟨hex, lt_of_le_of_lt ((Finset.sum_le_sum hstep).trans_eq htele) (by linarith [hex T le_rfl])⟩
  refine ⟨fun t ht1 htT hact l => ?_, hStop, fun hcap => hStop.elim id fun ⟨_, hlt⟩ => by linarith⟩
  dsimp only
  set F_tilde := pairing (waveletDual Act (V t l) (z t l)) (C t l.succ)
  set F_out := waveletOutlierPairing Act (V t l) (C t l.succ) (z t l) (tailOutliers (z t l) Z0)
  set d : ℕ := t - T₁
  have htd : T₁ + d = t := Nat.add_sub_of_le ht1
  obtain ⟨hA, hGdet, hDdet⟩ := hInv d (htd ▸ htT) (htd ▸ hact) l
  rw [htd] at hA hGdet hDdet
  have hArea : ρ₀ * (1 + κ_G l) ^ (r * d) * (1 + κ_D l) ^ (r * d) * δ_G * δ_D ≤ F_tilde.det ^ 2 := by
    have hal := (le_div_iff₀ (mul_pos (lt_of_lt_of_le hδD hA.2.1) (lt_of_lt_of_le hδG hA.1))).mp hA.2.2
    have hGD := (mul_le_mul hGdet hDdet (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) hδD.le) (lt_of_lt_of_le hδG hA.1).le).trans_eq (mul_comm _ _)
    exact ((show ρ₀ * (1 + κ_G l) ^ (r * d) * (1 + κ_D l) ^ (r * d) * δ_G * δ_D =
      ρ₀ * (((1 + κ_G l) ^ (r * d) * δ_G) * ((1 + κ_D l) ^ (r * d) * δ_D)) by ring).le.trans (mul_le_mul_of_nonneg_left hGD hρ₀.le)).trans hal
  have hF_fl : ρ₀ * δ_G * δ_D ≤ F_tilde.det ^ 2 := by
    have h1G : 1 ≤ (1 + κ_G l) ^ (r * d) := one_le_pow₀ (by linarith [hκG l])
    have h1D : 1 ≤ (1 + κ_D l) ^ (r * d) := one_le_pow₀ (by linarith [hκD l])
    exact ((le_mul_of_one_le_left (by positivity : 0 ≤ ρ₀ * δ_G * δ_D) (one_le_mul_of_one_le_of_one_le h1G h1D)).trans_eq (by ring)).trans hArea
  have hC_bd : ∀ j b, |C t l.succ j b| ≤ 1 := fun j b => by
    nlinarith [hContrast t ht1 htT hact l j b, sq_abs (C t l.succ j b), abs_nonneg (C t l.succ j b)]
  have hV_bd := hDualFrob t ht1 htT hact l
  have hE_bd := hPreactEnergy t ht1 htT hact l
  obtain ⟨hCard, _, hFout_E, _⟩ := wavelet_tail_outlier_pairing_discharge Act (V t l) (C t l.succ) (z t l) hZ0 hZ_tail hC_bd hE_bd
  have hFout_cap : frobSq F_out ≤ ((r : ℝ) * E_l2 / Z0 ^ 2) * (Act.φ_tail Z0) ^ 2 * M_V ^ 2 :=
    hFout_E.trans (mul_le_mul_of_nonneg_left hV_bd (by
      have hE_nn : 0 ≤ E_l2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hE_bd
      positivity))
  have hFt_cap : frobSq F_tilde ≤ (m l.succ : ℝ) * (r : ℝ) * B_jet ^ 2 * M_V ^ 2 := by
    have hProj1 : subsetProj (Finset.univ : Finset (Fin (m l.succ))) = 1 := by simp [subsetProj, Matrix.diagonal_one]
    have hEq : F_tilde = (waveletDual Act (V t l) (z t l))ᵀ * subsetProj Finset.univ * C t l.succ := by simp [F_tilde, pairing, hProj1]
    refine (hEq ▸ (frobSq_wavelet_sub_pairing_le Act (V t l) (C t l.succ) (z t l) Finset.univ B_jet
      (fun j _ => abs_jetK_le_pow_lip Act (z t l j)) hC_bd).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left hV_bd (by positivity))
    simp only [Finset.card_univ, Fintype.card_fin]; ring
  have hFt_nn : 0 ≤ frobSq F_tilde := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFo_nn : 0 ≤ frobSq F_out := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOut_pair : ∀ u : Fin r → ℝ, ∑ i : Fin r, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i : Fin r, (F_tilde.mulVec u i) ^ 2 := fun u => by
    have hΔ : 0 < ρ₀ * δ_G * δ_D := by positivity
    refine le_of_mul_le_mul_left ?_ hΔ
    have h1 := (mul_le_mul_of_nonneg_left (mulVec_sq_sum_le_frobSq F_out u) hΔ.le).trans_eq
      (show (ρ₀ * δ_G * δ_D) * (frobSq F_out * ∑ i, (u i) ^ 2) = frobSq F_out * ((ρ₀ * δ_G * δ_D) * ∑ i, (u i) ^ 2) by ring)
    have h2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF_fl (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hFo_nn).trans
      (mul_le_mul_of_nonneg_left (det_sq_mul_norm_sq_le_frobSq_pow_mulVec F_tilde u) hFo_nn)
    have h3 : (frobSq F_out * (frobSq F_tilde) ^ (r - 1)) * ∑ i, (F_tilde.mulVec u i) ^ 2 ≤
        (ρ₀ * δ_G * δ_D) * (θ_out ^ 2 * ∑ i, (F_tilde.mulVec u i) ^ 2) :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul hFout_cap (pow_le_pow_left₀ hFt_nn hFt_cap (r - 1))
        (pow_nonneg hFt_nn _) (by
          have hE_nn : 0 ≤ E_l2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hE_bd
          positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hZ0_tail l) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq (by ring)
    exact h1.trans ((h2.trans_eq (by ring)).trans h3)
  have hOut_det := outlier_det_lower F_tilde F_out hθ0 hθ1.le hOut_pair
  have hBulk_sq : (1 - θ_out) ^ (2 * r) * F_tilde.det ^ 2 ≤ (F_tilde - F_out).det ^ 2 := by
    simpa [mul_pow, sq_abs, ← pow_mul, mul_comm r 2] using
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) r) (abs_nonneg _)) hOut_det 2
  exact ⟨hA, hCard, hOut_pair, hArea, ((show (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * d) *
      (1 + κ_D l) ^ (r * d) * δ_G * δ_D = (1 - θ_out) ^ (2 * r) * (ρ₀ * (1 + κ_G l) ^ (r * d) * (1 + κ_D l) ^ (r * d) * δ_G * δ_D) by ring).le.trans
    (mul_le_mul_of_nonneg_left hArea (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) _))).trans hBulk_sq⟩

end WaveletAbsorbed

section RMSNormSpikeImmunity
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.SelfAlignmentClosure.RMSNormWaveletSpikeImmunity

/-- **Pure-`(M2)` Master Theorem 3 (`0-P10` RMSNorm Spike-Immune Mother-Wavelet Pairing Closure)**. -/
theorem rmsnorm_m2_spike_immune_pairing_closure (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m))
    {γ γ_spike E_tot : ℝ} (hγ : 0 < γ) (hγ_spike : 0 ≤ γ_spike)
    (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ Real.sqrt E_tot)
    (hZ_tail : Act.Z_tail ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))
    (hS : ∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|)
    (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) :
    let W := m2JetDual Act V (rmsNorm γ z)
    let F_spike := Wᵀ * subsetProj S * C
    Wᵀ * C - F_spike = Wᵀ * subsetProj (Finset.univ \ S) * C ∧
      frobSq F_spike ≤
        (r : ℝ) * (S.card : ℝ) *
          (Act.φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))) ^ 2 * frobSq V :=
  rmsnorm_m2_spike_immune_pairing_bound Act V C z S hγ hγ_spike hrms_pos hrms_le hZ_tail hS hC

end RMSNormSpikeImmunity

section CoupledOptimizer
open Matrix
open scoped BigOperators Matrix
open Paper.Library.SelfAlignmentClosure.CoupledOptimizerSelfAlignment

/-- **Finite-Step Anti-Alignment Self-Healing & `IsAntiTrappedGr` Discharge**. -/
theorem coupledIso_anti_alignment_self_healing {m r : ℕ}
    (CV₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ)
    {η μ_U M_W : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hμ : 0 < μ_U) (hMW : 0 ≤ M_W)
    (hU : ∀ u : Fin r → ℝ, μ_U * (u ⬝ᵥ u) ≤ quadForm (gram (bonding CV₀)) u)
    (hW : ∀ u : Fin r → ℝ, quadForm (gram (antiBonding CV₀)) u ≤ M_W * (u ⬝ᵥ u)) :
    (∀ t : ℕ,
      let CV_t := coupledIsoIter η t CV₀
      (1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ) =
          (1 / 4 : ℝ) • ((1 + η) ^ (2 * t) • gram (bonding CV₀) - (1 - η) ^ (2 * t) • gram (antiBonding CV₀)) ∧
        gram CV_t.1 + gram CV_t.2 =
          (1 / 2 : ℝ) • ((1 + η) ^ (2 * t) • gram (bonding CV₀) + (1 - η) ^ (2 * t) • gram (antiBonding CV₀))) ∧
    (∀ t : ℕ, (1 - η) ^ (2 * t) * M_W ≤ (1 / 4 : ℝ) * (1 + η) ^ (2 * t) * μ_U →
      let CV_t := coupledIsoIter η t CV₀
      let δ := ((1 / 16 : ℝ) * (1 + η) ^ (2 * t) * μ_U) ^ r
      (gram CV_t.1).PosDef ∧ (gram CV_t.2).PosDef ∧
        ((1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)).PosDef ∧
        δ ≤ (gram CV_t.1).det ∧ δ ≤ (gram CV_t.2).det ∧
        0 < (pairing CV_t.2 CV_t.1).det ^ 2 ∧ 0 < grassmannAlign CV_t.2 CV_t.1 ∧
        ∃ ρ₀ > 0, IsAntiTrappedGr CV_t.2 CV_t.1 ρ₀ δ δ) ∧
    (∃ T : ℕ, ∀ t ≥ T, (1 - η) ^ (2 * t) * M_W ≤ (1 / 4 : ℝ) * (1 + η) ^ (2 * t) * μ_U) := by
  refine ⟨fun t => coupledIso_polarization η t CV₀, fun t hdom => ?_, ?_⟩
  · intro CV_t δ; obtain ⟨hBt, hAt⟩ := coupledIso_bonding_antibonding_closed_form η t CV₀
    let A : Matrix (Fin m) (Fin r) ℝ := (1 + η) ^ t • bonding CV₀
    let B : Matrix (Fin m) (Fin r) ℝ := (1 - η) ^ t • antiBonding CV₀
    have hCV1 : CV_t.1 = (1 / 2 : ℝ) • (A - (-B)) :=
      (show CV_t.1 = (1 / 2 : ℝ) • (bonding CV_t + antiBonding CV_t) by ext i j; simp [bonding, antiBonding]; ring).trans
        (by simp [CV_t, A, B, hBt, hAt, sub_neg_eq_add])
    have hCV2 : CV_t.2 = (1 / 2 : ℝ) • (A - B) :=
      (show CV_t.2 = (1 / 2 : ℝ) • (bonding CV_t - antiBonding CV_t) by ext i j; simp [bonding, antiBonding]; ring).trans
        (by simp [CV_t, A, B, hBt, hAt])
    have hA_lb : ∀ u, ((1 + η) ^ (2 * t) * μ_U) * (u ⬝ᵥ u) ≤ quadForm (gram A) u := fun u => by
      have hq : quadForm (gram A) u = (1 + η) ^ (2 * t) * quadForm (gram (bonding CV₀)) u := by
        simp [A, gram_smul, ← pow_mul, mul_comm t 2, quadForm, Matrix.smul_mulVec, dotProduct_smul]
      rw [hq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hU u) (pow_nonneg (by linarith) _)
    have hB_ub : ∀ u, quadForm (gram B) u ≤ (1 / 4 : ℝ) * ((1 + η) ^ (2 * t) * μ_U) * (u ⬝ᵥ u) := fun u => by
      have hq : quadForm (gram B) u = (1 - η) ^ (2 * t) * quadForm (gram (antiBonding CV₀)) u := by
        simp [B, gram_smul, ← pow_mul, mul_comm t 2, quadForm, Matrix.smul_mulVec, dotProduct_smul]
      have h1 := mul_le_mul_of_nonneg_left (hW u) (pow_nonneg (by linarith : 0 ≤ 1 - η) (2 * t))
      rw [hq]; nlinarith [mul_le_mul_of_nonneg_right hdom (dotProduct_self_nonneg u)]
    have hrel1 := hCV1 ▸ half_sub_gram_relLower A (-B) hA_lb (fun u => by simpa [gram] using hB_ub u)
    have hrel2 := hCV2 ▸ half_sub_gram_relLower A B hA_lb hB_ub
    have hc_pos : 0 < (1 / 16 : ℝ) * ((1 + η) ^ (2 * t) * μ_U) := by positivity
    have hpos1 := relLower_posDef posDef_one (gram_isHermitian CV_t.1) hc_pos hrel1
    have hpos2 := relLower_posDef posDef_one (gram_isHermitian CV_t.2) hc_pos hrel2
    have hdet1 : δ ≤ (gram CV_t.1).det := by
      simpa [δ, mul_assoc] using relLower_det_transfer posDef_one (gram_isHermitian CV_t.1) hc_pos.le hrel1
    have hdet2 : δ ≤ (gram CV_t.2).det := by
      simpa [δ, mul_assoc] using relLower_det_transfer posDef_one (gram_isHermitian CV_t.2) hc_pos.le hrel2
    let St := (1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)
    have hSt_herm : St.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by simp [St, Matrix.IsSymm, add_comm])
    have hSt_pos : St.PosDef := relLower_posDef posDef_one hSt_herm
      (by positivity : 0 < (3 / 16 : ℝ) * (1 + η) ^ (2 * t) * μ_U) fun u => by
        have hqU := mul_le_mul_of_nonneg_left (hU u) (pow_nonneg (by linarith : 0 ≤ 1 + η) (2 * t))
        have hqW := mul_le_mul_of_nonneg_left (hW u) (pow_nonneg (by linarith : 0 ≤ 1 - η) (2 * t))
        have hdu := mul_le_mul_of_nonneg_right hdom (dotProduct_self_nonneg u)
        have hqSt : quadForm St u = (1 / 4 : ℝ) * ((1 + η) ^ (2 * t) * quadForm (gram (bonding CV₀)) u -
            (1 - η) ^ (2 * t) * quadForm (gram (antiBonding CV₀)) u) := by
          change quadForm ((1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)) u = _
          rw [(coupledIso_polarization η t CV₀).1]
          simp [quadForm, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        rw [hqSt, show quadForm (1 : Matrix (Fin r) (Fin r) ℝ) u = u ⬝ᵥ u by simp [quadForm]]; nlinarith
    have hdetP_sq_pos : 0 < (pairing CV_t.2 CV_t.1).det ^ 2 :=
      sq_pos_of_ne_zero (posDef_symmPart_det_sq_le (pairing CV_t.2 CV_t.1) hSt_pos).2
    have halign_pos : 0 < grassmannAlign CV_t.2 CV_t.1 :=
      div_pos hdetP_sq_pos (mul_pos (posDef_det_pos hpos2) (posDef_det_pos hpos1))
    exact ⟨hpos1, hpos2, hSt_pos, hdet1, hdet2, hdetP_sq_pos, halign_pos,
      ⟨grassmannAlign CV_t.2 CV_t.1, halign_pos, hpos1, hpos2, hdet1, hdet2, le_rfl⟩⟩
  · obtain ⟨T, hT⟩ := exists_nat_gt ((4 * M_W) / (2 * η * μ_U))
    refine ⟨T, fun t ht => ?_⟩
    have h1_sub : (1 - η) ^ (2 * t) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hbern : 1 + 2 * (t : ℝ) * η ≤ (1 + η) ^ (2 * t) := by
      simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using one_add_mul_le_pow hη0.le (2 * t)
    have hmul : 4 * M_W < (t : ℝ) * (2 * η * μ_U) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * η * μ_U)).mp (hT.trans_le (Nat.cast_le.mpr ht))
    nlinarith [mul_le_mul_of_nonneg_right h1_sub hMW, mul_le_mul_of_nonneg_right hbern hμ.le]

/-- **Discrete Holonomy One-Epoch Strict-Saddle Escape**. -/
theorem two_batch_discrete_holonomy_saddle_escape {m r : ℕ} {η : ℝ} (hη : 0 < η)
    {S K : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) (hK : Kᵀ = -K) (hKne : K ≠ 0)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (hdead : bonding (C₀, V₀) = 0) (hC₀ : (gram C₀).PosDef) :
    let CV_12 := coupledStep η (S - K) (coupledStep η (S + K) (C₀, V₀))
    bonding CV_12 ≠ 0 ∧ ((S * K + K * S).det ≠ 0 → (gram (bonding CV_12)).PosDef) := by
  intro CV_12; have hST : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hkick : bonding CV_12 = (2 * η ^ 2) • (C₀ * (S * K + K * S)) :=
    (two_batch_discrete_holonomy_bonding_kick η S K hST hK C₀ V₀ hdead).1
  let A : Matrix (Fin r) (Fin r) ℝ := S * K + K * S
  have hA_ne : A ≠ 0 := fun h0 => hKne ((posDef_anticommutator_eq_zero_iff hS K).mp h0)
  have hc_ne : 2 * η ^ 2 ≠ 0 := (by positivity : 0 < 2 * η ^ 2).ne'
  refine ⟨fun hB0 => hA_ne ?_, fun hAdet => ?_⟩
  · rw [hkick] at hB0
    have hGCA : gram C₀ * A = 0 := by
      rw [gram, Matrix.mul_assoc, (smul_eq_zero.mp hB0).resolve_left hc_ne, Matrix.mul_zero]
    have hGdet : IsUnit (gram C₀).det := isUnit_iff_ne_zero.mpr (posDef_det_pos hC₀).ne'
    rw [← Matrix.one_mul A, ← Matrix.nonsing_inv_mul _ hGdet, Matrix.mul_assoc, hGCA, Matrix.mul_zero]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian (bonding CV_12)) fun u hu => ?_
    have hAu_ne : A *ᵥ u ≠ 0 := fun h0 => hAdet (det_eq_zero_of_mulVec_eq_zero A hu h0)
    have hq_eq : u ⬝ᵥ (gram (bonding CV_12) *ᵥ u) =
        (2 * η ^ 2) ^ 2 * ((A *ᵥ u) ⬝ᵥ (gram C₀ *ᵥ (A *ᵥ u))) := by
      change quadForm (gram (bonding CV_12)) u = (2 * η ^ 2) ^ 2 * quadForm (gram C₀) (A *ᵥ u)
      rw [hkick, ← quadForm_congruence A (gram C₀) u]; dsimp only [A]
      simp [quadForm, gram, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_smul, smul_eq_mul, sq, Matrix.mul_assoc]
    simpa [hq_eq] using mul_pos (sq_pos_of_ne_zero hc_ne) (hC₀.dotProduct_mulVec_pos hAu_ne)

end CoupledOptimizer

section ActiveLaplacianSchur
open Matrix
open scoped BigOperators Matrix
open Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity

/-- **Multi-Stage Simultaneous Background Ratchet Growth Under Violent Shears (`0-P10`)**:
Stage 2 grows monotonically from `t = 0` at rate `(1 + κ₂)^(2 r₂ T)` under arbitrary time-varying shears `S(t)`. -/
theorem multi_stage_simultaneous_ratchet_growth {m r₁ r₂ : ℕ}
    (T : ℕ) (C₁ : ℕ → Matrix (Fin m) (Fin r₁) ℝ) (C₂ : ℕ → Matrix (Fin m) (Fin r₂) ℝ)
    (A₁ : ℕ → Matrix (Fin r₁) (Fin r₁) ℝ) (A₂ : ℕ → Matrix (Fin r₂) (Fin r₂) ℝ)
    (S : ℕ → Matrix (Fin r₁) (Fin r₂) ℝ) {κ₂ : ℝ} (hG₁₀ : (gram (C₁ 0)).PosDef) (hκ₂ : 0 ≤ κ₂)
    (hStep₁ : ∀ t < T, C₁ (t + 1) = C₁ t * A₁ t) (hStep₂ : ∀ t < T, C₂ (t + 1) = C₁ t * S t + C₂ t * A₂ t)
    (hA₁ : ∀ t < T, (A₁ t).det ≠ 0) (hGrow₂ : ∀ t < T, (1 + κ₂) ^ r₂ ≤ |(A₂ t).det|) :
    (gram (C₁ T)).PosDef ∧
      (1 + κ₂) ^ (2 * r₂ * T) * (schurFine (C₁ 0) (C₂ 0)).det ≤ (schurFine (C₁ T) (C₂ T)).det := by
  induction T with
  | zero => simpa using hG₁₀
  | succ t ih =>
    obtain ⟨hGt, hDet_t⟩ := ih (fun s hs => hStep₁ s (Nat.lt_succ_of_lt hs))
      (fun s hs => hStep₂ s (Nat.lt_succ_of_lt hs)) (fun s hs => hA₁ s (Nat.lt_succ_of_lt hs))
      (fun s hs => hGrow₂ s (Nat.lt_succ_of_lt hs))
    have hlt : t < t + 1 := Nat.lt_succ_self t
    obtain ⟨hG_next, _, _, hSchurDet, _⟩ :=
      multi_stage_borel_schur_invariance (C₁ t) (C₂ t) (A₁ t) (A₂ t) (S t) hGt (hA₁ t hlt)
    rw [← hStep₁ t hlt] at hG_next hSchurDet; rw [← hStep₂ t hlt] at hSchurDet
    have hA₂_sq : (1 + κ₂) ^ (2 * r₂) ≤ (A₂ t).det ^ 2 := by simpa [sq_abs, ← pow_mul, mul_comm r₂ 2] using pow_le_pow_left₀ (pow_nonneg (by linarith) r₂) (hGrow₂ t hlt) 2
    have hSchur_nn : 0 ≤ (schurFine (C₁ t) (C₂ t)).det :=
      posSemidef_det_nonneg (orthoFine_orthog_and_gram (C₁ t) (C₂ t) hGt).2.2.1
    refine ⟨hG_next, ?_⟩
    calc (1 + κ₂) ^ (2 * r₂ * (t + 1)) * (schurFine (C₁ 0) (C₂ 0)).det
        = (1 + κ₂) ^ (2 * r₂) * ((1 + κ₂) ^ (2 * r₂ * t) * (schurFine (C₁ 0) (C₂ 0)).det) := by
            rw [mul_add, mul_one, pow_add]; ring
      _ ≤ (1 + κ₂) ^ (2 * r₂) * (schurFine (C₁ t) (C₂ t)).det := mul_le_mul_of_nonneg_left hDet_t (pow_nonneg (by linarith) _)
      _ ≤ (A₂ t).det ^ 2 * (schurFine (C₁ t) (C₂ t)).det := mul_le_mul_of_nonneg_right hA₂_sq hSchur_nn
      _ = (schurFine (C₁ (t + 1)) (C₂ (t + 1))).det := hSchurDet.symm

/-- **Master Theorem B — `N`-Free Active-Subspace Underparameterized Descent (`0-P10`)**:
Coercivity `μ_act > 0` on the `r_task`-dimensional active subspace (`r_task ≤ m`) guarantees an
`N`-independent 1-step Bregman loss drop `(η / 2) c_act > 0`, **while `m < N` forces `det(H * Hᵀ) = 0`**! -/
theorem active_laplacian_shell_underparam_descent {N m r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H : Matrix (Fin N) (Fin m) ℝ) (R : Matrix (Fin N) (Fin C) ℝ)
    {loss_curr loss_next η L_breg Λ_op μ_act ε_res ε_tail δ_leak θ_leak : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hGap : ε_tail < ε_res) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hCoerc : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v))
    (hLeak : ∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H - U * (Uᵀ * H))ᵀ * Z) ≤ δ_leak ^ 2 * frobSq Z)
    (hLeakCap : δ_leak ^ 2 * ε_tail ≤ θ_leak ^ 2 * (μ_act * (ε_res - ε_tail)))
    (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H * G) ≤ Λ_op ^ 2 * frobSq G)
    (hL_nn : 0 ≤ L_breg) (hη_pos : 0 < η) (hη_mild : η * (L_breg * Λ_op ^ 2) ≤ 1)
    (hRes : ε_res ≤ frobSq R) (hTail : frobSq (R - U * (Uᵀ * R)) ≤ ε_tail)
    (hBreg : loss_next ≤ loss_curr - η * frobInner R (H * (Hᵀ * R)) +
      (L_breg / 2) * η ^ 2 * frobSq (H * (Hᵀ * R))) :
    let c_act := (1 - θ_leak) ^ 2 * μ_act * (ε_res - ε_tail)
    0 < c_act ∧ c_act ≤ frobSq (Hᵀ * R) ∧ loss_next ≤ loss_curr - (η / 2) * c_act ∧
      (m < N → (H * Hᵀ).det = 0 ∧ ∃ w : Fin N → ℝ, w ≠ 0 ∧ (H * Hᵀ) *ᵥ w = 0) := by
  intro c_act
  have hc_pos : 0 < c_act := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) hμ) (sub_pos.mpr hGap)
  have hGradFloor : c_act ≤ frobSq (Hᵀ * R) :=
    (active_shell_coercivity_gradient_floor U H R hU hμ.le hCoerc hRes hTail).2.2.2 hθ0 hθ1.le hLeak hLeakCap
  have hAlign : frobInner R (H * (Hᵀ * R)) = frobSq (Hᵀ * R) := by rw [frobInner_comm, frobInner_mul_left, frobInner_self]
  have hcoeff : (L_breg / 2) * η ^ 2 * Λ_op ^ 2 ≤ η / 2 := by linarith [mul_le_mul_of_nonneg_left hη_mild (by linarith : 0 ≤ η / 2)]
  have hQuadTerm : (L_breg / 2) * η ^ 2 * frobSq (H * (Hᵀ * R)) ≤ (η / 2) * frobSq (Hᵀ * R) :=
    (mul_le_mul_of_nonneg_left (hOp (Hᵀ * R)) (by positivity)).trans
      ((mul_assoc ((L_breg / 2) * η ^ 2) (Λ_op ^ 2) _).symm.le.trans
        (mul_le_mul_of_nonneg_right hcoeff (frobSq_nonneg _)))
  have hDrop : loss_next ≤ loss_curr - (η / 2) * c_act := by
    rw [hAlign] at hBreg; linarith [mul_le_mul_of_nonneg_left hGradFloor (by linarith : 0 ≤ η / 2)]
  exact ⟨hc_pos, hGradFloor, hDrop, fun hunder =>
    ⟨(underparam_full_ntk_det_zero hunder H).1, (underparam_full_ntk_det_zero hunder H).2.1⟩⟩

end ActiveLaplacianSchur

open Paper.Library.SelfAlignmentClosure.CoupledOptimizerSelfAlignment in
open scoped Matrix in
/-- **Unconditional `r = 2` Discrete Holonomy Full-Rank Saddle Escape**. -/
theorem two_batch_discrete_holonomy_saddle_escape_two {m : ℕ} {η : ℝ} (hη : 0 < η)
    {S K : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (hK : Kᵀ = -K) (hKne : K ≠ 0)
    (C₀ V₀ : Matrix (Fin m) (Fin 2) ℝ) (hdead : bonding (C₀, V₀) = 0) (hC₀ : (gram C₀).PosDef) :
    let CV_12 := coupledStep η (S - K) (coupledStep η (S + K) (C₀, V₀))
    bonding CV_12 ≠ 0 ∧ (gram (bonding CV_12)).PosDef := by
  intro CV_12; have hST : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hesc := two_batch_discrete_holonomy_saddle_escape hη hS hK hKne C₀ V₀ hdead hC₀
  exact ⟨hesc.1, hesc.2 ((two_by_two_symm_skew_anticommutator S K hST hK).2 hS hKne)⟩

end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.ClosureGeneralization.WaveletSelfAlignmentClosure
