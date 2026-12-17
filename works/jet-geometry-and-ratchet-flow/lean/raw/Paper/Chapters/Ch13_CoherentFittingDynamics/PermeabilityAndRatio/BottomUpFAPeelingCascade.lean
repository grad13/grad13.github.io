module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.JetWaveletClosure.OrderKMotherWavelet
public import Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade

/-!
# `Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade`

Chapter 13 monograph theorems for bottom-up Feedback Alignment (FA) peeling and fine-tuning
(`0 sorry`, `0 admit`, `0` calculus/limits):
1. `input_laplacian_retention_governs_fa_snr_and_depth_ceiling`: exponential FA-SNR depth ceiling
   `L_max` and peeling SNR restoration.
2. `OrderKJetMotherWavelet.bottom_up_fa_peeling_cascade`: arbitrary-depth (`L : ℕ`) bottom-up FA
   peeling cascade on `(M2)` with dead-top/live-bottom step-0 asymmetry, finite-horizon full-depth
   peeling arrival, and simultaneous graded-wave amplification.
3. `fa_to_aligned_finetune_and_ce_self_quenching`: `O(t⁻²)` FA-to-Jacobian fine-tuning alignment,
   macro-`η` Cross-Entropy exponential Fisher curvature self-quenching, and squared-loss (MSE)
   non-quenching overshoot converse.
-/

@[expose] public section
namespace Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade

noncomputable section
set_option autoImplicit false

/-! ## 1. Input-Laplacian Retention, FA SNR Depth Ceiling & Peeling Restoration -/

/-- **Theorem (`input_laplacian_retention_governs_fa_snr_and_depth_ceiling`)**:
(a) Bottom-up exponential FA-SNR ordering & `L_max` cutoff under `ρ_0 * α_min^l ≤ ρ_l`.
(b) Peeling SNR restoration whenever Layer `l` lowers distortion `0 < ρ_l_after < ρ_l_before`. -/
theorem input_laplacian_retention_governs_fa_snr_and_depth_ceiling :
    (∀ {B_batch p_fa_0 p_fa_l ρ_0 ρ_l α_min SNR_crit : ℝ} (l : ℕ),
      0 < B_batch → 0 < p_fa_l → p_fa_l ≤ p_fa_0 → 0 < ρ_0 → 1 < α_min →
      ρ_0 * α_min ^ l ≤ ρ_l →
      faLayerSNR B_batch p_fa_l ρ_l ≤ faLayerSNR B_batch p_fa_0 ρ_0 / α_min ^ l ∧
      (0 < SNR_crit → faLayerSNR B_batch p_fa_0 ρ_0 / SNR_crit < α_min ^ l →
        faLayerSNR B_batch p_fa_l ρ_l < SNR_crit)) ∧
    (∀ {B_batch p_fa ρ_l_before ρ_l_after : ℝ},
      0 < B_batch → 0 < p_fa → 0 < ρ_l_after → ρ_l_after < ρ_l_before →
      faLayerSNR B_batch p_fa ρ_l_before < faLayerSNR B_batch p_fa ρ_l_after) := by
  refine ⟨fun {B_batch p_fa_0 p_fa_l ρ_0 ρ_l α_min SNR_crit} l hB hp_pos hp_le hρ0 hα hρl => ?_,
    fun {B_batch p_fa ρ_before ρ_after} hB hp h_after hlt => ?_⟩
  · have hα_pos : 0 < α_min ^ l := pow_pos (by linarith) l
    have hden_pos : 0 < ρ_0 * α_min ^ l := mul_pos hρ0 hα_pos
    have hnum : B_batch * p_fa_l ≤ B_batch * p_fa_0 := mul_le_mul_of_nonneg_left hp_le hB.le
    have hsnr_le : faLayerSNR B_batch p_fa_l ρ_l ≤ faLayerSNR B_batch p_fa_0 ρ_0 / α_min ^ l := by
      unfold faLayerSNR; rw [div_div]
      exact div_le_div₀ (mul_nonneg hB.le (hp_pos.le.trans hp_le)) hnum hden_pos hρl
    refine ⟨hsnr_le, fun hSNR hcut => ?_⟩
    have hmul : faLayerSNR B_batch p_fa_0 ρ_0 < α_min ^ l * SNR_crit := (div_lt_iff₀ hSNR).mp hcut
    exact hsnr_le.trans_lt ((div_lt_iff₀ hα_pos).mpr (by linarith))
  · unfold faLayerSNR; exact div_lt_div_of_pos_left (mul_pos hB hp) h_after hlt

/-! ## 2. Arbitrary-Depth Bottom-Up FA Peeling Cascade on `(M2)` -/

private lemma faPeelingTraj_le_of_le (W : OrderKJetMotherWavelet) (z_2 η c_fa : ℝ)
    (hη : 0 ≤ η) (hc_fa : 0 ≤ c_fa) {L : ℕ} (g_0 : Fin (L + 1) → ℝ)
    (hg0 : ∀ k : Fin (L + 1), 0 ≤ g_0 k) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (k : Fin (L + 1)) :
    faPeelingTraj W z_2 η c_fa g_0 t₁ k ≤ faPeelingTraj W z_2 η c_fa g_0 t₂ k := by
  have hmono := (faPeelingTraj_nonneg_and_mono W z_2 η c_fa hη hc_fa g_0 hg0).2
  induction ht with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hmono m k)

/-- **Theorem (`OrderKJetMotherWavelet.bottom_up_fa_peeling_cascade`)**:
For any `(M2)` activation `W` and `z_star ∈ W.S_active`, at the derived active center
`z_2 = z_star + (r + 1) W.h`: (a) zero hidden contrast freezes every deeper layer `0 < l.val` at
`t = 0` while Layer 1 moves strictly positively by `≥ η * c_fa * (2 * w_min) * Δ_star`;
(b) in finite steps `τ_L`, every layer `0..L` peels open past `W.h` with forward contrast `≥ Δ_star`,
and strictly positive initial gaps/contrasts move all hidden layers simultaneously from step `0`. -/
theorem _root_.Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.OrderKJetMotherWavelet.bottom_up_fa_peeling_cascade
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (L : ℕ) {g_in η c_fa : ℝ} (hg_in : W.h ≤ g_in) (hη : 0 < η) (hc_fa : 0 < c_fa) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let g_0 : Fin (L + 1) → ℝ := faPeelingZeroHiddenInit L g_in
      let traj := faPeelingTraj W z_2 η c_fa g_0
      ((∀ l : Fin L, 0 < l.val →
          faPeelingContrast W z_2 g_0 l = 0 ∧ faPeelingStep W z_2 η c_fa g_0 l.succ = 0) ∧
        (∀ hL : 1 ≤ L,
          0 < η * c_fa * (2 * w_min) * Δ_star ∧
            η * c_fa * (2 * w_min) * Δ_star ≤
              faPeelingStep W z_2 η c_fa g_0 (⟨0, hL⟩ : Fin L).succ)) ∧
      (∃ τ_L : ℕ, ∀ t : ℕ, τ_L ≤ t →
        (∀ k : Fin (L + 1), W.h ≤ traj t k) ∧
        (∀ l : Fin L, Δ_star ≤ faPeelingContrast W z_2 (traj t) l)) ∧
      (∀ (g_init : Fin (L + 1) → ℝ),
        (∀ k : Fin (L + 1), 0 < g_init k) →
        (∀ l : Fin L, 0 < faPeelingContrast W z_2 g_init l) →
        ∀ (t : ℕ) (l : Fin L),
          g_init l.succ < faPeelingTraj W z_2 η c_fa g_init (t + 1) l.succ) := by
  intro w_min Δ_star
  obtain ⟨hw_pos, _, r, hr_le, hgap, hsec, _⟩ := W.derived_active_ball_secant_floor hz_star
  refine ⟨r, hr_le, ?_⟩
  intro z_2 g_0 traj
  have h2w_pos : 0 < 2 * w_min := mul_pos zero_lt_two hw_pos
  have hΔ_eq : (W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)) / 2 = Δ_star := by
    have hk : W.k_star - 1 = (W.k_star - 2) + 1 := by have := W.hk_ge_two; omega
    dsimp [Δ_star]; rw [hk, pow_succ, div_div]
  have hΔ_pos : 0 < Δ_star := by dsimp [Δ_star]; have := W.hκ_pos; positivity
  have hΔ_of_h : ∀ g : Fin (L + 1) → ℝ, ∀ l : Fin L, W.h ≤ g l.castSucc →
      Δ_star ≤ faPeelingContrast W z_2 g l := fun g l hge => by
    unfold faPeelingContrast; rw [min_eq_right hge, ← hΔ_eq]; linarith
  have hg0_nn : ∀ k : Fin (L + 1), 0 ≤ g_0 k := fun k =>
    Fin.cases (W.hh_pos.le.trans hg_in) (fun _ => le_rfl) k
  have hpartA : (∀ l : Fin L, 0 < l.val →
        faPeelingContrast W z_2 g_0 l = 0 ∧ faPeelingStep W z_2 η c_fa g_0 l.succ = 0) ∧
      (∀ hL : 1 ≤ L,
        0 < η * c_fa * (2 * w_min) * Δ_star ∧
          η * c_fa * (2 * w_min) * Δ_star ≤
            faPeelingStep W z_2 η c_fa g_0 (⟨0, hL⟩ : Fin L).succ) := by
    refine ⟨fun l hl0 => ?_, fun hL => ⟨mul_pos (mul_pos (mul_pos hη hc_fa) h2w_pos) hΔ_pos, ?_⟩⟩
    · have hm : l.val - 1 < L := by omega
      have hcast : l.castSucc = (⟨l.val - 1, hm⟩ : Fin L).succ := by ext; simp; omega
      have hg_cast : g_0 l.castSucc = 0 := by rw [hcast]; simp only [g_0, faPeelingZeroHiddenInit, Fin.cases_succ]
      have hcon0 : faPeelingContrast W z_2 g_0 l = 0 := by
        unfold faPeelingContrast; rw [hg_cast, min_eq_left W.hh_pos.le, add_zero, sub_zero, sub_self, zero_div]
      have hg_succ : g_0 l.succ = 0 := by simp only [g_0, faPeelingZeroHiddenInit, Fin.cases_succ]
      refine ⟨hcon0, ?_⟩
      simp only [faPeelingStep, Fin.cases_succ, hg_succ, hcon0, mul_zero, add_zero]
    · set l0 : Fin L := ⟨0, hL⟩
      have hcast0 : l0.castSucc = 0 := by ext; rfl
      have hg_00 : g_0 l0.castSucc = g_in := by rw [hcast0]; simp only [g_0, faPeelingZeroHiddenInit, Fin.cases_zero]
      have hcon0 : Δ_star ≤ faPeelingContrast W z_2 g_0 l0 := hΔ_of_h g_0 l0 (hg_00 ▸ hg_in)
      have hg_succ0 : g_0 l0.succ = 0 := by simp only [g_0, faPeelingZeroHiddenInit, Fin.cases_succ]
      simp only [faPeelingStep, Fin.cases_succ, hg_succ0, zero_add]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsec (mul_nonneg hη.le hc_fa.le)) hcon0
        hΔ_pos.le (mul_nonneg (mul_nonneg hη.le hc_fa.le) (h2w_pos.le.trans hsec))
  refine ⟨hpartA, ?_, ?_⟩
  · set δ_step : ℝ := η * c_fa * (2 * w_min) * Δ_star
    have hδ_pos : 0 < δ_step := mul_pos (mul_pos (mul_pos hη hc_fa) h2w_pos) hΔ_pos
    set K_layer : ℕ := Nat.floor (W.h / δ_step) + 1
    have hK_gt : W.h < (K_layer : ℝ) * δ_step :=
      (div_lt_iff₀ hδ_pos).mp (by dsimp [K_layer]; exact_mod_cast Nat.lt_floor_add_one _)
    have hlayer_open : ∀ j : ℕ, j ≤ L → ∀ hLt : j < L + 1, W.h ≤ traj (j * K_layer) ⟨j, hLt⟩ := by
      intro j; induction j with
      | zero =>
        intro _ _
        have h0_eq : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
        have htr : traj 0 0 = g_0 0 := rfl
        rw [h0_eq, zero_mul, htr]; simpa [g_0, faPeelingZeroHiddenInit] using hg_in
      | succ j ih =>
        intro hj hLt
        have hj_lt : j < L := Nat.succ_le_iff.mp hj
        let l : Fin L := ⟨j, hj_lt⟩
        have ih_j : W.h ≤ traj (j * K_layer) l.castSucc := ih (Nat.le_of_succ_le hj) (Nat.lt_succ_of_lt hj_lt)
        have hstep_δ : ∀ s : ℕ,
            traj (j * K_layer + s) l.succ + δ_step ≤ traj (j * K_layer + (s + 1)) l.succ := fun s => by
          have hge_s : W.h ≤ traj (j * K_layer + s) l.castSucc :=
            ih_j.trans (faPeelingTraj_le_of_le W z_2 η c_fa hη.le hc_fa.le g_0 hg0_nn (Nat.le_add_right _ _) _)
          change _ ≤ (faPeelingStep W z_2 η c_fa (traj (j * K_layer + s))) l.succ
          simp only [faPeelingStep, Fin.cases_succ]
          have hmul : δ_step ≤ η * c_fa * symSecant W.σ W.h z_2 *
              faPeelingContrast W z_2 (traj (j * K_layer + s)) l :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsec (mul_nonneg hη.le hc_fa.le))
              (hΔ_of_h _ l hge_s) hΔ_pos.le (mul_nonneg (mul_nonneg hη.le hc_fa.le) (h2w_pos.le.trans hsec))
          linarith
        have hadd_K : ∀ s : ℕ,
            traj (j * K_layer) l.succ + (s : ℝ) * δ_step ≤ traj (j * K_layer + s) l.succ := fun s => by
          induction s with
          | zero => simp
          | succ s ihs => push_cast; linarith [hstep_δ s]
        have h0_le : 0 ≤ traj (j * K_layer) l.succ :=
          (faPeelingTraj_nonneg_and_mono W z_2 η c_fa hη.le hc_fa.le g_0 hg0_nn).1 _ _
        have hsucc_eq : (⟨j + 1, hLt⟩ : Fin (L + 1)) = l.succ := rfl
        rw [hsucc_eq, show (j + 1) * K_layer = j * K_layer + K_layer by ring]
        linarith [hadd_K K_layer, hK_gt]
    refine ⟨L * K_layer, fun t ht => ?_⟩
    have hk_open : ∀ k : Fin (L + 1), W.h ≤ traj t k := fun k => by
      have hk_le : k.val ≤ L := Nat.lt_succ_iff.mp k.isLt
      exact (hlayer_open k.val hk_le k.isLt).trans
        (faPeelingTraj_le_of_le W z_2 η c_fa hη.le hc_fa.le g_0 hg0_nn
          ((Nat.mul_le_mul_right K_layer hk_le).trans ht) k)
    exact ⟨hk_open, fun l => hΔ_of_h (traj t) l (hk_open l.castSucc)⟩
  · intro g_init hg_init hΔ_init t l
    have h1 : g_init l.succ < faPeelingTraj W z_2 η c_fa g_init 1 l.succ := by
      change g_init l.succ < faPeelingStep W z_2 η c_fa g_init l.succ
      simp only [faPeelingStep, Fin.cases_succ]
      exact lt_add_of_pos_right _ (mul_pos (mul_pos (mul_pos hη hc_fa) (lt_of_lt_of_le h2w_pos hsec)) (hΔ_init l))
    exact h1.trans_le (faPeelingTraj_le_of_le W z_2 η c_fa hη.le hc_fa.le g_init
      (fun k => (hg_init k).le) (Nat.succ_le_succ (Nat.zero_le t)) l.succ)

/-! ## 3. `O(t⁻²)` Fine-Tuning Alignment, CE Self-Quenching & MSE Converse -/

private lemma ortho_lincomb_dot {m : ℕ} {u r : Fin m → ℝ} (horth : u ⬝ᵥ r = 0) (a b c d : ℝ) :
    (a • u + b • r) ⬝ᵥ (c • u + d • r) = a * c * (u ⬝ᵥ u) + b * d * (r ⬝ᵥ r) := by
  have hru : r ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact horth
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth, hru]; ring

/-- **Theorem (`fa_to_aligned_finetune_and_ce_self_quenching`)**:
(a) `O(t⁻²)` FA-to-Jacobian fine-tuning alignment with exact `w_traj t` formula and strict 1-step
    alignment improvement whenever `0 < r_perp ⬝ᵥ r_perp`.
(b) Macro-`η` Cross-Entropy exponential curvature self-quenching below `2`, even when `η * Λ_max > 2`.
(c) Squared-loss (MSE) non-quenching overshoot converse: `|e_t| = |1 - η x²|^t |e_0| > |e_0|` for `t ≥ 1`. -/
theorem fa_to_aligned_finetune_and_ce_self_quenching :
    (∀ {m : ℕ} (u_B r_perp : Fin m → ℝ) {γ η α : ℝ},
      0 < u_B ⬝ᵥ u_B → u_B ⬝ᵥ r_perp = 0 → 0 < γ → 0 < η → 0 < α →
      let Δh := γ • u_B + r_perp
      let δ_sq := Δh ⬝ᵥ Δh
      let w_traj := faFinetuneTraj u_B Δh η α
      0 < δ_sq ∧
      (∀ t : ℕ,
        w_traj t = u_B + ((t : ℝ) * (η * α)) • Δh ∧
        faAlignDefect (w_traj t) Δh ≤ (r_perp ⬝ᵥ r_perp) / ((1 + (t : ℝ) * η * α * γ) ^ 2 * δ_sq) ∧
        (0 < r_perp ⬝ᵥ r_perp → faAlignDefect (w_traj (t + 1)) Δh < faAlignDefect (w_traj t) Δh))) ∧
    (∀ (C : ℕ), 2 ≤ C → ∀ (y : Fin C) (p : Fin C → ℝ),
      (∀ c : Fin C, 0 ≤ p c) → ∑ c : Fin C, p c = 1 →
      ∀ {η Λ_max γ_margin : ℝ}, 0 < η → 0 < Λ_max → 0 < γ_margin →
      1 - p y ≤ ((C : ℝ) - 1) * Real.exp (-γ_margin) →
      η * Λ_max * (p y * (1 - p y)) ≤ η * Λ_max * ((C : ℝ) - 1) * Real.exp (-γ_margin) ∧
      (η * Λ_max * ((C : ℝ) - 1) * Real.exp (-γ_margin) < 2 →
        η * Λ_max * (p y * (1 - p y)) < 2)) ∧
    (∀ (C : ℕ), 2 ≤ C → ∀ {η Λ_max : ℝ}, 0 < η → 0 < Λ_max →
      ∃ γ_0 : ℝ, 0 < γ_0 ∧ ∀ {γ_margin : ℝ}, γ_0 ≤ γ_margin →
        η * Λ_max * ((C : ℝ) - 1) * Real.exp (-γ_margin) < 2) ∧
    (∀ {x y η w_0 : ℝ}, x ≠ 0 → 2 < η * x ^ 2 →
      let e_traj : ℕ → ℝ := fun t => mseScalarTraj x y η w_0 t * x - y
      (∀ t : ℕ, e_traj (t + 1) = (1 - η * x ^ 2) * e_traj t ∧
        |e_traj t| = |1 - η * x ^ 2| ^ t * |e_traj 0|) ∧
      (e_traj 0 ≠ 0 → ∀ t : ℕ, 1 ≤ t → |e_traj 0| < |e_traj t|)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m u_B r_perp γ η α hu_pos horth hγ hη hα Δh δ_sq w_traj
    set u_sq : ℝ := u_B ⬝ᵥ u_B; set r_sq : ℝ := r_perp ⬝ᵥ r_perp
    have hr_nn : 0 ≤ r_sq := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hδ_eq : δ_sq = γ ^ 2 * u_sq + r_sq := by
      have hΔ : Δh = γ • u_B + (1 : ℝ) • r_perp := by dsimp [Δh]; rw [one_smul]
      dsimp [δ_sq]; rw [hΔ, ortho_lincomb_dot horth]; ring
    have hδ_pos : 0 < δ_sq := by rw [hδ_eq]; positivity
    have hdecomp : ∀ t : ℕ,
        let c := (t : ℝ) * (η * α)
        w_traj t = (1 + c * γ) • u_B + c • r_perp ∧
        w_traj t ⬝ᵥ w_traj t = (1 + c * γ) ^ 2 * u_sq + c ^ 2 * r_sq ∧
        0 < w_traj t ⬝ᵥ w_traj t ∧
        faAlignDefect (w_traj t) Δh = (u_sq * r_sq) / ((w_traj t ⬝ᵥ w_traj t) * δ_sq) := by
      intro t c
      have hwt : w_traj t = (1 + c * γ) • u_B + c • r_perp := by
        rw [show w_traj t = faFinetuneTraj u_B Δh η α t from rfl, faFinetuneTraj_closed_form]
        dsimp [Δh, c]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnorm : w_traj t ⬝ᵥ w_traj t = (1 + c * γ) ^ 2 * u_sq + c ^ 2 * r_sq := by
        rw [hwt, ortho_lincomb_dot horth]; ring
      have hA_pos : 0 < 1 + c * γ := by dsimp [c]; positivity
      have hnorm_pos : 0 < w_traj t ⬝ᵥ w_traj t := by rw [hnorm]; positivity
      have hdot : w_traj t ⬝ᵥ Δh = (1 + c * γ) * γ * u_sq + c * r_sq := by
        have hΔ : Δh = γ • u_B + (1 : ℝ) • r_perp := by dsimp [Δh]; rw [one_smul]
        rw [hwt, hΔ, ortho_lincomb_dot horth]; ring
      have hden_pos : 0 < (w_traj t ⬝ᵥ w_traj t) * δ_sq := mul_pos hnorm_pos hδ_pos
      have hlag : (w_traj t ⬝ᵥ w_traj t) * δ_sq - (w_traj t ⬝ᵥ Δh) ^ 2 = u_sq * r_sq := by
        rw [hnorm, hδ_eq, hdot]; ring
      have hdef : faAlignDefect (w_traj t) Δh = (u_sq * r_sq) / ((w_traj t ⬝ᵥ w_traj t) * δ_sq) := by
        unfold faAlignDefect
        rw [show (1 : ℝ) - (w_traj t ⬝ᵥ Δh) ^ 2 / ((w_traj t ⬝ᵥ w_traj t) * δ_sq) =
          ((w_traj t ⬝ᵥ w_traj t) * δ_sq - (w_traj t ⬝ᵥ Δh) ^ 2) / ((w_traj t ⬝ᵥ w_traj t) * δ_sq) by
          field_simp [hden_pos.ne'], hlag]
      exact ⟨hwt, hnorm, hnorm_pos, hdef⟩
    refine ⟨hδ_pos, fun t => ⟨faFinetuneTraj_closed_form u_B Δh η α t, ?_, ?_⟩⟩
    · obtain ⟨_, hnorm, _, hdef⟩ := hdecomp t
      set c := (t : ℝ) * (η * α)
      have hA_pos : 0 < 1 + c * γ := by dsimp [c]; positivity
      have hsub_den : 0 < (1 + c * γ) ^ 2 * u_sq * δ_sq := by positivity
      have hden_le : (1 + c * γ) ^ 2 * u_sq * δ_sq ≤ (w_traj t ⬝ᵥ w_traj t) * δ_sq := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) hr_nn)) hδ_pos.le
      rw [hdef]
      calc (u_sq * r_sq) / ((w_traj t ⬝ᵥ w_traj t) * δ_sq)
          ≤ (u_sq * r_sq) / ((1 + c * γ) ^ 2 * u_sq * δ_sq) :=
            div_le_div_of_nonneg_left (mul_nonneg hu_pos.le hr_nn) hsub_den hden_le
        _ = r_sq / ((1 + (t : ℝ) * η * α * γ) ^ 2 * δ_sq) := by
            rw [show 1 + c * γ = 1 + (t : ℝ) * η * α * γ by dsimp [c]; ring]; field_simp [hu_pos.ne']
    · intro hr_pos
      obtain ⟨_, hnorm_t, hpos_t, hdef_t⟩ := hdecomp t
      obtain ⟨_, hnorm_t1, _, hdef_t1⟩ := hdecomp (t + 1)
      have hc_lt : (t : ℝ) * (η * α) < ((t + 1 : ℕ) : ℝ) * (η * α) := by push_cast; nlinarith [mul_pos hη hα]
      have hA_lt : 1 + (t : ℝ) * (η * α) * γ < 1 + ((t + 1 : ℕ) : ℝ) * (η * α) * γ := by nlinarith
      have hA_nn : 0 ≤ 1 + (t : ℝ) * (η * α) * γ := by positivity
      have hc_nn : 0 ≤ (t : ℝ) * (η * α) := by positivity
      have hnorm_lt : w_traj t ⬝ᵥ w_traj t < w_traj (t + 1) ⬝ᵥ w_traj (t + 1) := by
        rw [hnorm_t, hnorm_t1]
        have h1 : (1 + (t : ℝ) * (η * α) * γ) ^ 2 < (1 + ((t + 1 : ℕ) : ℝ) * (η * α) * γ) ^ 2 := by nlinarith
        have h2 : ((t : ℝ) * (η * α)) ^ 2 ≤ (((t + 1 : ℕ) : ℝ) * (η * α)) ^ 2 := by nlinarith
        nlinarith [mul_lt_mul_of_pos_right h1 hu_pos, mul_le_mul_of_nonneg_right h2 hr_nn]
      rw [hdef_t, hdef_t1]
      exact div_lt_div_of_pos_left (mul_pos hu_pos hr_pos) (mul_pos hpos_t hδ_pos)
        (mul_lt_mul_of_pos_right hnorm_lt hδ_pos)
  · intro C _ y p hp_nn hp_sum η Λ_max γ_margin hη hΛ _ hmargin
    have hpy_le : p y ≤ 1 := by
      have hsingle := Finset.single_le_sum (fun c _ => hp_nn c) (Finset.mem_univ y); linarith
    have hprod : p y * (1 - p y) ≤ ((C : ℝ) - 1) * Real.exp (-γ_margin) :=
      (mul_le_of_le_one_left (sub_nonneg.mpr hpy_le) hpy_le).trans hmargin
    have hub : η * Λ_max * (p y * (1 - p y)) ≤ η * Λ_max * ((C : ℝ) - 1) * Real.exp (-γ_margin) :=
      (mul_le_mul_of_nonneg_left hprod (mul_pos hη hΛ).le).trans_eq (by ring)
    exact ⟨hub, fun hlt => hub.trans_lt hlt⟩
  · intro C hC η Λ_max hη hΛ
    have hCm1 : (0 : ℝ) < (C : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      linarith
    have hK_pos : 0 < η * Λ_max * ((C : ℝ) - 1) := mul_pos (mul_pos hη hΛ) hCm1
    refine ⟨max 1 (Real.log (η * Λ_max * ((C : ℝ) - 1))), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro γ_margin hγ
    have hexp_le : Real.exp (-γ_margin) ≤ (η * Λ_max * ((C : ℝ) - 1))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hK_pos ((Real.exp_log hK_pos).symm ▸ Real.exp_le_exp.mpr ((le_max_right _ _).trans hγ))
    calc η * Λ_max * ((C : ℝ) - 1) * Real.exp (-γ_margin)
        ≤ η * Λ_max * ((C : ℝ) - 1) * (η * Λ_max * ((C : ℝ) - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le hK_pos.le
      _ = 1 := mul_inv_cancel₀ hK_pos.ne'
      _ < 2 := one_lt_two
  · intro x y η w_0 _ hηx e_traj
    have hstep : ∀ t : ℕ, e_traj (t + 1) = (1 - η * x ^ 2) * e_traj t := fun t => by
      dsimp [e_traj, mseScalarTraj, mseScalarStep]; ring
    have hclosed : ∀ t : ℕ, e_traj t = (1 - η * x ^ 2) ^ t * e_traj 0 := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hstep t, ih, pow_succ']; ring
    refine ⟨fun t => ⟨hstep t, by rw [hclosed t, abs_mul, abs_pow]⟩, fun he0 t ht => ?_⟩
    have hgt : 1 < |1 - η * x ^ 2| := by rw [lt_abs]; right; linarith
    have hpow_gt : 1 < |1 - η * x ^ 2| ^ t := one_lt_pow₀ hgt (by omega)
    have he0_pos : 0 < |e_traj 0| := abs_pos.mpr he0
    rw [hclosed t, abs_mul, abs_pow]; nlinarith

end
end Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade
