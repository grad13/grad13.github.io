module

public import Paper.MultilayerSGD.VanillaModel
import Mathlib.Tactic

/-!
# Paper.MultilayerSGD.MultilayerRatioLaw — Arbitrary-Depth Vanilla CE-SGD Sensitivity-Ratio Law

Connects `Theorem 15.3` directly to **actual arbitrary-depth `L`-hidden-layer vanilla mini-batch
CE-SGD** (`Paper.MultilayerSGD.VanillaModel`, `ReLU` or `tanh`, arbitrary widths, arbitrary
biases, arbitrary finite `η > 0`, arbitrary mini-batches `B`, zero Taylor remainders, zero
`η → 0`, zero `hw_step` assumption):

1. `firstLayerStepAction_eq_neg_smul_sum`: exact algebraic identity for `(W_0⁺ - W_0) e` as a
   batch-averaged sum of first-layer backpropagated sensitivities `δ_0(B_slot)` weighted by
   `⟨X (B_slot), e⟩`.
2. `theorem_15_6_vanilla_multilayer_one_step_ratio`: exact 1-step ratio between the private-axis
   update norm `‖(W_0⁺ - W_0) e_*‖` and the valley-aligned coherent update
   `⟨u_hat, (W_0⁺ - W_0) e_coh⟩`:
   - `η`, `m_b`, and the entire grown trunk norm `‖δ̄_0‖` cancel identically;
   - `‖(W_0⁺ - W_0) e_*‖ / ⟨u_hat, (W_0⁺ - W_0) e_coh⟩ ≤ (N_*(B) / N_U(B)) * (r_* / β_c) * ((1 + ε) / (1 - ε))`.
3. `theorem_15_7_vanilla_multilayer_trajectory_ratio`: exact `T`-step trajectory telescoping
   across any sequence of states `θ_0, ..., θ_{T-1}` and mini-batches `B_0, ..., B_{T-1}`
   (zero Grönwall, zero `L`-th power blowup):
   - `‖∑_t (W_0^{(t+1)} - W_0^{(t)}) e_*‖ / ⟨u_hat, ∑_t (W_0^{(t+1)} - W_0^{(t)}) e_coh⟩`
     `≤ θ_draw * (r_* / β_c) * ((1 + ε) / (c_ang - ε))`.
-/

namespace Paper.MultilayerSGD.MultilayerRatioLaw

open scoped BigOperators
open Paper.MultilayerSGD.VanillaModel

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Standard Euclidean inner product `∑ c, x c * e c` on input coordinates `Fin d → ℝ`. -/
def inputDot {d : ℕ} (x e : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, x c * e c

/-- Number of mini-batch slots landing in a sample subset `S : Finset (Fin n)`. -/
def batchHits {n m_b : ℕ} (B : Fin m_b → Fin n) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun slot : Fin m_b => B slot ∈ S).card

/-- Exact 1-step first-layer update action along any input direction `e` for an arbitrary-depth
`L`-layer vanilla MLP (`ReLU` or `tanh`, any widths, any biases, any `η`). -/
lemma firstLayerStepAction_eq_neg_smul_sum (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (η : ℝ) (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (e : Fin (arch.widths 0) → ℝ) :
    firstLayerStepAction arch X Y η B θ e =
      (-(η / (m_b : ℝ))) • ∑ slot : Fin m_b,
        inputDot (X (B slot)) e • firstLayerSens arch θ (X (B slot)) (Y (B slot)) := by
  ext r
  simp only [firstLayerStepAction, firstLayerSGDStep, firstLayerSens, inputDot,
    WithLp.equiv_symm_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, smul_eq_mul, sub_sub_cancel_left]
  calc ∑ c : Fin (arch.widths 0),
        (-(η / (m_b : ℝ) * ∑ slot : Fin m_b,
          backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r * X (B slot) c)) * e c
      = -(η / (m_b : ℝ)) * ∑ c : Fin (arch.widths 0),
          (∑ slot : Fin m_b,
            backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r * X (B slot) c) * e c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = -(η / (m_b : ℝ)) * ∑ c : Fin (arch.widths 0),
          ∑ slot : Fin m_b,
            (X (B slot) c * e c) * backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun slot _ => by ring
    _ = -(η / (m_b : ℝ)) * ∑ slot : Fin m_b,
          (∑ c : Fin (arch.widths 0), X (B slot) c * e c) *
            backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun slot _ => by rw [Finset.sum_mul]

/-- Exact 1-step norm bound on a private axis `e_*` active only on a single sample `s_*`. -/
lemma private_step_norm_le (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η r_star ε : ℝ} (hη : 0 < η) (hm_b : 0 < m_b) (hr : 0 < r_star)
    (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (s_star : Fin n) (e_star : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (δ_bar : EuclideanSpace ℝ (Fin (arch.widths 1)))
    (hdisp : ‖firstLayerSens arch θ (X s_star) (Y s_star) - δ_bar‖ ≤ ε * ‖δ_bar‖) :
    ‖firstLayerStepAction arch X Y η B θ e_star‖ ≤
      (η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖ := by
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hηm : 0 ≤ η / (m_b : ℝ) := div_nonneg (le_of_lt hη) (le_of_lt hm_pos)
  rw [firstLayerStepAction_eq_neg_smul_sum, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hηm]
  have hsum_eq :
      ∑ slot : Fin m_b,
        inputDot (X (B slot)) e_star • firstLayerSens arch θ (X (B slot)) (Y (B slot)) =
      ((batchHits B {s_star} : ℝ) * r_star) •
        firstLayerSens arch θ (X s_star) (Y s_star) := by
    have hfilt :
        ∑ slot : Fin m_b,
          inputDot (X (B slot)) e_star • firstLayerSens arch θ (X (B slot)) (Y (B slot)) =
        ∑ slot ∈ Finset.univ.filter (fun slot : Fin m_b => B slot ∈ ({s_star} : Finset (Fin n))),
          r_star • firstLayerSens arch θ (X s_star) (Y s_star) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun slot : Fin m_b => B slot ∈ ({s_star} : Finset (Fin n)))]
      have hzero :
          ∑ slot ∈ Finset.univ.filter (fun slot : Fin m_b => ¬ B slot ∈ ({s_star} : Finset (Fin n))),
            inputDot (X (B slot)) e_star • firstLayerSens arch θ (X (B slot)) (Y (B slot)) = 0 := by
        refine Finset.sum_eq_zero fun slot hslot => ?_
        have hne : B slot ≠ s_star := by
          simpa using (Finset.mem_filter.mp hslot).2
        simp [hpriv (B slot), hne]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun slot hslot => ?_
      have heq : B slot = s_star := by
        simpa using (Finset.mem_filter.mp hslot).2
      simp [heq, hpriv s_star]
    rw [hfilt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rfl
  rw [hsum_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hr))]
  have hsens : ‖firstLayerSens arch θ (X s_star) (Y s_star)‖ ≤ (1 + ε) * ‖δ_bar‖ := by
    have htri := norm_add_le δ_bar (firstLayerSens arch θ (X s_star) (Y s_star) - δ_bar)
    rw [add_sub_cancel] at htri
    linarith
  have hfac : 0 ≤ (η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star) :=
    mul_nonneg hηm (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hr))
  calc (η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star *
          ‖firstLayerSens arch θ (X s_star) (Y s_star)‖)
      = ((η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star)) *
          ‖firstLayerSens arch θ (X s_star) (Y s_star)‖ := by ring
    _ ≤ ((η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star)) *
          ((1 + ε) * ‖δ_bar‖) := mul_le_mul_of_nonneg_left hsens hfac
    _ = (η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖ := by ring

/-- Exact 1-step lower bound on the valley-aligned coherent update along any unit direction `u_hat`
with alignment `⟨u_hat, -δ̄_0⟩ ≥ c_ang * ‖δ̄_0‖` and relative dispersion `≤ ε`. -/
lemma coherent_step_inner_ge (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η β_c c_ang ε : ℝ} (hη : 0 < η) (hm_b : 0 < m_b) (hβ : 0 < β_c) (hε_lt : ε < c_ang)
    (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (U : Finset (Fin n)) (hB_in_U : ∀ slot : Fin m_b, B slot ∈ U)
    (e_coh : Fin (arch.widths 0) → ℝ)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (u_hat δ_bar : EuclideanSpace ℝ (Fin (arch.widths 1)))
    (hu_norm : ‖u_hat‖ = 1)
    (halign : c_ang * ‖δ_bar‖ ≤ inner ℝ u_hat (-δ_bar))
    (hdisp : ∀ s ∈ U, ‖firstLayerSens arch θ (X s) (Y s) - δ_bar‖ ≤ ε * ‖δ_bar‖) :
    (η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (c_ang - ε) * ‖δ_bar‖ ≤
      inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) := by
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hηm : 0 ≤ η / (m_b : ℝ) := div_nonneg (le_of_lt hη) (le_of_lt hm_pos)
  rw [firstLayerStepAction_eq_neg_smul_sum, inner_smul_right, inner_sum]
  have hhits : batchHits B U = m_b := by
    dsimp [batchHits]
    rw [Finset.filter_true_of_mem (fun slot _ => hB_in_U slot), Finset.card_univ, Fintype.card_fin]
  rw [hhits]
  have hslot : ∀ slot : Fin m_b,
      β_c * (c_ang - ε) * ‖δ_bar‖ ≤
        -(inner ℝ u_hat (inputDot (X (B slot)) e_coh •
          firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by
    intro slot
    have hsU : B slot ∈ U := hB_in_U slot
    have hdot_ge : β_c ≤ inputDot (X (B slot)) e_coh := hcoh (B slot) hsU
    have hdot_nn : 0 ≤ inputDot (X (B slot)) e_coh := le_trans (le_of_lt hβ) hdot_ge
    rw [inner_smul_right]
    have hsens_lb : (c_ang - ε) * ‖δ_bar‖ ≤
        -(inner ℝ u_hat (firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by
      set d := firstLayerSens arch θ (X (B slot)) (Y (B slot)) - δ_bar
      have hdecomp : firstLayerSens arch θ (X (B slot)) (Y (B slot)) = δ_bar + d :=
        (add_sub_cancel _ _).symm
      rw [hdecomp, inner_add_right]
      have hcs : |inner ℝ u_hat d| ≤ ‖u_hat‖ * ‖d‖ := abs_real_inner_le_norm u_hat d
      rw [hu_norm, one_mul] at hcs
      have hd_le : ‖d‖ ≤ ε * ‖δ_bar‖ := hdisp (B slot) hsU
      have h_upper : inner ℝ u_hat d ≤ ε * ‖δ_bar‖ := le_trans (le_abs_self _) (le_trans hcs hd_le)
      have hneg : inner ℝ u_hat (-δ_bar) = -inner ℝ u_hat δ_bar := inner_neg_right _ _
      linarith
    have hpos_gap : 0 ≤ (c_ang - ε) * ‖δ_bar‖ :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hε_lt)) (norm_nonneg _)
    calc β_c * (c_ang - ε) * ‖δ_bar‖
        = β_c * ((c_ang - ε) * ‖δ_bar‖) := by ring
      _ ≤ inputDot (X (B slot)) e_coh * ((c_ang - ε) * ‖δ_bar‖) :=
          mul_le_mul_of_nonneg_right hdot_ge hpos_gap
      _ ≤ inputDot (X (B slot)) e_coh *
            (-(inner ℝ u_hat (firstLayerSens arch θ (X (B slot)) (Y (B slot))))) :=
          mul_le_mul_of_nonneg_left hsens_lb hdot_nn
      _ = -(inputDot (X (B slot)) e_coh *
            inner ℝ u_hat (firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by ring
  have hsum_lb : (m_b : ℝ) * (β_c * (c_ang - ε) * ‖δ_bar‖) ≤
      ∑ slot : Fin m_b,
        -(inner ℝ u_hat (inputDot (X (B slot)) e_coh •
          firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by
    calc (m_b : ℝ) * (β_c * (c_ang - ε) * ‖δ_bar‖)
        = ∑ _slot : Fin m_b, (β_c * (c_ang - ε) * ‖δ_bar‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ slot : Fin m_b,
            -(inner ℝ u_hat (inputDot (X (B slot)) e_coh •
              firstLayerSens arch θ (X (B slot)) (Y (B slot)))) :=
          Finset.sum_le_sum fun slot _ => hslot slot
  rw [Finset.sum_neg_distrib] at hsum_lb
  have hmul := mul_le_mul_of_nonneg_left hsum_lb hηm
  linarith

/-- **Theorem 15.6 (Arbitrary-Depth Vanilla CE-SGD 1-Step Trunk-Cancelling Ratio Law)**:
For an actual `L`-hidden-layer vanilla MLP (`ReLU` or `tanh`, any depth `L`, any widths, any
biases, any `η > 0`), on a valley `U` containing private sample `s_*` with valley-mean sensitivity
`δ̄_0 ≠ 0` and relative within-valley sensitivity dispersion `≤ ε < 1`:
`η`, `m_b`, and the entire grown trunk norm `‖δ̄_0‖` cancel identically, yielding:
`‖(W_0⁺ - W_0) e_*‖ / ⟨u_hat, (W_0⁺ - W_0) e_coh⟩ ≤ (N_*(B) / N_U(B)) * (r_* / β_c) * ((1 + ε) / (1 - ε))`. -/
theorem theorem_15_6_vanilla_multilayer_one_step_ratio
    (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η r_star β_c ε : ℝ} (hη : 0 < η) (hm_b : 0 < m_b)
    (hr : 0 < r_star) (hβ : 0 < β_c) (hε_lt : ε < 1)
    (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (U : Finset (Fin n)) (hB_in_U : ∀ slot : Fin m_b, B slot ∈ U)
    (s_star : Fin n) (hs_in_U : s_star ∈ U)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (δ_bar : EuclideanSpace ℝ (Fin (arch.widths 1))) (hδ_ne : δ_bar ≠ 0)
    (hdisp : ∀ s ∈ U, ‖firstLayerSens arch θ (X s) (Y s) - δ_bar‖ ≤ ε * ‖δ_bar‖) :
    let u_hat : EuclideanSpace ℝ (Fin (arch.widths 1)) := (‖δ_bar‖⁻¹) • (-δ_bar)
    0 < inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) ∧
    ‖firstLayerStepAction arch X Y η B θ e_star‖ /
      inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) ≤
        ((batchHits B {s_star} : ℝ) / (batchHits B U : ℝ)) *
          (r_star / β_c) * ((1 + ε) / (1 - ε)) := by
  intro u_hat
  have hδ_pos : 0 < ‖δ_bar‖ := norm_pos_iff.mpr hδ_ne
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hhitsU : batchHits B U = m_b := by
    dsimp [batchHits]
    rw [Finset.filter_true_of_mem (fun slot _ => hB_in_U slot), Finset.card_univ, Fintype.card_fin]
  have hu_norm : ‖u_hat‖ = 1 := by
    dsimp [u_hat]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos),
      inv_mul_cancel₀ (ne_of_gt hδ_pos)]
  have halign : 1 * ‖δ_bar‖ ≤ inner ℝ u_hat (-δ_bar) := by
    dsimp [u_hat]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_neg]
    simp only [conj_trivial]
    have hcalc : ‖δ_bar‖⁻¹ * ‖δ_bar‖ ^ 2 = 1 * ‖δ_bar‖ := by
      field_simp
    linarith
  have hnum := private_step_norm_le arch X Y hη hm_b hr B θ s_star e_star hpriv δ_bar
    (hdisp s_star hs_in_U)
  have hden := coherent_step_inner_ge arch X Y hη hm_b hβ hε_lt B θ U hB_in_U e_coh hcoh
    u_hat δ_bar hu_norm halign hdisp
  have hden_lb_pos : 0 < (η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (1 - ε) * ‖δ_bar‖ := by
    rw [hhitsU]
    have h1 : 0 < 1 - ε := sub_pos.mpr hε_lt
    positivity
  have hden_pos : 0 < inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) :=
    lt_of_lt_of_le hden_lb_pos hden
  refine ⟨hden_pos, ?_⟩
  have hdiv_le :
      ‖firstLayerStepAction arch X Y η B θ e_star‖ /
        inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) ≤
      ((η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖) /
        ((η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (1 - ε) * ‖δ_bar‖) := by
    calc ‖firstLayerStepAction arch X Y η B θ e_star‖ /
          inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh)
        ≤ ((η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖) /
            inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ ≤ ((η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖) /
            ((η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (1 - ε) * ‖δ_bar‖) :=
          div_le_div_of_nonneg_left
            (le_trans (norm_nonneg _) hnum) hden_lb_pos hden
  refine le_trans hdiv_le (le_of_eq ?_)
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hm0 : (m_b : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hδ0 : ‖δ_bar‖ ≠ 0 := ne_of_gt hδ_pos
  have hβ0 : β_c ≠ 0 := ne_of_gt hβ
  have hε0 : 1 - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε_lt)
  rw [hhitsU]
  field_simp

/-- **Theorem 15.7 (Arbitrary-Depth Vanilla CE-SGD `T`-Step Trajectory Ratio Law)**:
Along ANY `T`-step trajectory `θ : Fin T → MLPParams arch` and mini-batch sequence
`B : Fin T → Fin m_b → Fin n` (zero Grönwall, zero `L`-th power blowup, zero `hw_step`),
if the trunk-weighted cumulative private draw clock obeys
`∑_t (η / m_b) * N_*(B_t) * ‖δ̄_t‖ ≤ θ_draw * ∑_t (η / m_b) * N_U(B_t) * ‖δ̄_t‖`
and a unit direction `u_hat` stays aligned with `-δ̄_t` (`c_ang * ‖δ̄_t‖ ≤ ⟨u_hat, -δ̄_t⟩`, `ε < c_ang`),
then the cumulative `T`-step private-to-coherent ratio obeys:
`‖∑_t ΔW_0^{(t)} e_*‖ / ⟨u_hat, ∑_t ΔW_0^{(t)} e_coh⟩ ≤ θ_draw * (r_* / β_c) * ((1 + ε) / (c_ang - ε))`. -/
theorem theorem_15_7_vanilla_multilayer_trajectory_ratio
    (arch : MLPArch) {n m_b T : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η r_star β_c c_ang ε θ_draw : ℝ}
    (hη : 0 < η) (hm_b : 0 < m_b) (hr : 0 < r_star) (hβ : 0 < β_c)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < c_ang)
    (B : Fin T → Fin m_b → Fin n) (θ : Fin T → MLPParams arch)
    (U : Finset (Fin n)) (hB_in_U : ∀ t slot, B t slot ∈ U)
    (s_star : Fin n) (hs_in_U : s_star ∈ U)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (u_hat : EuclideanSpace ℝ (Fin (arch.widths 1))) (hu_norm : ‖u_hat‖ = 1)
    (δ_bar : Fin T → EuclideanSpace ℝ (Fin (arch.widths 1)))
    (halign : ∀ t : Fin T, c_ang * ‖δ_bar t‖ ≤ inner ℝ u_hat (-δ_bar t))
    (hdisp : ∀ t : Fin T, ∀ s ∈ U,
      ‖firstLayerSens arch (θ t) (X s) (Y s) - δ_bar t‖ ≤ ε * ‖δ_bar t‖)
    (hclock_pos : 0 < ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * ‖δ_bar t‖)
    (hdraw : ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) {s_star} : ℝ) * ‖δ_bar t‖ ≤
      θ_draw * ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * ‖δ_bar t‖) :
    let Δ_priv := ∑ t : Fin T, firstLayerStepAction arch X Y η (B t) (θ t) e_star
    let Δ_coh  := ∑ t : Fin T, firstLayerStepAction arch X Y η (B t) (θ t) e_coh
    0 < inner ℝ u_hat Δ_coh ∧
    ‖Δ_priv‖ / inner ℝ u_hat Δ_coh ≤ θ_draw * (r_star / β_c) * ((1 + ε) / (c_ang - ε)) := by
  intro Δ_priv Δ_coh
  set C_U := ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * ‖δ_bar t‖
  set C_p := ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) {s_star} : ℝ) * ‖δ_bar t‖
  have hpriv_le : ‖Δ_priv‖ ≤ r_star * (1 + ε) * C_p := by
    calc ‖Δ_priv‖
        ≤ ∑ t : Fin T, ‖firstLayerStepAction arch X Y η (B t) (θ t) e_star‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t : Fin T,
            (η / (m_b : ℝ)) * (batchHits (B t) {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar t‖ :=
          Finset.sum_le_sum fun t _ =>
            private_step_norm_le arch X Y hη hm_b hr (B t) (θ t) s_star e_star hpriv
              (δ_bar t) (hdisp t s_star hs_in_U)
      _ = r_star * (1 + ε) * C_p := by
          dsimp [C_p]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
  have hpriv_le' : ‖Δ_priv‖ ≤ θ_draw * r_star * (1 + ε) * C_U := by
    have hfac : 0 ≤ r_star * (1 + ε) := by positivity
    calc ‖Δ_priv‖ ≤ r_star * (1 + ε) * C_p := hpriv_le
      _ ≤ r_star * (1 + ε) * (θ_draw * C_U) := mul_le_mul_of_nonneg_left hdraw hfac
      _ = θ_draw * r_star * (1 + ε) * C_U := by ring
  have hcoh_ge : β_c * (c_ang - ε) * C_U ≤ inner ℝ u_hat Δ_coh := by
    dsimp [Δ_coh]
    rw [inner_sum]
    calc β_c * (c_ang - ε) * C_U
        = ∑ t : Fin T,
            (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * β_c * (c_ang - ε) * ‖δ_bar t‖ := by
          dsimp [C_U]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t : Fin T, inner ℝ u_hat (firstLayerStepAction arch X Y η (B t) (θ t) e_coh) :=
          Finset.sum_le_sum fun t _ =>
            coherent_step_inner_ge arch X Y hη hm_b hβ hε_lt (B t) (θ t) U (hB_in_U t)
              e_coh hcoh u_hat (δ_bar t) hu_norm (halign t) (hdisp t)
  have hden_lb_pos : 0 < β_c * (c_ang - ε) * C_U := by
    have hgap : 0 < c_ang - ε := sub_pos.mpr hε_lt
    positivity
  have hden_pos : 0 < inner ℝ u_hat Δ_coh := lt_of_lt_of_le hden_lb_pos hcoh_ge
  refine ⟨hden_pos, ?_⟩
  have hdiv_le :
      ‖Δ_priv‖ / inner ℝ u_hat Δ_coh ≤
        (θ_draw * r_star * (1 + ε) * C_U) / (β_c * (c_ang - ε) * C_U) := by
    calc ‖Δ_priv‖ / inner ℝ u_hat Δ_coh
        ≤ (θ_draw * r_star * (1 + ε) * C_U) / inner ℝ u_hat Δ_coh :=
          div_le_div_of_nonneg_right hpriv_le' (le_of_lt hden_pos)
      _ ≤ (θ_draw * r_star * (1 + ε) * C_U) / (β_c * (c_ang - ε) * C_U) :=
          div_le_div_of_nonneg_left (le_trans (norm_nonneg _) hpriv_le') hden_lb_pos hcoh_ge
  refine le_trans hdiv_le (le_of_eq ?_)
  have hCU0 : C_U ≠ 0 := ne_of_gt hclock_pos
  have hβ0 : β_c ≠ 0 := ne_of_gt hβ
  have hgap0 : c_ang - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε_lt)
  field_simp

end
end
end Paper.MultilayerSGD.MultilayerRatioLaw
