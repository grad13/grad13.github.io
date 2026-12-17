module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch10_DataAndScaling.AugmentationPowerLawScaling

Chapter 10 proofs of Data-Augmentation Reynolds Projection (`prop_11_1_data_augmentation_reynolds_projection`) and `H¹`/`L²` Power-Law Scaling (`prop_11_2_h1_and_l2_power_law_scaling`).
-/

namespace Paper.Chapters.Ch10_DataAndScaling.AugmentationPowerLawScaling

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Proposition 11.1 (Data Augmentation as Orthogonal `r`-Axis Reynolds Projection & SNR Boost)**:
Orthogonal decomposition, shell preservation `R_G (Q_r u) = Q_r (R_G u)`, strict SNR boost,
and complete annihilation when `R_G a_nuis = 0`. -/
theorem prop_11_1_data_augmentation_reynolds_projection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R_G Q_r : H →L[ℝ] H)
    (hidem : R_G.comp R_G = R_G)
    (hsym : ∀ u v : H, inner ℝ (R_G u) v = inner ℝ u (R_G v))
    (hcomm : R_G.comp Q_r = Q_r.comp R_G) :
    (∀ u : H, u = R_G u + (u - R_G u) ∧ inner ℝ (R_G u) (u - R_G u) = 0 ∧
      ‖u‖ ^ 2 = ‖R_G u‖ ^ 2 + ‖u - R_G u‖ ^ 2) ∧
    (∀ u : H, R_G (Q_r u) = Q_r (R_G u)) ∧
    (∀ b_sig a_nuis : H, R_G b_sig = b_sig → b_sig ≠ 0 →
      ((a_nuis - R_G a_nuis ≠ 0 → R_G a_nuis ≠ 0 →
        ‖b_sig‖ ^ 2 / ‖a_nuis‖ ^ 2 < ‖R_G b_sig‖ ^ 2 / ‖R_G a_nuis‖ ^ 2) ∧
       (R_G a_nuis = 0 → ‖R_G (b_sig + a_nuis) - b_sig‖ = 0))) := by
  have horth_pyth : ∀ u : H, u = R_G u + (u - R_G u) ∧
      inner ℝ (R_G u) (u - R_G u) = 0 ∧ ‖u‖ ^ 2 = ‖R_G u‖ ^ 2 + ‖u - R_G u‖ ^ 2 := fun u => by
    have hsplit : u = R_G u + (u - R_G u) := by abel
    have hrr : R_G (R_G u) = R_G u := congrArg (fun T : H →L[ℝ] H => T u) hidem
    have horth : inner ℝ (R_G u) (u - R_G u) = 0 := by
      rw [inner_sub_right, ← hsym (R_G u) u, hrr, sub_self]
    have horth' : inner ℝ (u - R_G u) (R_G u) = 0 := by rw [real_inner_comm]; exact horth
    have hpyth : ‖u‖ ^ 2 = ‖R_G u‖ ^ 2 + ‖u - R_G u‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    exact ⟨hsplit, horth, hpyth⟩
  refine ⟨horth_pyth, fun u => congrArg (fun T : H →L[ℝ] H => T u) hcomm, ?_⟩
  intro b_sig a_nuis hb_inv hb_ne
  refine ⟨fun ha_perp ha_proj => ?_, fun ha0 => by
    rw [map_add, hb_inv, ha0, add_zero, sub_self, norm_zero]⟩
  have hb_pos : 0 < ‖b_sig‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
  have hproj_pos : 0 < ‖R_G a_nuis‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_proj)
  have hperp_pos : 0 < ‖a_nuis - R_G a_nuis‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_perp)
  have ha_pyth : ‖a_nuis‖ ^ 2 = ‖R_G a_nuis‖ ^ 2 + ‖a_nuis - R_G a_nuis‖ ^ 2 :=
    (horth_pyth a_nuis).2.2
  rw [hb_inv, lt_div_iff₀ hproj_pos, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-! ## Section 3: `H¹` vs. `L^∞ / L²` Power-Law Scaling Tail Bounds (`prop:scaling-law`) -/

/-- **Proposition 11.2 (`H¹` Dirichlet-Slope vs. `L^∞ / L²` Power-Law Scaling Tail Bounds)**:
Separates the `H¹` Dirichlet-slope exponent `2β - 2` (`β > 1`) from the `L^∞ / L²` amplitude
exponent `β` (`β > 0`) under `|c j k| ≤ C * (2^(-β))^j`. -/
theorem prop_11_2_h1_and_l2_power_law_scaling
    (c : ℕ → ℕ → ℝ) (C β : ℝ) (hC : 0 ≤ C)
    (hc : ∀ j k : ℕ, |c j k| ≤ C * ((2 : ℝ) ^ (-β)) ^ j) :
    (1 < β →
      (2 : ℝ) ^ (2 - 2 * β) < 1 ∧
      ∀ J M : ℕ,
        ∑ j ∈ Finset.Ico J (J + M),
          (2 : ℝ) ^ (j + 2) * ∑ k ∈ Finset.range (2 ^ j), (c j k) ^ 2 ≤
          (4 * C ^ 2 / (1 - (2 : ℝ) ^ (-(2 * β - 2)))) *
            ((2 : ℝ) ^ J) ^ (-(2 * β - 2))) ∧
    (0 < β →
      (2 : ℝ) ^ (-β) < 1 ∧
      ∀ J M : ℕ,
        ∑ j ∈ Finset.Ico J (J + M), C * ((2 : ℝ) ^ (-β)) ^ j ≤
          (C / (1 - (2 : ℝ) ^ (-β))) * ((2 : ℝ) ^ J) ^ (-β)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  constructor
  · intro hβ
    have hq_lt1 : (2 : ℝ) ^ (2 - 2 * β) < 1 := two_rpow_lt_one_of_neg (by linarith)
    have hexp_eq : (-(2 * β - 2) : ℝ) = 2 - 2 * β := by ring
    refine ⟨hq_lt1, fun J M => ?_⟩
    let q : ℝ := (2 : ℝ) ^ (-(2 * β - 2))
    have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos h2pos _).le
    have hq1 : q < 1 := by dsimp [q]; rw [hexp_eq]; exact hq_lt1
    have hlevel : ∀ j : ℕ,
        (2 : ℝ) ^ (j + 2) * ∑ k ∈ Finset.range (2 ^ j), (c j k) ^ 2 ≤
          (4 * C ^ 2) * q ^ j := by
      intro j
      have hterm : ∀ k ∈ Finset.range (2 ^ j),
          (c j k) ^ 2 ≤ C ^ 2 * (((2 : ℝ) ^ (-β)) ^ j) ^ 2 := by
        intro k _
        have hsq : |c j k| ^ 2 ≤ (C * ((2 : ℝ) ^ (-β)) ^ j) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hc j k) 2
        rw [sq_abs] at hsq
        linarith [show (C * ((2 : ℝ) ^ (-β)) ^ j) ^ 2 =
          C ^ 2 * (((2 : ℝ) ^ (-β)) ^ j) ^ 2 by ring]
      have hsum : ∑ k ∈ Finset.range (2 ^ j), (c j k) ^ 2 ≤
          (2 : ℝ) ^ j * (C ^ 2 * (((2 : ℝ) ^ (-β)) ^ j) ^ 2) :=
        calc ∑ k ∈ Finset.range (2 ^ j), (c j k) ^ 2
            ≤ ∑ _k ∈ Finset.range (2 ^ j), (C ^ 2 * (((2 : ℝ) ^ (-β)) ^ j) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = (2 : ℝ) ^ j * (C ^ 2 * (((2 : ℝ) ^ (-β)) ^ j) ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hq_base : (2 : ℝ) * (2 : ℝ) * ((2 : ℝ) ^ (-β) * (2 : ℝ) ^ (-β)) = q := by
        have h21 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        have hL : (2 : ℝ) * (2 : ℝ) = (2 : ℝ) ^ ((1 : ℝ) + 1) := by
          calc (2 : ℝ) * (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by rw [← h21]
            _ = (2 : ℝ) ^ ((1 : ℝ) + 1) := (Real.rpow_add h2pos 1 1).symm
        rw [hL, (Real.rpow_add h2pos (-β) (-β)).symm, ← Real.rpow_add h2pos]
        dsimp [q]; congr 1; ring
      have hqj : (2 : ℝ) ^ (j + 2) * ((2 : ℝ) ^ j * (C ^ 2 * (((2 : ℝ) ^ (-β)) ^ j) ^ 2)) =
          (4 * C ^ 2) * q ^ j := by
        rw [← hq_base, pow_succ, pow_succ, mul_pow, mul_pow, mul_pow]; ring
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq hqj
    calc ∑ j ∈ Finset.Ico J (J + M),
          (2 : ℝ) ^ (j + 2) * ∑ k ∈ Finset.range (2 ^ j), (c j k) ^ 2
        ≤ ∑ j ∈ Finset.Ico J (J + M), (4 * C ^ 2) * q ^ j :=
          Finset.sum_le_sum fun j _ => hlevel j
      _ ≤ (4 * C ^ 2 / (1 - q)) * q ^ J := geom_tail_Ico_le (by positivity) hq0 hq1 J M
      _ = (4 * C ^ 2 / (1 - (2 : ℝ) ^ (-(2 * β - 2)))) *
            ((2 : ℝ) ^ J) ^ (-(2 * β - 2)) := by dsimp [q]; rw [two_rpow_pow_comm]
  · intro hβ
    have hq_lt1 : (2 : ℝ) ^ (-β) < 1 := two_rpow_lt_one_of_neg (by linarith)
    refine ⟨hq_lt1, fun J M => ?_⟩
    have hq0 : 0 ≤ (2 : ℝ) ^ (-β) := (Real.rpow_pos_of_pos h2pos _).le
    calc ∑ j ∈ Finset.Ico J (J + M), C * ((2 : ℝ) ^ (-β)) ^ j
        ≤ (C / (1 - (2 : ℝ) ^ (-β))) * ((2 : ℝ) ^ (-β)) ^ J :=
          geom_tail_Ico_le hC hq0 hq_lt1 J M
      _ = (C / (1 - (2 : ℝ) ^ (-β))) * ((2 : ℝ) ^ J) ^ (-β) := by rw [two_rpow_pow_comm]

end
end
end Paper.Chapters.Ch10_DataAndScaling.AugmentationPowerLawScaling
