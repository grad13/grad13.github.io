module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
public import Paper.Library.HarmonicFrames.Uncertainty.TensionSplitBounds
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty

Chapter 8 proofs of the Universal Lipschitz Tension–Split Uncertainty Principle (`theorem_3_1_universal_lipschitz_tension_split_uncertainty`) and Smooth Excess-Tension Heisenberg Bound (`theorem_3_2_smooth_excess_tension_heisenberg_bound`).
-/

namespace Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
open Paper.Library.HarmonicFrames.Uncertainty.TensionSplitBounds
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 3.1 (Universal `ReLU` & `tanh` All-Regime Tension `×` Transverse-Split Uncertainty Principle)**:
   `(f_θ x - f_coarse x) ^ 2 ≤ L_σ ^ 2 * v_out ^ 2 * ‖x‖ ^ 2 * ccTension a * (∑ j, ‖w j - w_bar‖ ^ 2)`.
2. **Weighted `L²(p)` Tension `×` Split Bound**:
   Under `∑ i, p i * ‖x i‖ ^ 2 ≤ R_sq`,
   `∑ i, p i * (f_θ (x i) - f_coarse (x i)) ^ 2 ≤ L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a * (∑ j, ‖w j - w_bar‖ ^ 2)`.
3. **All-Regime Tension `×` Split Uncertainty Lower Bound**:
   Whenever `η_high ^ 2 ≤ ∑ i, p i * (Y i - f_coarse (x i)) ^ 2` (`0 < η_high`, `v_out ≠ 0`, `0 < R_sq`)
   and `∑ i, p i * (f_θ (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2`, one has strict symmetry breaking
   `0 < ∑ j, ‖w j - w_bar‖ ^ 2` and
   `ccTension a * (∑ j, ‖w j - w_bar‖ ^ 2) ≥ η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq)`. -/
theorem theorem_3_1_universal_lipschitz_tension_split_uncertainty
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 < L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (x : Fin N → X)
    {R_sq : ℝ} (hR_sq : 0 < R_sq)
    (h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R_sq)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∑ j : Fin k, (w j - blockCentroid w) = 0 ∧
      ∀ z : X,
        (expansionBlock σ v_out a w z - coarsePredictor σ v_out w z) ^ 2 ≤
          L_σ ^ 2 * v_out ^ 2 * ‖z‖ ^ 2 * ccTension a *
            (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∑ i : Fin N, p i *
        (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (0 < ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ∧
      η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) ≤
        ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have h1 : ∀ z : X,
      (expansionBlock σ v_out a w z - coarsePredictor σ v_out w z) ^ 2 ≤
        L_σ ^ 2 * v_out ^ 2 * ‖z‖ ^ 2 * ccTension a *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) :=
    pointwise_lipschitz_tension_split_bound hL.le hLip v_out ha w
  have h2 := weighted_l2_lipschitz_tension_split_bound hL.le hLip v_out ha w hp x h_moment
  have hq := weighted_l2_quarter_separation hp Y
    (fun i => expansionBlock σ v_out a w (x i))
    (fun i => coarsePredictor σ v_out w (x i)) h_sep h_fit
  have hcomb : η_high ^ 2 / 4 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq *
        (ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
    linarith
  have hv_sq : 0 < v_out ^ 2 := sq_pos_of_ne_zero hv
  have hden : 0 < 4 * L_σ ^ 2 * v_out ^ 2 * R_sq := by positivity
  have h3 : η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) ≤
      ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    rw [div_le_iff₀ hden]
    linarith
  have hprod_pos : 0 < ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    have hlow_pos : 0 < η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) :=
      div_pos (sq_pos_of_pos hη) hden
    exact lt_of_lt_of_le hlow_pos h3
  have hsplit_pos : 0 < ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 := by
    by_contra hnot
    have hle : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ≤ 0 := le_of_not_gt hnot
    have hsplit_nn : 0 ≤ ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hzero : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 = 0 := le_antisymm hle hsplit_nn
    rw [hzero, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  exact ⟨⟨sum_sub_blockCentroid_eq_zero hk w, h1⟩, h2, ⟨hsplit_pos, h3⟩⟩

/-! ## 4. Theorem 3.2 — Smooth Excess-Tension Heisenberg Product Lower Bound -/

/-- **Theorem 3.2 (Excess-Tension `(τ_k(a) - 1/k)` Heisenberg Product Lower Bound for Smooth
`tanh` / `C^{1,1}` Activations)**:
For any `k`-unit (`1 ≤ k`) CC-allocated expansion block with `L_σ`-Lipschitz activation `σ`
whose derivative `σ'` satisfies the `C^{1,1}` quadratic remainder bound with constant `L_σ'`
(applicable out-of-the-box to `Real.tanh` with `L_σ = 1`, `σ' = tanhSlope`, `L_σ' = 2` via
`tanh_one_lipschitz` and `tanh_quadratic_remainder_le`):
1. **Symmetric first-order centroid cancellation**:
   `|(v_out / k) * ∑ j, (σ ⟨w j, z⟩ - σ ⟨w_bar, z⟩)| ≤ (|v_out| * L_σ' / (2 * k)) * ‖z‖² * ∑ j, ‖w j - w_bar‖²`.
2. **Asymmetric excess-tension Cauchy–Schwarz bound**:
   `(∑ j, (a j - 1/k) * (σ ⟨w j, z⟩ - σ ⟨w_bar, z⟩))² ≤ (ccTension a - 1/k) * L_σ² * ‖z‖² * ∑ j, ‖w j - w_bar‖²`.
3. **Heisenberg Excess-Tension Uncertainty Lower Bound (exact constant `1 / 16`)**:
   Under `∀ i, ‖x i‖ ≤ R` (`0 < R`), `∑ i, p i = 1`, and small-split tube
   `(∑ j, ‖w j - w_bar‖²) ≤ δ_split_sq` with
   `(|v_out| * L_σ' * R² / (2 * k)) * δ_split_sq ≤ η_high / 4`, fitting an `η_high`-separated
   target `Y` within `η_high / 2` forces
   `(ccTension a - 1 / (k : ℝ)) * (∑ j, ‖w j - w_bar‖ ^ 2) ≥ η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)`
   (which in particular implies the `1 / 32` bound as well). -/
theorem theorem_3_2_smooth_excess_tension_heisenberg_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ σ' : ℝ → ℝ} {L_σ L_σ' : ℝ} (hL : 0 < L_σ) (hL' : 0 ≤ L_σ')
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    {δ_split_sq : ℝ} (h_tube : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ≤ δ_split_sq)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_quad_small : (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq ≤ η_high / 4)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∀ z : X,
      |(v_out / (k : ℝ)) * ∑ j : Fin k,
          (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))| ≤
        (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖z‖ ^ 2 *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∀ z : X,
      (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))) ^ 2 ≤
        (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖z‖ ^ 2 *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (1 / (k : ℝ) < ccTension a ∧
      η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ∧
      η_high ^ 2 / (32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1 := smooth_symmetric_centroid_shift_bound hk hL' hQuad v_out w
  have h2 := asymmetric_excess_tension_split_bound hk hL.le hLip ha w
  set S_split : ℝ := ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2
  have hS_nn : 0 ≤ S_split := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  -- Pointwise upper bound on `(f_θ (x i) - f_coarse (x i)) ^ 2` for each sample `i`
  have hpt_i : ∀ i : Fin N,
      (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
        2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
          ((ccTension a - 1 / (k : ℝ)) * S_split) + η_high ^ 2 / 8 := by
    intro i
    have hxi_sq : ‖x i‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
    set u_i : ℝ := v_out * ∑ j : Fin k, (a j - 1 / (k : ℝ)) *
        (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))
    set s_i : ℝ := (v_out / (k : ℝ)) * ∑ j : Fin k,
        (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))
    have hdecomp : expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i) =
        u_i + s_i := expansionBlock_sub_coarse_excess_decomp hk σ v_out ha w (x i)
    have hu_sq : u_i ^ 2 ≤ L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
        ((ccTension a - 1 / (k : ℝ)) * S_split) := by
      dsimp [u_i]
      rw [mul_pow]
      have ha_i := h2 (x i)
      calc v_out ^ 2 * (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
              (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))) ^ 2
          ≤ v_out ^ 2 * ((ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖x i‖ ^ 2 * S_split) :=
            mul_le_mul_of_nonneg_left ha_i (sq_nonneg v_out)
        _ = (v_out ^ 2 * L_σ ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split)) * ‖x i‖ ^ 2 := by
            ring
        _ ≤ (v_out ^ 2 * L_σ ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split)) * R ^ 2 :=
            mul_le_mul_of_nonneg_left hxi_sq (by positivity)
        _ = L_σ ^ 2 * v_out ^ 2 * R ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split) := by ring
    have hs_abs : |s_i| ≤ η_high / 4 := by
      have hs1 := h1 (x i)
      have hcoeff_nn : 0 ≤ |v_out| * L_σ' / (2 * (k : ℝ)) := by positivity
      have hprod_le : ‖x i‖ ^ 2 * S_split ≤ R ^ 2 * δ_split_sq :=
        mul_le_mul hxi_sq h_tube hS_nn (sq_nonneg R)
      calc |s_i|
          ≤ (|v_out| * L_σ' / (2 * (k : ℝ))) * (‖x i‖ ^ 2 * S_split) := by
            dsimp [s_i, S_split] at hs1 ⊢; linarith
        _ ≤ (|v_out| * L_σ' / (2 * (k : ℝ))) * (R ^ 2 * δ_split_sq) :=
            mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
        _ = (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq := by ring
        _ ≤ η_high / 4 := h_quad_small
    have hs_sq : s_i ^ 2 ≤ η_high ^ 2 / 16 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg s_i) hs_abs 2
      rw [sq_abs] at hsq
      linarith
    have huv : (u_i + s_i) ^ 2 ≤ 2 * u_i ^ 2 + 2 * s_i ^ 2 := by
      have hnn : 0 ≤ (u_i - s_i) ^ 2 := sq_nonneg _
      linarith
    rw [hdecomp]
    linarith
  -- Average against `p` (`∑ i, p i = 1`) and combine with `weighted_l2_quarter_separation`
  have hl2_upper :
      ∑ i : Fin N, p i *
          (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
        2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
          ((ccTension a - 1 / (k : ℝ)) * S_split) + η_high ^ 2 / 8 := by
    set B : ℝ := 2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
        ((ccTension a - 1 / (k : ℝ)) * S_split) + η_high ^ 2 / 8
    calc ∑ i : Fin N, p i *
            (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2
        ≤ ∑ i : Fin N, p i * B :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt_i i) (hp i)
      _ = (∑ i : Fin N, p i) * B := by rw [← Finset.sum_mul]
      _ = B := by rw [hp_sum, one_mul]
  have hq := weighted_l2_quarter_separation hp Y
    (fun i => expansionBlock σ v_out a w (x i))
    (fun i => coarsePredictor σ v_out w (x i)) h_sep h_fit
  have hcore : η_high ^ 2 / 8 ≤
      2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split) := by
    linarith
  have hv_sq : 0 < v_out ^ 2 := sq_pos_of_ne_zero hv
  have hden16 : 0 < 16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 := by positivity
  have hden32 : 0 < 32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 := by positivity
  have h16 : η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      (ccTension a - 1 / (k : ℝ)) * S_split := by
    rw [div_le_iff₀ hden16]
    linarith
  have h32 : η_high ^ 2 / (32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      (ccTension a - 1 / (k : ℝ)) * S_split := by
    have hhalf : η_high ^ 2 / (32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) := by
      rw [div_le_div_iff₀ hden32 hden16]
      have hη_sq : 0 ≤ η_high ^ 2 := sq_nonneg η_high
      nlinarith
    exact le_trans hhalf h16
  have hex_pos : 1 / (k : ℝ) < ccTension a := by
    have hprod_pos : 0 < (ccTension a - 1 / (k : ℝ)) * S_split :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos hη) hden16) h16
    by_contra hnot
    have hle : ccTension a ≤ 1 / (k : ℝ) := le_of_not_gt hnot
    have hzero : ccTension a - 1 / (k : ℝ) = 0 := le_antisymm (by linarith) hex_nn
    rw [hzero, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  exact ⟨h1, h2, ⟨hex_pos, h16, h32⟩⟩

/-! ## 5. Theorem 3.3 — Neural Bernstein–Nikolskii Dirichlet Frequency Gate -/

end
end
end Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
