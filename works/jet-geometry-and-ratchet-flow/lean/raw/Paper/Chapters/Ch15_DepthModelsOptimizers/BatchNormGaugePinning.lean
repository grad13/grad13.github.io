module

public import Paper.Library.MultilayerSGD.BatchNormGaugePinning
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch15_DepthModelsOptimizers.BatchNormGaugePinning — BatchNorm Gauge Pinning & Auto-Annealing

Chapter 15 theorems for two-stage Dynamic/Static BatchNorm on the jet bundle:
1. `theorem_15_12_batchnorm_dynamic_static_gauge_pinning`: Dinh gauge quotient, Pythagorean
   auto-annealing, DC annihilation, unit variance pin, static–dynamic energy split, and
   double-orthogonal backward projection contraction.
2. `theorem_15_13_batchnorm_cross_sample_train_eval_and_annealing`: Cross-sample `O(1/b)`
   leakage, exact train/eval distribution-shift gap, `T`-step `Θ(T^{-1/2})` spherical
   auto-annealing, and minimum batch size.
3. `theorem_15_13b_batchnorm_weight_decay_equilibrium`: Exact `(-1)`-homogeneous BatchNorm +
   weight-decay steady-state norm law.
-/

namespace Paper.Chapters.Ch15_DepthModelsOptimizers.BatchNormGaugePinning

open scoped BigOperators
open Paper.Library.MultilayerSGD.MultilayerJetBundle
open Paper.Library.MultilayerSGD.BatchNormGaugePinning

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 15.12 (Dynamic/Static BatchNorm: Dinh Gauge Quotient, Auto-Annealing, DC/Variance Pinning & Double-Orthogonal Projection)**:
1. `bnDynamic 0 (λ z + s) = bnDynamic 0 z` (`λ > 0`) and `‖w - η g‖² = ‖w‖² + η² ‖g‖²` when `⟨w, g⟩ = 0`.
2. `batchMean (bnDynamic ε z) = 0`, `batchSqNorm (bnDynamic ε z) = batchVar z / (batchVar z + ε) ≤ 1`
   (`= 1` at `ε = 0`), `batchMean (bnFull ε γ β z) = β`, and orthogonal static–dynamic energy split.
3. Double-orthogonal projection `bnDualOrthProj zhat v` onto `{1, ẑ}⊥` contracts by `mean(v)² + ⟨ẑ, v⟩_B²`. -/
theorem theorem_15_12_batchnorm_dynamic_static_gauge_pinning
    {b d : ℕ} (hb : 0 < b) (z zhat v : Fin b → ℝ) (w g : Fin d → ℝ)
    {lam s ε γ β η : ℝ}
    (hlam : 0 < lam) (hvar_pos : 0 < batchVar z) (hε_nn : 0 ≤ ε)
    (horth : vecDot w g = 0) (hw_pos : 0 < vecSqNorm w) (hη_pos : 0 < η)
    (hzhat_mean : batchMean zhat = 0) (hzhat_sq : batchSqNorm zhat = 1) :
    -- (1) Dynamic scale/shift invariance & Pythagorean auto-annealing
    ((∀ i : Fin b, bnDynamic 0 (fun j => lam * z j + s) i = bnDynamic 0 z i) ∧
      vecSqNorm (fun j => w j - η * g j) = vecSqNorm w + η ^ 2 * vecSqNorm g ∧
      η / vecSqNorm (fun j => w j - η * g j) ≤ η / vecSqNorm w) ∧
    -- (2) Dynamic DC annihilation, unit variance pin & orthogonal static-dynamic energy split
    (batchMean (bnDynamic ε z) = 0 ∧
      batchSqNorm (bnDynamic ε z) = batchVar z / (batchVar z + ε) ∧
      batchSqNorm (bnDynamic ε z) ≤ 1 ∧
      batchSqNorm (bnDynamic 0 z) = 1 ∧
      batchMean (bnFull ε γ β z) = β ∧
      batchSqNorm (bnFull ε γ β z) = β ^ 2 + γ ^ 2 * (batchVar z / (batchVar z + ε))) ∧
    -- (3) Dynamic backward double-orthogonal projection contraction
    (batchMean (bnDualOrthProj zhat v) = 0 ∧
      batchInner zhat (bnDualOrthProj zhat v) = 0 ∧
      batchSqNorm (bnDualOrthProj zhat v) =
        batchSqNorm v - (batchMean v) ^ 2 - (batchInner zhat v) ^ 2 ∧
      batchSqNorm (bnDualOrthProj zhat v) ≤ batchSqNorm v) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  -- (1) Scale/shift invariance & Pythagorean auto-annealing
  have hinv : ∀ i : Fin b, bnDynamic 0 (fun j => lam * z j + s) i = bnDynamic 0 z i := by
    intro i
    unfold bnDynamic
    rw [batchMean_affine hb lam s z, batchVar_affine hb lam s z, add_zero, add_zero,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    have hnum : lam * z i + s - (lam * batchMean z + s) = lam * (z i - batchMean z) := by ring
    rw [hnum, mul_div_mul_left _ _ hlam.ne']
  have hpyth : vecSqNorm (fun j => w j - η * g j) = vecSqNorm w + η ^ 2 * vecSqNorm g := by
    simpa using vecSqNorm_orth_comb w g 1 η horth
  have hanneal : η / vecSqNorm (fun j => w j - η * g j) ≤ η / vecSqNorm w :=
    div_le_div_of_nonneg_left hη_pos.le hw_pos
      (by rw [hpyth]; linarith [mul_nonneg (sq_nonneg η) (vecSqNorm_nonneg g)])
  -- (2) DC annihilation, unit variance pin & orthogonal static-dynamic split
  have hden_pos : 0 < batchVar z + ε := by linarith
  have hsqrt_sq : (Real.sqrt (batchVar z + ε)) ^ 2 = batchVar z + ε := Real.sq_sqrt hden_pos.le
  have hdyn_mean : batchMean (bnDynamic ε z) = 0 := by
    unfold batchMean bnDynamic; rw [← Finset.sum_div, sum_sub_batchMean hb z, zero_div, zero_div]
  have hdyn_sq : batchSqNorm (bnDynamic ε z) = batchVar z / (batchVar z + ε) := by
    unfold batchSqNorm bnDynamic
    have hpt : ∀ i : Fin b, ((z i - batchMean z) / Real.sqrt (batchVar z + ε)) ^ 2 =
        (z i - batchMean z) ^ 2 / (batchVar z + ε) := fun i => by rw [div_pow, hsqrt_sq]
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_div, div_right_comm]; rfl
  have hdyn_le_one : batchSqNorm (bnDynamic ε z) ≤ 1 := by rw [hdyn_sq, div_le_one hden_pos]; linarith
  have hdyn_zero : batchSqNorm (bnDynamic 0 z) = 1 := by
    unfold batchSqNorm bnDynamic
    have hsq0 : (Real.sqrt (batchVar z + 0)) ^ 2 = batchVar z := by rw [add_zero, Real.sq_sqrt hvar_pos.le]
    have hpt : ∀ i : Fin b, ((z i - batchMean z) / Real.sqrt (batchVar z + 0)) ^ 2 =
        (z i - batchMean z) ^ 2 / batchVar z := fun i => by rw [div_pow, hsq0]
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_div, div_right_comm]
    exact div_self hvar_pos.ne'
  have hfull_mean : batchMean (bnFull ε γ β z) = β := by
    unfold bnFull; rw [batchMean_affine hb γ β (bnDynamic ε z), hdyn_mean]; ring
  have hfull_sq :
      batchSqNorm (bnFull ε γ β z) = β ^ 2 + γ ^ 2 * (batchVar z / (batchVar z + ε)) := by
    unfold batchSqNorm bnFull
    have hpt : ∀ i : Fin b, (γ * bnDynamic ε z i + β) ^ 2 =
        γ ^ 2 * (bnDynamic ε z i) ^ 2 + (2 * γ * β) * bnDynamic ε z i + β ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hpt i,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_dyn : ∑ i : Fin b, bnDynamic ε z i = 0 := by
      unfold batchMean at hdyn_mean
      exact (div_eq_zero_iff.mp hdyn_mean).resolve_right hb_ne
    have hsum_sq : (∑ i : Fin b, (bnDynamic ε z i) ^ 2) / (b : ℝ) =
        batchVar z / (batchVar z + ε) := hdyn_sq
    rw [hsum_dyn, mul_zero, add_zero, add_div, mul_div_assoc, hsum_sq, mul_div_cancel_left₀ _ hb_ne]
    ring
  -- (3) Dynamic backward double-orthogonal projection
  have hzhat_sum : ∑ i : Fin b, zhat i = 0 :=
    (div_eq_zero_iff.mp hzhat_mean).resolve_right hb_ne
  have hproj_mean : batchMean (bnDualOrthProj zhat v) = 0 := by
    unfold batchMean bnDualOrthProj
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hzhat_sum, mul_zero,
      sub_zero, ← Finset.sum_sub_distrib, sum_sub_batchMean hb v, zero_div]
  have hproj_inner : batchInner zhat (bnDualOrthProj zhat v) = 0 := by
    unfold batchInner bnDualOrthProj
    have hpt : ∀ i : Fin b, zhat i * (v i - batchMean v - batchInner zhat v * zhat i) =
        zhat i * v i - batchMean v * zhat i - batchInner zhat v * (zhat i) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hzhat_sum, mul_zero, sub_zero, sub_div, mul_div_assoc]
    change batchInner zhat v - batchInner zhat v * batchSqNorm zhat = 0; rw [hzhat_sq]; ring
  have hproj_sq : batchSqNorm (bnDualOrthProj zhat v) =
      batchSqNorm v - (batchMean v) ^ 2 - (batchInner zhat v) ^ 2 := by
    set μv := batchMean v
    set cv := batchInner zhat v
    unfold batchSqNorm bnDualOrthProj
    have hpt : ∀ i : Fin b, (v i - μv - cv * zhat i) ^ 2 =
        (v i) ^ 2 - (2 * μv) * v i - (2 * cv) * (zhat i * v i) +
        (2 * μv * cv) * zhat i + μv ^ 2 + cv ^ 2 * (zhat i) ^ 2 := fun i => by ring
    have hsum_v : ∑ i : Fin b, v i = (b : ℝ) * μv := by
      change ∑ i : Fin b, v i = (b : ℝ) * ((∑ i : Fin b, v i) / (b : ℝ)); field_simp [hb_ne]
    have hsum_zv : ∑ i : Fin b, zhat i * v i = (b : ℝ) * cv := by
      change ∑ i : Fin b, zhat i * v i = (b : ℝ) * ((∑ i : Fin b, zhat i * v i) / (b : ℝ)); field_simp [hb_ne]
    have hsum_z2 : ∑ i : Fin b, (zhat i) ^ 2 = (b : ℝ) := by
      have := (div_eq_iff hb_ne).mp hzhat_sq; linarith
    rw [Finset.sum_congr rfl fun i _ => hpt i]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_v, hsum_zv, hzhat_sum, hsum_z2]
    change ((∑ i : Fin b, (v i) ^ 2) - 2 * μv * ((b : ℝ) * μv) - 2 * cv * ((b : ℝ) * cv) +
      2 * μv * cv * 0 + (b : ℝ) * μv ^ 2 + cv ^ 2 * (b : ℝ)) / (b : ℝ) =
      (∑ i : Fin b, (v i) ^ 2) / (b : ℝ) - μv ^ 2 - cv ^ 2
    field_simp [hb_ne]; ring
  have hproj_le : batchSqNorm (bnDualOrthProj zhat v) ≤ batchSqNorm v := by
    rw [hproj_sq]; nlinarith [sq_nonneg (batchMean v), sq_nonneg (batchInner zhat v)]
  exact ⟨⟨hinv, hpyth, hanneal⟩,
    ⟨hdyn_mean, hdyn_sq, hdyn_le_one, hdyn_zero, hfull_mean, hfull_sq⟩,
    ⟨hproj_mean, hproj_inner, hproj_sq, hproj_le⟩⟩

/-- **Theorem 15.13 (Dynamic BatchNorm Cross-Sample `O(1/b)` Leakage, Train/Eval Gap & `T`-Step `Θ(T^{-1/2})` Spherical Auto-Annealing)**:
1. **Cross-Sample `O(1/b)` Private Perturbation**: for `z'` differing from `z` only at `i_star` by `≤ Δ_*`,
   `|bnDynamic ε z' i - bnDynamic ε z i| ≤ (1 / b) * (Δ_* / σ₀ + M * Δ_* * (2 M + Δ_*) / (2 σ₀³))` (`i ≠ i_star`).
2. **Exact Train/Eval Distribution-Shift Gap**:
   `|y_tr - y_ev| ≤ |γ| * (|μ_B - μ_pop| / σ₀ + M * |v_B - v_pop| / (2 σ₀³))`.
3. **Explicit `Θ(T^{-1/2})` `(-1)`-Homogeneous Spherical Auto-Annealing**:
   Over `T` orthogonal-gradient steps with spherical floor `g_sph_min_sq ≤ vecSqNorm (w t) * vecSqNorm (g t)`,
   `(vecSqNorm (w 0))² + 2 T η² g_sph_min_sq ≤ (vecSqNorm (w T))²`, so
   `η / vecSqNorm (w T) ≤ η / √((vecSqNorm (w 0))² + 2 T η² g_sph_min_sq)`.
4. **Minimum Batch Size**: `C_BN < (1 - ε_disp) * b → ε_disp + C_BN / b < 1`. -/
theorem theorem_15_13_batchnorm_cross_sample_train_eval_and_annealing
    {b d : ℕ} (hb : 0 < b) (z z' : Fin b → ℝ) (i_star : Fin b)
    (hother : ∀ i : Fin b, i ≠ i_star → z' i = z i)
    {ε Δ_star M σ₀ : ℝ} (hε_nn : 0 ≤ ε) (hΔ : |z' i_star - z i_star| ≤ Δ_star)
    (hM : ∀ i : Fin b, |z i - batchMean z| ≤ M) (hM_nn : 0 ≤ M)
    (hσ₀_pos : 0 < σ₀)
    (hσ : σ₀ ≤ Real.sqrt (batchVar z + ε)) (hσ' : σ₀ ≤ Real.sqrt (batchVar z' + ε))
    {γ β z_val μ_B μ_pop v_B v_pop : ℝ}
    (hv_B : 0 ≤ v_B) (hv_pop : 0 ≤ v_pop)
    (hσB : σ₀ ≤ Real.sqrt (v_B + ε)) (hσpop : σ₀ ≤ Real.sqrt (v_pop + ε))
    (hzM : |z_val - μ_pop| ≤ M)
    (T : ℕ) (w g : ℕ → Fin d → ℝ) {η g_sph_min_sq : ℝ}
    (hw₀_pos : 0 < vecSqNorm (w 0)) (hη_pos : 0 < η) (hg_sph_nn : 0 ≤ g_sph_min_sq)
    (hstep : ∀ t, t < T → ∀ j, w (t + 1) j = w t j - η * g t j)
    (horth : ∀ t, t < T → vecDot (w t) (g t) = 0)
    (hg_sph : ∀ t, t < T → g_sph_min_sq ≤ vecSqNorm (w t) * vecSqNorm (g t))
    {C_BN ε_disp : ℝ} (hb_min : C_BN < (1 - ε_disp) * (b : ℝ)) :
    -- (1) Cross-sample O(1/b) leakage on every clean sample i ≠ i_star
    (∀ i : Fin b, i ≠ i_star →
      |bnDynamic ε z' i - bnDynamic ε z i| ≤
        (1 / (b : ℝ)) * (Δ_star / σ₀ + M * Δ_star * (2 * M + Δ_star) / (2 * σ₀ ^ 3))) ∧
    -- (2) Exact train/eval gap
    (|(γ * ((z_val - μ_B) / Real.sqrt (v_B + ε)) + β) -
      (γ * ((z_val - μ_pop) / Real.sqrt (v_pop + ε)) + β)| ≤
      |γ| * (|μ_B - μ_pop| / σ₀ + M * |v_B - v_pop| / (2 * σ₀ ^ 3))) ∧
    -- (3) Explicit Θ(T^{-1/2}) (-1)-homogeneous spherical auto-annealing over T steps
    ((vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq ≤ (vecSqNorm (w T)) ^ 2 ∧
      Real.sqrt ((vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq) ≤ vecSqNorm (w T) ∧
      η / vecSqNorm (w T) ≤
        η / Real.sqrt ((vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq)) ∧
    -- (4) Minimum batch size preserves coherent-vs-private dispersion margin < 1
    (ε_disp + C_BN / (b : ℝ) < 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hΔ_nn : 0 ≤ Δ_star := le_trans (abs_nonneg _) hΔ
  -- (1) Cross-sample O(1/b) leakage
  have hcross : ∀ i : Fin b, i ≠ i_star →
      |bnDynamic ε z' i - bnDynamic ε z i| ≤
        (1 / (b : ℝ)) * (Δ_star / σ₀ + M * Δ_star * (2 * M + Δ_star) / (2 * σ₀ ^ 3)) := by
    intro i hi
    unfold bnDynamic
    rw [hother i hi]
    have hdiff := batch_one_sample_mean_var_diff hb z z' i_star hother
    have hmean_abs : |batchMean z' - batchMean z| ≤ Δ_star / (b : ℝ) := by
      rw [hdiff.1, abs_div, abs_of_pos hb_pos]
      exact div_le_div_of_nonneg_right hΔ hb_pos.le
    have hvar_abs : |batchVar z' - batchVar z| ≤ Δ_star * (2 * M + Δ_star) / (b : ℝ) := by
      rw [hdiff.2, abs_mul, abs_div, abs_of_pos hb_pos]
      have h1b : |1 - 1 / (b : ℝ)| ≤ 1 := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hinv_le : 1 / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hb1
        have hinv_nn : 0 ≤ 1 / (b : ℝ) := div_nonneg zero_le_one hb_pos.le
        rw [abs_of_nonneg (by linarith)]; linarith
      have hfac : |2 * (z i_star - batchMean z) + (1 - 1 / (b : ℝ)) * (z' i_star - z i_star)| ≤
          2 * M + Δ_star := by
        calc |2 * (z i_star - batchMean z) + (1 - 1 / (b : ℝ)) * (z' i_star - z i_star)|
            ≤ |2 * (z i_star - batchMean z)| + |(1 - 1 / (b : ℝ)) * (z' i_star - z i_star)| :=
              abs_add_le _ _
          _ = 2 * |z i_star - batchMean z| + |1 - 1 / (b : ℝ)| * |z' i_star - z i_star| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * M + 1 * Δ_star := by
              have h1 := hM i_star
              have h2 := mul_le_mul h1b hΔ (abs_nonneg _) zero_le_one
              linarith
          _ = 2 * M + Δ_star := by ring
      calc |z' i_star - z i_star| / (b : ℝ) *
            |2 * (z i_star - batchMean z) + (1 - 1 / (b : ℝ)) * (z' i_star - z i_star)|
          ≤ (Δ_star / (b : ℝ)) * (2 * M + Δ_star) :=
            mul_le_mul (div_le_div_of_nonneg_right hΔ hb_pos.le) hfac (abs_nonneg _)
              (div_nonneg hΔ_nn hb_pos.le)
        _ = Δ_star * (2 * M + Δ_star) / (b : ℝ) := by ring
    have hσ_diff : |Real.sqrt (batchVar z' + ε) - Real.sqrt (batchVar z + ε)| ≤
        Δ_star * (2 * M + Δ_star) / (2 * σ₀ * (b : ℝ)) := by
      have ha : 0 ≤ batchVar z' + ε := add_nonneg (batchVar_nonneg z') hε_nn
      have hc : 0 ≤ batchVar z + ε := add_nonneg (batchVar_nonneg z) hε_nn
      have hsum : 2 * σ₀ ≤ Real.sqrt (batchVar z' + ε) + Real.sqrt (batchVar z + ε) := by linarith
      rw [sqrt_sub_sqrt_eq_div ha hc (by linarith), abs_div,
        abs_of_pos (by linarith : 0 < Real.sqrt (batchVar z' + ε) + Real.sqrt (batchVar z + ε))]
      have hsub : batchVar z' + ε - (batchVar z + ε) = batchVar z' - batchVar z := by ring
      rw [hsub]
      calc |batchVar z' - batchVar z| / (Real.sqrt (batchVar z' + ε) + Real.sqrt (batchVar z + ε))
          ≤ (Δ_star * (2 * M + Δ_star) / (b : ℝ)) / (2 * σ₀) :=
            div_le_div₀ (div_nonneg (mul_nonneg hΔ_nn (by linarith)) hb_pos.le) hvar_abs
              (by linarith) hsum
        _ = Δ_star * (2 * M + Δ_star) / (2 * σ₀ * (b : ℝ)) := by
            rw [div_div, mul_comm (b : ℝ) (2 * σ₀)]
    have hfb := bn_frac_perturbation_bound (μ' := batchMean z') hM_nn hσ₀_pos hσ hσ' (hM i)
    have h1 : |batchMean z' - batchMean z| / σ₀ ≤ (1 / (b : ℝ)) * (Δ_star / σ₀) := by
      calc |batchMean z' - batchMean z| / σ₀ ≤ (Δ_star / (b : ℝ)) / σ₀ :=
            div_le_div_of_nonneg_right hmean_abs hσ₀_pos.le
        _ = (1 / (b : ℝ)) * (Δ_star / σ₀) := by ring
    have h2 : M * |Real.sqrt (batchVar z' + ε) - Real.sqrt (batchVar z + ε)| / σ₀ ^ 2 ≤
        (1 / (b : ℝ)) * (M * Δ_star * (2 * M + Δ_star) / (2 * σ₀ ^ 3)) := by
      calc M * |Real.sqrt (batchVar z' + ε) - Real.sqrt (batchVar z + ε)| / σ₀ ^ 2
          ≤ M * (Δ_star * (2 * M + Δ_star) / (2 * σ₀ * (b : ℝ))) / σ₀ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_diff hM_nn) (sq_nonneg σ₀)
        _ = (1 / (b : ℝ)) * (M * Δ_star * (2 * M + Δ_star) / (2 * σ₀ ^ 3)) := by
            field_simp [hb_pos.ne', hσ₀_pos.ne']
    linarith
  -- (2) Train/Eval gap
  have hte :
      |(γ * ((z_val - μ_B) / Real.sqrt (v_B + ε)) + β) -
        (γ * ((z_val - μ_pop) / Real.sqrt (v_pop + ε)) + β)| ≤
        |γ| * (|μ_B - μ_pop| / σ₀ + M * |v_B - v_pop| / (2 * σ₀ ^ 3)) := by
    have hfac : (γ * ((z_val - μ_B) / Real.sqrt (v_B + ε)) + β) -
        (γ * ((z_val - μ_pop) / Real.sqrt (v_pop + ε)) + β) =
        γ * ((z_val - μ_B) / Real.sqrt (v_B + ε) - (z_val - μ_pop) / Real.sqrt (v_pop + ε)) := by ring
    rw [hfac, abs_mul]
    have hσ_diff : |Real.sqrt (v_B + ε) - Real.sqrt (v_pop + ε)| ≤ |v_B - v_pop| / (2 * σ₀) := by
      have ha : 0 ≤ v_B + ε := add_nonneg hv_B hε_nn
      have hc : 0 ≤ v_pop + ε := add_nonneg hv_pop hε_nn
      have hsum : 2 * σ₀ ≤ Real.sqrt (v_B + ε) + Real.sqrt (v_pop + ε) := by linarith
      rw [sqrt_sub_sqrt_eq_div ha hc (by linarith), abs_div,
        abs_of_pos (by linarith : 0 < Real.sqrt (v_B + ε) + Real.sqrt (v_pop + ε)),
        show v_B + ε - (v_pop + ε) = v_B - v_pop by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hsum
    have hfb := bn_frac_perturbation_bound (μ' := μ_B) hM_nn hσ₀_pos hσpop hσB hzM
    have h2 : M * |Real.sqrt (v_B + ε) - Real.sqrt (v_pop + ε)| / σ₀ ^ 2 ≤
        M * |v_B - v_pop| / (2 * σ₀ ^ 3) := by
      calc M * |Real.sqrt (v_B + ε) - Real.sqrt (v_pop + ε)| / σ₀ ^ 2
          ≤ M * (|v_B - v_pop| / (2 * σ₀)) / σ₀ ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_diff hM_nn) (sq_nonneg σ₀)
        _ = M * |v_B - v_pop| / (2 * σ₀ ^ 3) := by field_simp [hσ₀_pos.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg γ)
  -- (3) T-step explicit Θ(T^{-1/2}) (-1)-homogeneous spherical auto-annealing
  have hwT_sq_lb := trajectory_spherical_norm_sq_growth T w g hstep horth hg_sph
  have hwT_lb :
      Real.sqrt ((vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq) ≤ vecSqNorm (w T) := by
    calc Real.sqrt ((vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq)
        ≤ Real.sqrt ((vecSqNorm (w T)) ^ 2) := Real.sqrt_le_sqrt hwT_sq_lb
      _ = vecSqNorm (w T) := Real.sqrt_sq (vecSqNorm_nonneg (w T))
  have hrad_pos : 0 < (vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq := by
    have h0 : 0 < (vecSqNorm (w 0)) ^ 2 := sq_pos_of_pos hw₀_pos
    have hnn : 0 ≤ 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg η)) hg_sph_nn
    linarith
  have hanneal_T : η / vecSqNorm (w T) ≤
      η / Real.sqrt ((vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq) :=
    div_le_div_of_nonneg_left hη_pos.le (Real.sqrt_pos.mpr hrad_pos) hwT_lb
  -- (4) Minimum batch size
  have hbatch_ok : ε_disp + C_BN / (b : ℝ) < 1 := by
    have hdiv : C_BN / (b : ℝ) < 1 - ε_disp := (div_lt_iff₀ hb_pos).mpr hb_min
    linarith
  exact ⟨hcross, hte, ⟨hwT_sq_lb, hwT_lb, hanneal_T⟩, hbatch_ok⟩

/-- **Theorem 15.13b (`(-1)`-Homogeneous BatchNorm + Weight-Decay Steady-State Norm Law)**:
For `w_plus = (1 - η * lam_w) • w - η • g` with `⟨w, g⟩ = 0` and `‖w‖² * ‖g‖² = g_tilde_sq`
(`0 < vecSqNorm w`, `0 < η`, `0 < lam_w`, `η * lam_w < 2`), norm stationarity holds iff
`(vecSqNorm w) ^ 2 = η * g_tilde_sq / (lam_w * (2 - η * lam_w))`. -/
theorem theorem_15_13b_batchnorm_weight_decay_equilibrium
    {d : ℕ} (w g : Fin d → ℝ) {η lam_w g_tilde_sq : ℝ}
    (hw_pos : 0 < vecSqNorm w) (hη_pos : 0 < η) (hlam_pos : 0 < lam_w) (hstab : η * lam_w < 2)
    (horth : vecDot w g = 0)
    (hsph : vecSqNorm w * vecSqNorm g = g_tilde_sq) :
    let w_plus : Fin d → ℝ := fun j => (1 - η * lam_w) * w j - η * g j
    vecSqNorm w_plus = vecSqNorm w ↔
      (vecSqNorm w) ^ 2 = η * g_tilde_sq / (lam_w * (2 - η * lam_w)) := by
  intro w_plus
  have hexp : vecSqNorm w_plus = (1 - η * lam_w) ^ 2 * vecSqNorm w + η ^ 2 * vecSqNorm g :=
    vecSqNorm_orth_comb w g (1 - η * lam_w) η horth
  have hden_pos : 0 < lam_w * (2 - η * lam_w) := mul_pos hlam_pos (by linarith)
  rw [hexp, eq_div_iff hden_pos.ne']
  have hpoly : ∀ u v : ℝ,
      u * (((1 - η * lam_w) ^ 2 * u + η ^ 2 * v) - u) =
        η * (η * (u * v) - u ^ 2 * (lam_w * (2 - η * lam_w))) := fun u v => by ring
  constructor
  · intro heq
    have h0 : vecSqNorm w *
        (((1 - η * lam_w) ^ 2 * vecSqNorm w + η ^ 2 * vecSqNorm g) - vecSqNorm w) = 0 := by
      rw [heq, sub_self, mul_zero]
    rw [hpoly, hsph, mul_eq_zero] at h0
    rcases h0 with hη0 | hdiff
    · exact absurd hη0 hη_pos.ne'
    · linarith
  · intro heq
    have h0 : vecSqNorm w *
        (((1 - η * lam_w) ^ 2 * vecSqNorm w + η ^ 2 * vecSqNorm g) - vecSqNorm w) = 0 := by
      rw [hpoly, hsph, heq, sub_self, mul_zero]
    rcases mul_eq_zero.mp h0 with hw0 | hdiff
    · exact absurd hw0 hw_pos.ne'
    · linarith

end
end
end Paper.Chapters.Ch15_DepthModelsOptimizers.BatchNormGaugePinning
