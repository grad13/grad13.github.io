module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch3RedundantEnergy — Mean–Variance Redundant-Energy Decomposition & Exact Dilution

Proves the exact orthogonal mean–variance decomposition of readout energy for a `k`-copy
expansion block (`v_1, ..., v_k ∈ E`, net readout `v := ∑_j v_j`, mean `v̄ := k⁻¹ • v`,
redundant variance energy `D := ∑_j ‖v_j - v̄‖²`):
1. `∑_j ‖v_j‖² = ‖v‖² / k + D` (exact Pythagorean mean–variance split, `0 ≤ D`).
2. `D = 0 ↔ ∀ j, v_j = v̄` (unique Kronecker minimizer of readout energy at fixed function `v`).
3. One-step SGD invariance on an aligned fiber (`v_j⁺ = v_j - η • g_v` for all `j`):
   `D⁺ = D` identically (for any `η : ℝ`, any `g_v : E`, any loss, any activation `σ`),
   while the net readout updates as `v⁺ = v - (k * η) • g_v`.
4. Exact excess-tension dilution: with `Δτ(V) := D(V) / ‖v‖²`,
   `Δτ(V⁺) = Δτ(V) * (‖v‖² / ‖v - (k * η) • g_v‖²)`.
-/

namespace Paper.Ch3RedundantEnergy

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Net readout vector `v := ∑ j, V j` of a `k`-copy block. -/
def blockNet {k : ℕ} (V : Fin k → E) : E :=
  ∑ j : Fin k, V j

/-- Block mean readout `v̄ := (k : ℝ)⁻¹ • ∑ j, V j`. -/
def blockMean {k : ℕ} (V : Fin k → E) : E :=
  ((k : ℝ)⁻¹) • blockNet V

/-- Redundant (function-preserving) variance energy `D(V) := ∑ j, ‖V j - v̄‖²`. -/
def redundantEnergy {k : ℕ} (V : Fin k → E) : ℝ :=
  ∑ j : Fin k, ‖V j - blockMean V‖ ^ 2

/-- Excess tension `Δτ(V) := D(V) / ‖blockNet V‖²`. -/
def excessTension {k : ℕ} (V : Fin k → E) : ℝ :=
  redundantEnergy V / ‖blockNet V‖ ^ 2

lemma sum_sub_blockMean {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) :
    ∑ j : Fin k, (V j - blockMean V) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [blockMean, blockNet, smul_smul, mul_inv_cancel₀ hk0, one_smul, sub_self]

/-- **Theorem 3.5 (Mean–Variance Redundant-Energy Decomposition, Fiber Invariance & Dilution)**:
For any `k`-copy block `V : Fin k → E` (`1 ≤ k`), any step size `η : ℝ`, and any shared
readout gradient `g_v : E` on an aligned fiber (`V⁺ j := V j - η • g_v`):
1. `∑ j, ‖V j‖² = ‖blockNet V‖² / k + redundantEnergy V` and `0 ≤ redundantEnergy V`.
2. `redundantEnergy V = 0 ↔ ∀ j, V j = blockMean V`.
3. `blockNet V⁺ = blockNet V - (k * η) • g_v` and `redundantEnergy V⁺ = redundantEnergy V`.
4. Whenever `blockNet V ≠ 0` and `blockNet V⁺ ≠ 0`,
   `excessTension V⁺ = excessTension V * (‖blockNet V‖² / ‖blockNet V⁺‖²)`. -/
theorem theorem_3_5_redundant_energy_mean_variance_and_dilution
    {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E) :
    let V' : Fin k → E := fun j => V j - η • g_v
    (∑ j : Fin k, ‖V j‖ ^ 2 = ‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V ∧
      0 ≤ redundantEnergy V) ∧
    (redundantEnergy V = 0 ↔ ∀ j : Fin k, V j = blockMean V) ∧
    (blockNet V' = blockNet V - ((k : ℝ) * η) • g_v ∧
      redundantEnergy V' = redundantEnergy V) ∧
    (blockNet V ≠ 0 → blockNet V' ≠ 0 →
      excessTension V' = excessTension V * (‖blockNet V‖ ^ 2 / ‖blockNet V'‖ ^ 2)) := by
  intro V'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hD_nn : 0 ≤ redundantEnergy V :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsplit : ∑ j : Fin k, ‖V j‖ ^ 2 = ‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V := by
    have h1 : ∀ j : Fin k,
        ‖V j‖ ^ 2 = ‖V j - blockMean V‖ ^ 2 +
          2 * inner ℝ (V j - blockMean V) (blockMean V) + ‖blockMean V‖ ^ 2 := by
      intro j
      have hdecomp : V j = (V j - blockMean V) + blockMean V := (sub_add_cancel _ _).symm
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real]
    simp_rw [h1, Finset.sum_add_distrib]
    have hcross : ∑ j : Fin k, 2 * inner ℝ (V j - blockMean V) (blockMean V) = 0 := by
      rw [← Finset.mul_sum, ← sum_inner, sum_sub_blockMean hk V, inner_zero_left, mul_zero]
    have hmean_sum : ∑ _j : Fin k, ‖blockMean V‖ ^ 2 = ‖blockNet V‖ ^ 2 / (k : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [blockMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      field_simp
    rw [hcross, hmean_sum]
    dsimp [redundantEnergy]
    ring
  have hzero : redundantEnergy V = 0 ↔ ∀ j : Fin k, V j = blockMean V := by
    constructor
    · intro h j
      have hsq : ‖V j - blockMean V‖ ^ 2 = 0 := by
        have hle := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun i _ => sq_nonneg ‖V i - blockMean V‖)).mp h
        exact hle j (Finset.mem_univ j)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · intro h
      dsimp [redundantEnergy]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h j, sub_self, norm_zero, sq, zero_mul]
  have hnet' : blockNet V' = blockNet V - ((k : ℝ) * η) • g_v := by
    dsimp [blockNet, V']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hmean' : blockMean V' = blockMean V - η • g_v := by
    dsimp [blockMean]
    rw [hnet', smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
  have hD' : redundantEnergy V' = redundantEnergy V := by
    dsimp [redundantEnergy]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : V' j - blockMean V' = V j - blockMean V := by
      dsimp [V']
      rw [hmean']
      abel
    rw [hsub]
  refine ⟨⟨hsplit, hD_nn⟩, hzero, ⟨hnet', hD'⟩, ?_⟩
  intro hv hv'
  have hnv : ‖blockNet V‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hnv' : ‖blockNet V'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv')
  dsimp [excessTension]
  rw [hD']
  field_simp

/-! ## 3. Theorem 15.16 — Momentum Temporal SNR Filter & Adam Permeability Gate -/

/-- Exact finite-horizon geometric sum `(∑_{k < T} r^k) * (1 - r) = 1 - r^T`. -/
lemma geom_sum_mul_one_sub (r : ℝ) (T : ℕ) :
    (∑ k ∈ Finset.range T, r ^ k) * (1 - r) = 1 - r ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- **Theorem 15.16 (Momentum Temporal SNR Boost & Adam Coordinate Permeability Gate)**:
Unifies Momentum and Adam directly inside the mean–variance permeability framework
(zero `sorry`, zero Taylor remainders, zero P10):
1. **Momentum Temporal Low-Pass SNR Boost**:
   For `μ ∈ [0, 1)` and horizon `T ≥ 1`, let `S₁ := ∑_{k < T} μ^k` (coherent signal gain) and
   `S₂ := ∑_{k < T} μ^(2k)` (uncorrelated variance gain). Then
   - `S₁² / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ^T) / (1 + μ^T))`,
   - `1 ≤ S₁² / S₂` and `S₁² / S₂ ≤ (1 + μ) / (1 - μ)`.
2. **Adam Coordinate Permeability Gate & Gradient-Side Dinh Quotient**:
   For any coordinate with EMA mean `m_hat` and EMA variance `var_g ≥ 0`, setting
   `v_hat := m_hat² + var_g > 0` and `ε ≥ 0`:
   - `(m_hat / √v_hat)² = m_hat² / (m_hat² + var_g)` (and `= (1 + var_g / m_hat²)⁻¹` when
     `m_hat ≠ 0`, i.e. the exact coordinate permeability `p_j`),
   - `0 ≤ (m_hat / (√v_hat + ε))² ≤ 1`,
   - Positive gradient rescaling `λ > 0` (`m_hat ↦ λ m_hat`, `var_g ↦ λ² var_g`) leaves
     `m_hat / √v_hat` strictly invariant.
3. **Adam's Stage-Ordering Side Effect (Flattening Coarse-vs-Fine Amplitude Separation)**:
   For consistent signals `0 < A_f < A_c` (`var = 0`, `η > 0`), unmodified SGD preserves the
   strict separation ratio `(η * A_f) / (η * A_c) = A_f / A_c < 1`, whereas Adam (`ε = 0`)
   flattens the step-size ratio to `(η * (A_f / √(A_f²))) / (η * (A_c / √(A_c²))) = 1`. -/
theorem theorem_15_16_momentum_snr_and_adam_permeability_gate
    {μ : ℝ} (hμ_nn : 0 ≤ μ) (hμ_lt : μ < 1) {T : ℕ} (hT : 1 ≤ T)
    {m_hat var_g ε lam η A_f A_c : ℝ}
    (hvar_nn : 0 ≤ var_g) (hv_pos : 0 < m_hat ^ 2 + var_g) (hε_nn : 0 ≤ ε)
    (hlam_pos : 0 < lam) (hη_pos : 0 < η) (hAf_pos : 0 < A_f) (hAf_lt : A_f < A_c) :
    let S₁ : ℝ := ∑ k ∈ Finset.range T, μ ^ k
    let S₂ : ℝ := ∑ k ∈ Finset.range T, (μ ^ 2) ^ k
    let v_hat : ℝ := m_hat ^ 2 + var_g
    -- (1) Momentum finite-horizon SNR boost
    (S₁ ^ 2 / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) ∧
      1 ≤ S₁ ^ 2 / S₂ ∧ S₁ ^ 2 / S₂ ≤ (1 + μ) / (1 - μ)) ∧
    -- (2) Adam permeability gate & scale invariance
    ((m_hat / Real.sqrt v_hat) ^ 2 = m_hat ^ 2 / (m_hat ^ 2 + var_g) ∧
      (m_hat ≠ 0 → (m_hat / Real.sqrt v_hat) ^ 2 = (1 + var_g / m_hat ^ 2)⁻¹) ∧
      0 ≤ (m_hat / (Real.sqrt v_hat + ε)) ^ 2 ∧
      (m_hat / (Real.sqrt v_hat + ε)) ^ 2 ≤ 1 ∧
      (lam * m_hat) / Real.sqrt ((lam * m_hat) ^ 2 + lam ^ 2 * var_g) =
        m_hat / Real.sqrt v_hat) ∧
    -- (3) Unmodified SGD vs Adam coarse-to-fine step ratio
    ((η * A_f) / (η * A_c) = A_f / A_c ∧ (η * A_f) / (η * A_c) < 1 ∧
      (η * (A_f / Real.sqrt (A_f ^ 2))) / (η * (A_c / Real.sqrt (A_c ^ 2))) = 1) := by
  intro S₁ S₂ v_hat
  -- (1) Momentum SNR boost
  have h1mμ : 0 < 1 - μ := by linarith
  have h1pμ : 0 < 1 + μ := by linarith
  have h1mμ2 : 0 < 1 - μ ^ 2 := by nlinarith
  have hμT_lt : μ ^ T < 1 := pow_lt_one₀ hμ_nn hμ_lt (by omega)
  have hμT_nn : 0 ≤ μ ^ T := pow_nonneg hμ_nn T
  have h1mμT : 0 < 1 - μ ^ T := by linarith
  have h1pμT : 0 < 1 + μ ^ T := by linarith
  have hS1 : S₁ = (1 - μ ^ T) / (1 - μ) := by
    rw [eq_div_iff h1mμ.ne']
    exact geom_sum_mul_one_sub μ T
  have hS2 : S₂ = (1 - (μ ^ 2) ^ T) / (1 - μ ^ 2) := by
    rw [eq_div_iff h1mμ2.ne']
    exact geom_sum_mul_one_sub (μ ^ 2) T
  have hS2_pos : 0 < S₂ := by
    rw [hS2]
    have hpow2 : (μ ^ 2) ^ T = (μ ^ T) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow2]
    exact div_pos (by nlinarith) h1mμ2
  have hsnr_eq : S₁ ^ 2 / S₂ = ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) := by
    rw [hS1, hS2]
    have hpow2 : (μ ^ 2) ^ T = (μ ^ T) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow2]
    have h1mμ2_eq : 1 - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
    have h1mμT2_eq : 1 - (μ ^ T) ^ 2 = (1 - μ ^ T) * (1 + μ ^ T) := by ring
    rw [h1mμ2_eq, h1mμT2_eq]
    field_simp [h1mμ.ne', h1pμ.ne', h1mμT.ne', h1pμT.ne']
  have hsnr_ge1 : 1 ≤ S₁ ^ 2 / S₂ := by
    rw [hsnr_eq]
    have hμT_le : μ ^ T ≤ μ := by
      calc μ ^ T ≤ μ ^ 1 := pow_le_pow_of_le_one hμ_nn hμ_lt.le hT
        _ = μ := pow_one μ
    have hnum : (1 - μ) * (1 + μ ^ T) ≤ (1 + μ) * (1 - μ ^ T) := by nlinarith
    have hden : 0 < (1 - μ) * (1 + μ ^ T) := mul_pos h1mμ h1pμT
    have hrew : ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) =
        ((1 + μ) * (1 - μ ^ T)) / ((1 - μ) * (1 + μ ^ T)) := div_mul_div_comm _ _ _ _
    rw [hrew, one_le_div hden]
    exact hnum
  have hsnr_le : S₁ ^ 2 / S₂ ≤ (1 + μ) / (1 - μ) := by
    rw [hsnr_eq]
    have hfrac : (1 - μ ^ T) / (1 + μ ^ T) ≤ 1 := by
      rw [div_le_one h1pμT]; linarith
    have h1 : ((1 + μ) / (1 - μ)) * ((1 - μ ^ T) / (1 + μ ^ T)) ≤ ((1 + μ) / (1 - μ)) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (div_nonneg h1pμ.le h1mμ.le)
    linarith
  -- (2) Adam permeability gate & scale invariance
  have hsqv : Real.sqrt v_hat ^ 2 = v_hat := Real.sq_sqrt hv_pos.le
  have hsqv_pos : 0 < Real.sqrt v_hat := Real.sqrt_pos.mpr hv_pos
  have hadam_sq : (m_hat / Real.sqrt v_hat) ^ 2 = m_hat ^ 2 / (m_hat ^ 2 + var_g) := by
    rw [div_pow, hsqv]
  have hadam_perm : m_hat ≠ 0 → (m_hat / Real.sqrt v_hat) ^ 2 = (1 + var_g / m_hat ^ 2)⁻¹ := by
    intro hm
    have hm2 : m_hat ^ 2 ≠ 0 := pow_ne_zero 2 hm
    rw [hadam_sq]
    have hden : m_hat ^ 2 + var_g ≠ 0 := hv_pos.ne'
    field_simp [hm2, hden]
  have hadam_le1 : (m_hat / (Real.sqrt v_hat + ε)) ^ 2 ≤ 1 := by
    have hden_pos : 0 < Real.sqrt v_hat + ε := by linarith
    rw [div_pow, div_le_one (sq_pos_of_pos hden_pos)]
    have h1 : m_hat ^ 2 ≤ v_hat := by dsimp [v_hat]; linarith
    have h2 : v_hat ≤ (Real.sqrt v_hat + ε) ^ 2 := by nlinarith [hsqv]
    linarith
  have hadam_inv :
      (lam * m_hat) / Real.sqrt ((lam * m_hat) ^ 2 + lam ^ 2 * var_g) =
        m_hat / Real.sqrt v_hat := by
    have hfac : (lam * m_hat) ^ 2 + lam ^ 2 * var_g = lam ^ 2 * v_hat := by dsimp [v_hat]; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam_pos.le,
      mul_div_mul_left _ _ hlam_pos.ne']
  -- (3) Unmodified SGD vs Adam coarse-to-fine step ratio
  have hAc_pos : 0 < A_c := lt_trans hAf_pos hAf_lt
  have hsgd_eq : (η * A_f) / (η * A_c) = A_f / A_c := mul_div_mul_left _ _ hη_pos.ne'
  have hsgd_lt : (η * A_f) / (η * A_c) < 1 := by
    rw [hsgd_eq, div_lt_one hAc_pos]; exact hAf_lt
  have hadam_flat :
      (η * (A_f / Real.sqrt (A_f ^ 2))) / (η * (A_c / Real.sqrt (A_c ^ 2))) = 1 := by
    rw [Real.sqrt_sq hAf_pos.le, Real.sqrt_sq hAc_pos.le,
      div_self hAf_pos.ne', div_self hAc_pos.ne', mul_one, div_self hη_pos.ne']
  exact ⟨⟨hsnr_eq, hsnr_ge1, hsnr_le⟩,
    ⟨hadam_sq, hadam_perm, sq_nonneg _, hadam_le1, hadam_inv⟩,
    ⟨hsgd_eq, hsgd_lt, hadam_flat⟩⟩

/-! ## 4. Theorem 15.17 — Two-Class Dual Schur Coordinates & Discrete Hyperbolic Boost -/

/-- **Theorem 15.17 (Two-Class Natural Pair, Dual Schur Coordinates, Discrete Hyperbolic Boost & Additive CE Clock)**:
Pure exact finite-step algebra (0 `sorry`, 0 Taylor, 0 `η → 0`, 0 P10):
1. **Natural 2-Class Pair Channel Split**:
   For class kernels `K_pp, K_mm, K_pm` with `K_contrast := K_pp + K_mm - 2 K_pm`,
   `K_common := K_pp + K_mm + 2 K_pm`, and `r_bar := 2 K_pm / (K_pp + K_mm)` (`K_pp + K_mm ≠ 0`):
   `K_contrast = (1 - r_bar) * (K_pp + K_mm)` and `K_common = (1 + r_bar) * (K_pp + K_mm)`.
2. **Biorthogonal Dual Ray Coordinates & Schur-Complement Decoupling**:
   For `r_p := K_pm / K_mm` (`K_mm ≠ 0`), the dual coordinate `ψ_+ = M_+ + r_p M_-` cancels the
   opposite-ray update identically (`(-c_m K_pm) + r_p (c_m K_mm) = 0`) and advances under its own
   ray solely by the Schur complement `(c_p K_pp) + r_p (-c_p K_pm) = c_p ((K_pp K_mm - K_pm²) / K_mm)`.
3. **Discrete 2D & 3D Hyperbolic Boost (1st-Order Invariant, 2nd-Order `(1 - s²)` Contraction)**:
   - One-sided unit `(v, w) ↦ (v + s w, s v + w)`: light-cone diagonalization
     `P⁺ = (1 + s) P`, `Q⁺ = (1 - s) Q`, and `(v⁺)² - (w⁺)² = (1 - s²) (v² - w²)`.
   - Two-sided unit `(a, m, d) ↦ (a + 2 s_m m + 2 s_d d, m + s_m a, d + s_d a)`:
     `(a⁺)² - 2(m⁺)² - 2(d⁺)² = (a² - 2 m² - 2 d²) + ((2 s_m m + 2 s_d d)² - (2 s_m² + 2 s_d²) a²)`
     (zero first-order drift; exact `(1 - 2 s_m²)` / `(1 - 2 s_d²)` contraction along pure channels).
4. **Additive CE Clock Cancellation**:
   `(1 + Real.exp (Φ / 2)) * (1 / (1 + Real.exp (Φ / 2))) = 1` identically for every `Φ : ℝ`. -/
theorem theorem_15_17_dual_schur_coordinates_and_discrete_hyperbolic_boost
    {K_pp K_mm K_pm c_p c_m v w s a m_val d_val s_m s_d Φ : ℝ}
    (hKsum : K_pp + K_mm ≠ 0) (hKmm : K_mm ≠ 0) :
    let r_bar : ℝ := 2 * K_pm / (K_pp + K_mm)
    let r_p : ℝ := K_pm / K_mm
    let v_plus : ℝ := v + s * w
    let w_plus : ℝ := s * v + w
    let a_plus : ℝ := a + 2 * s_m * m_val + 2 * s_d * d_val
    let m_plus : ℝ := m_val + s_m * a
    let d_plus : ℝ := d_val + s_d * a
    -- (1) Natural 2-class contrast/common split
    (K_pp + K_mm - 2 * K_pm = (1 - r_bar) * (K_pp + K_mm) ∧
      K_pp + K_mm + 2 * K_pm = (1 + r_bar) * (K_pp + K_mm)) ∧
    -- (2) Biorthogonal dual ray cancellation & Schur complement self-drive
    ((-c_m * K_pm) + r_p * (c_m * K_mm) = 0 ∧
      (c_p * K_pp) + r_p * (-c_p * K_pm) = c_p * ((K_pp * K_mm - K_pm ^ 2) / K_mm)) ∧
    -- (3) Discrete 2D hyperbolic boost & (1 - s²) contraction
    (v_plus + w_plus = (1 + s) * (v + w) ∧
      v_plus - w_plus = (1 - s) * (v - w) ∧
      v_plus ^ 2 - w_plus ^ 2 = (1 - s ^ 2) * (v ^ 2 - w ^ 2)) ∧
    -- (4) Discrete 3D two-sided hyperbolic boost (zero 1st-order drift) & additive CE clock
    (a_plus ^ 2 - 2 * m_plus ^ 2 - 2 * d_plus ^ 2 =
        (a ^ 2 - 2 * m_val ^ 2 - 2 * d_val ^ 2) +
        ((2 * s_m * m_val + 2 * s_d * d_val) ^ 2 - (2 * s_m ^ 2 + 2 * s_d ^ 2) * a ^ 2) ∧
      (1 + Real.exp (Φ / 2)) * (1 / (1 + Real.exp (Φ / 2))) = 1) := by
  intro r_bar r_p v_plus w_plus a_plus m_plus d_plus
  have h1a : K_pp + K_mm - 2 * K_pm = (1 - r_bar) * (K_pp + K_mm) := by
    dsimp [r_bar]; field_simp [hKsum]
  have h1b : K_pp + K_mm + 2 * K_pm = (1 + r_bar) * (K_pp + K_mm) := by
    dsimp [r_bar]; field_simp [hKsum]
  have h2a : (-c_m * K_pm) + r_p * (c_m * K_mm) = 0 := by
    dsimp [r_p]; field_simp [hKmm]; ring
  have h2b : (c_p * K_pp) + r_p * (-c_p * K_pm) = c_p * ((K_pp * K_mm - K_pm ^ 2) / K_mm) := by
    dsimp [r_p]; field_simp [hKmm]; ring
  have h3a : v_plus + w_plus = (1 + s) * (v + w) := by dsimp [v_plus, w_plus]; ring
  have h3b : v_plus - w_plus = (1 - s) * (v - w) := by dsimp [v_plus, w_plus]; ring
  have h3c : v_plus ^ 2 - w_plus ^ 2 = (1 - s ^ 2) * (v ^ 2 - w ^ 2) := by
    dsimp [v_plus, w_plus]; ring
  have h4a : a_plus ^ 2 - 2 * m_plus ^ 2 - 2 * d_plus ^ 2 =
      (a ^ 2 - 2 * m_val ^ 2 - 2 * d_val ^ 2) +
      ((2 * s_m * m_val + 2 * s_d * d_val) ^ 2 - (2 * s_m ^ 2 + 2 * s_d ^ 2) * a ^ 2) := by
    dsimp [a_plus, m_plus, d_plus]; ring
  have h4b : (1 + Real.exp (Φ / 2)) * (1 / (1 + Real.exp (Φ / 2))) = 1 := by
    have hpos : 0 < 1 + Real.exp (Φ / 2) := by linarith [Real.exp_pos (Φ / 2)]
    field_simp [hpos.ne']
  exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b⟩⟩

end
end
end Paper.Ch3RedundantEnergy
