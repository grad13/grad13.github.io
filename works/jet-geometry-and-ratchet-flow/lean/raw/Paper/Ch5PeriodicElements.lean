module

public import Paper.Shared
public import Paper.Ch2JetWavelets
public import Paper.Ch3Uncertainty
import Mathlib.Tactic

/-!
# Paper.Ch5PeriodicElements — Machine-Checked Core of the Periodic Table of Deep Learning Elements

Formalizes five core results from the Periodic Table of Deep Learning Elements and Mendeleev's
Empty Cells under Jet Harmonic Analysis (`0 sorry`, standard 3 axioms only):
1. `theorem_5_1_swiglu_bilinear_second_jet`:
   Exact 1st-order symmetric vanishing and single-layer bilinear 2nd-jet cross-term for
   `SwiGLU / GeGLU` gated blocks even with frozen readout (`δv = 0`).
2. `theorem_5_2_muon_spectral_tension_and_rp_muon_ratchet`:
   Muon polar orthogonalization attains the global minimum matrix spectral tension `relTension = 1`
   (vs. rank-1 spike maximum `r`), and thresholded `RP-Muon` (`ϕ_ε(σ) = σ / √(σ² + ε²)`)
   simultaneously suppresses saturated bands (`ϕ_ε(σ) ≤ σ / ε`) and equalizes active bands.
3. `theorem_5_3_dropout_scale_relative_and_label_smoothing_cap`:
   Inverted Dropout is an exact scale-relative multiplicative cloud on 2-layer homogeneous `ReLU`
   units (unbiased mean, exact variance `((1 - p) / p) * f²`), and Label Smoothing caps the binary
   CE optimum at `γ* = log((1 - ε) / ε)` with strictly positive Fisher weight `ε * (1 - ε) > 0`.
4. `theorem_5_4_relu_faber_schauder_analysis_and_h1_parseval`:
   Exact `ReLU` Faber–Schauder forward analysis identity `∫_a^b f' h_{a,b} = 2 (f m - (f a + f b)/2)`
   and exact 2-level dyadic `H^1` Parseval energy identity on `[0, 1]`.
5. `theorem_5_5_gnn_oversmoothing_vs_jet_gnn_rescue`:
   Exponential low-pass shell collapse `(1 - α λ)^(2 L) ≤ exp (-2 L α λ)` under standard GNN
   message passing, vs. exact zero-sum neighbor differences (`∑ δ_u = 0`) with strictly positive
   2nd-jet energy (`∑ δ_u² > 0`) on any non-constant neighborhood (`Jet-GNN`).
-/

namespace Paper.Ch5PeriodicElements

open Paper.Shared
open Paper.Ch2JetWavelets
open Paper.Ch3Uncertainty
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: SwiGLU / GeGLU Bilinear 2nd-Jet Cross-Term (Theorem 5.1) -/

/-- Coarse parent gated unit `v_bar * σ(⟨w₁, x⟩) * ⟨w₂, x⟩`. -/
def gluCoarseUnit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (σ : ℝ → ℝ) (v_bar : ℝ) (w₁ w₂ x : X) : ℝ :=
  v_bar * σ (inner ℝ w₁ x) * inner ℝ w₂ x

/-- Split `k`-unit gated FFN block (`SwiGLU / GeGLU`) with frozen symmetric readout `v_bar / k`
and zero-sum gate/value splits `δw₁, δw₂`. -/
def gluSplitBlock {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_bar : ℝ) (w₁ w₂ : X)
    (δw₁ δw₂ : Fin k → X) (x : X) : ℝ :=
  ∑ j : Fin k, (v_bar / (k : ℝ)) *
    σ (inner ℝ (w₁ + δw₁ j) x) * inner ℝ (w₂ + δw₂ j) x

/-- Exact single-layer 2nd-jet mother wavelet of a gated FFN block:
pure bilinear gate-value cross-term `(v_bar / k) * σ'(z₁) * ∑ h₁ h₂` plus gate curvature
`(v_bar / (2 k)) * z₂ * σ''(z₁) * ∑ h₁²`. -/
def gluSecondJet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ' σ'' : ℝ → ℝ) (v_bar : ℝ) (w₁ w₂ : X)
    (δw₁ δw₂ : Fin k → X) (x : X) : ℝ :=
  (v_bar / (k : ℝ)) * σ' (inner ℝ w₁ x) *
      (∑ j : Fin k, inner ℝ (δw₁ j) x * inner ℝ (δw₂ j) x) +
    (v_bar / (2 * (k : ℝ))) * inner ℝ w₂ x * σ'' (inner ℝ w₁ x) *
      (∑ j : Fin k, (inner ℝ (δw₁ j) x) ^ 2)

/-- **Theorem 5.1 (`SwiGLU / GeGLU` Single-Layer Bilinear 2nd-Jet Theorem)**:
For a `k`-unit (`1 ≤ k`) gated FFN block with frozen symmetric readout `v_bar / k` and zero-sum
gate/value splits `∑ δw₁ = 0`, `∑ δw₂ = 0`:
1. Pure `δw₂`-only splitting cancels identically (`gluSplitBlock σ v_bar w₁ w₂ 0 δw₂ x = gluCoarseUnit σ v_bar w₁ w₂ x`).
2. For any `C²` gate `σ` satisfying `|σ(z + h) - σ(z) - σ'(z) h| ≤ (1/2) M₂ h²` and
   `|σ(z + h) - σ(z) - σ'(z) h - (1/2) σ''(z) h²| ≤ (1/6) M₃ |h|³`, the split residual is
   governed by the exact single-layer bilinear 2nd-jet `gluSecondJet` up to cubic error:
   `|gluSplitBlock - gluCoarseUnit - gluSecondJet| ≤ (|v_bar| / k) * ∑ j, ((1/6) M₃ |z₂| |h₁|³ + (1/2) M₂ |h₁|² |h₂|)`. -/
theorem theorem_5_1_swiglu_bilinear_second_jet
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) (v_bar : ℝ) (w₁ w₂ : X)
    (δw₁ δw₂ : Fin k → X)
    (hδw₁ : ∑ j : Fin k, δw₁ j = 0)
    (hδw₂ : ∑ j : Fin k, δw₂ j = 0) :
    (∀ (σ : ℝ → ℝ) (x : X),
      gluSplitBlock σ v_bar w₁ w₂ (fun _ => 0) δw₂ x = gluCoarseUnit σ v_bar w₁ w₂ x) ∧
    (∀ (σ σ' σ'' : ℝ → ℝ) (M₂ M₃ : ℝ),
      (∀ z h : ℝ, |σ (z + h) - (σ z + σ' z * h)| ≤ (1 / 2) * M₂ * h ^ 2) →
      (∀ z h : ℝ, |σ (z + h) - (σ z + σ' z * h + (1 / 2) * σ'' z * h ^ 2)| ≤
        (1 / 6) * M₃ * |h| ^ 3) →
      ∀ x : X,
        |gluSplitBlock σ v_bar w₁ w₂ δw₁ δw₂ x - gluCoarseUnit σ v_bar w₁ w₂ x -
          gluSecondJet σ' σ'' v_bar w₁ w₂ δw₁ δw₂ x| ≤
        (|v_bar| / (k : ℝ)) * ∑ j : Fin k,
          ((1 / 6) * M₃ * |inner ℝ w₂ x| * |inner ℝ (δw₁ j) x| ^ 3 +
            (1 / 2) * M₂ * |inner ℝ (δw₁ j) x| ^ 2 * |inner ℝ (δw₂ j) x|)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum1 : ∀ x : X, ∑ j : Fin k, inner ℝ (δw₁ j) x = 0 := fun x => by
    rw [← sum_inner, hδw₁, inner_zero_left]
  have hsum2 : ∀ x : X, ∑ j : Fin k, inner ℝ (δw₂ j) x = 0 := fun x => by
    rw [← sum_inner, hδw₂, inner_zero_left]
  refine ⟨?_, ?_⟩
  · intro σ x
    unfold gluSplitBlock gluCoarseUnit
    have hpt : ∀ j : Fin k,
        (v_bar / (k : ℝ)) * σ (inner ℝ (w₁ + 0) x) * inner ℝ (w₂ + δw₂ j) x =
          ((v_bar / (k : ℝ)) * σ (inner ℝ w₁ x) * inner ℝ w₂ x) +
          ((v_bar / (k : ℝ)) * σ (inner ℝ w₁ x)) * inner ℝ (δw₂ j) x := fun j => by
      rw [add_zero, inner_add_left]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum2 x, mul_zero, add_zero]
    field_simp [hk_ne]
  · intro σ σ' σ'' M₂ M₃ hRem1 hRem2 x
    set z₁ : ℝ := inner ℝ w₁ x
    set z₂ : ℝ := inner ℝ w₂ x
    let h₁ : Fin k → ℝ := fun j => inner ℝ (δw₁ j) x
    let h₂ : Fin k → ℝ := fun j => inner ℝ (δw₂ j) x
    let R₁ : Fin k → ℝ := fun j => σ (z₁ + h₁ j) - (σ z₁ + σ' z₁ * h₁ j)
    let R₂ : Fin k → ℝ := fun j => σ (z₁ + h₁ j) - (σ z₁ + σ' z₁ * h₁ j + (1 / 2) * σ'' z₁ * (h₁ j) ^ 2)
    have hident :
        gluSplitBlock σ v_bar w₁ w₂ δw₁ δw₂ x - gluCoarseUnit σ v_bar w₁ w₂ x -
          gluSecondJet σ' σ'' v_bar w₁ w₂ δw₁ δw₂ x =
        (v_bar / (k : ℝ)) * ∑ j : Fin k, (z₂ * R₂ j + h₂ j * R₁ j) := by
      unfold gluSplitBlock gluCoarseUnit gluSecondJet
      have hterm : ∀ j : Fin k,
          (v_bar / (k : ℝ)) * σ (inner ℝ (w₁ + δw₁ j) x) * inner ℝ (w₂ + δw₂ j) x =
            ((v_bar / (k : ℝ)) * σ z₁ * z₂) +
            ((v_bar / (k : ℝ)) * σ z₁) * h₂ j +
            ((v_bar / (k : ℝ)) * σ' z₁ * z₂) * h₁ j +
            ((v_bar / (k : ℝ)) * σ' z₁) * (h₁ j * h₂ j) +
            ((v_bar / (2 * (k : ℝ))) * z₂ * σ'' z₁) * (h₁ j) ^ 2 +
            (v_bar / (k : ℝ)) * (z₂ * R₂ j + h₂ j * R₁ j) := by
        intro j
        have ha : inner ℝ (w₁ + δw₁ j) x = z₁ + h₁ j := inner_add_left w₁ (δw₁ j) x
        have hb : inner ℝ (w₂ + δw₂ j) x = z₂ + h₂ j := inner_add_left w₂ (δw₂ j) x
        rw [ha, hb]
        dsimp [R₁, R₂]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hs1 : ∑ j : Fin k, h₁ j = 0 := hsum1 x
      have hs2 : ∑ j : Fin k, h₂ j = 0 := hsum2 x
      rw [hs1, hs2]
      dsimp [z₁, z₂, h₁, h₂]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      field_simp [hk_ne]
      ring
    rw [hident, abs_mul, abs_div, abs_of_pos hk_pos]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg v_bar) hk_pos.le)
    calc
      |∑ j : Fin k, (z₂ * R₂ j + h₂ j * R₁ j)|
        ≤ ∑ j : Fin k, |z₂ * R₂ j + h₂ j * R₁ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, ((1 / 6) * M₃ * |z₂| * |h₁ j| ^ 3 + (1 / 2) * M₂ * |h₁ j| ^ 2 * |h₂ j|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have htri := abs_add_le (z₂ * R₂ j) (h₂ j * R₁ j)
          rw [abs_mul, abs_mul] at htri
          have hb1 : |R₁ j| ≤ (1 / 2) * M₂ * |h₁ j| ^ 2 := by
            simpa [sq_abs] using hRem1 z₁ (h₁ j)
          have hb2 : |R₂ j| ≤ (1 / 6) * M₃ * |h₁ j| ^ 3 := hRem2 z₁ (h₁ j)
          have hm1 : |z₂| * |R₂ j| ≤ (1 / 6) * M₃ * |z₂| * |h₁ j| ^ 3 := by
            have := mul_le_mul_of_nonneg_left hb2 (abs_nonneg z₂)
            linarith [show |z₂| * ((1 / 6) * M₃ * |h₁ j| ^ 3) = (1 / 6) * M₃ * |z₂| * |h₁ j| ^ 3 by ring]
          have hm2 : |h₂ j| * |R₁ j| ≤ (1 / 2) * M₂ * |h₁ j| ^ 2 * |h₂ j| := by
            have := mul_le_mul_of_nonneg_left hb1 (abs_nonneg (h₂ j))
            linarith [show |h₂ j| * ((1 / 2) * M₂ * |h₁ j| ^ 2) = (1 / 2) * M₂ * |h₁ j| ^ 2 * |h₂ j| by ring]
          linarith

/-! ## Section 2: Muon Spectral Tension Minimum & Ratchet-Protected `RP-Muon` (Theorem 5.2) -/

/-- Thresholded polar filter for Empty Cell E2 (`RP-Muon`): `ϕ_ε(σ) = σ / √(σ² + ε²)`. -/
def rpMuonFilter (ε σ : ℝ) : ℝ :=
  σ / Real.sqrt (σ ^ 2 + ε ^ 2)

/-- **Theorem 5.2 (Muon Spectral Tension Minimum & Ratchet-Protected `RP-Muon` Filter)**:
1. **Muon Polar Orthogonalization = Global Minimum Spectral Tension (`relTension = 1`)**:
   For any nonnegative singular values `s : Fin r → ℝ` (`1 ≤ r`, `∑ s_i > 0`), the normalized
   spectral weights `a_i = s_i / ∑ s_j` satisfy `1 ≤ relTension a ≤ r`, with `relTension a = 1`
   iff all singular values are equal (`Muon` polar factor `U Vᵀ`), whereas any rank-1 spike
   (`s i₀ > 0`, `s i = 0` for `i ≠ i₀`) attains the exact maximum `relTension a = r`.
2. **Thresholded `RP-Muon` (`ϕ_ε(σ) = σ / √(σ² + ε²)`, `ε > 0`)**:
   - **Saturated-band ratchet protection**: For every `σ ≥ 0`, `0 ≤ rpMuonFilter ε σ ≤ σ / ε`,
     so exponentially tiny saturated singular values `σ ~ e^{-γ₀} ≪ ε` remain suppressed instead
     of being re-amplified to `1` as in exact SVD.
   - **Active-band spectral equalization**: For every `M > 0` and `σ ≥ M * ε`,
     `M / √(M² + 1) ≤ rpMuonFilter ε σ < 1`. -/
theorem theorem_5_2_muon_spectral_tension_and_rp_muon_ratchet :
    -- (1) Muon minimum spectral tension = 1, rank-1 spike maximum = r
    (∀ {r : ℕ}, 1 ≤ r → ∀ (s : Fin r → ℝ),
      (∀ i : Fin r, 0 ≤ s i) → (0 < ∑ i : Fin r, s i) →
      let a : Fin r → ℝ := fun i => s i / (∑ j : Fin r, s j)
      IsCCAlloc a ∧
      1 ≤ relTension a ∧ relTension a ≤ (r : ℝ) ∧
      (relTension a = 1 ↔ ∀ i : Fin r, s i = (∑ j : Fin r, s j) / (r : ℝ)) ∧
      (∀ i₀ : Fin r, (∀ i : Fin r, i ≠ i₀ → s i = 0) → relTension a = (r : ℝ))) ∧
    -- (2) RP-Muon thresholded polar filter: ratchet protection + active equalization
    (∀ {ε : ℝ}, 0 < ε →
      (∀ {σ : ℝ}, 0 ≤ σ → 0 ≤ rpMuonFilter ε σ ∧ rpMuonFilter ε σ ≤ σ / ε ∧ rpMuonFilter ε σ < 1) ∧
      (∀ {M σ : ℝ}, 0 < M → M * ε ≤ σ →
        M / Real.sqrt (M ^ 2 + 1) ≤ rpMuonFilter ε σ)) := by
  refine ⟨?_, ?_⟩
  · intro r hr s hs_nn hsum_pos a
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
    have hsum_ne : (∑ j : Fin r, s j) ≠ 0 := hsum_pos.ne'
    have halloc : IsCCAlloc a := by
      unfold IsCCAlloc
      dsimp [a]
      rw [← Finset.sum_div, div_self hsum_ne]
    obtain ⟨hge1, hiff1⟩ := theorem_3_5_relative_dimension_tension_renormalization.1 hr halloc
    have ha_nn : ∀ i : Fin r, 0 ≤ a i := fun i => div_nonneg (hs_nn i) hsum_pos.le
    have ha_le1 : ∀ i : Fin r, a i ≤ 1 := fun i => by
      dsimp [a]
      rw [div_le_one hsum_pos]
      exact Finset.single_le_sum (fun j _ => hs_nn j) (Finset.mem_univ i)
    have hcc_le1 : ccTension a ≤ 1 := by
      unfold ccTension
      calc
        ∑ i : Fin r, (a i) ^ 2 ≤ ∑ i : Fin r, a i := Finset.sum_le_sum fun i _ => by
            nlinarith [ha_nn i, ha_le1 i]
        _ = 1 := halloc
    have hle_r : relTension a ≤ (r : ℝ) := by
      unfold relTension
      nlinarith
    have hiff_s : relTension a = 1 ↔ ∀ i : Fin r, s i = (∑ j : Fin r, s j) / (r : ℝ) := by
      rw [hiff1]
      constructor
      · intro h i
        have hi := h i
        dsimp [a] at hi
        rw [div_eq_div_iff hsum_ne hr_pos.ne'] at hi
        rw [eq_div_iff hr_pos.ne']
        linarith
      · intro h i
        dsimp [a]
        rw [h i, div_div, mul_comm, ← div_div, div_self hsum_ne]
    refine ⟨halloc, hge1, hle_r, hiff_s, ?_⟩
    intro i₀ hspike
    have hsum_eq : ∑ j : Fin r, s j = s i₀ :=
      Finset.sum_eq_single i₀ (fun i _ hne => hspike i hne) (fun h => absurd (Finset.mem_univ i₀) h)
    have hcc1 : ccTension a = 1 := by
      unfold ccTension
      rw [Finset.sum_eq_single i₀]
      · dsimp [a]; rw [hsum_eq, div_self (by linarith : s i₀ ≠ 0)]; norm_num
      · intro i _ hne; dsimp [a]; rw [hspike i hne, zero_div]; norm_num
      · intro h; exact absurd (Finset.mem_univ i₀) h
    unfold relTension
    rw [hcc1, mul_one]
  · intro ε hε
    refine ⟨?_, ?_⟩
    · intro σ hσ
      unfold rpMuonFilter
      have hden_pos : 0 < Real.sqrt (σ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hε_le : ε ≤ Real.sqrt (σ ^ 2 + ε ^ 2) := by
        calc
          ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
          _ ≤ Real.sqrt (σ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg σ])
      have hσ_lt : σ < Real.sqrt (σ ^ 2 + ε ^ 2) := by
        calc
          σ = Real.sqrt (σ ^ 2) := (Real.sqrt_sq hσ).symm
          _ < Real.sqrt (σ ^ 2 + ε ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg σ) (by linarith [sq_pos_of_pos hε])
      refine ⟨div_nonneg hσ hden_pos.le, ?_, (div_lt_one hden_pos).mpr hσ_lt⟩
      exact div_le_div_of_nonneg_left hσ hε hε_le
    · intro M σ hM hσ
      unfold rpMuonFilter
      have hσ_pos : 0 < σ := lt_of_lt_of_le (mul_pos hM hε) hσ
      have hden1 : 0 < Real.sqrt (M ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hden2 : 0 < Real.sqrt (σ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ hden1 hden2]
      have hsq : (M * Real.sqrt (σ ^ 2 + ε ^ 2)) ^ 2 ≤ (σ * Real.sqrt (M ^ 2 + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hMε : (M * ε) ^ 2 ≤ σ ^ 2 := by nlinarith [mul_pos hM hε]
        nlinarith [show (M * ε) ^ 2 = M ^ 2 * ε ^ 2 by ring]
      nlinarith [mul_nonneg hM.le hden2.le, mul_nonneg hσ_pos.le hden1.le]

/-! ## Section 3: Dropout Scale-Relative Cloud & Label Smoothing Margin Cap (Theorem 5.3) -/

/-- **Theorem 5.3 (Inverted Dropout Scale-Relative Cloud & Label Smoothing Fisher Ratchet Cap)**:
1. **Inverted Dropout on Homogeneous 2-Layer `ReLU`**:
   For `f(v, w, x) = v * relu(⟨w, x⟩)`, keep probability `p ∈ (0, 1]`, and scale `R > 0`:
   - Both active (`m = 1/p`) and dropped (`m = 0`) branches scale homogeneously by `R²`,
   - Expected value `p * ((1/p) * f) + (1 - p) * 0 = f` (unbiased),
   - Exact variance `p * ((1/p) * f - f)² + (1 - p) * (0 - f)² = ((1 - p) / p) * f²`.
2. **Label Smoothing (`ε ∈ (0, 1/2)`) Caps CE Margin & Prevents Total Fisher Ratchet Freezing**:
   At `γ* = Real.log ((1 - ε) / ε)`:
   - `0 < γ*`,
   - `ceProb γ* = 1 - ε` (the exact stationary point of smoothed binary CE),
   - `ceFisherWeight γ* = ε * (1 - ε) > 0` (strictly positive Fisher floor preventing complete
     exponential ratchet freezing). -/
theorem theorem_5_3_dropout_scale_relative_and_label_smoothing_cap
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    -- (1) Inverted Dropout: scale-relative R² invariance, unbiased mean, exact ((1-p)/p) f² variance
    (∀ (v : ℝ) (w x : X) {p R : ℝ}, 0 < p → p ≤ 1 → 0 < R →
      let f := v * relu (inner ℝ w x)
      ((1 / p) * (R * v)) * relu (inner ℝ (R • w) x) = R ^ 2 * ((1 / p) * f) ∧
      p * ((1 / p) * f) + (1 - p) * 0 = f ∧
      p * ((1 / p) * f - f) ^ 2 + (1 - p) * (0 - f) ^ 2 = ((1 - p) / p) * f ^ 2) ∧
    -- (2) Label Smoothing: exact optimum γ* = log((1-ε)/ε) with strictly positive Fisher floor ε(1-ε)
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      let γ_star := Real.log ((1 - ε) / ε)
      0 < γ_star ∧ ceProb γ_star = 1 - ε ∧
      ceFisherWeight γ_star = ε * (1 - ε) ∧ 0 < ceFisherWeight γ_star) := by
  refine ⟨?_, ?_⟩
  · intro v w x p R hp _hp1 hR f
    have hp_ne : p ≠ 0 := hp.ne'
    have hrelu_hom : relu (R * inner ℝ w x) = R * relu (inner ℝ w x) := by
      unfold relu
      rcases le_total (inner ℝ w x) 0 with ht | ht
      · rw [max_eq_right ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hR.le ht), mul_zero]
      · rw [max_eq_left ht, max_eq_left (mul_nonneg hR.le ht)]
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_smul_left, RCLike.conj_to_real, hrelu_hom]
      dsimp [f]; ring
    · field_simp [hp_ne]; ring
    · field_simp [hp_ne]; ring
  · intro ε hε hε_half γ_star
    have h1ε_pos : 0 < 1 - ε := by linarith
    have hratio_gt1 : 1 < (1 - ε) / ε := by
      rw [one_lt_div hε]; linarith
    have hγ_pos : 0 < γ_star := Real.log_pos hratio_gt1
    have hexp_neg : Real.exp (-γ_star) = ε / (1 - ε) := by
      dsimp [γ_star]
      rw [Real.exp_neg, Real.exp_log (div_pos h1ε_pos hε), inv_div]
    have hprob : ceProb γ_star = 1 - ε := by
      unfold ceProb
      rw [hexp_neg]
      have h1ε_ne : 1 - ε ≠ 0 := h1ε_pos.ne'
      field_simp [h1ε_ne]
      ring
    have hfish : ceFisherWeight γ_star = ε * (1 - ε) := by
      unfold ceFisherWeight
      rw [hprob]
      ring
    exact ⟨hγ_pos, hprob, hfish, by rw [hfish]; positivity⟩

/-! ## Section 4: Exact `ReLU` Faber–Schauder Forward Analysis & 2-Level `H^1` Parseval (Theorem 5.4) -/

/-- **Theorem 5.4 (Exact `ReLU` Faber–Schauder Forward Analysis & 2-Level Dyadic `H^1` Parseval)**:
1. **Exact Forward Analysis Identity (Dirichlet Inner Product = 2 × Midpoint Excess)**:
   For any interval `a ≤ b` with midpoint `m = (a + b) / 2` and any `C¹` function `f` with
   continuous derivative `f'`,
   `∫ z in a..b, f' z * dyadicHaar a b z = 2 * (f m - (f a + f b) / 2)`.
2. **Exact 2-Level Dyadic `H^1` Parseval Identity on `[0, 1]`**:
   For `g(z) = c₀ + c₁ * dyadicHaar 0 1 z + c₂ * dyadicHaar 0 (1/2) z + c₃ * dyadicHaar (1/2) 1 z`,
   `∫ z in (0 : ℝ)..1, (g z) ^ 2 = c₀ ^ 2 + c₁ ^ 2 + (1 / 2) * c₂ ^ 2 + (1 / 2) * c₃ ^ 2`. -/
theorem theorem_5_4_relu_faber_schauder_analysis_and_h1_parseval :
    -- (1) Exact Faber–Schauder forward analysis identity
    (∀ {a b : ℝ}, a ≤ b → ∀ (f f' : ℝ → ℝ),
      (∀ z ∈ Set.uIcc a b, HasDerivAt f (f' z) z) →
      Continuous f' →
      ∫ z in a..b, f' z * dyadicHaar a b z = 2 * (f ((a + b) / 2) - (f a + f b) / 2)) ∧
    -- (2) Exact 2-level dyadic H^1 Parseval identity on [0, 1]
    (∀ (c₀ c₁ c₂ c₃ : ℝ),
      ∫ z in (0 : ℝ)..1,
          (c₀ + c₁ * dyadicHaar 0 1 z + c₂ * dyadicHaar 0 (1 / 2) z +
            c₃ * dyadicHaar (1 / 2) 1 z) ^ 2 =
        c₀ ^ 2 + c₁ ^ 2 + (1 / 2) * c₂ ^ 2 + (1 / 2) * c₃ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro a b hab f f' hf hcont
    set m : ℝ := (a + b) / 2
    have hm1 : a ≤ m := by dsimp [m]; linarith
    have hm2 : m ≤ b := by dsimp [m]; linarith
    have hcongr : ∀ {p q : ℝ} (hpq : p ≤ q) {g₁ g₂ : ℝ → ℝ},
        (∀ x ∈ Set.Ioo p q, g₁ x = g₂ x) →
        ∫ x in p..q, g₁ x = ∫ x in p..q, g₂ x := by
      intro p q hpq g₁ g₂ hfg
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg
    have hint_congr : ∀ {p q : ℝ} (hpq : p ≤ q) {g₁ g₂ : ℝ → ℝ},
        IntervalIntegrable g₂ MeasureTheory.volume p q →
        (∀ x ∈ Set.Ioo p q, g₁ x = g₂ x) →
        IntervalIntegrable g₁ MeasureTheory.volume p q := by
      intro p q hpq g₁ g₂ hg₂ hfg
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq] at hg₂ ⊢
      exact hg₂.congr_fun (fun x hx => (hfg x hx).symm) measurableSet_Ioo
    have hi1 : IntervalIntegrable (fun z => f' z * dyadicHaar a b z) MeasureTheory.volume a m :=
      hint_congr hm1 (hcont.intervalIntegrable a m) (fun z hz => by
        rw [dyadicHaar_eq_one_on_left hz, mul_one])
    have hi2 : IntervalIntegrable (fun z => f' z * dyadicHaar a b z) MeasureTheory.volume m b :=
      hint_congr hm2 (g₂ := fun z => -f' z)
        ((continuous_neg.comp hcont).intervalIntegrable m b) (fun z hz => by
          rw [dyadicHaar_eq_neg_one_on_right hz]; ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [hcongr hm1 (g₂ := f') (fun z hz => by rw [dyadicHaar_eq_one_on_left hz, mul_one]),
        hcongr hm2 (g₂ := fun z => -f' z) (fun z hz => by rw [dyadicHaar_eq_neg_one_on_right hz]; ring),
        intervalIntegral.integral_neg]
    have hftc1 : ∫ z in a..m, f' z = f m - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hf z (by
          rw [Set.uIcc_of_le hab]; rw [Set.uIcc_of_le hm1] at hz; exact ⟨hz.1, le_trans hz.2 hm2⟩))
        (hcont.intervalIntegrable a m)
    have hftc2 : ∫ z in m..b, f' z = f b - f m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hf z (by
          rw [Set.uIcc_of_le hab]; rw [Set.uIcc_of_le hm2] at hz; exact ⟨le_trans hm1 hz.1, hz.2⟩))
        (hcont.intervalIntegrable m b)
    rw [hftc1, hftc2]
    ring
  · intro c₀ c₁ c₂ c₃
    -- Piecewise constant on the 4 dyadic quarters [0, 1/4], [1/4, 1/2], [1/2, 3/4], [3/4, 1]
    let g : ℝ → ℝ := fun z =>
      (c₀ + c₁ * dyadicHaar 0 1 z + c₂ * dyadicHaar 0 (1 / 2) z + c₃ * dyadicHaar (1 / 2) 1 z) ^ 2
    have hcongr : ∀ {p q : ℝ} (hpq : p ≤ q) (val : ℝ),
        (∀ z ∈ Set.Ioo p q, g z = val) →
        IntervalIntegrable g MeasureTheory.volume p q ∧ ∫ z in p..q, g z = (q - p) * val := by
      intro p q hpq val hval
      have hint : IntervalIntegrable g MeasureTheory.volume p q := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
        exact ((intervalIntegrable_const (c := val) (a := p) (b := q)).1.mono_set
          Set.Ioo_subset_Ioc_self).congr_fun (fun z hz => (hval z hz).symm) measurableSet_Ioo
      have heq : ∫ z in p..q, g z = ∫ _ in p..q, val := by
        rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hval
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      exact ⟨hint, rfl⟩
    have hq1 := hcongr (p := (0 : ℝ)) (q := 1 / 4) (by norm_num) ((c₀ + c₁ + c₂) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = 1 := dyadicHaar_eq_one_on_left ⟨hz.1, by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = 1 := dyadicHaar_eq_one_on_left ⟨hz.1, by linarith [hz.2]⟩
      have h3 : dyadicHaar (1 / 2) 1 z = 0 := dyadicHaar_eq_zero_of_le_left (by linarith [hz.2])
      rw [h1, h2, h3]; ring)
    have hq2 := hcongr (p := (1 / 4 : ℝ)) (q := 1 / 2) (by norm_num) ((c₀ + c₁ - c₂) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = 1 := dyadicHaar_eq_one_on_left ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h3 : dyadicHaar (1 / 2) 1 z = 0 := dyadicHaar_eq_zero_of_le_left hz.2.le
      rw [h1, h2, h3]; ring)
    have hq3 := hcongr (p := (1 / 2 : ℝ)) (q := 3 / 4) (by norm_num) ((c₀ - c₁ + c₃) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = 0 := dyadicHaar_eq_zero_of_ge_right hz.1.le
      have h3 : dyadicHaar (1 / 2) 1 z = 1 := dyadicHaar_eq_one_on_left ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [h1, h2, h3]; ring)
    have hq4 := hcongr (p := (3 / 4 : ℝ)) (q := 1) (by norm_num) ((c₀ - c₁ - c₃) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = 0 := dyadicHaar_eq_zero_of_ge_right (by linarith [hz.1])
      have h3 : dyadicHaar (1 / 2) 1 z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [h1, h2, h3]; ring)
    change ∫ z in (0 : ℝ)..1, g z = _
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hq1.1.trans hq2.1).trans hq3.1) hq4.1,
        ← intervalIntegral.integral_add_adjacent_intervals (hq1.1.trans hq2.1) hq3.1,
        ← intervalIntegral.integral_add_adjacent_intervals hq1.1 hq2.1,
        hq1.2, hq2.2, hq3.2, hq4.2]
    ring

/-! ## Section 5: GNN Over-Smoothing Exponential Collapse vs. `Jet-GNN` Rescue (Theorem 5.5) -/

/-- **Theorem 5.5 (GNN Over-Smoothing Exponential Collapse vs. `Jet-GNN` High-Pass Rescue)**:
1. **Standard GNN Over-Smoothing**: For any positive graph Laplacian shell eigenvalue `λ > 0`,
   step size `α > 0` with `α * λ < 1`, and depth `L : ℕ`, the shell attenuation factor satisfies
   `0 < (1 - α * λ) ^ (2 * L) ≤ Real.exp (-(2 * (L : ℝ) * α * λ))` (exponential collapse of all
   non-constant `r ≥ 1` shells to `0`).
2. **`Jet-GNN` Zero-Sum Neighbor Difference Rescue (Empty Cell E5)**:
   For any node with `d ≥ 1` neighbors `h : Fin d → ℝ` and mean `h_bar = (1 / d) * ∑ u, h u`,
   the neighbor differences `δ u = h u - h_bar` satisfy:
   - Exact zero sum `∑ u, δ u = 0` (1st-order symmetric vanishing), and
   - Strictly positive 2nd-jet energy `0 < ∑ u, (δ u) ^ 2` whenever any two neighbors differ
     (`∃ u₁ u₂, h u₁ ≠ h u₂`). -/
theorem theorem_5_5_gnn_oversmoothing_vs_jet_gnn_rescue :
    -- (1) Exponential over-smoothing of r ≥ 1 graph shells
    (∀ {α lam : ℝ} (L : ℕ), 0 < α → 0 < lam → α * lam < 1 →
      0 < (1 - α * lam) ^ (2 * L) ∧
      (1 - α * lam) ^ (2 * L) ≤ Real.exp (-(2 * (L : ℝ) * α * lam))) ∧
    -- (2) Jet-GNN zero-sum neighbor differences & strictly positive 2nd-jet energy
    (∀ {d : ℕ}, 1 ≤ d → ∀ (h : Fin d → ℝ),
      let h_bar : ℝ := (1 / (d : ℝ)) * ∑ u : Fin d, h u
      (∑ u : Fin d, (h u - h_bar) = 0) ∧
      ((∃ u₁ u₂ : Fin d, h u₁ ≠ h u₂) → 0 < ∑ u : Fin d, (h u - h_bar) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro α lam L hα hlam hlt1
    have hpos : 0 < 1 - α * lam := by linarith
    refine ⟨pow_pos hpos (2 * L), ?_⟩
    have h1 : 1 - α * lam ≤ Real.exp (-(α * lam)) := by
      have := Real.add_one_le_exp (-(α * lam))
      linarith
    have hpow : (1 - α * lam) ^ (2 * L) ≤ (Real.exp (-(α * lam))) ^ (2 * L) :=
      pow_le_pow_left₀ hpos.le h1 (2 * L)
    rw [← Real.exp_nat_mul] at hpow
    have harg : ((2 * L : ℕ) : ℝ) * (-(α * lam)) = -(2 * (L : ℝ) * α * lam) := by
      push_cast; ring
    rwa [harg] at hpow
  · intro d hd h h_bar
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hsum0 : ∑ u : Fin d, (h u - h_bar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [h_bar]
      field_simp [hd_ne]
      ring
    refine ⟨hsum0, ?_⟩
    rintro ⟨u₁, u₂, hne⟩
    have hnn : ∀ u : Fin d, 0 ≤ (h u - h_bar) ^ 2 := fun u => sq_nonneg _
    have hsum_nn : 0 ≤ ∑ u : Fin d, (h u - h_bar) ^ 2 := Finset.sum_nonneg fun u _ => hnn u
    by_contra hnot
    have hzero : ∑ u : Fin d, (h u - h_bar) ^ 2 = 0 := le_antisymm (le_of_not_gt hnot) hsum_nn
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hnn u)).mp hzero
    have h1 : h u₁ = h_bar := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall u₁ (Finset.mem_univ u₁)))
    have h2 : h u₂ = h_bar := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall u₂ (Finset.mem_univ u₂)))
    exact hne (h1.trans h2.symm)

end
end
end Paper.Ch5PeriodicElements
