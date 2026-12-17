module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.PacketsAndDAG.ArchitecturalJetDefs
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch15_DepthModelsOptimizers.NormalizationAttentionRatchet

Chapter 9 proofs of RMSNorm Tangential Projection & Softmax Attention Internal Ratchet (`theorem_2_9_rmsnorm_and_softmax_attention_ratchet`) and BatchNorm Data-Axis Duality & Multiplicative Cloud (`theorem_2_10_batchnorm_data_axis_duality_and_multiplicative_cloud`).
-/

namespace Paper.Chapters.Ch15_DepthModelsOptimizers.NormalizationAttentionRatchet

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.PacketsAndDAG.ArchitecturalJetDefs
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.9 (RMSNorm Tangential Projection & Softmax Attention Internal Ratchet)**:
1. **RMSNorm Tangential Projection**: For any nonzero hidden state `h ≠ 0`:
   - Every radial shift `c • h` is annihilated: `rmsTangentialProj h (c • h) = 0`.
   - Every orthogonal normal split (`⟨h, δ⟩ = 0`) passes through unattenuated:
     `rmsTangentialProj h δ = δ`.
   - The output is always orthogonal to `h`: `⟨h, rmsTangentialProj h v⟩ = 0`.
2. **Softmax Attention Internal Ratchet**: For any attention distribution `p : Fin T → ℝ`
   (`0 ≤ p t`, `∑ p t = 1`) sharpening onto a dominant token `t*` with tail mass
   `1 - p t* ≤ ε` (`0 ≤ ε`), any bounded score split `|δs t| ≤ B_s` (`0 ≤ B_s`) and bounded
   values `‖v t‖ ≤ B_v` (`0 ≤ B_v`):
   - `‖attnFirstJetCov p δs v‖ ≤ 4 * B_s * B_v * ε`, and
   - `‖attnSecondJetCov p δs v‖ ≤ 16 * B_s ^ 2 * B_v * ε`.
   In particular, exponential 1-hot sharpening (`ε ≤ (T - 1) * exp (-γ_attn)`) exponentially
   freezes BOTH 1st-order gradients and 2nd-jet head splitting. -/
theorem theorem_2_9_rmsnorm_and_softmax_attention_ratchet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E} (hh : h ≠ 0) :
    -- (1) RMSNorm tangential projection identities
    ((∀ c : ℝ, rmsTangentialProj h (c • h) = 0) ∧
     (∀ δ : E, inner ℝ h δ = 0 → rmsTangentialProj h δ = δ) ∧
     (∀ v : E, inner ℝ h (rmsTangentialProj h v) = 0)) ∧
    -- (2) Softmax Attention internal exponential ratchet on 1st-jet and 2nd-jet covariances
    (∀ {T : ℕ} (p δs : Fin T → ℝ) (v : Fin T → E) (t₀ : Fin T) {ε B_s B_v : ℝ},
      (∀ t : Fin T, 0 ≤ p t) →
      (∑ t : Fin T, p t = 1) →
      1 - p t₀ ≤ ε →
      0 ≤ B_s → 0 ≤ B_v →
      (∀ t : Fin T, |δs t| ≤ B_s) →
      (∀ t : Fin T, ‖v t‖ ≤ B_v) →
      ‖attnFirstJetCov p δs v‖ ≤ 4 * B_s * B_v * ε ∧
      ‖attnSecondJetCov p δs v‖ ≤ 16 * B_s ^ 2 * B_v * ε) := by
  have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hnorm_ne : ‖h‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c
    unfold rmsTangentialProj
    rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ c hnorm_ne, sub_self]
  · intro δ hδ
    unfold rmsTangentialProj
    rw [hδ, zero_div, zero_smul, sub_zero]
  · intro v
    unfold rmsTangentialProj
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_ne, sub_self]
  · intro T p δs v t₀ ε B_s B_v hp_nn hp_sum htail hBs hBv hδs hv
    set μ : ℝ := ∑ t : Fin T, p t * δs t
    set var : ℝ := ∑ t : Fin T, p t * (δs t - μ) ^ 2
    have hpt₀_le1 : p t₀ ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun t _ => hp_nn t) (Finset.mem_univ t₀)
    have herase_sum : ∑ t ∈ Finset.univ.erase t₀, p t = 1 - p t₀ := by
      have hsp := Finset.add_sum_erase Finset.univ p (Finset.mem_univ t₀)
      linarith
    have hμ_abs : |μ| ≤ B_s := by
      calc
        |μ| ≤ ∑ t : Fin T, |p t * δs t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T, p t * B_s := Finset.sum_le_sum fun t _ => by
            rw [abs_mul, abs_of_nonneg (hp_nn t)]
            exact mul_le_mul_of_nonneg_left (hδs t) (hp_nn t)
        _ = (∑ t : Fin T, p t) * B_s := (Finset.sum_mul ..).symm
        _ = B_s := by rw [hp_sum, one_mul]
    have hdiff_le : ∀ t : Fin T, |δs t - μ| ≤ 2 * B_s := fun t => by
      have h1 := abs_sub (δs t) μ
      linarith [hδs t, hμ_abs]
    have hdiff_t0 : |δs t₀ - μ| ≤ 2 * B_s * (1 - p t₀) := by
      have hrew : δs t₀ - μ = ∑ t : Fin T, p t * (δs t₀ - δs t) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        rfl
      rw [hrew]
      have hsp := Finset.add_sum_erase Finset.univ (fun t : Fin T => p t * (δs t₀ - δs t))
        (Finset.mem_univ t₀)
      simp only [sub_self, mul_zero, zero_add] at hsp
      rw [← hsp]
      calc
        |∑ t ∈ Finset.univ.erase t₀, p t * (δs t₀ - δs t)|
          ≤ ∑ t ∈ Finset.univ.erase t₀, |p t * (δs t₀ - δs t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (2 * B_s) := Finset.sum_le_sum fun t _ => by
            rw [abs_mul, abs_of_nonneg (hp_nn t)]
            exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (δs t₀) (δs t), hδs t₀, hδs t]) (hp_nn t)
        _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (2 * B_s) := (Finset.sum_mul ..).symm
        _ = 2 * B_s * (1 - p t₀) := by rw [herase_sum]; ring
    have hvar_nn : 0 ≤ var := Finset.sum_nonneg fun t _ => mul_nonneg (hp_nn t) (sq_nonneg _)
    have hvar_le : var ≤ 4 * B_s ^ 2 * (1 - p t₀) := by
      have hmin : var ≤ ∑ t : Fin T, p t * (δs t - δs t₀) ^ 2 := by
        have hident : ∑ t : Fin T, p t * (δs t - δs t₀) ^ 2 =
            var + (μ - δs t₀) ^ 2 := by
          have hexp : ∀ t : Fin T, p t * (δs t - δs t₀) ^ 2 =
              p t * (δs t - μ) ^ 2 + 2 * (μ - δs t₀) * (p t * (δs t - μ)) +
              p t * (μ - δs t₀) ^ 2 := fun t => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
          have hzero : ∑ t : Fin T, p t * (δs t - μ) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
            exact sub_self μ
          rw [hzero, mul_zero, add_zero]
        linarith [sq_nonneg (μ - δs t₀)]
      have hsp2 := Finset.add_sum_erase Finset.univ (fun t : Fin T => p t * (δs t - δs t₀) ^ 2)
        (Finset.mem_univ t₀)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at hsp2
      rw [← hsp2] at hmin
      calc
        var ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (δs t - δs t₀) ^ 2 := hmin
        _ ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (4 * B_s ^ 2) := Finset.sum_le_sum fun t _ => by
            have hsub : |δs t - δs t₀| ≤ 2 * B_s := by linarith [abs_sub (δs t) (δs t₀), hδs t, hδs t₀]
            have hsq : (δs t - δs t₀) ^ 2 ≤ 4 * B_s ^ 2 := by
              nlinarith [sq_abs (δs t - δs t₀), abs_nonneg (δs t - δs t₀), hsub]
            exact mul_le_mul_of_nonneg_left hsq (hp_nn t)
        _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (4 * B_s ^ 2) := (Finset.sum_mul ..).symm
        _ = 4 * B_s ^ 2 * (1 - p t₀) := by rw [herase_sum]; ring
    have h1_bound : ‖attnFirstJetCov p δs v‖ ≤ 4 * B_s * B_v * ε := by
      unfold attnFirstJetCov
      dsimp only
      have hsum_bd : ‖∑ t : Fin T, (p t * (δs t - μ)) • v t‖ ≤
          ∑ t : Fin T, ‖(p t * (δs t - μ)) • v t‖ := norm_sum_le _ _
      have hsp := Finset.add_sum_erase Finset.univ
        (fun t : Fin T => ‖(p t * (δs t - μ)) • v t‖) (Finset.mem_univ t₀)
      rw [← hsp] at hsum_bd
      have ht0_bd : ‖(p t₀ * (δs t₀ - μ)) • v t₀‖ ≤ 2 * B_s * B_v * (1 - p t₀) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t₀)]
        have h1 : p t₀ * |δs t₀ - μ| ≤ 1 * (2 * B_s * (1 - p t₀)) :=
          mul_le_mul hpt₀_le1 hdiff_t0 (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 (hv t₀) (norm_nonneg _) (by positivity : 0 ≤ 1 * (2 * B_s * (1 - p t₀)))
        linarith
      have herase_bd : ∑ t ∈ Finset.univ.erase t₀, ‖(p t * (δs t - μ)) • v t‖ ≤
          2 * B_s * B_v * (1 - p t₀) := by
        calc
          ∑ t ∈ Finset.univ.erase t₀, ‖(p t * (δs t - μ)) • v t‖
            ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (2 * B_s * B_v) := Finset.sum_le_sum fun t _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t)]
              have h1 := mul_le_mul_of_nonneg_left (hdiff_le t) (hp_nn t)
              have h2 := mul_le_mul h1 (hv t) (norm_nonneg _) (mul_nonneg (hp_nn t) (by positivity))
              linarith
          _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (2 * B_s * B_v) := (Finset.sum_mul ..).symm
          _ = 2 * B_s * B_v * (1 - p t₀) := by rw [herase_sum]; ring
      have h4 : 4 * B_s * B_v * (1 - p t₀) ≤ 4 * B_s * B_v * ε :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      linarith
    have h2_bound : ‖attnSecondJetCov p δs v‖ ≤ 16 * B_s ^ 2 * B_v * ε := by
      unfold attnSecondJetCov
      dsimp only
      have hsum_bd : ‖∑ t : Fin T, (p t * ((δs t - μ) ^ 2 - var)) • v t‖ ≤
          ∑ t : Fin T, ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖ := norm_sum_le _ _
      have hsp := Finset.add_sum_erase Finset.univ
        (fun t : Fin T => ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖) (Finset.mem_univ t₀)
      rw [← hsp] at hsum_bd
      have h1_le : 0 ≤ 1 - p t₀ := by linarith
      have ht0_diff : |(δs t₀ - μ) ^ 2 - var| ≤ 8 * B_s ^ 2 * (1 - p t₀) := by
        have ht0_sq : (δs t₀ - μ) ^ 2 ≤ 4 * B_s ^ 2 * (1 - p t₀) := by
          have hsq1 : (δs t₀ - μ) ^ 2 ≤ 4 * B_s ^ 2 * (1 - p t₀) ^ 2 := by
            nlinarith [sq_abs (δs t₀ - μ), abs_nonneg (δs t₀ - μ), hdiff_t0]
          have hle1 : (1 - p t₀) ^ 2 ≤ 1 - p t₀ := by nlinarith [hp_nn t₀]
          nlinarith [sq_nonneg B_s]
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (δs t₀ - μ)]
      have ht0_bd : ‖(p t₀ * ((δs t₀ - μ) ^ 2 - var)) • v t₀‖ ≤ 8 * B_s ^ 2 * B_v * (1 - p t₀) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t₀)]
        have h1 : p t₀ * |(δs t₀ - μ) ^ 2 - var| ≤ 1 * (8 * B_s ^ 2 * (1 - p t₀)) :=
          mul_le_mul hpt₀_le1 ht0_diff (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 (hv t₀) (norm_nonneg _) (by positivity)
        linarith
      have hvar_4Bs : var ≤ 4 * B_s ^ 2 := by nlinarith [hp_nn t₀, sq_nonneg B_s]
      have herase_bd : ∑ t ∈ Finset.univ.erase t₀, ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖ ≤
          8 * B_s ^ 2 * B_v * (1 - p t₀) := by
        calc
          ∑ t ∈ Finset.univ.erase t₀, ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖
            ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (8 * B_s ^ 2 * B_v) := Finset.sum_le_sum fun t _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t)]
              have hsq : (δs t - μ) ^ 2 ≤ 4 * B_s ^ 2 := by
                nlinarith [sq_abs (δs t - μ), abs_nonneg (δs t - μ), hdiff_le t]
              have hd : |(δs t - μ) ^ 2 - var| ≤ 8 * B_s ^ 2 := by
                rw [abs_le]
                constructor <;> linarith [sq_nonneg (δs t - μ)]
              have h1 := mul_le_mul_of_nonneg_left hd (hp_nn t)
              have h2 := mul_le_mul h1 (hv t) (norm_nonneg _) (mul_nonneg (hp_nn t) (by positivity))
              linarith
          _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (8 * B_s ^ 2 * B_v) := (Finset.sum_mul ..).symm
          _ = 8 * B_s ^ 2 * B_v * (1 - p t₀) := by rw [herase_sum]; ring
      have h16 : 16 * B_s ^ 2 * B_v * (1 - p t₀) ≤ 16 * B_s ^ 2 * B_v * ε :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      linarith
    exact ⟨h1_bound, h2_bound⟩

/-- **Theorem 2.10 (BatchNorm Data-Axis Duality & Scale-Relative Multiplicative Cloud)**:
1. **Exact Data-Axis (`r`-Axis) Tangential Projection**:
   For any mini-batch size `m ≥ 1` and any normalized batch-activation vector `zhat : Fin m → ℝ`
   satisfying zero mean `∑ i, zhat i = 0` and unit variance `∑ i, (zhat i)^2 = m`:
   - **DC shell (`r = 0`) annihilation**: `bnDataTangentialProj zhat (fun _ => c) = 0`.
   - **Radial rescaling annihilation**: `bnDataTangentialProj zhat (fun i => c * zhat i) = 0`.
   - **Orthogonal `r ≥ 1` data-shell preservation**: if `∑ i, δ i = 0` and `∑ i, zhat i * δ i = 0`,
     then `bnDataTangentialProj zhat δ = δ`.
   - **Exact orthogonality of output**: for every `v`, `∑ i, bnDataTangentialProj zhat v i = 0` and
     `∑ i, zhat i * bnDataTangentialProj zhat v i = 0`.
2. **Exact Scale-Relative Multiplicative Parameter Cloud Identity**:
   For any channel weight `w : X`, input `x : X`, batch statistics `(μ_B, σ_B)` (`σ_B ≠ 0`), and
   population statistics `(μ_pop, σ_pop)` (`σ_pop ≠ 0`):
   `(⟨w, x⟩ - μ_B) / σ_B = (⟨(σ_pop / σ_B) • w, x⟩ - (σ_pop / σ_B) * μ_B) / σ_pop`,
   proving that mini-batch statistics fluctuations are algebraically identical to a
   **scale-relative (multiplicative) parameter cloud** `w ↦ (σ_pop / σ_B) • w`. -/
theorem theorem_2_10_batchnorm_data_axis_duality_and_multiplicative_cloud
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    -- (1) Exact BatchNorm data-axis (r-axis) tangential projection
    (∀ {m : ℕ}, 1 ≤ m → ∀ (zhat : Fin m → ℝ),
      (∑ i : Fin m, zhat i = 0) →
      (∑ i : Fin m, (zhat i) ^ 2 = (m : ℝ)) →
      (∀ c : ℝ, bnDataTangentialProj zhat (fun _ => c) = fun _ => 0) ∧
      (∀ c : ℝ, bnDataTangentialProj zhat (fun i => c * zhat i) = fun _ => 0) ∧
      (∀ δ : Fin m → ℝ, (∑ i : Fin m, δ i = 0) → (∑ i : Fin m, zhat i * δ i = 0) →
        bnDataTangentialProj zhat δ = δ) ∧
      (∀ v : Fin m → ℝ,
        (∑ i : Fin m, bnDataTangentialProj zhat v i = 0) ∧
        (∑ i : Fin m, zhat i * bnDataTangentialProj zhat v i = 0))) ∧
    -- (2) Exact scale-relative multiplicative parameter cloud identity
    (∀ (w x : X) (μ_B σ_B σ_pop : ℝ), σ_B ≠ 0 → σ_pop ≠ 0 →
      (inner ℝ w x - μ_B) / σ_B =
        (inner ℝ ((σ_pop / σ_B) • w) x - (σ_pop / σ_B) * μ_B) / σ_pop) := by
  refine ⟨?_, ?_⟩
  · intro m hm zhat hmean hvar
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      ext i
      unfold bnDataTangentialProj
      dsimp only
      have h1 : (∑ _j : Fin m, c) / (m : ℝ) = c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ c hm_ne]
      have h2 : (∑ j : Fin m, zhat j * c) / (m : ℝ) = 0 := by
        rw [← Finset.sum_mul, hmean, zero_mul, zero_div]
      rw [h1, h2]
      ring
    · intro c
      ext i
      unfold bnDataTangentialProj
      dsimp only
      have h1 : (∑ j : Fin m, c * zhat j) / (m : ℝ) = 0 := by
        rw [← Finset.mul_sum, hmean, mul_zero, zero_div]
      have h2 : (∑ j : Fin m, zhat j * (c * zhat j)) / (m : ℝ) = c := by
        have hrew : ∀ j : Fin m, zhat j * (c * zhat j) = c * (zhat j) ^ 2 := fun j => by ring
        simp_rw [hrew, ← Finset.mul_sum, hvar, mul_div_cancel_right₀ c hm_ne]
      rw [h1, h2]
      ring
    · intro δ hδ1 hδ2
      ext i
      unfold bnDataTangentialProj
      rw [hδ1, hδ2, zero_div, sub_zero, zero_mul, sub_zero]
    · intro v
      unfold bnDataTangentialProj
      constructor
      · simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hmean, mul_zero, sub_zero,
          mul_div_cancel₀ _ hm_ne, sub_self]
      · have hrew : ∀ i : Fin m,
            zhat i * (v i - (∑ j : Fin m, v j) / (m : ℝ) -
              (∑ j : Fin m, zhat j * v j) / (m : ℝ) * zhat i) =
              zhat i * v i - ((∑ j : Fin m, v j) / (m : ℝ)) * zhat i -
                ((∑ j : Fin m, zhat j * v j) / (m : ℝ)) * (zhat i) ^ 2 := fun i => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hvar, mul_zero, sub_zero,
          div_mul_cancel₀ _ hm_ne, sub_self]
  · intro w x μ_B σ_B σ_pop hσB hσpop
    rw [inner_smul_left, RCLike.conj_to_real]
    field_simp [hσB, hσpop]

end
end
end Paper.Chapters.Ch15_DepthModelsOptimizers.NormalizationAttentionRatchet
