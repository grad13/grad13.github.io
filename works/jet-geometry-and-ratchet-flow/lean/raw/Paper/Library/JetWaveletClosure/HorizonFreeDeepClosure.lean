module

public import Paper.Library.JetWaveletClosure.Core.GaussNewtonHarmonicDecay

/-!
# `Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure` — Pure `(M2)` Non-Gronwall Multilayer Closure

Pure-Mathlib (`v4.35.0`), limit-purged (`0-P10`, `0 sorry`) formalization strictly above the Axiom
`(M2)` jet-wavelet abstraction barrier (zero concrete activation formulas, zero `η T` horizon
parameterization, zero smuggled dissipation cap):
1. `gauss_newton_contraction_le_self` & `coupled_gn_residual_step_and_product`,
2. `ce_harmonic_residual_telescoping_log_bound`, `ce_polynomial_goal_amplification_bound`, &
   `ce_polynomial_goal_perturbation_closure` (`(T, η)`-free polynomial `(L_0 / ε_goal)^(...)` bound),
3. `row_delocalized_l2_contrast_outlier_pairing_bound` & `row_delocalized_markov_outlier_pairing_bound`
   (`O(1 / m)` outlier pairing suppression without 1-jet tail decay).
-/

@[expose] public section
namespace Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.SelfAlignmentClosure.RMSNormWaveletSpikeImmunity
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Row-Delocalized Markov Outlier Pairing (`O(1 / m)` Without 1-Jet Tail Decay) -/

private lemma outlier_card_le_markov {m : ℕ} (z : Fin m → ℝ) {Z_0 E_l2 : ℝ}
    (hZ0 : 0 < Z_0) (hEnergy : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2) :
    ((Finset.univ.filter (fun j : Fin m => Z_0 ≤ |z j|)).card : ℝ) ≤ E_l2 / Z_0 ^ 2 := by
  let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
  rw [le_div_iff₀ (sq_pos_of_pos hZ0)]
  have h1 : (S.card : ℝ) * Z_0 ^ 2 ≤ ∑ j ∈ S, (z j) ^ 2 := by
    calc (S.card : ℝ) * Z_0 ^ 2
        = ∑ _j ∈ S, Z_0 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (z j) ^ 2 := Finset.sum_le_sum fun j hj =>
            (pow_le_pow_left₀ hZ0.le (Finset.mem_filter.mp hj).2 2).trans_eq (sq_abs _)
  exact (h1.trans (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (z j))).trans hEnergy

private lemma kernel_subset_pairing_entry_eq {m r : ℕ} (w : ℝ → ℝ)
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin r) :
    (((kernelDual w V z)ᵀ * subsetProj S * C) a b) =
      ∑ j ∈ S, V j a * (w (z j) * C j b) := by
  have hSC : ∀ j : Fin m, (subsetProj S * C) j b = if j ∈ S then C j b else 0 := fun j => by
    simp [subsetProj, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Matrix.mul_assoc]
  simp only [kernelDual, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hSC]
  refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]).symm.trans ?_
  exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]; ring

private theorem row_delocalized_l2_contrast_outlier_pairing_bound_aux {m r : ℕ} (hm : 0 < m)
    (w : ℝ → ℝ) (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ)
    {L_σ Z_0 E_l2 B_C κ_row : ℝ}
    (hLσ : 0 ≤ L_σ) (hZ0 : 0 < Z_0) (hBC : 0 ≤ B_C) (hκ : 0 ≤ κ_row)
    (hw_bdd : ∀ u : ℝ, |w u| ≤ L_σ)
    (hEnergy : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2)
    (hC_l2 : ∀ b : Fin r, ∑ j : Fin m, (C j b) ^ 2 ≤ B_C ^ 2)
    (hRow : ∀ j : Fin m, ∑ a : Fin r, (V j a) ^ 2 ≤ (κ_row / (m : ℝ)) * frobSq V) :
    let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
    let F_out : Matrix (Fin r) (Fin r) ℝ := (kernelDual w V z)ᵀ * subsetProj S * C
    (S.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
    frobSq F_out ≤
      (r : ℝ) * L_σ ^ 2 * B_C ^ 2 * (κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V ∧
    frobSq F_out ≤
      ((r : ℝ) * L_σ ^ 2 * B_C ^ 2 * κ_row * E_l2 / ((m : ℝ) * Z_0 ^ 2)) * frobSq V := by
  have _ := hLσ; have _ := hBC
  intro S F_out
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_card : (S.card : ℝ) ≤ E_l2 / Z_0 ^ 2 := outlier_card_le_markov z hZ0 hEnergy
  have hW_col : ∀ b : Fin r, ∑ j ∈ S, (w (z j) * C j b) ^ 2 ≤ L_σ ^ 2 * B_C ^ 2 := by
    intro b
    have h1 : ∑ j ∈ S, (w (z j) * C j b) ^ 2 ≤ L_σ ^ 2 * ∑ j ∈ S, (C j b) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_pow, ← sq_abs (w (z j))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hw_bdd (z j)) 2) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (C j b)).trans (hC_l2 b))
      (sq_nonneg L_σ))
  have hV_sub : ∑ a : Fin r, ∑ j ∈ S, (V j a) ^ 2 ≤
      (κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ S, ∑ a : Fin r, (V j a) ^ 2
        ≤ ∑ _j ∈ S, ((κ_row / (m : ℝ)) * frobSq V) := Finset.sum_le_sum fun j _ => hRow j
      _ = (κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hfrob1 : frobSq F_out ≤
      (r : ℝ) * L_σ ^ 2 * B_C ^ 2 * (κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V := by
    unfold frobSq
    have ha_le : ∀ a : Fin r, ∑ b : Fin r, (F_out a b) ^ 2 ≤
        ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ j ∈ S, (V j a) ^ 2 := by
      intro a
      calc ∑ b : Fin r, (F_out a b) ^ 2
          ≤ ∑ _b : Fin r, ((∑ j ∈ S, (V j a) ^ 2) * (L_σ ^ 2 * B_C ^ 2)) := by
              refine Finset.sum_le_sum fun b _ => ?_
              dsimp [F_out]; rw [kernel_subset_pairing_entry_eq]
              exact (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans
                (mul_le_mul_of_nonneg_left (hW_col b) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ j ∈ S, (V j a) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc ∑ a : Fin r, ∑ b : Fin r, (F_out a b) ^ 2
        ≤ ∑ a : Fin r, ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ j ∈ S, (V j a) ^ 2 :=
            Finset.sum_le_sum fun a _ => ha_le a
      _ = ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ a : Fin r, ∑ j ∈ S, (V j a) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ((κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V) :=
            mul_le_mul_of_nonneg_left hV_sub (by positivity)
      _ = (r : ℝ) * L_σ ^ 2 * B_C ^ 2 * (κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V := by ring
  have hfrobV_nn : 0 ≤ frobSq V :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (V i j)
  have hfrob2 : frobSq F_out ≤
      ((r : ℝ) * L_σ ^ 2 * B_C ^ 2 * κ_row * E_l2 / ((m : ℝ) * Z_0 ^ 2)) * frobSq V := by
    have hS_sub : κ_row * (S.card : ℝ) / (m : ℝ) ≤ κ_row * (E_l2 / Z_0 ^ 2) / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_card hκ) hm_pos.le
    refine hfrob1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_sub (by positivity)) hfrobV_nn).trans_eq ?_)
    field_simp [hm_pos.ne', (sq_pos_of_pos hZ0).ne']
  exact ⟨hS_card, hfrob1, hfrob2⟩

/-- **Theorem 3A (Row-Delocalized Markov Outlier Pairing on `OrderKJetMotherWavelet` — Column-`ℓ_2` Form)**:
For every `W : OrderKJetMotherWavelet` (automatically `|symSecant W.σ W.h u| ≤ W.L_σ`, zero 1-jet tail
decay assumed!), `ℓ_2` energy `∑ z_j² ≤ E_l2`, column-`ℓ_2` contrast `∑_j C_{j,b}² ≤ B_C²`, and row
delocalization `∑_a V_{j,a}² ≤ (κ_row / m) frobSq V`, outlier pairing is `O(1 / m)`-suppressed. -/
theorem row_delocalized_l2_contrast_outlier_pairing_bound (W : OrderKJetMotherWavelet)
    {m r : ℕ} (hm : 0 < m) (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ)
    {Z_0 E_l2 B_C κ_row : ℝ}
    (hZ0 : 0 < Z_0) (hBC : 0 ≤ B_C) (hκ : 0 ≤ κ_row)
    (hEnergy : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2)
    (hC_l2 : ∀ b : Fin r, ∑ j : Fin m, (C j b) ^ 2 ≤ B_C ^ 2)
    (hRow : ∀ j : Fin m, ∑ a : Fin r, (V j a) ^ 2 ≤ (κ_row / (m : ℝ)) * frobSq V) :
    let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
    let F_out : Matrix (Fin r) (Fin r) ℝ := (kernelDual (symSecant W.σ W.h) V z)ᵀ * subsetProj S * C
    (S.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
    frobSq F_out ≤
      (r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * (κ_row * (S.card : ℝ) / (m : ℝ)) * frobSq V ∧
    frobSq F_out ≤
      ((r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * κ_row * E_l2 / ((m : ℝ) * Z_0 ^ 2)) * frobSq V :=
  row_delocalized_l2_contrast_outlier_pairing_bound_aux hm (symSecant W.σ W.h) V C z W.hL_pos.le
    hZ0 hBC hκ (fun u => abs_le.mpr ⟨by linarith [(W.symSecant_regularity u u).1.1, W.hL_pos],
      (W.symSecant_regularity u u).1.2⟩) hEnergy hC_l2 hRow

/-- **Theorem 3B (Row-Delocalized Markov Outlier Pairing on `OrderKJetMotherWavelet` — Entrywise Form)**. -/
theorem row_delocalized_markov_outlier_pairing_bound (W : OrderKJetMotherWavelet)
    {m r : ℕ} (hm : 0 < m) (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ)
    {Z_0 E_l2 B_C κ_row : ℝ}
    (hZ0 : 0 < Z_0) (hBC : 0 ≤ B_C) (hκ : 0 ≤ κ_row)
    (hEnergy : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2)
    (hC_bdd : ∀ (j : Fin m) (b : Fin r), |C j b| ≤ B_C)
    (hRow : ∀ j : Fin m, ∑ a : Fin r, (V j a) ^ 2 ≤ (κ_row / (m : ℝ)) * frobSq V) :
    let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
    let F_out : Matrix (Fin r) (Fin r) ℝ := (kernelDual (symSecant W.σ W.h) V z)ᵀ * subsetProj S * C
    (S.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
    frobSq F_out ≤
      (r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * (κ_row * (S.card : ℝ) ^ 2 / (m : ℝ)) * frobSq V ∧
    frobSq F_out ≤
      ((r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * κ_row * E_l2 ^ 2 / ((m : ℝ) * Z_0 ^ 4)) * frobSq V := by
  intro S F_out
  let C_S : Matrix (Fin m) (Fin r) ℝ := subsetProj S * C
  have hEq : F_out = (kernelDual (symSecant W.σ W.h) V z)ᵀ * subsetProj S * C_S := by
    dsimp [F_out, C_S]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (subsetProj S)]
    have hidem : subsetProj S * subsetProj S = subsetProj S := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ S <;> simp [subsetProj, hi]
      · simp [subsetProj, Matrix.diagonal_apply_ne _ hij]
    rw [hidem]
  have hCS_l2 : ∀ b : Fin r, ∑ j : Fin m, (C_S j b) ^ 2 ≤ (Real.sqrt (S.card : ℝ) * B_C) ^ 2 := by
    intro b
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg S.card)]
    have hpt : ∀ j : Fin m, (C_S j b) ^ 2 = if j ∈ S then (C j b) ^ 2 else 0 := fun j => by
      dsimp [C_S]; simp only [subsetProj, Matrix.mul_apply, Matrix.diagonal_apply]
      simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
      by_cases hj : j ∈ S <;> simp [hj]
    simp_rw [hpt]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc ∑ j ∈ S, (C j b) ^ 2
        ≤ ∑ _j ∈ S, B_C ^ 2 := Finset.sum_le_sum fun j _ =>
            (sq_abs (C j b)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hC_bdd j b) 2)
      _ = (S.card : ℝ) * B_C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hS_card, hf1, _⟩ := row_delocalized_l2_contrast_outlier_pairing_bound W hm V C_S z
    hZ0 (mul_nonneg (Real.sqrt_nonneg _) hBC) hκ hEnergy hCS_l2 hRow
  rw [← hEq] at hf1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfrobV_nn : 0 ≤ frobSq V :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (V i j)
  have hf1' : frobSq F_out ≤
      (r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * (κ_row * (S.card : ℝ) ^ 2 / (m : ℝ)) * frobSq V := by
    refine hf1.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg S.card)]; ring
  have hf2' : frobSq F_out ≤
      ((r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * κ_row * E_l2 ^ 2 / ((m : ℝ) * Z_0 ^ 4)) * frobSq V := by
    have hS_sq : (S.card : ℝ) ^ 2 ≤ (E_l2 / Z_0 ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg S.card) hS_card 2
    have hsub : κ_row * (S.card : ℝ) ^ 2 / (m : ℝ) ≤
        κ_row * (E_l2 / Z_0 ^ 2) ^ 2 / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_sq hκ) hm_pos.le
    refine hf1'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (by positivity)) hfrobV_nn).trans_eq ?_)
    have hZ_ne : Z_0 ≠ 0 := hZ0.ne'
    field_simp [hm_pos.ne', hZ_ne]
  exact ⟨hS_card, hf1', hf2'⟩

end
end Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure
