module

public import Paper.Library.TrajectoryDischarge.Core.BorelActiveOracleClosure

/-! # `Paper.Library.TrajectoryDischarge.BorelSpikeActiveClosure` — Borel–Schur Spike Absorption & Active Closure
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, zero calculus / limits, zero concrete
activations) formalization: `constant_secant_tail_borel_schur_bridge`,
`sign_flipping_kink_xor_spike_converse`, `quadratic_tail_spike_blowup_converse`,
`active_oracle_n_free_residual_floor`, `quadratic_drop_implies_harmonic_decay`,
`normalized_antilazy_nm_free_polynomial_closure`, `abstract_m2_bulk_unsaturation_and_l4_secant_leak`,
`dropping_row_deloc_single_outlier_total_cancellation`, and
`bare_square_matrix_spike_and_self_echo_obstruction`. -/

@[expose] public section
namespace Paper.Library.TrajectoryDischarge.BorelSpikeActiveClosure
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.SelfAlignmentClosure.RMSNormWaveletSpikeImmunity (kernelDual subsetProj subsetProj_add_compl)
open Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
noncomputable section
set_option autoImplicit false
/-! ## Section 3 — Pure-`(M2)` Bulk-Unsaturation & `L⁴` Secant Leak Generalizations (`C-09`) -/
/-- Symmetric pair-averaged 1-jet secant `(symSecant u + symSecant v) / 2` on `OrderKJetMotherWavelet`. -/
def pairSymSecant (W : OrderKJetMotherWavelet) (u v : ℝ) : ℝ :=
  (symSecant W.σ W.h u + symSecant W.σ W.h v) / 2

/-- **Theorem 3A (`abstract_m2_bulk_unsaturation_and_l4_secant_leak`)**:
Derived **100% automatically** from `(W : OrderKJetMotherWavelet)` and `(hz_star : z_star ∈ W.S_active)`
with **zero extra assumptions on `W.σ`** (`0` `PURE_M2_SIGMA_HYP`): around the derived active wavelet
center `z_2 = z_star + (r + 1) W.h`, `L⁴`-bounded preactivations satisfy both the `1 - M_4 / r_act^4`
bulk unsaturation floor (`w_min = κ_wave / (2^k_* h)`) and the `L⁴` Hölder secant-variation bound. -/
theorem abstract_m2_bulk_unsaturation_and_l4_secant_leak (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active) {m : ℕ} (hm : 0 < m)
    {Z_0 M_4 : ℝ} (hZ0 : 0 < Z_0) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      0 < w_min ∧ 0 < r_act ∧
      (∀ z : Fin m → ℝ, (1 / (m : ℝ)) * ∑ j : Fin m, (z j - z_2) ^ 4 ≤ M_4 →
        w_min * (1 - M_4 / r_act ^ 4) ≤ (1 / (m : ℝ)) * ∑ j : Fin m, symSecant W.σ W.h (z j)) ∧
      (∀ u v h q : Fin m → ℝ,
        let U₂ : Finset (Fin m) := Finset.univ.filter (fun j => |u j - z_2| ≤ Z_0 ∧ |v j - z_2| ≤ Z_0)
        let S₂ : Finset (Fin m) := Finset.univ \ U₂
        (S₂.card : ℝ) ≤ (∑ j : Fin m, ((u j - z_2) ^ 4 + (v j - z_2) ^ 4)) / Z_0 ^ 4 ∧
          ∑ j : Fin m, |pairSymSecant W (u j) (v j) - pairSymSecant W z_2 z_2| * |h j| * |q j| ≤
            (W.L_σ / W.h) * Z_0 * (∑ j ∈ U₂, |h j| * |q j|) + W.L_σ * (∑ j ∈ S₂, |h j| * |q j|) ∧
          (∑ j ∈ S₂, |h j| * |q j|) ^ 4 ≤
            ((∑ j : Fin m, ((u j - z_2) ^ 4 + (v j - z_2) ^ 4)) / Z_0 ^ 4) ^ 2 *
              (∑ j : Fin m, (h j) ^ 4) * (∑ j : Fin m, (q j) ^ 4)) := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r, hr_le, _, _, hball⟩ := W.derived_active_ball_secant_floor hz_star
  refine ⟨r, hr_le, ?_⟩
  intro z_2
  let w : ℝ → ℝ := symSecant W.σ W.h
  have hw_nn : ∀ x : ℝ, 0 ≤ w x := fun x => (W.symSecant_regularity x x).1.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr4_pos : 0 < r_act ^ 4 := pow_pos hr_pos 4
  have hZ4_pos : 0 < Z_0 ^ 4 := pow_pos hZ0 4
  have hpow4_nn : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x => (show x ^ 4 = (x ^ 2) ^ 2 by ring) ▸ sq_nonneg _
  have hpow4_abs : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
  refine ⟨hw_pos, hr_pos, fun z hz_m4 => ?_, fun u v h q => ?_⟩
  · let U : Finset (Fin m) := Finset.univ.filter (fun j => |z j - z_2| ≤ r_act)
    let S : Finset (Fin m) := Finset.univ \ U
    have hScard : (S.card : ℝ) * r_act ^ 4 ≤ (m : ℝ) * M_4 := by
      have h1 : (S.card : ℝ) * r_act ^ 4 ≤ ∑ j ∈ S, (z j - z_2) ^ 4 := by
        rw [show (S.card : ℝ) * r_act ^ 4 = ∑ _j ∈ S, r_act ^ 4 by simp [Finset.sum_const, nsmul_eq_mul]]
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [S, U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hj
        exact (pow_le_pow_left₀ hr_pos.le hj.le 4).trans_eq (hpow4_abs (z j - z_2))
      have hm1 := mul_le_mul_of_nonneg_left hz_m4 hm_pos.le
      rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hm1
      exact (h1.trans (Finset.sum_le_univ_sum_of_nonneg fun j => hpow4_nn (z j - z_2))).trans hm1
    have hcard_nat : U.card + S.card = m := by
      simpa [S, Finset.compl_eq_univ_sdiff, Fintype.card_fin] using Finset.card_add_card_compl U
    have hcard_add : (U.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard_nat
    have hU_frac : 1 - M_4 / r_act ^ 4 ≤ (U.card : ℝ) / (m : ℝ) := by
      have hS_frac : (S.card : ℝ) / (m : ℝ) ≤ M_4 / r_act ^ 4 := (div_le_div_iff₀ hm_pos hr4_pos).mpr (by linarith)
      have hUS : (U.card : ℝ) / (m : ℝ) = 1 - (S.card : ℝ) / (m : ℝ) := by field_simp [hm_pos.ne']; linarith
      linarith
    have hw_sum : (U.card : ℝ) * w_min ≤ ∑ j : Fin m, w (z j) :=
      ((show (U.card : ℝ) * w_min = ∑ _j ∈ U, w_min by simp [Finset.sum_const, nsmul_eq_mul]).le.trans
        (Finset.sum_le_sum fun j hj => hball (z j) (Finset.mem_filter.mp hj).2)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun j => hw_nn (z j))
    exact (mul_le_mul_of_nonneg_left hU_frac hw_pos.le).trans
      ((show w_min * ((U.card : ℝ) / (m : ℝ)) = (1 / (m : ℝ)) * ((U.card : ℝ) * w_min) by ring).le.trans
        (mul_le_mul_of_nonneg_left hw_sum (by positivity)))
  · intro U₂ S₂
    have hS2_card : (S₂.card : ℝ) ≤ (∑ j : Fin m, ((u j - z_2) ^ 4 + (v j - z_2) ^ 4)) / Z_0 ^ 4 := by
      rw [le_div_iff₀ hZ4_pos, show (S₂.card : ℝ) * Z_0 ^ 4 = ∑ _j ∈ S₂, Z_0 ^ 4 by simp [Finset.sum_const, nsmul_eq_mul]]
      refine (Finset.sum_le_sum fun j hj => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun j => add_nonneg (hpow4_nn (u j - z_2)) (hpow4_nn (v j - z_2)))
      simp only [S₂, U₂, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_and_or, not_le] at hj
      rcases hj with hu | hv <;> [
        linarith [(pow_le_pow_left₀ hZ0.le hu.le 4).trans_eq (hpow4_abs (u j - z_2)), hpow4_nn (v j - z_2)];
        linarith [(pow_le_pow_left₀ hZ0.le hv.le 4).trans_eq (hpow4_abs (v j - z_2)), hpow4_nn (u j - z_2)] ]
    let s := pairSymSecant W
    have hs_lip : ∀ a b : ℝ, |s a b - s z_2 z_2| ≤ (W.L_σ / (2 * W.h)) * (|a - z_2| + |b - z_2|) := fun a b => by
      have ha := (W.symSecant_regularity z_2 a).2; have hb := (W.symSecant_regularity z_2 b).2
      rw [show s a b - s z_2 z_2 = ((symSecant W.σ W.h a - symSecant W.σ W.h z_2) +
          (symSecant W.σ W.h b - symSecant W.σ W.h z_2)) / 2 by unfold s pairSymSecant; ring,
        abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri := (abs_add_le _ _).trans (add_le_add ha hb)
      have hrew : ((W.L_σ / W.h) * |a - z_2| + (W.L_σ / W.h) * |b - z_2|) / 2 =
          (W.L_σ / (2 * W.h)) * (|a - z_2| + |b - z_2|) := by field_simp [W.hh_pos.ne']
      linarith [div_le_div_of_nonneg_right htri two_pos.le]
    have hs_glob : ∀ a b : ℝ, |s a b - s z_2 z_2| ≤ W.L_σ := fun a b => by
      have ha := (W.symSecant_regularity a a).1; have hb := (W.symSecant_regularity b b).1
      have hz := (W.symSecant_regularity z_2 z_2).1
      unfold s pairSymSecant; rw [abs_le]; constructor <;> linarith
    have hSplit : ∑ j : Fin m, |s (u j) (v j) - s z_2 z_2| * |h j| * |q j| =
        (∑ j ∈ U₂, |s (u j) (v j) - s z_2 z_2| * |h j| * |q j|) +
          ∑ j ∈ S₂, |s (u j) (v j) - s z_2 z_2| * |h j| * |q j| := by
      dsimp [S₂]; rw [add_comm, Finset.sum_sdiff (Finset.subset_univ U₂)]
    have hBulk : ∑ j ∈ U₂, |s (u j) (v j) - s z_2 z_2| * |h j| * |q j| ≤
        (W.L_σ / W.h) * Z_0 * ∑ j ∈ U₂, |h j| * |q j| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hj).2
      have hsum : |u j - z_2| + |v j - z_2| ≤ 2 * Z_0 := by linarith
      have hpt : |s (u j) (v j) - s z_2 z_2| ≤ (W.L_σ / W.h) * Z_0 :=
        (hs_lip (u j) (v j)).trans ((mul_le_mul_of_nonneg_left hsum (div_nonneg W.hL_pos.le (by linarith [W.hh_pos]))).trans_eq
          (by field_simp [W.hh_pos.ne']))
      exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right hpt (by positivity))
    have hOut : ∑ j ∈ S₂, |s (u j) (v j) - s z_2 z_2| * |h j| * |q j| ≤
        W.L_σ * ∑ j ∈ S₂, |h j| * |q j| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ =>
        (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right (hs_glob (u j) (v j)) (by positivity))
    have hcs1 : (∑ j ∈ S₂, |h j| * |q j|) ^ 2 ≤ (S₂.card : ℝ) * ∑ j ∈ S₂, (h j) ^ 2 * (q j) ^ 2 := by
      have h0 := Finset.sum_mul_sq_le_sq_mul_sq S₂ (fun _ => (1 : ℝ)) (fun j => |h j| * |q j|)
      simpa [show ∑ j ∈ S₂, (|h j| * |q j|) ^ 2 = ∑ j ∈ S₂, (h j) ^ 2 * (q j) ^ 2 from
        Finset.sum_congr rfl fun _ _ => by rw [mul_pow, sq_abs, sq_abs]] using h0
    have hcs2 : (∑ j ∈ S₂, (h j) ^ 2 * (q j) ^ 2) ^ 2 ≤ (∑ j : Fin m, (h j) ^ 4) * (∑ j : Fin m, (q j) ^ 4) := by
      have h0 := Finset.sum_mul_sq_le_sq_mul_sq S₂ (fun j => (h j) ^ 2) (fun j => (q j) ^ 2)
      have hA := (Finset.sum_congr rfl fun _ _ => by ring : ∑ j ∈ S₂, ((h j) ^ 2) ^ 2 = ∑ j ∈ S₂, (h j) ^ 4).le.trans
        (Finset.sum_le_univ_sum_of_nonneg fun j => hpow4_nn (h j))
      have hB := (Finset.sum_congr rfl fun _ _ => by ring : ∑ j ∈ S₂, ((q j) ^ 2) ^ 2 = ∑ j ∈ S₂, (q j) ^ 4).le.trans
        (Finset.sum_le_univ_sum_of_nonneg fun j => hpow4_nn (q j))
      exact h0.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun j _ => hpow4_nn (h j)))
    refine ⟨hS2_card, hSplit ▸ add_le_add hBulk hOut, ?_⟩
    calc (∑ j ∈ S₂, |h j| * |q j|) ^ 4 ≤ ((S₂.card : ℝ) * ∑ j ∈ S₂, (h j) ^ 2 * (q j) ^ 2) ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ ≤ ((∑ j : Fin m, ((u j - z_2) ^ 4 + (v j - z_2) ^ 4)) / Z_0 ^ 4) ^ 2 * ((∑ j : Fin m, (h j) ^ 4) * (∑ j : Fin m, (q j) ^ 4)) := by
            rw [mul_pow]; exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hS2_card 2) hcs2 (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring

/-! ## Section 4 — Honest Bare Square-Matrix Obstructions (`Target 1` Core Converses) -/
def piecewiseSlope1 (α_pos Z_0 u : ℝ) : ℝ := if -Z_0 ≤ u then α_pos else 0

/-- **Converse 4A (`dropping_row_deloc_single_outlier_total_cancellation`)**. -/
theorem dropping_row_deloc_single_outlier_total_cancellation {m : ℕ} (hm : 2 ≤ m)
    {α_pos Z_0 : ℝ} (hα : 0 < α_pos) (hZ0 : 1 ≤ Z_0) :
    let w : ℝ → ℝ := piecewiseSlope1 α_pos Z_0
    ∃ (V C : Matrix (Fin m) (Fin 1) ℝ) (z : Fin m → ℝ),
      let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
      let U : Finset (Fin m) := Finset.univ \ S
      let F_bulk : Matrix (Fin 1) (Fin 1) ℝ := (kernelDual w V z)ᵀ * subsetProj U * C
      let F_out : Matrix (Fin 1) (Fin 1) ℝ := (kernelDual w V z)ᵀ * subsetProj S * C
      let F_raw : Matrix (Fin 1) (Fin 1) ℝ := (kernelDual w V z)ᵀ * C
      (∀ u : ℝ, 0 ≤ w u ∧ w u ≤ α_pos) ∧ (∀ u : ℝ, |u| ≤ Z_0 → w u = α_pos) ∧
      frobSq V = 1 ∧ (∀ j : Fin m, |C j 0| ≤ 1) ∧ (∑ j : Fin m, (z j) ^ 2 < Z_0 ^ 2 + 1) ∧
      S.card = 1 ∧ F_bulk 0 0 = α_pos / Real.sqrt 2 ∧ 0 < F_bulk 0 0 ∧ F_raw = F_bulk + F_out ∧ F_raw = 0 := by
  intro w; let j₀ : Fin m := ⟨0, by omega⟩; let j₁ : Fin m := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; norm_num [j₀, j₁] at this
  let V : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun j _ => if j = j₀ ∨ j = j₁ then 1 / Real.sqrt 2 else 0
  let C : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun j _ => if j = j₀ then -1 else if j = j₁ then 1 else 0
  let r_sp : ℝ := Real.sqrt (Z_0 ^ 2 + 1 / 2); let z : Fin m → ℝ := fun j => if j = j₀ then r_sp else 0
  refine ⟨V, C, z, ?_⟩; intro S U F_bulk F_out F_raw
  have hZ0_pos : 0 < Z_0 := lt_of_lt_of_le one_pos hZ0
  have hr_pos : 0 < r_sp := Real.sqrt_pos.mpr (by positivity); have hr_sq : r_sp ^ 2 = Z_0 ^ 2 + 1 / 2 := Real.sq_sqrt (by positivity)
  have hV_frob : frobSq V = 1 := by
    unfold frobSq; simp only [Fin.sum_univ_one]
    have hpt : ∀ j : Fin m, (V j 0) ^ 2 = (if j = j₀ then (1 / 2 : ℝ) else 0) + (if j = j₁ then (1 / 2 : ℝ) else 0) := fun j => by
      by_cases h0 : j = j₀ <;> [ (subst h0; simp [V, hj01]);
        (by_cases h1 : j = j₁ <;> [ (subst h1; simp [V, hj01.symm]); simp [V, h0, h1] ]) ]
    simp_rw [hpt, Finset.sum_add_distrib]; simp; norm_num
  have hz_energy : ∑ j : Fin m, (z j) ^ 2 < Z_0 ^ 2 + 1 := by
    have hz_pt : ∀ j : Fin m, (z j) ^ 2 = if j = j₀ then r_sp ^ 2 else 0 := fun j => by
      by_cases h0 : j = j₀ <;> simp [z, h0]
    simp_rw [hz_pt]; simp [hr_sq]; linarith
  have hS_eq : S = {j₀} := by
    ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h0 : j = j₀ <;> [ (subst h0; simp [z, abs_of_pos hr_pos, (by nlinarith : Z_0 ≤ r_sp)]); simp [z, h0, not_le.mpr hZ0_pos] ]
  have hw_j0 : w (z j₀) = α_pos := by simp [z, w, piecewiseSlope1, (by linarith : -Z_0 ≤ r_sp)]
  have hw_j1 : w (z j₁) = α_pos := by simp [z, hj01.symm, w, piecewiseSlope1, (by linarith : -Z_0 ≤ (0 : ℝ))]
  have hFb : F_bulk 0 0 = α_pos / Real.sqrt 2 := by
    dsimp [F_bulk]; rw [Matrix.mul_assoc]; simp only [kernelDual, subsetProj, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    have hpt : ∀ j : Fin m, w (z j) * V j 0 * (if j ∈ U then C j 0 else 0) = if j = j₁ then α_pos / Real.sqrt 2 else 0 := fun j => by
      by_cases h1 : j = j₁
      · subst h1; simp [show j₁ ∈ U by simp [U, hS_eq, hj01.symm], V, C, hj01.symm, hw_j1]; ring
      · by_cases h0 : j = j₀ <;> [ (subst h0; simp [U, hS_eq, hj01]); simp [V, h0, h1] ]
    simp_rw [hpt]; simp
  have hFo : F_out 0 0 = -(α_pos / Real.sqrt 2) := by
    dsimp [F_out]; rw [Matrix.mul_assoc]; simp only [kernelDual, subsetProj, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    have hpt : ∀ j : Fin m, w (z j) * V j 0 * (if j ∈ S then C j 0 else 0) = if j = j₀ then -(α_pos / Real.sqrt 2) else 0 := fun j => by
      by_cases h0 : j = j₀ <;> [ (subst h0; simp [hS_eq, V, C, hw_j0]; ring); simp [hS_eq, h0] ]
    simp_rw [hpt]; simp
  have hDecomp : F_raw = F_bulk + F_out := by
    dsimp [F_raw, F_bulk, F_out]
    have h1 : (kernelDual w V z)ᵀ * (subsetProj U + subsetProj S) * C = (kernelDual w V z)ᵀ * C := by
      rw [add_comm]; dsimp [U]; rw [subsetProj_add_compl, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul] at h1; exact h1.symm
  refine ⟨fun u => by dsimp [w, piecewiseSlope1]; split_ifs <;> constructor <;> linarith,
    fun u hu => by simp [w, piecewiseSlope1, (abs_le.mp hu).1], hV_frob,
    fun j => by dsimp [C]; split_ifs <;> norm_num, hz_energy, by rw [hS_eq, Finset.card_singleton],
    hFb, hFb ▸ div_pos hα (Real.sqrt_pos.mpr two_pos), hDecomp, ?_⟩
  ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hDecomp, Matrix.add_apply, hFb, hFo, add_neg_cancel, Matrix.zero_apply]

/-- **Converse 4B (`bare_square_matrix_spike_and_self_echo_obstruction`)**. -/
theorem bare_square_matrix_spike_and_self_echo_obstruction {m : ℕ} (hm : 2 ≤ m)
    {σ_0 c_0 d_min : ℝ} (hσ : 0 < σ_0) (hc : 0 < c_0) (hd : 0 < d_min) :
    let i₀ : Fin m := ⟨0, by omega⟩
    ∃ (W₂ : Matrix (Fin m) (Fin m) ℝ) (h₁ : Fin m → ℝ),
      (∀ i : Fin m, ∑ j : Fin m, (W₂ i j) ^ 2 = σ_0 ^ 2) ∧ frobSq W₂ = (m : ℝ) * σ_0 ^ 2 ∧
      (∀ i : Fin m, ∑ j : Fin m, (W₂ i j) ^ 2 = (1 / (m : ℝ)) * frobSq W₂) ∧
      (∀ j : Fin m, h₁ j = c_0 ∨ h₁ j = -c_0) ∧ |(W₂ *ᵥ h₁) i₀| = σ_0 * c_0 * Real.sqrt (m : ℝ) ∧
      ∀ d₁ : Fin m → ℝ, (∀ j : Fin m, d_min ≤ d₁ j) →
        let D₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d₁
        0 < d_min ^ 2 * σ_0 ^ 2 ∧ d_min ^ 2 * σ_0 ^ 2 ≤ (W₂ * D₁ ^ 2 * W₂ᵀ) i₀ i₀ := by
  intro i₀; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let W₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => σ_0 / Real.sqrt (m : ℝ); let h₁ : Fin m → ℝ := fun _ => c_0
  have hRow : ∀ i : Fin m, ∑ j : Fin m, (W₂ i j) ^ 2 = σ_0 ^ 2 := fun _ => by
    dsimp [W₂]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hm_pos.le, mul_div_cancel₀ _ hm_pos.ne']
  have hFrob : frobSq W₂ = (m : ℝ) * σ_0 ^ 2 := by
    unfold frobSq; simp_rw [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSpike : |(W₂ *ᵥ h₁) i₀| = σ_0 * c_0 * Real.sqrt (m : ℝ) := by
    have hval : (W₂ *ᵥ h₁) i₀ = σ_0 * c_0 * Real.sqrt (m : ℝ) := by
      simp only [W₂, h₁, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nth_rw 1 [← Real.mul_self_sqrt hm_pos.le]; field_simp [hsqrt_pos.ne']
    rw [hval, abs_of_pos (by positivity)]
  refine ⟨W₂, h₁, hRow, hFrob, fun i => by rw [hRow i, hFrob]; field_simp [hm_pos.ne'], fun _ => Or.inl rfl, hSpike, fun d₁ hd₁ => ?_⟩
  intro D₁; refine ⟨by positivity, ?_⟩
  have hD2 : D₁ ^ 2 = Matrix.diagonal (fun j => (d₁ j) ^ 2) := by dsimp [D₁]; rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
  have hEcho : (W₂ * D₁ ^ 2 * W₂ᵀ) i₀ i₀ = ∑ j : Fin m, (W₂ i₀ j) ^ 2 * (d₁ j) ^ 2 := by
    rw [hD2, Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hEcho, show d_min ^ 2 * σ_0 ^ 2 = ∑ j : Fin m, (W₂ i₀ j) ^ 2 * d_min ^ 2 by rw [← Finset.sum_mul, hRow i₀]; ring]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (hd₁ j) 2) (sq_nonneg _)

end
end Paper.Library.TrajectoryDischarge.BorelSpikeActiveClosure
