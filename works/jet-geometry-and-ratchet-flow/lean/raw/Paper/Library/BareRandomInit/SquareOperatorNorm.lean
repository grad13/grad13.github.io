module

public import Paper.Library.BareRandomInit.Core.EpsilonNetQuantization

/-!
# `Paper.Library.BareRandomInit.SquareOperatorNorm` — `0-P10` Square Rademacher Operator Norm & Bulk Control

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` `sSup`/limits/compactness, `0`
concrete activation tokens) formalization of:
1. Finite integer-grid `1/2`-contraction bound proving `‖W_ℓ(0)‖_op ≤ 10 σ_ℓ` on `m × m` i.i.d.
   Rademacher square matrices with probability `≥ 1 - 2 exp (-m)` (`radMatrix_opNorm_le_ten_prob`).
2. Deterministic `(M2)` active-bulk pre-activation & `symSecant ≥ w_min > 0` preservation across
   arbitrary correlated inputs under `‖W_ℓ(0)‖_op ≤ 10 σ_ℓ`.
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.SquareOperatorNorm

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (OrderKJetMotherWavelet symSecant)
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.BareRandomInit.RandomJetFrame
noncomputable section
set_option autoImplicit false
private lemma sqrt_nat_le_two_pow (m : ℕ) : Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ m := by
  have h1 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  exact (Real.sqrt_le_sqrt (h1.trans (by nlinarith : (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ m) ^ 2))).trans_eq
    (Real.sqrt_sq (by positivity))

/-- **`0-P10` Square Rademacher Matrix Operator-Norm Ceiling (`‖W_ℓ(0)‖_op ≤ 10 σ`)**:
On the finite Rademacher ensemble `Fin m → RadVec m`, the event that either `W_0` or `W_0ᵀ`
exceeds Euclidean operator norm `10 * σ` has probability at most `2 exp (-m)`, yielding certified
confidence `≥ 1 - δ` whenever `log (2 / δ) ≤ m` (`0 < δ < 1`). -/
theorem radMatrix_opNorm_le_ten_prob {m : ℕ} (hm : 0 < m) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Good : (Fin m → RadVec m) → Prop := fun ω =>
      (∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ ω *ᵥ u) ≤ 10 * σ * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ ω)ᵀ *ᵥ v) ≤ 10 * σ * vecNorm v)
    unifProb (fun ω => ¬ Good ω) ≤ 2 * Real.exp (-(m : ℝ)) ∧
      (Real.log (2 / δ) ≤ (m : ℝ) → 1 - δ ≤ unifProb Good) := by
  classical
  have _ := hδ1
  intro Good
  set M : ℝ := (9 / 2 : ℝ) * σ
  let BadPair : (Fin m → ℤ) × (Fin m → ℤ) → (Fin m → RadVec m) → Prop :=
    fun pq ω => M ≤ |(gridVec pq.1) ⬝ᵥ (radMatrix m m σ ω *ᵥ gridVec pq.2)|
  let GridPairs : Finset ((Fin m → ℤ) × (Fin m → ℤ)) := (gridSet m).product (gridSet m)
  have hbad_imp : ∀ ω : Fin m → RadVec m, ¬ Good ω → ∃ pq ∈ GridPairs, BadPair pq ω := by
    intro ω hng; by_contra hno; push Not at hno
    have hop := opNorm_of_grid_bound hm (radMatrix m m σ ω) (by positivity)
      (fun p hp q hq => le_of_not_gt (fun hgt => hno (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩) hgt.le))
    have hfrob : Real.sqrt (frobSq (radMatrix m m σ ω)) / (2 : ℝ) ^ m ≤ σ := by
      rw [radMatrix_frobSq hm σ ω, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hσ.le,
        mul_div_right_comm]
      exact mul_le_of_le_one_left hσ.le ((div_le_one (by positivity)).mpr (sqrt_nat_le_two_pow m))
    have h10 : 2 * M + Real.sqrt (frobSq (radMatrix m m σ ω)) / (2 : ℝ) ^ m ≤ 10 * σ := by
      dsimp [M]; linarith
    exact hng ⟨fun u => (hop.1 u).trans (mul_le_mul_of_nonneg_right h10 (vecNorm_nonneg u)),
      fun v => (hop.2 v).trans (mul_le_mul_of_nonneg_right h10 (vecNorm_nonneg v))⟩
  have hgv_le1 : ∀ r ∈ gridSet m, vecNormSq (gridVec r) ≤ 1 := fun r hr => by
    have h1 : (∑ i : Fin m, (r i : ℝ) ^ 2) ≤ 16 * (m : ℝ) :=
      by exact_mod_cast (Finset.mem_filter.mp hr).2.2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    unfold vecNormSq gridVec
    have hrew : ∑ i : Fin m, ((r i : ℝ) / (4 * Real.sqrt (m : ℝ))) ^ 2 =
        (∑ i : Fin m, (r i : ℝ) ^ 2) / (16 * (m : ℝ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    rw [hrew, div_le_one (by positivity)]; exact h1
  have hpair_prob : ∀ pq ∈ GridPairs,
      unifProb (BadPair pq) ≤ 2 * Real.exp (-((81 / 8 : ℝ) * (m : ℝ))) := fun pq hpq => by
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    have hprod_le : vecNormSq (gridVec pq.1) * vecNormSq (gridVec pq.2) ≤ 1 := by
      nlinarith [hgv_le1 _ hp, hgv_le1 _ hq, vecNormSq_nonneg (gridVec pq.1), vecNormSq_nonneg (gridVec pq.2)]
    refine (radMatrix_bilinear_tail_le hm hσ zero_lt_one (by dsimp [M]; positivity)
      (gridVec pq.1) (gridVec pq.2) hprod_le).trans_eq ?_
    congr 2; dsimp [M]; field_simp [hσ.ne']; ring
  have hunion : unifProb (fun ω => ¬ Good ω) ≤
      (GridPairs.card : ℝ) * (2 * Real.exp (-((81 / 8 : ℝ) * (m : ℝ)))) := by
    have hsub : Finset.univ.filter (fun ω => ¬ Good ω) ⊆
        GridPairs.biUnion (fun pq => Finset.univ.filter (BadPair pq)) := fun ω hω => by
      obtain ⟨pq, hpq, hb⟩ := hbad_imp ω (Finset.mem_filter.mp hω).2
      exact Finset.mem_biUnion.mpr ⟨pq, hpq, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hb⟩⟩
    rw [unifProb_eq_card_filter]
    have hcard_le : ((Finset.univ.filter (fun ω => ¬ Good ω)).card : ℝ) ≤
        ∑ pq ∈ GridPairs, ((Finset.univ.filter (BadPair pq)).card : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans_eq
        (Nat.cast_sum (R := ℝ) _ _)
    calc ((Finset.univ.filter (fun ω => ¬ Good ω)).card : ℝ) /
            (Fintype.card (Fin m → RadVec m) : ℝ)
        ≤ (∑ pq ∈ GridPairs, ((Finset.univ.filter (BadPair pq)).card : ℝ)) /
            (Fintype.card (Fin m → RadVec m) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)
      _ = ∑ pq ∈ GridPairs, unifProb (BadPair pq) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun pq _ => (unifProb_eq_card_filter (BadPair pq)).symm
      _ ≤ ∑ _pq ∈ GridPairs, (2 * Real.exp (-((81 / 8 : ℝ) * (m : ℝ)))) :=
          Finset.sum_le_sum hpair_prob
      _ = (GridPairs.card : ℝ) * (2 * Real.exp (-((81 / 8 : ℝ) * (m : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hgp_card : (GridPairs.card : ℝ) ≤ Real.exp (9 * (m : ℝ)) := by
    have hc1 : (GridPairs.card : ℝ) = ((gridSet m).card : ℝ) ^ 2 := by
      dsimp [GridPairs]; rw [Finset.card_product]; push_cast; ring
    have hc2 : ((gridSet m).card : ℝ) ^ 2 ≤ ((22 : ℝ) ^ 2) ^ m := by
      calc ((gridSet m).card : ℝ) ^ 2 ≤ ((22 : ℝ) ^ m) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (gridSet_card_le m) 2
        _ = ((22 : ℝ) ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    have h22 : (22 : ℝ) ^ 2 ≤ Real.exp 9 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h512 : ((22 : ℝ) ^ 2) ≤ (2 : ℝ) ^ 9 := by norm_num
      have he9 : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h2e 9
      rw [← Real.exp_nat_mul, mul_one] at he9
      exact h512.trans (by simpa using he9)
    rw [hc1]; refine hc2.trans ((pow_le_pow_left₀ (by norm_num) h22 m).trans_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hnot_ub : unifProb (fun ω => ¬ Good ω) ≤ 2 * Real.exp (-(m : ℝ)) := by
    refine hunion.trans ?_
    calc (GridPairs.card : ℝ) * (2 * Real.exp (-((81 / 8 : ℝ) * (m : ℝ))))
        ≤ Real.exp (9 * (m : ℝ)) * (2 * Real.exp (-((81 / 8 : ℝ) * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_right hgp_card (by positivity)
      _ = 2 * Real.exp (9 * (m : ℝ) + -((81 / 8 : ℝ) * (m : ℝ))) := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])) zero_le_two
  refine ⟨hnot_ub, fun hm_δ => ?_⟩
  have hexp_le : Real.exp (-(m : ℝ)) ≤ δ / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg hm_δ)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0), inv_div])
  have hnot_δ : unifProb (fun ω => ¬ Good ω) ≤ δ := hnot_ub.trans (by linarith)
  rw [unifProb_compl] at hnot_δ; linarith

/-! ## Section 2 — Deterministic `(M2)` Active-Bulk Unsaturation Under Operator-Norm Control -/

/-- **Deterministic `(M2)` Active-Bulk Unsaturation Under Static Operator-Norm Control**:
From `(W : OrderKJetMotherWavelet)` and `hz_star : z_star ∈ W.S_active` alone (`0` extra hypotheses
on `W.σ`), whenever a matrix `A : Matrix (Fin m) (Fin m) ℝ` satisfies `‖A u‖₂ ≤ 10 σ ‖u‖₂`, then
for **every** (even arbitrarily correlated `t ≥ 1`) vector `h_prev : Fin m → ℝ` with
`vecNormSq h_prev ≤ m * B_h²` and `(10 * σ * B_h / r_act)² ≤ ρ_out`, at least `(1 - ρ_out) m` bulk
coordinates of `z := A *ᵥ h_prev + const z_2` lie inside the active wavelet ball `|z_i - z_2| ≤ r_act`
and enjoy `symSecant W.σ W.h (z_i) ≥ w_min > 0`. -/
theorem OrderKJetMotherWavelet.opNorm_preserves_active_bulk_unsaturation
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ) (h_prev : Fin m → ℝ)
    {σ B_h ρ_out : ℝ}
    (hop : ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ 10 * σ * vecNorm u)
    (hh : vecNormSq h_prev ≤ (m : ℝ) * B_h ^ 2) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let z : Fin m → ℝ := fun i => (A *ᵥ h_prev) i + z_2
      let U : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => |z i - z_2| ≤ r_act)
      0 < w_min ∧ 0 < r_act ∧
      ((10 * σ * B_h / r_act) ^ 2 ≤ ρ_out →
        (1 - ρ_out) * (m : ℝ) ≤ (U.card : ℝ) ∧
        (∀ i ∈ U, w_min ≤ symSecant W.σ W.h (z i)) ∧
        w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i)) := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r, hr_le, _, _, hball⟩ := W.derived_active_ball_secant_floor hz_star
  refine ⟨r, hr_le, ?_⟩
  intro z_2 z U
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨hw_pos, hr_pos, fun hε => ?_⟩
  let S : Finset (Fin m) := Finset.univ \ U
  have hdev_sq : vecNormSq (A *ᵥ h_prev) ≤ (10 * σ * B_h) ^ 2 * (m : ℝ) := by
    have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) (hop h_prev) 2
    rw [sq_vecNorm, mul_pow, sq_vecNorm] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring))
  have hS_mul : (S.card : ℝ) * r_act ^ 2 ≤ vecNormSq (A *ᵥ h_prev) := by
    calc (S.card : ℝ) * r_act ^ 2 = ∑ _i ∈ S, r_act ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ((A *ᵥ h_prev) i) ^ 2 := Finset.sum_le_sum fun i hi => by
          have hnot : ¬ (|z i - z_2| ≤ r_act) := (Finset.mem_sdiff.mp hi).2 ∘
            fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          have hgt : r_act < |(A *ᵥ h_prev) i| := by dsimp [z] at hnot; rw [add_sub_cancel_right] at hnot; linarith
          exact (pow_le_pow_left₀ hr_pos.le hgt.le 2).trans_eq (sq_abs _)
      _ ≤ vecNormSq (A *ᵥ h_prev) := Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have hS_le : (S.card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have hr2_pos : 0 < r_act ^ 2 := sq_pos_of_pos hr_pos
    have hdiv : (S.card : ℝ) ≤ ((10 * σ * B_h) ^ 2 * (m : ℝ)) / r_act ^ 2 :=
      (le_div_iff₀ hr2_pos).mpr (hS_mul.trans hdev_sq)
    refine hdiv.trans ?_
    rw [show ((10 * σ * B_h) ^ 2 * (m : ℝ)) / r_act ^ 2 = (10 * σ * B_h / r_act) ^ 2 * (m : ℝ) by
      rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_right hε hm_pos.le
  have hUS : (U.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by simpa [S, Finset.compl_eq_univ_sdiff, Fintype.card_fin] using Finset.card_add_card_compl U :
      U.card + S.card = m)
  have hU_lb : (1 - ρ_out) * (m : ℝ) ≤ (U.card : ℝ) := by linarith
  have hU_sec : ∀ i ∈ U, w_min ≤ symSecant W.σ W.h (z i) := fun i hi =>
    hball (z i) (Finset.mem_filter.mp hi).2
  have havg : w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) := by
    have hsumU : (U.card : ℝ) * w_min ≤ ∑ i : Fin m, symSecant W.σ W.h (z i) :=
      ((show (U.card : ℝ) * w_min = ∑ _i ∈ U, w_min by simp [Finset.sum_const, nsmul_eq_mul]).le.trans
        (Finset.sum_le_sum hU_sec)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i => (W.symSecant_regularity (z i) 0).1.1)
    have hm1 := mul_le_mul_of_nonneg_right hU_lb hw_pos.le
    calc w_min * (1 - ρ_out) = (1 / (m : ℝ)) * (((1 - ρ_out) * (m : ℝ)) * w_min) := by
            field_simp [hm_pos.ne']
      _ ≤ (1 / (m : ℝ)) * ((U.card : ℝ) * w_min) := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) :=
            mul_le_mul_of_nonneg_left hsumU (by positivity)
  exact ⟨hU_lb, hU_sec, havg⟩

end
end Paper.Library.BareRandomInit.SquareOperatorNorm
