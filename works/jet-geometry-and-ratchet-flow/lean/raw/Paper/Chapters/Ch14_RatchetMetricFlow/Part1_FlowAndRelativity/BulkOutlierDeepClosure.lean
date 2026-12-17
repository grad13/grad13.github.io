module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.JetWaveletClosure.OrderKMotherWavelet
public import Paper.Library.DeepClosure.BulkUnsaturationAMGM
public import Paper.Library.DeepClosure.SecantBregmanRidge
public import Paper.Library.DeepClosure.RMSNormBulkTransfer
public import Paper.Library.DeepClosure.FiniteGaussianConditioning
public import Paper.Library.DeepClosure.DepthOneClosureToolkit
public import Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.GrassmannianMatrixAMGM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Chapter 14 Part 1 — Bulk-Outlier Matrix AM–GM, Ridge Mahalanobis, RMSNorm IPR & Two-Sided Projection

Assembles the Sec 14.5 deep-closure monograph theorems from `Paper.Library.DeepClosure`:
- `bulk_outlier_matrix_amgm_floor`
- `ridge_mahalanobis_split_ceiling`
- `markov_ipr_bulk_unsaturation_floor`
- `two_sided_proj_orthogonal_decomp`
- `softmax_fisher_quadForm_le`
-/

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.BulkOutlierDeepClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.DeepClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Arbitrary-`(L, r)` bulk-projected Matrix AM–GM floor: replaces uniform `dMin`
by bulk threshold `d0` on `U l` (`S l = Finset.univ \ U l`), subtracting only `F_S l`. -/
theorem bulk_outlier_matrix_amgm_floor {L r m : ℕ} (hr : 0 < r)
    (U : Fin L → Finset (Fin m))
    (d : Fin L → Fin m → ℝ) {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hd_bulk : ∀ l : Fin L, ∀ j ∈ U l, d0 ≤ d l j)
    (C : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ)
    (V : Fin L → Matrix (Fin m) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    let projS : Fin L → Matrix (Fin m) (Fin m) ℝ :=
      fun l => Matrix.diagonal (fun j => if j ∈ U l then 0 else 1)
    let F : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * C l.succ
    let F_S : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * projS l * C l.succ
    let Dd : Fin L → Matrix (Fin m) (Fin m) ℝ := fun l => Matrix.diagonal (d l)
    let G : Fin (L + 1) → Matrix (Fin r) (Fin r) ℝ := fun k => (C k)ᵀ * C k
    let K : Fin (L + 1) → ℝ := Fin.lastCases ((Mᵀ * M) * G (Fin.last L)).trace
      (fun l => ((Mᵀ * ((V l)ᵀ * Dd l ^ 2 * V l) * M) * G l.castSucc).trace)
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      d0 ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      ((G 0).det * ∏ l : Fin L, (F l - F_S l).det ^ 2) ^
        ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  intro projS F F_S Dd G K
  let projU : Fin L → Matrix (Fin m) (Fin m) ℝ :=
    fun l => Matrix.diagonal (fun j => if j ∈ U l then 1 else 0)
  let Cb : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ :=
    Fin.cases (C 0) (fun l => projU l * C l.succ)
  let Vb : Fin L → Matrix (Fin m) (Fin r) ℝ := fun l => projU l * V l
  let RC : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ :=
    Fin.cases 0 (fun l => projS l * C l.succ)
  have hprojU_idem : ∀ l : Fin L, (projU l)ᵀ * projU l = projU l := fun l => by
    dsimp [projU]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> ring
  have hprojS_idem : ∀ l : Fin L, (projS l)ᵀ * projS l = projS l := fun l => by
    dsimp [projS]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> ring
  have hproj_add : ∀ l : Fin L, projU l + projS l = 1 := fun l => by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hj : i ∈ U l <;> simp [projU, projS, hj]
    · simp [projU, projS, hij]
  have hG_decomp : ∀ k : Fin (L + 1), G k = (Cb k)ᵀ * Cb k + (RC k)ᵀ * RC k := by
    refine Fin.cases ?_ ?_
    · simp [G, Cb, RC]
    · intro l
      simp only [G, Cb, RC, Fin.cases_succ, Matrix.transpose_mul, Matrix.mul_assoc]
      calc (C l.succ)ᵀ * C l.succ
          = (C l.succ)ᵀ * ((projU l + projS l) * C l.succ) := by rw [hproj_add l, Matrix.one_mul]
        _ = (C l.succ)ᵀ * (projU l * C l.succ) + (C l.succ)ᵀ * (projS l * C l.succ) := by
            rw [Matrix.add_mul, Matrix.mul_add]
        _ = (C l.succ)ᵀ * ((projU l)ᵀ * (projU l * C l.succ)) +
              (C l.succ)ᵀ * ((projS l)ᵀ * (projS l * C l.succ)) := by
            rw [← Matrix.mul_assoc (projU l)ᵀ, hprojU_idem l,
                ← Matrix.mul_assoc (projS l)ᵀ, hprojS_idem l]
  have hF_eq : ∀ l : Fin L, (Vb l)ᵀ * Cb l.succ = F l - F_S l := fun l => by
    dsimp [Vb, Cb, F, F_S]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (projU l)ᵀ, hprojU_idem l]
    have hU : projU l = 1 - projS l := eq_sub_iff_add_eq.mpr (hproj_add l)
    rw [hU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    simp [Matrix.mul_assoc]
  have hbase := Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.GrassmannianMatrixAMGM.arbitrary_depth_rank_gram_amgm_floor
    hr Cb Vb M hd0
  dsimp only at hbase
  have hG0_eq : ((Cb 0)ᵀ * Cb 0) = G 0 := by simp [Cb, G]
  have hprod_eq : (∏ l : Fin L, ((Vb l)ᵀ * Cb l.succ).det ^ 2) =
      ∏ l : Fin L, (F l - F_S l).det ^ 2 :=
    Finset.prod_congr rfl fun l _ => by rw [hF_eq l]
  rw [hG0_eq, hprod_eq] at hbase
  refine hbase.trans (Finset.sum_le_sum fun k _ => ?_)
  refine Fin.lastCases ?_ ?_ k
  · simp only [K, Fin.lastCases_last]
    rw [hG_decomp (Fin.last L), Matrix.mul_add, Matrix.trace_add]
    linarith [trace_gram_mul_gram_nonneg M (RC (Fin.last L))]
  · intro l
    simp only [K, Fin.lastCases_castSucc]
    let w : Fin m → ℝ := fun j => d l j ^ 2 - if j ∈ U l then d0 ^ 2 else 0
    have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun j => by
      dsimp [w]
      split_ifs with hj
      · have hdl : d0 ≤ d l j := hd_bulk l j hj
        nlinarith
      · rw [sub_zero]; exact sq_nonneg (d l j)
    let RV : Matrix (Fin m) (Fin r) ℝ := Matrix.diagonal (fun j => Real.sqrt (w j)) * V l
    have hV_decomp : (V l)ᵀ * Dd l ^ 2 * V l =
        d0 ^ 2 • ((Vb l)ᵀ * Vb l) + RVᵀ * RV := by
      have hRV : RVᵀ * RV = (V l)ᵀ * Matrix.diagonal w * V l := by
        dsimp [RV]
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        have hdiag : Matrix.diagonal (fun j => Real.sqrt (w j)) *
            Matrix.diagonal (fun j => Real.sqrt (w j)) = Matrix.diagonal w := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext j; exact Real.mul_self_sqrt (hw_nn j)
        calc (V l)ᵀ * Matrix.diagonal (fun j => Real.sqrt (w j)) *
              (Matrix.diagonal (fun j => Real.sqrt (w j)) * V l)
            = (V l)ᵀ * (Matrix.diagonal (fun j => Real.sqrt (w j)) *
                Matrix.diagonal (fun j => Real.sqrt (w j))) * V l := by simp only [Matrix.mul_assoc]
          _ = (V l)ᵀ * Matrix.diagonal w * V l := by rw [hdiag]
      have hVb : d0 ^ 2 • ((Vb l)ᵀ * Vb l) =
          (V l)ᵀ * Matrix.diagonal (fun j => if j ∈ U l then d0 ^ 2 else 0) * V l := by
        dsimp [Vb]
        rw [Matrix.transpose_mul]
        calc d0 ^ 2 • ((V l)ᵀ * (projU l)ᵀ * (projU l * V l))
            = d0 ^ 2 • ((V l)ᵀ * ((projU l)ᵀ * projU l) * V l) := by simp only [Matrix.mul_assoc]
          _ = d0 ^ 2 • ((V l)ᵀ * projU l * V l) := by rw [hprojU_idem l]
          _ = (V l)ᵀ * (d0 ^ 2 • projU l) * V l := by simp [Matrix.mul_smul, Matrix.smul_mul]
          _ = (V l)ᵀ * Matrix.diagonal (fun j => if j ∈ U l then d0 ^ 2 else 0) * V l := by
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; by_cases hj : i ∈ U l <;> simp [projU, hj]
              · simp [projU, hij]
      have hDd2 : Dd l ^ 2 = Matrix.diagonal (fun j => d l j ^ 2) := by
        dsimp [Dd]; rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
      have hw_sum : Matrix.diagonal (fun j => d l j ^ 2) =
          Matrix.diagonal (fun j => if j ∈ U l then d0 ^ 2 else 0) + Matrix.diagonal w := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [w]
        · simp [hij]
      rw [hRV, hVb, hDd2, hw_sum, Matrix.mul_add, Matrix.add_mul]
    have hA_eq : Mᵀ * ((V l)ᵀ * Dd l ^ 2 * V l) * M =
        (d0 • (Vb l * M))ᵀ * (d0 • (Vb l * M)) + (RV * M)ᵀ * (RV * M) := by
      rw [hV_decomp, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, sq, Matrix.mul_assoc]
      · simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hK_bulk_eq : d0 ^ 2 * ((Mᵀ * ((Vb l)ᵀ * Vb l) * M) * ((Cb l.castSucc)ᵀ * Cb l.castSucc)).trace =
        (((d0 • (Vb l * M))ᵀ * (d0 • (Vb l * M))) * ((Cb l.castSucc)ᵀ * Cb l.castSucc)).trace := by
      have h1 : (d0 • (Vb l * M))ᵀ * (d0 • (Vb l * M)) = d0 ^ 2 • (Mᵀ * ((Vb l)ᵀ * Vb l) * M) := by
        simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, sq, Matrix.mul_assoc]
      rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hK_bulk_eq, hA_eq, hG_decomp l.castSucc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hnn1 := trace_gram_mul_gram_nonneg (d0 • (Vb l * M)) (RC l.castSucc)
    have hnn2 := trace_gram_mul_gram_nonneg (RV * M) (Cb l.castSucc)
    have hnn3 := trace_gram_mul_gram_nonneg (RV * M) (RC l.castSucc)
    linarith


/-- Theorem 4(2b) (`BUG-V4-2`, `0 < lam`): split Mahalanobis ceilings `‖h‖₂² + ‖d‖₂² / lam` and `2×`. -/
theorem ridge_mahalanobis_split_ceiling {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (d vz : Fin m_out → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hvz : ∀ i, ∑ j, A i j * (∑ k, A k j * vz k) + lam * vz i = (∑ j, A i j * h j) + d i) :
    (∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2)) ∧
    (∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ 2 * (∑ j, h j ^ 2) + (2 / lam) * (∑ i, d i ^ 2)) := by
  have hm := ridge_master_bound A h d vz lam hvz
  have hsq2 : 2 * (∑ i, d i * vz i) - lam * (∑ i, vz i ^ 2) ≤ (1 / lam) * (∑ i, d i ^ 2) := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      show 2 * (d i * vz i) - lam * vz i ^ 2 ≤ (1 / lam) * d i ^ 2 by
        have hid : (1 / lam) * d i ^ 2 - (2 * (d i * vz i) - lam * vz i ^ 2) =
            lam * (vz i - d i / lam) ^ 2 := by field_simp [hlam.ne']; ring
        linarith [mul_nonneg hlam.le (sq_nonneg (vz i - d i / lam))]
  have hsharp : ∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2) := by linarith
  exact ⟨hsharp, by
    rw [show (2 / lam) = 2 * (1 / lam) by ring, mul_assoc]
    linarith [(by positivity : 0 ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2))]⟩

/-- Theorem B1: `(M2)` Markov–IPR Bulk-Unsaturation Energy Transfer (`0-P10`). -/
theorem markov_ipr_bulk_unsaturation_floor (Act : OrderKJetMotherWavelet) {m : ℕ} (hm : 0 < m)
    {z_star γ K4 : ℝ} (hz_star : z_star ∈ Act.S_active) (hγ : 0 < γ) (hK4 : 1 ≤ K4)
    (hr : γ * Real.sqrt K4 < Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r ≤ Act.k_star - 2,
        let z_2 : ℝ := z_star + ((r : ℝ) + 1) * Act.h
        ∀ (zhat v : Fin m → ℝ),
          (∑ j, (zhat j - z_2) ^ 2 ≤ γ ^ 2 * (m : ℝ)) →
          (0 < ∑ j, v j ^ 2) →
          (∑ j, v j ^ 4 ≤ (K4 / (m : ℝ)) * (∑ j, v j ^ 2) ^ 2) →
          let d : Fin m → ℝ := fun j => symSecant Act.σ Act.h (zhat j)
          w_min ^ 2 * (1 - γ * Real.sqrt K4 / r_act) * (∑ j, v j ^ 2) ≤ ∑ j, (d j * v j) ^ 2 ∧
          w_min * (1 - γ * Real.sqrt K4 / r_act) * (∑ j, v j ^ 2) ≤ ∑ j, d j * v j ^ 2 := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r, hr_le, _, _, hball⟩ := Act.derived_active_ball_secant_floor hz_star
  refine ⟨hw_pos, hr_pos, r, hr_le, ?_⟩
  intro z_2 zhat v hz_norm hv_nz hv_ipr d
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK4_pos : 0 < K4 := by linarith
  have hsqrtK_pos : 0 < Real.sqrt K4 := Real.sqrt_pos.mpr hK4_pos
  have hr_act : γ * Real.sqrt K4 < r_act := hr
  set U : Finset (Fin m) := Finset.univ.filter fun j : Fin m => |zhat j - z_2| ≤ r_act
  set S : Finset (Fin m) := Finset.univ \ U
  have hS_card : (S.card : ℝ) ≤ γ ^ 2 * (m : ℝ) / r_act ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
    have hpt : ∀ j ∈ S, r_act ^ 2 ≤ (zhat j - z_2) ^ 2 := fun j hj => by
      have hgt : r_act < |zhat j - z_2| := by
        have hnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      exact sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact hgt.le)
    calc (S.card : ℝ) * r_act ^ 2
        = ∑ _j ∈ S, r_act ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (zhat j - z_2) ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ j : Fin m, (zhat j - z_2) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      _ ≤ γ ^ 2 * (m : ℝ) := hz_norm
  set Sv : ℝ := ∑ j : Fin m, v j ^ 2
  have hSv_nn : 0 ≤ Sv := hv_nz.le
  have hS_v2 : ∑ j ∈ S, v j ^ 2 ≤ (γ * Real.sqrt K4 / r_act) * Sv := by
    have hcs : (∑ j ∈ S, v j ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, v j ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => v j ^ 2)
      simpa [← pow_mul] using h
    have hv4_le : ∑ j ∈ S, v j ^ 4 ≤ (K4 / (m : ℝ)) * Sv ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j => by positivity).trans hv_ipr
    have hsq_le : (∑ j ∈ S, v j ^ 2) ^ 2 ≤ ((γ * Real.sqrt K4 / r_act) * Sv) ^ 2 := by
      calc (∑ j ∈ S, v j ^ 2) ^ 2
          ≤ (S.card : ℝ) * ∑ j ∈ S, v j ^ 4 := hcs
        _ ≤ (γ ^ 2 * (m : ℝ) / r_act ^ 2) * ((K4 / (m : ℝ)) * Sv ^ 2) :=
            mul_le_mul hS_card hv4_le (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = ((γ * Real.sqrt K4 / r_act) * Sv) ^ 2 := by
            have hK : Real.sqrt K4 ^ 2 = K4 := Real.sq_sqrt hK4_pos.le
            field_simp [hm_pos.ne']
            rw [hK]
    have hrhs_nn : 0 ≤ (γ * Real.sqrt K4 / r_act) * Sv :=
      mul_nonneg (div_nonneg (mul_pos hγ hsqrtK_pos).le hr_pos.le) hSv_nn
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _), abs_of_nonneg hrhs_nn] at habs
  have hU_v2 : (1 - γ * Real.sqrt K4 / r_act) * Sv ≤ ∑ j ∈ U, v j ^ 2 := by
    have hsplit : ∑ j ∈ S, v j ^ 2 + ∑ j ∈ U, v j ^ 2 = Sv :=
      Finset.sum_sdiff (Finset.subset_univ U)
    linarith
  have hd_nn : ∀ j : Fin m, 0 ≤ d j := fun j => (Act.symSecant_regularity (zhat j) (zhat j)).1.1
  have hd_bulk : ∀ j ∈ U, w_min ≤ d j := fun j hj =>
    hball (zhat j) (Finset.mem_filter.mp hj).2
  have hfrac_nn : 0 ≤ 1 - γ * Real.sqrt K4 / r_act := by
    have : γ * Real.sqrt K4 / r_act < 1 := (div_lt_one hr_pos).mpr hr_act
    linarith
  have _ := hfrac_nn
  refine ⟨?_, ?_⟩
  · calc w_min ^ 2 * (1 - γ * Real.sqrt K4 / r_act) * Sv
        = w_min ^ 2 * ((1 - γ * Real.sqrt K4 / r_act) * Sv) := by ring
      _ ≤ w_min ^ 2 * ∑ j ∈ U, v j ^ 2 :=
          mul_le_mul_of_nonneg_left hU_v2 (sq_nonneg _)
      _ = ∑ j ∈ U, w_min ^ 2 * v j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ U, (d j * v j) ^ 2 := Finset.sum_le_sum fun j hj => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hw_pos.le (hd_bulk j hj) 2) (sq_nonneg _)
      _ ≤ ∑ j : Fin m, (d j * v j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  · calc w_min * (1 - γ * Real.sqrt K4 / r_act) * Sv
        = w_min * ((1 - γ * Real.sqrt K4 / r_act) * Sv) := by ring
      _ ≤ w_min * ∑ j ∈ U, v j ^ 2 :=
          mul_le_mul_of_nonneg_left hU_v2 hw_pos.le
      _ = ∑ j ∈ U, w_min * v j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ U, d j * v j ^ 2 := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hd_bulk j hj) (sq_nonneg _)
      _ ≤ ∑ j : Fin m, d j * v j ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hd_nn j) (sq_nonneg _)


/-- **Theorem 1.1 & Lemma 1.2 (Exact Two-Sided Finite-`m` Orthogonal Projection Decomposition)**:
For arbitrary finite `m, k₁, k₂ : ℕ` (including `k₁ = 0` or `k₂ = 0`), column-orthonormal frames
`Q_V` (`Q_Vᵀ Q_V = I_{k₁}`) and `Q_U` (`Q_Uᵀ Q_U = I_{k₂}`), and any `W : Matrix (Fin m) (Fin m) ℝ`:
1. `W_cond(W Q_V, Wᵀ Q_U) = W Π_V + Π_U W Π_V^⊥`,
2. `W = W_cond + Π_U^⊥ W Π_V^⊥` (exact decomposition into conditioned + doubly-orthogonal blocks),
3. `W_cond Q_V = W Q_V`, `W_condᵀ Q_U = Wᵀ Q_U`, `(Π_U^⊥ W Π_V^⊥) Q_V = 0`, and
   `(Π_U^⊥ W Π_V^⊥)ᵀ Q_U = 0`,
4. Frobenius orthogonality `Tr(W_condᵀ (Π_U^⊥ M Π_V^⊥)) = 0` for every `M : Matrix (Fin m) (Fin m) ℝ`,
5. Three-term query split: for every `h : Fin m → ℝ`,
   `W h = W_cond (Π_V h) + (Q_U (Wᵀ Q_U)ᵀ) (Π_V^⊥ h) + (Π_U^⊥ W) (Π_V^⊥ h)`. -/
theorem two_sided_proj_orthogonal_decomp {m k1 k2 : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (QV : Matrix (Fin m) (Fin k1) ℝ) (QU : Matrix (Fin m) (Fin k2) ℝ)
    (hQV : QVᵀ * QV = 1) (hQU : QUᵀ * QU = 1) :
    let PV := colOrthProj QV
    let PVp := colOrthProjPerp QV
    let PU := colOrthProj QU
    let PUp := colOrthProjPerp QU
    let Wcond := twoSidedCondMat QV QU (W * QV) (Wᵀ * QU)
    Wcond = W * PV + PU * W * PVp ∧
    W = Wcond + PUp * W * PVp ∧
    (Wcond * QV = W * QV ∧ Wcondᵀ * QU = Wᵀ * QU ∧
      (PUp * W * PVp) * QV = 0 ∧ (PUp * W * PVp)ᵀ * QU = 0) ∧
    (∀ M : Matrix (Fin m) (Fin m) ℝ, (Wcondᵀ * (PUp * M * PVp)).trace = 0) ∧
    (∀ h : Fin m → ℝ,
      W.mulVec h =
        Wcond.mulVec (PV.mulVec h) +
          (QU * (Wᵀ * QU)ᵀ).mulVec (PVp.mulVec h) +
          (PUp * W).mulVec (PVp.mulVec h)) := by
  dsimp only
  set PV := colOrthProj QV
  set PVp := colOrthProjPerp QV
  set PU := colOrthProj QU
  set PUp := colOrthProjPerp QU
  set Wcond := twoSidedCondMat QV QU (W * QV) (Wᵀ * QU)
  have hWcond_eq : Wcond = W * PV + PU * W * PVp := by
    dsimp [Wcond, twoSidedCondMat, PV, PVp, PU, colOrthProjPerp, colOrthProj]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_one]
    have h1 : W * QV * QVᵀ = W * (QV * QVᵀ) := by simp [Matrix.mul_assoc]
    have h2 : QU * (QUᵀ * W) = (QU * QUᵀ) * W := by simp [Matrix.mul_assoc]
    have h3 : QU * (QUᵀ * (W * QV)) * QVᵀ = (QU * QUᵀ) * W * (QV * QVᵀ) := by
      simp [Matrix.mul_assoc]
    rw [h1, h2, h3]
    abel
  have hdecomp : W = Wcond + PUp * W * PVp := by
    rw [hWcond_eq]
    dsimp [PVp, PUp, colOrthProjPerp]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  have hobs :
      Wcond * QV = W * QV ∧ Wcondᵀ * QU = Wᵀ * QU ∧
        (PUp * W * PVp) * QV = 0 ∧ (PUp * W * PVp)ᵀ * QU = 0 := by
    have hremV : (PUp * W * PVp) * QV = 0 := by
      rw [Matrix.mul_assoc (PUp * W), colOrthProjPerp_mul_basis hQV, Matrix.mul_zero]
    have hremU : (PUp * W * PVp)ᵀ * QU = 0 := by
      have ht : (PUp * W * PVp)ᵀ = PVp * Wᵀ * PUp := by
        simp [PVp, PUp, Matrix.transpose_mul, colOrthProjPerp_transpose, Matrix.mul_assoc]
      rw [ht, Matrix.mul_assoc (PVp * Wᵀ), colOrthProjPerp_mul_basis hQU, Matrix.mul_zero]
    have hWsub : W - PUp * W * PVp = Wcond := sub_eq_of_eq_add hdecomp
    have hcV : Wcond * QV = W * QV := by
      calc Wcond * QV = (W - PUp * W * PVp) * QV := by rw [hWsub]
        _ = W * QV - (PUp * W * PVp) * QV := Matrix.sub_mul _ _ _
        _ = W * QV := by rw [hremV, sub_zero]
    have hcU : Wcondᵀ * QU = Wᵀ * QU := by
      calc Wcondᵀ * QU = (W - PUp * W * PVp)ᵀ * QU := by rw [hWsub]
        _ = Wᵀ * QU - (PUp * W * PVp)ᵀ * QU := by rw [Matrix.transpose_sub, Matrix.sub_mul]
        _ = Wᵀ * QU := by rw [hremU, sub_zero]
    exact ⟨hcV, hcU, hremV, hremU⟩
  have horth : ∀ M : Matrix (Fin m) (Fin m) ℝ, (Wcondᵀ * (PUp * M * PVp)).trace = 0 := by
    intro M
    have hWt : Wcondᵀ = PV * Wᵀ + PVp * Wᵀ * PU := by
      rw [hWcond_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, colOrthProj_transpose, colOrthProj_transpose,
        colOrthProjPerp_transpose]
      dsimp [PV, PVp, PU]; simp [Matrix.mul_assoc]
    rw [hWt, Matrix.add_mul, Matrix.trace_add]
    have h2 : (PVp * Wᵀ * PU * (PUp * M * PVp)) = 0 := by
      calc PVp * Wᵀ * PU * (PUp * M * PVp)
          = PVp * Wᵀ * (PU * PUp) * M * PVp := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [colOrthProj_mul_perp hQU]; simp
    have h1 : (PV * Wᵀ * (PUp * M * PVp)).trace = 0 := by
      have hcomm : (PV * Wᵀ * (PUp * M * PVp)).trace =
          (PVp * (PV * Wᵀ * (PUp * M))).trace := by
        rw [show PV * Wᵀ * (PUp * M * PVp) = (PV * Wᵀ * (PUp * M)) * PVp by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
      rw [hcomm, show PVp * (PV * Wᵀ * (PUp * M)) = (PVp * PV) * (Wᵀ * (PUp * M)) by
        simp [Matrix.mul_assoc], colOrthProjPerp_mul_proj hQV, Matrix.zero_mul, Matrix.trace_zero]
    rw [h1, h2, Matrix.trace_zero, add_zero]
  have hsplit : ∀ h : Fin m → ℝ,
      W.mulVec h =
        Wcond.mulVec (PV.mulVec h) +
          (QU * (Wᵀ * QU)ᵀ).mulVec (PVp.mulVec h) +
          (PUp * W).mulVec (PVp.mulVec h) := by
    intro h
    have hmat :
        W = Wcond * PV + (QU * (Wᵀ * QU)ᵀ) * PVp + (PUp * W) * PVp := by
      have h1 : Wcond * PV = W * PV := by
        rw [hWcond_eq, Matrix.add_mul, Matrix.mul_assoc W PV PV,
          show PV * PV = PV from colOrthProj_idem hQV,
          Matrix.mul_assoc (PU * W) PVp PV,
          show PVp * PV = 0 from colOrthProjPerp_mul_proj hQV, Matrix.mul_zero, add_zero]
      have h2 : (QU * (Wᵀ * QU)ᵀ) * PVp = PU * W * PVp := by
        simp [PU, colOrthProj, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, h2, ← hWcond_eq, ← hdecomp]
    calc W.mulVec h
        = (Wcond * PV + (QU * (Wᵀ * QU)ᵀ) * PVp + (PUp * W) * PVp).mulVec h := by rw [← hmat]
      _ = (Wcond * PV).mulVec h + ((QU * (Wᵀ * QU)ᵀ) * PVp).mulVec h +
            ((PUp * W) * PVp).mulVec h := by
          simp [Matrix.add_mulVec, add_assoc]
      _ = Wcond.mulVec (PV.mulVec h) +
            (QU * (Wᵀ * QU)ᵀ).mulVec (PVp.mulVec h) +
            (PUp * W).mulVec (PVp.mulVec h) := by
          simp [Matrix.mulVec_mulVec]
  exact ⟨hWcond_eq, hdecomp, hobs, horth, hsplit⟩


/-- **Lemma 1.6(1) (`softmax_fisher_quadForm_le`, `BUG-V3-LEAN-1` `sup'`-pinned)**:
For any probability vector `p ∈ Δ_C` (`0 < C`) with `pmax = max_c p_c` and any `u : Fin C → ℝ`,
`⟨u, F_p u⟩ = ∑_c p_c (u_c - ⟨p, u⟩)² ≤ min(1 / 2, 2 (1 - pmax)) ∑_c u_c²`. -/
theorem softmax_fisher_quadForm_le {C : ℕ} (hC : 0 < C) {p u : Fin C → ℝ}
    (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c, p c = 1) :
    let pmax := Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p
    ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤
      min (1 / 2 : ℝ) (2 * (1 - pmax)) * ∑ c, u c ^ 2 := by
  dsimp only
  rcases le_total (1 / 2 : ℝ)
      (2 * (1 - Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p)) with hmin | hmin
  · rw [min_eq_left hmin]
    exact prob_var_le_half_sum_sq hC hp_nn hp_sum
  · rw [min_eq_right hmin]
    exact prob_var_le_two_one_sub_pmax hC hp_nn hp_sum

end
end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.BulkOutlierDeepClosure
