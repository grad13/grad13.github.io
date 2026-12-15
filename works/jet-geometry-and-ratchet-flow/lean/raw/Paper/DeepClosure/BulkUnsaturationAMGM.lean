module

public import Mathlib.Tactic
public import Paper.RatchetFlow.MatrixAMGMFloor

/-!
# Paper.DeepClosure.BulkUnsaturationAMGM — Non-`ℓ_∞` Bulk-Unsaturation Matrix AM–GM & Outlier Bounds

Standalone Lean 4 (`v4.35.0`) formalization at **full finite generality** (arbitrary finite depth
`L : ℕ`, arbitrary finite contrast rank `r : ℕ`, arbitrary finite width `m : ℕ`, arbitrary sample
count `C : ℕ`, `0 sorry`, `0 admit`, `0` MVT / `0-P10`, standard 3 axioms only):
1. `markov_outlier_cardinality_bound` (Vector 1 Theorem A1(2)): box-free `L²` Markov outlier
   cardinality ceiling `|{j : ∃ a, Z₀ < |z_{a,j}|}| ≤ E / Z₀²` with zero Leave-One-Out.
2. `bulk_outlier_matrix_amgm_floor` (Vector 1 Theorem A2(1)–(2)): arbitrary-`(L, r)` bulk-projected
   Matrix AM–GM floor replacing uniform `d_min` by bulk threshold `d₀` on `U_ℓ` and subtracting only
   the outlier pairing `F_S`.
3. `sym2_gram_schmidt_outlier_det_lower` (Vector 1 Theorem A2(4)): square-root-free `2 × 2`
   Gram–Schmidt determinant perturbation floor `|det A| - (√(2 ε²) + ε² / 2) ≤ |det(A - B)|`.
-/

namespace Paper.DeepClosure

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Box-Free `L²` Markov Outlier Cardinality Ceiling (`Theorem A1`) -/

/-- Box-free Markov outlier count bound from an `L²` pre-activation energy ceiling:
`#{j ∈ [m] : ∃ a ∈ [C], Z0 < |z a j|} ≤ E / Z0²` (valid for all `m, C : ℕ`, zero LOO). -/
theorem markov_outlier_cardinality_bound {m C : ℕ} (z : Fin C → Fin m → ℝ)
    {Z0 E : ℝ} (hZ0 : 0 < Z0) (hE : ∑ a : Fin C, ∑ j : Fin m, z a j ^ 2 ≤ E) :
    ((Finset.univ.filter fun j : Fin m => ∃ a : Fin C, Z0 < |z a j|).card : ℝ) ≤ E / Z0 ^ 2 := by
  set S : Finset (Fin m) := Finset.univ.filter fun j : Fin m => ∃ a : Fin C, Z0 < |z a j|
  have hZ0_sq : 0 < Z0 ^ 2 := sq_pos_of_pos hZ0
  rw [le_div_iff₀ hZ0_sq]
  have hcard : (S.card : ℝ) * Z0 ^ 2 = ∑ _j ∈ S, Z0 ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ j ∈ S, Z0 ^ 2 ≤ ∑ a : Fin C, z a j ^ 2 := fun j hj => by
    obtain ⟨_, a, ha⟩ := Finset.mem_filter.mp hj
    have h1 : Z0 ^ 2 ≤ z a j ^ 2 := by
      have habs : |Z0| ≤ |z a j| := by rw [abs_of_pos hZ0]; exact ha.le
      exact sq_le_sq.mpr habs
    exact h1.trans (Finset.single_le_sum (fun b _ => sq_nonneg (z b j)) (Finset.mem_univ a))
  calc (S.card : ℝ) * Z0 ^ 2
      = ∑ _j ∈ S, Z0 ^ 2 := hcard
    _ ≤ ∑ j ∈ S, ∑ a : Fin C, z a j ^ 2 := Finset.sum_le_sum hpt
    _ ≤ ∑ j : Fin m, ∑ a : Fin C, z a j ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun a _ => sq_nonneg (z a j)
    _ = ∑ a : Fin C, ∑ j : Fin m, z a j ^ 2 := Finset.sum_comm
    _ ≤ E := hE

/-! ## Section 2 — Bulk-Projected Arbitrary-`(L, r)` Matrix AM–GM Floor (`Theorem A2`) -/

private lemma trace_gram_mul_gram_nonneg {m1 m2 r : ℕ}
    (X : Matrix (Fin m1) (Fin r) ℝ) (Y : Matrix (Fin m2) (Fin r) ℝ) :
    0 ≤ ((Xᵀ * X) * (Yᵀ * Y)).trace := by
  have htr : ((Xᵀ * X) * (Yᵀ * Y)).trace = ((Y * Xᵀ) * (Y * Xᵀ)ᵀ).trace := by
    calc ((Xᵀ * X) * (Yᵀ * Y)).trace
        = (((Xᵀ * X) * Yᵀ) * Y).trace := by simp only [Matrix.mul_assoc]
      _ = (Y * ((Xᵀ * X) * Yᵀ)).trace := Matrix.trace_mul_comm _ Y
      _ = ((Y * Xᵀ) * (Y * Xᵀ)ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg ((Y * Xᵀ) i j)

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
  have hbase := Paper.RatchetFlow.MatrixAMGMFloor.arbitrary_depth_rank_gram_amgm_floor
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

/-! ## Section 3 — `2 × 2` Square-Root-Free Gram–Schmidt Outlier Stability (`Theorem A2(4)`) -/

/-- Pure `2 × 2` square-root-free outlier stability for `det(A - B)` on orthonormal GS frames:
whenever `‖A‖_F² ≤ 2` and `‖B‖_F² ≤ eps2`, `|det A| - (√(2 eps2) + eps2 / 2) ≤ |det(A - B)|`. -/
theorem sym2_gram_schmidt_outlier_det_lower
    (A B : Matrix (Fin 2) (Fin 2) ℝ) {eps2 : ℝ}
    (hA_frob : ∑ i, ∑ j, A i j ^ 2 ≤ 2)
    (hB_frob : ∑ i, ∑ j, B i j ^ 2 ≤ eps2) :
    |A.det| - (Real.sqrt (2 * eps2) + eps2 / 2) ≤ |(A - B).det| := by
  have hA_sum : A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 ≤ 2 := by
    simpa [Fin.sum_univ_two, add_assoc] using hA_frob
  have hB_sum : B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 ≤ eps2 := by
    simpa [Fin.sum_univ_two, add_assoc] using hB_frob
  have heps_nn : 0 ≤ eps2 := le_trans (by positivity) hB_sum
  set cross : ℝ := A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 0 0 * B 1 1
  have hdet_sub : A.det = (A - B).det + cross - B.det := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, cross]; ring
  have hcross_sq : cross ^ 2 ≤ 2 * eps2 := by
    have hcs : cross ^ 2 ≤
        (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) *
          (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) := by
      dsimp [cross]
      nlinarith [sq_nonneg (A 1 1 * B 1 0 + A 0 1 * B 0 0),
        sq_nonneg (A 1 1 * B 0 1 + A 1 0 * B 0 0),
        sq_nonneg (A 1 1 * B 1 1 - A 0 0 * B 0 0),
        sq_nonneg (A 0 1 * B 0 1 - A 1 0 * B 1 0),
        sq_nonneg (A 0 1 * B 1 1 + A 0 0 * B 1 0),
        sq_nonneg (A 1 0 * B 1 1 + A 0 0 * B 0 1)]
    exact hcs.trans (mul_le_mul hA_sum hB_sum (by positivity) (by norm_num))
  have hcross_abs : |cross| ≤ Real.sqrt (2 * eps2) :=
    Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have hB_det_abs : |B.det| ≤ eps2 / 2 := by
    rw [Matrix.det_fin_two, abs_le]
    constructor
    · nlinarith [sq_nonneg (B 0 0 + B 1 1), sq_nonneg (B 0 1 - B 1 0)]
    · nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 0 1 + B 1 0)]
  have htri : |A.det| ≤ |(A - B).det| + |cross| + |B.det| := by
    rw [hdet_sub]
    calc |((A - B).det + cross) - B.det|
        ≤ |(A - B).det + cross| + |B.det| := abs_sub _ _
      _ ≤ |(A - B).det| + |cross| + |B.det| := by linarith [abs_add_le (A - B).det cross]
  linarith

end
end
end Paper.DeepClosure
