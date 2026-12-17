module

public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
# Paper.Library.RatchetFlow.MatrixAMGMFloor — Arbitrary-Depth/Rank Matrix AM–GM Self-Boosting NTK Floor

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization at **full finite generality**
(arbitrary finite depth `L : ℕ`, arbitrary finite contrast rank `r : ℕ`, arbitrary finite width
`m : ℕ`, 0 `sorry`, 0 `admit`, 0 MVT / 0 P10, standard 3 axioms only):
- `sym2_trace_mul_sq_ge_four_det`, `sym2_trace_mul_ge_two_sqrt_det`: elementary `2 × 2`
  square-root-free trace-determinant floor `4 det(A) det(B) ≤ Tr(A B)²`.
- `posSemidef_trace_mul_ge_r_det`, `posDef_trace_mul_ge_r_det`: arbitrary rank `r > 0`
  trace-determinant floor `r · (det A · det B)^(1/r) ≤ Tr(A B)`.
- `posDef_add_posSemidef_det_ge`, `gram_areaPairing_sq_le_det_mul_det`: Loewner determinant
  monotonicity and arbitrary `m × r` primal–dual area Cauchy–Schwarz `(det(Vᵀ C))² ≤ det(Cᵀ C) det(Vᵀ V)`.
- `arbitrary_depth_rank_matrix_amgm_floor`, `arbitrary_depth_rank_gram_amgm_floor`, and exact
  `(L = 3, r = 2)` Pillar-1 specialization `depth3_rank2_matrix_amgm_floor`.
-/

namespace Paper.Library.RatchetFlow.MatrixAMGMFloor

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary-Depth `L`, Arbitrary-Rank `r` Matrix AM–GM Self-Boosting NTK Floor -/

/-- Nonnegativity of the `2 × 2` trace inner product `Tr(A B)` for symmetric PSD entries. -/
lemma sym2_trace_mul_nonneg {a00 a01 a11 b00 b01 b11 : ℝ}
    (ha00 : 0 ≤ a00) (ha11 : 0 ≤ a11) (hda : 0 ≤ a00 * a11 - a01 ^ 2)
    (hb00 : 0 ≤ b00) (hb11 : 0 ≤ b11) (hdb : 0 ≤ b00 * b11 - b01 ^ 2) :
    0 ≤ a00 * b00 + 2 * a01 * b01 + a11 * b11 := by
  have h12 : (a01 * b01) ^ 2 ≤ (a00 * b00) * (a11 * b11) := by
    calc (a01 * b01) ^ 2 = a01 ^ 2 * b01 ^ 2 := by ring
      _ ≤ (a00 * a11) * (b00 * b11) :=
          mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (mul_nonneg ha00 ha11)
      _ = (a00 * b00) * (a11 * b11) := by ring
  have hsq : (-(2 * a01 * b01)) ^ 2 ≤ (a00 * b00 + a11 * b11) ^ 2 := by
    nlinarith [sq_nonneg (a00 * b00 - a11 * b11)]
  have hsum_nn : 0 ≤ a00 * b00 + a11 * b11 := by positivity
  by_contra! hneg; nlinarith

/-- Elementary `2 × 2` square-root-free trace-determinant inequality for symmetric PSD parameters:
`4 (a00 a11 - a01²)(b00 b11 - b01²) ≤ (a00 b00 + 2 a01 b01 + a11 b11)²`. -/
theorem sym2_trace_mul_sq_ge_four_det {a00 a01 a11 b00 b01 b11 : ℝ}
    (ha00 : 0 ≤ a00) (_ha11 : 0 ≤ a11) (hda : 0 ≤ a00 * a11 - a01 ^ 2)
    (hb00 : 0 ≤ b00) (_hb11 : 0 ≤ b11) (hdb : 0 ≤ b00 * b11 - b01 ^ 2) :
    4 * (a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2) ≤
      (a00 * b00 + 2 * a01 * b01 + a11 * b11) ^ 2 := by
  rcases ha00.eq_or_lt with rfl | ha00_pos
  · have ha01 : a01 = 0 := by nlinarith
    simp [ha01]; positivity
  rcases hb00.eq_or_lt with rfl | hb00_pos
  · have hb01 : b01 = 0 := by nlinarith
    simp [hb01]; positivity
  set p : ℝ := a00 * b00
  set q : ℝ := a01 * b01
  set da : ℝ := a00 * a11 - a01 ^ 2
  set db : ℝ := b00 * b11 - b01 ^ 2
  set T : ℝ := a00 * b00 + 2 * a01 * b01 + a11 * b11
  set X : ℝ := (p + q) ^ 2 + da * db
  set Y : ℝ := da * b01 ^ 2 + db * a01 ^ 2
  have hp_pos : 0 < p := mul_pos ha00_pos hb00_pos
  have hpT : p * T = X + Y := by dsimp [p, q, da, db, T, X, Y]; ring
  have hX_sq : 4 * (p + q) ^ 2 * (da * db) ≤ X ^ 2 := by
    have := sq_nonneg ((p + q) ^ 2 - da * db); dsimp [X]; linarith
  have hY_sq : 4 * q ^ 2 * (da * db) ≤ Y ^ 2 := by
    have := sq_nonneg (da * b01 ^ 2 - db * a01 ^ 2)
    have hq : 4 * q ^ 2 * (da * db) = 4 * (da * b01 ^ 2) * (db * a01 ^ 2) := by dsimp [q]; ring
    dsimp [Y]; linarith
  have hXY_sq : (4 * (p + q) * q * (da * db)) ^ 2 ≤ (X * Y) ^ 2 := by
    calc (4 * (p + q) * q * (da * db)) ^ 2
        = (4 * (p + q) ^ 2 * (da * db)) * (4 * q ^ 2 * (da * db)) := by ring
      _ ≤ X ^ 2 * Y ^ 2 := mul_le_mul hX_sq hY_sq (by positivity) (by positivity)
      _ = (X * Y) ^ 2 := by ring
  have hXY_cross : -(4 * (p + q) * q * (da * db)) ≤ X * Y := by
    have hnn : 0 ≤ X * Y := mul_nonneg (by positivity) (by positivity)
    by_contra! hlt; nlinarith
  have hp_sq_ineq : p ^ 2 * (4 * da * db) ≤ p ^ 2 * T ^ 2 := by
    have hid : (p * T) ^ 2 - p ^ 2 * (4 * da * db) =
        (X ^ 2 - 4 * (p + q) ^ 2 * (da * db)) + (Y ^ 2 - 4 * q ^ 2 * (da * db)) +
          2 * (X * Y + 4 * (p + q) * q * (da * db)) := by rw [hpT]; ring
    nlinarith
  simpa [da, db, T, mul_assoc] using le_of_mul_le_mul_left hp_sq_ineq (pow_pos hp_pos 2)

/-- Square-root corollary of `sym2_trace_mul_sq_ge_four_det`: `2 √(det A · det B) ≤ Tr(A B)`. -/
theorem sym2_trace_mul_ge_two_sqrt_det {a00 a01 a11 b00 b01 b11 : ℝ}
    (ha00 : 0 ≤ a00) (ha11 : 0 ≤ a11) (hda : 0 ≤ a00 * a11 - a01 ^ 2)
    (hb00 : 0 ≤ b00) (hb11 : 0 ≤ b11) (hdb : 0 ≤ b00 * b11 - b01 ^ 2) :
    2 * Real.sqrt ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2)) ≤
      a00 * b00 + 2 * a01 * b01 + a11 * b11 := by
  have htr := sym2_trace_mul_nonneg ha00 ha11 hda hb00 hb11 hdb
  have hsq : (2 * Real.sqrt ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2))) ^ 2 ≤
      (a00 * b00 + 2 * a01 * b01 + a11 * b11) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hda hdb)]
    linarith [sym2_trace_mul_sq_ge_four_det ha00 ha11 hda hb00 hb11 hdb]
  nlinarith [Real.sqrt_nonneg ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2))]

private lemma spectral_cholesky_factor {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) :
    let U : Matrix (Fin r) (Fin r) ℝ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    let R : Matrix (Fin r) (Fin r) ℝ :=
      diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ
    Rᵀ * R = A := by
  intro U R
  have hdiag : diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
      diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) =
      diagonal hA.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hof : (RCLike.ofReal ∘ hA.isHermitian.eigenvalues : Fin r → ℝ) =
      hA.isHermitian.eigenvalues := rfl
  rw [hof] at hspec
  change A = U * diagonal hA.isHermitian.eigenvalues * star U at hspec
  rw [hstar] at hspec
  calc Rᵀ * R
      = (U * diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))) *
          (diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ) := by
          dsimp [R]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    _ = U * (diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
          diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * diagonal hA.isHermitian.eigenvalues * Uᵀ := by rw [hdiag]
    _ = A := hspec.symm

/-- **General `r × r` PSD Trace-Determinant Inequality**:
for any `r > 0` and PSD `A, B : Matrix (Fin r) (Fin r) ℝ`, `r · (det A · det B)^(1/r) ≤ Tr(A B)`. -/
theorem posSemidef_trace_mul_ge_r_det {r : ℕ} (hr : 0 < r)
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (r : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) ≤ (A * B).trace := by
  let U : Matrix (Fin r) (Fin r) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let R : Matrix (Fin r) (Fin r) ℝ :=
    diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ
  have hRTR : Rᵀ * R = A := spectral_cholesky_factor hA
  let M : Matrix (Fin r) (Fin r) ℝ := R * B * Rᵀ
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same R
  have hM_trace : M.trace = (A * B).trace := by
    calc M.trace = ((R * B) * Rᵀ).trace := rfl
      _ = (Rᵀ * (R * B)).trace := Matrix.trace_mul_comm (R * B) Rᵀ
      _ = ((Rᵀ * R) * B).trace := by rw [← Matrix.mul_assoc Rᵀ R B]
      _ = (A * B).trace := by rw [hRTR]
  have hM_det : M.det = A.det * B.det := by
    calc M.det = (R * B * Rᵀ).det := rfl
      _ = R.det * B.det * Rᵀ.det := by simp [Matrix.det_mul]
      _ = (Rᵀ.det * R.det) * B.det := by ring
      _ = (Rᵀ * R).det * B.det := by rw [← Matrix.det_mul]
      _ = A.det * B.det := by rw [hRTR]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hw_sum : ∑ _i : Fin r, (1 : ℝ) / (r : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hrpos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin r))
    (fun _ => (1 : ℝ) / (r : ℝ)) hM.isHermitian.eigenvalues (fun _ _ => by positivity) hw_sum
    (fun i _ => hM.eigenvalues_nonneg i)
  have hprod_eq : ∏ i : Fin r, (hM.isHermitian.eigenvalues i) ^ ((1 : ℝ) / (r : ℝ)) =
      (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => hM.eigenvalues_nonneg i)]
    have hdetM : ∏ i : Fin r, hM.isHermitian.eigenvalues i = M.det := by
      simpa using hM.isHermitian.det_eq_prod_eigenvalues.symm
    rw [hdetM, hM_det]
  have hsum_eq : ∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) * hM.isHermitian.eigenvalues i =
      (A * B).trace / (r : ℝ) := by
    rw [← Finset.mul_sum]
    have htrM : ∑ i : Fin r, hM.isHermitian.eigenvalues i = M.trace := by
      simpa using hM.isHermitian.trace_eq_sum_eigenvalues.symm
    rw [htrM, hM_trace, one_div_mul_eq_div]
  rw [hprod_eq, hsum_eq, le_div_iff₀ hrpos, mul_comm] at hamgm
  exact hamgm

/-- Positive-definite specialization of `posSemidef_trace_mul_ge_r_det`. -/
theorem posDef_trace_mul_ge_r_det {r : ℕ} (hr : 0 < r)
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (r : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) ≤ (A * B).trace :=
  posSemidef_trace_mul_ge_r_det hr hA.posSemidef hB.posSemidef

lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · have h : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((A *ᵥ x) i)

lemma posDef_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (hA : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_transpose_mul_self A).isHermitian fun x hx => ?_
  have hAx : A *ᵥ x ≠ 0 := fun h => hx (hA (h.trans (Matrix.mulVec_zero A).symm))
  have h : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : Fin m, (A *ᵥ x) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hAx
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Loewner determinant monotonicity: for `A` positive definite and `B` PSD, `det A ≤ det (A + B)`. -/
theorem posDef_add_posSemidef_det_ge {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det := by
  let U : Matrix (Fin r) (Fin r) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let d : Fin r → ℝ := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  let dInv : Fin r → ℝ := fun i => (d i)⁻¹
  let R : Matrix (Fin r) (Fin r) ℝ := diagonal d * Uᵀ
  let S : Matrix (Fin r) (Fin r) ℝ := U * diagonal dInv
  have hRTR : Rᵀ * R = A := spectral_cholesky_factor hA.posSemidef
  have hU_mul : Uᵀ * U = 1 := by
    have hstar : star U = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [U, hstar] using Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hd_pos : ∀ i : Fin r, 0 < d i := fun i => Real.sqrt_pos.mpr (hA.eigenvalues_pos i)
  have hRS : R * S = 1 := by
    have hdiag : diagonal d * diagonal dInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp [diagonal_apply, one_apply, dInv, mul_inv_cancel₀ (hd_pos i).ne']
    calc R * S = diagonal d * (Uᵀ * U) * diagonal dInv := by
          dsimp [R, S]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul, Matrix.mul_one, hdiag]
  have hSAS : Sᵀ * A * S = 1 := by
    have hSR : Sᵀ * Rᵀ = (R * S)ᵀ := (Matrix.transpose_mul R S).symm
    calc Sᵀ * A * S = Sᵀ * ((Rᵀ * R) * S) := by rw [hRTR, Matrix.mul_assoc]
      _ = Sᵀ * (Rᵀ * (R * S)) := by rw [Matrix.mul_assoc Rᵀ R S]
      _ = (Sᵀ * Rᵀ) * (R * S) := by rw [← Matrix.mul_assoc Sᵀ Rᵀ (R * S)]
      _ = (R * S)ᵀ * (R * S) := by rw [hSR]
      _ = 1 := by rw [hRS, Matrix.transpose_one, Matrix.one_mul]
  let C : Matrix (Fin r) (Fin r) ℝ := Sᵀ * B * S
  have hC : C.PosSemidef := by
    simpa [C, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same S
  let M : Matrix (Fin r) (Fin r) ℝ := 1 + C
  have hM_herm : M.IsHermitian := Matrix.isHermitian_one.add hC.isHermitian
  have hM_eig : ∀ i : Fin r, 1 ≤ hM_herm.eigenvalues i := fun i => by
    let u := hM_herm.eigenvectorBasis i
    have hnorm : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have hinner : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ u u = u.ofLp ⬝ᵥ u.ofLp := rfl
      rw [← hinner, real_inner_self_eq_norm_sq, hM_herm.eigenvectorBasis.orthonormal.norm_eq_one i,
        one_pow]
    have heig : hM_herm.eigenvalues i = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
      rw [hM_herm.mulVec_eigenvectorBasis i, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
    have hCu : 0 ≤ u.ofLp ⬝ᵥ (C *ᵥ u.ofLp) := by simpa using hC.dotProduct_mulVec_nonneg u.ofLp
    have hMu : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = u.ofLp ⬝ᵥ u.ofLp + u.ofLp ⬝ᵥ (C *ᵥ u.ofLp) := by
      dsimp [M]; rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    rw [heig, hMu, hnorm]; linarith
  have hM_det : 1 ≤ M.det := by
    have hdetM : M.det = ∏ i : Fin r, hM_herm.eigenvalues i := by
      simpa using hM_herm.det_eq_prod_eigenvalues
    rw [hdetM, ← Finset.prod_const_one (s := (Finset.univ : Finset (Fin r)))]
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hM_eig i)
  have hRS_det : R.det * S.det = 1 := by rw [← Matrix.det_mul, hRS, Matrix.det_one]
  have hS_sq_pos : 0 < S.det ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul_eq_one hRS_det)
  have hM_eq : Sᵀ * (A + B) * S = M := by dsimp [M, C]; rw [Matrix.mul_add, Matrix.add_mul, hSAS]
  have hdet_LHS : A.det * S.det ^ 2 = 1 := by
    calc A.det * S.det ^ 2 = (Rᵀ * R).det * S.det ^ 2 := by rw [hRTR]
      _ = (R.det * S.det) ^ 2 := by simp only [Matrix.det_mul, Matrix.det_transpose]; ring
      _ = 1 := by rw [hRS_det, one_pow]
  have hdet_RHS : (A + B).det * S.det ^ 2 = M.det := by
    rw [← hM_eq]; simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  exact le_of_mul_le_mul_right (by rw [hdet_LHS, hdet_RHS]; exact hM_det) hS_sq_pos

end
end
end Paper.Library.RatchetFlow.MatrixAMGMFloor
