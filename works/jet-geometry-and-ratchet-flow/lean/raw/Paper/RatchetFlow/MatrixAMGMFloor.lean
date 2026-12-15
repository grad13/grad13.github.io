module

public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

/-!
# Paper.RatchetFlow.MatrixAMGMFloor — Arbitrary-Depth/Rank Matrix AM–GM Self-Boosting NTK Floor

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

namespace Paper.RatchetFlow.MatrixAMGMFloor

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

private lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · have h : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((A *ᵥ x) i)

private lemma posDef_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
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

/-- Arbitrary-width, arbitrary-rank **Primal–Dual Area Cauchy–Schwarz**:
for any `C, V : Matrix (Fin m) (Fin r) ℝ`, `(det(Vᵀ C))² ≤ det(Cᵀ C) · det(Vᵀ V)`. -/
theorem gram_areaPairing_sq_le_det_mul_det {m r : ℕ}
    (C V : Matrix (Fin m) (Fin r) ℝ) :
    (Vᵀ * C).det ^ 2 ≤ (Cᵀ * C).det * (Vᵀ * V).det := by
  let G : Matrix (Fin r) (Fin r) ℝ := Cᵀ * C
  let D : Matrix (Fin r) (Fin r) ℝ := Vᵀ * V
  let F : Matrix (Fin r) (Fin r) ℝ := Vᵀ * C
  have hG_psd : G.PosSemidef := posSemidef_transpose_mul_self C
  have hD_psd : D.PosSemidef := posSemidef_transpose_mul_self V
  by_cases hF0 : F.det = 0
  · rw [hF0, sq, mul_zero]; exact mul_nonneg hG_psd.det_nonneg hD_psd.det_nonneg
  have hF_unit : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF0)
  have hC_inj : Function.Injective C.mulVec := fun x y hxy =>
    (Matrix.mulVec_injective_of_isUnit hF_unit) (by dsimp [F]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy])
  have hG_pd : G.PosDef := posDef_transpose_mul_self C hC_inj
  have hG_det_pos : 0 < G.det := hG_pd.det_pos
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_det_pos.ne')
  have hGT : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hGinv_sym : G⁻¹ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGT]
  let Vperp : Matrix (Fin m) (Fin r) ℝ := V - C * G⁻¹ * Fᵀ
  have hSchur_psd : (D - F * G⁻¹ * Fᵀ).PosSemidef := by
    have hVp_eq : Vperpᵀ * Vperp = D - F * G⁻¹ * Fᵀ := by
      have hVpT : Vperpᵀ = Vᵀ - F * G⁻¹ * Cᵀ := by
        simp [Vperp, Matrix.transpose_sub, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc]
      rw [hVpT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : Vᵀ * (C * G⁻¹ * Fᵀ) = F * G⁻¹ * Fᵀ := by simp [F, Matrix.mul_assoc]
      have h2 : F * G⁻¹ * Cᵀ * V = F * G⁻¹ * Fᵀ := by
        have hCTV : Cᵀ * V = Fᵀ := by simp [F, Matrix.transpose_mul]
        calc F * G⁻¹ * Cᵀ * V = F * G⁻¹ * (Cᵀ * V) := by simp [Matrix.mul_assoc]
          _ = F * G⁻¹ * Fᵀ := by rw [hCTV]
      have h3 : F * G⁻¹ * Cᵀ * (C * G⁻¹ * Fᵀ) = F * G⁻¹ * Fᵀ := by
        calc F * G⁻¹ * Cᵀ * (C * G⁻¹ * Fᵀ) = F * (G⁻¹ * (G * G⁻¹)) * Fᵀ := by
              simp only [G, Matrix.mul_assoc]
          _ = F * G⁻¹ * Fᵀ := by rw [hGGinv, Matrix.mul_one]
      rw [h1, h2, h3]; abel
    rw [← hVp_eq]; exact posSemidef_transpose_mul_self Vperp
  have hFGinvFT_pd : (F * G⁻¹ * Fᵀ).PosDef := by
    let Mf : Matrix (Fin m) (Fin r) ℝ := C * G⁻¹ * Fᵀ
    have hMf_eq : Mfᵀ * Mf = F * G⁻¹ * Fᵀ := by
      have h1 : Mfᵀ = F * G⁻¹ * Cᵀ := by
        simp [Mf, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc]
      rw [h1]
      calc (F * G⁻¹ * Cᵀ) * (C * G⁻¹ * Fᵀ)
          = F * (G⁻¹ * (G * G⁻¹)) * Fᵀ := by simp only [G, Matrix.mul_assoc]
        _ = F * G⁻¹ * Fᵀ := by rw [hGGinv, Matrix.mul_one]
    have hMf_inj : Function.Injective Mf.mulVec := fun x y hxy => by
      have h1 : C *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ x)) = C *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ y)) := by
        simpa [Mf, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hxy
      have h2 := hC_inj h1
      have h3 : G *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ x)) = G *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ y)) := congrArg (G *ᵥ ·) h2
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec] at h3
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec] at h3
      exact Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det Fᵀ).mpr (by simpa [Matrix.det_transpose] using isUnit_iff_ne_zero.mpr hF0)) h3
    rw [← hMf_eq]; exact posDef_transpose_mul_self Mf hMf_inj
  have hdet_le := posDef_add_posSemidef_det_ge hFGinvFT_pd hSchur_psd
  rw [add_sub_cancel] at hdet_le
  have hdet_eq : (F * G⁻¹ * Fᵀ).det = F.det ^ 2 * G.det⁻¹ := by
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    ring
  rw [hdet_eq] at hdet_le
  have hfin := mul_le_mul_of_nonneg_right hdet_le hG_det_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hG_det_pos.ne', mul_one, mul_comm D.det G.det] at hfin

/-- **Arbitrary-Depth `L`, Arbitrary-Rank `r` Matrix AM–GM Self-Boosting NTK Floor**:
`(L + 1) · r · (|detM|²)^(1/r) · dMin^(2L/(L+1)) · (detG_0 · ∏ areaF_l²)^(1/(r(L+1))) ≤ ∑ K_k`. -/
theorem arbitrary_depth_rank_matrix_amgm_floor {L r : ℕ} (hr : 0 < r)
    (detG : Fin (L + 1) → ℝ) (detD : Fin L → ℝ) (areaF : Fin L → ℝ) (K : Fin (L + 1) → ℝ)
    {dMin detM : ℝ} (hd : 0 ≤ dMin)
    (hG0 : 0 ≤ detG 0) (hG_nonneg : ∀ l : Fin L, 0 ≤ detG l.succ)
    (hD_nonneg : ∀ l : Fin L, 0 ≤ detD l)
    (hK_top : (r : ℝ) * (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / (r : ℝ)) ≤ K (Fin.last L))
    (hK_hid : ∀ l : Fin L,
      dMin ^ 2 * ((r : ℝ) * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / (r : ℝ))) ≤
        K l.castSucc)
    (hArea : ∀ l : Fin L, areaF l ^ 2 ≤ detD l * detG l.succ) :
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|detM| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  let R : ℝ := (r : ℝ)
  let N : ℝ := ((L + 1 : ℕ) : ℝ)
  have hRpos : 0 < R := Nat.cast_pos.mpr hr
  have hNpos : 0 < N := by positivity
  have hG_all_nn : ∀ k : Fin (L + 1), 0 ≤ detG k := Fin.cases hG0 hG_nonneg
  have hG_last_nn : 0 ≤ detG (Fin.last L) := hG_all_nn (Fin.last L)
  have hterm_nn : ∀ l : Fin L, 0 ≤ detM ^ 2 * detD l * detG l.castSucc := fun l =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hD_nonneg l)) (hG_all_nn l.castSucc)
  have hhid_nn : ∀ l : Fin L,
      0 ≤ dMin ^ 2 * (R * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R)) := fun l =>
    mul_nonneg (sq_nonneg _) (mul_nonneg hRpos.le (Real.rpow_nonneg (hterm_nn l) _))
  have hK_nn : ∀ k : Fin (L + 1), 0 ≤ K k := fun k => Fin.lastCases
    (le_trans (mul_nonneg hRpos.le (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hG_last_nn) _)) hK_top)
    (fun l => le_trans (hhid_nn l) (hK_hid l)) k
  have hprod_K_lower :
      (R * (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R)) *
          ∏ l : Fin L, (dMin ^ 2 * (R * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R))) ≤
        ∏ k : Fin (L + 1), K k := by
    rw [Fin.prod_univ_castSucc, mul_comm (∏ l : Fin L, K l.castSucc) (K (Fin.last L))]
    exact mul_le_mul hK_top (Finset.prod_le_prod₀ (fun l _ => hhid_nn l) (fun l _ => hK_hid l))
      (Finset.prod_nonneg fun l _ => hhid_nn l) (hK_nn _)
  have hshift : detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc = detG 0 * ∏ l : Fin L, detG l.succ := by
    have h1 := Fin.prod_univ_castSucc detG; have h2 := Fin.prod_univ_succ detG; linarith
  have hdet_prod_lower :
      detG 0 * ∏ l : Fin L, areaF l ^ 2 ≤ detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) := by
    have htele : detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) =
        detG 0 * ∏ l : Fin L, (detD l * detG l.succ) := by
      simp only [Finset.prod_mul_distrib]
      calc detG (Fin.last L) * ((∏ l : Fin L, detD l) * ∏ l : Fin L, detG l.castSucc)
          = (detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc) * ∏ l : Fin L, detD l := by ring
        _ = (detG 0 * ∏ l : Fin L, detG l.succ) * ∏ l : Fin L, detD l := by rw [hshift]
        _ = detG 0 * ((∏ l : Fin L, detD l) * ∏ l : Fin L, detG l.succ) := by ring
    rw [htele]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun l _ => sq_nonneg _) (fun l _ => hArea l)) hG0
  have hdet_rpow :
      (detM ^ 2) ^ ((L + 1 : ℕ) : ℝ) * (detG 0 * ∏ l : Fin L, areaF l ^ 2) ≤
        (detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) := by
    have hM_pow : (detM ^ 2) ^ (L + 1) = detM ^ 2 * ∏ _l : Fin L, detM ^ 2 := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
    have hRHS_eq : (detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) =
        (detM ^ 2 * ∏ _l : Fin L, detM ^ 2) * (detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc)) := by
      simp only [Finset.prod_mul_distrib]; ring
    rw [hRHS_eq, ← hM_pow, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hdet_prod_lower (pow_nonneg (sq_nonneg detM) (L + 1))
  have hLHS_rpow :
      (R ^ (L + 1) * dMin ^ (2 * L)) *
          ((detM ^ 2) ^ ((L + 1 : ℕ) : ℝ) * (detG 0 * ∏ l : Fin L, areaF l ^ 2)) ^ ((1 : ℝ) / R) ≤
        ∏ k : Fin (L + 1), K k := by
    have hrpow_le := Real.rpow_le_rpow (by positivity) hdet_rpow (by positivity : (0 : ℝ) ≤ 1 / R)
    have hrpow_prod :
        ((detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) =
          (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R) *
            ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R) := by
      rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) hG_last_nn) (Finset.prod_nonneg fun l _ => hterm_nn l),
        ← Real.finsetProd_rpow Finset.univ (fun l => detM ^ 2 * detD l * detG l.castSucc) (fun l _ => hterm_nn l)]
    have hrearr :
        (R ^ (L + 1) * dMin ^ (2 * L)) * ((detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R) *
            ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R)) =
          (R * (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R)) *
            ∏ l : Fin L, (dMin ^ 2 * (R * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R))) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, pow_succ']; ring
    calc _ ≤ (R ^ (L + 1) * dMin ^ (2 * L)) *
            ((detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = _ := by rw [hrpow_prod, hrearr]
      _ ≤ ∏ k : Fin (L + 1), K k := hprod_K_lower
  have hw_sum : ∑ _k : Fin (L + 1), (1 : ℝ) / N = 1 := by
    dsimp [N]; simp [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => (1 : ℝ) / N) K (fun _ _ => by positivity) hw_sum (fun k _ => hK_nn k)
  rw [Real.finsetProd_rpow _ _ (fun k _ => hK_nn k), ← Finset.mul_sum, one_div_mul_eq_div] at hamgm
  have hrpow_N := Real.rpow_le_rpow (by positivity) hLHS_rpow (by positivity : (0 : ℝ) ≤ 1 / N)
  have hsimplify :
      ((R ^ (L + 1) * dMin ^ (2 * L)) *
          ((detM ^ 2) ^ ((L + 1 : ℕ) : ℝ) * (detG 0 * ∏ l : Fin L, areaF l ^ 2)) ^ ((1 : ℝ) / R)) ^ ((1 : ℝ) / N) =
        R * (|detM| ^ 2) ^ ((1 : ℝ) / R) * dMin ^ ((2 * (L : ℝ)) / N) *
          (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N)) := by
    have hd_pow : (dMin ^ (2 * L)) ^ ((1 : ℝ) / N) = dMin ^ ((2 * (L : ℝ)) / N) := by
      rw [← Real.rpow_natCast dMin (2 * L), ← Real.rpow_mul hd]; push_cast; rw [mul_one_div]
    have hR_pow : (R ^ (L + 1)) ^ ((1 : ℝ) / N) = R := by
      rw [← Real.rpow_natCast R (L + 1), ← Real.rpow_mul hRpos.le,
        mul_one_div_cancel hNpos.ne', Real.rpow_one]
    have hM_pow : (((detM ^ 2) ^ ((L + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / R)) ^ ((1 : ℝ) / N) =
        (|detM| ^ 2) ^ ((1 : ℝ) / R) := by
      rw [← Real.rpow_mul (sq_nonneg detM), ← Real.rpow_mul (sq_nonneg detM),
        mul_right_comm ((L + 1 : ℕ) : ℝ) ((1 : ℝ) / R) ((1 : ℝ) / N),
        show ((L + 1 : ℕ) : ℝ) * ((1 : ℝ) / N) = 1 from mul_one_div_cancel hNpos.ne',
        one_mul, sq_abs]
    have hA_pow : ((detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / R)) ^ ((1 : ℝ) / N) =
        (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N)) := by
      rw [← Real.rpow_mul (mul_nonneg hG0 (Finset.prod_nonneg fun l _ => sq_nonneg _)), one_div_mul_one_div]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (mul_nonneg hG0 (Finset.prod_nonneg fun l _ => sq_nonneg _)),
      Real.mul_rpow (by positivity) (by positivity), hR_pow, hd_pow, hM_pow, hA_pow]
    ring
  have hfinal := le_trans hrpow_N hamgm
  rw [hsimplify, le_div_iff₀ hNpos] at hfinal
  calc N * R * (|detM| ^ 2) ^ ((1 : ℝ) / R) * dMin ^ ((2 * (L : ℝ)) / N) *
        (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N))
      = R * (|detM| ^ 2) ^ ((1 : ℝ) / R) * dMin ^ ((2 * (L : ℝ)) / N) *
          (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N)) * N := by ring
    _ ≤ ∑ k : Fin (L + 1), K k := hfinal

/-- **Matrix-Level Arbitrary-Depth `L`, Arbitrary-Rank `r` AM–GM Self-Boosting NTK Floor**. -/
theorem arbitrary_depth_rank_gram_amgm_floor {L r m : ℕ} (hr : 0 < r)
    (C : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ) (V : Fin L → Matrix (Fin m) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) {dMin : ℝ} (hd : 0 ≤ dMin) :
    let G : Fin (L + 1) → Matrix (Fin r) (Fin r) ℝ := fun k => (C k)ᵀ * C k
    let D : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * V l
    let F : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * C l.succ
    let K : Fin (L + 1) → ℝ := Fin.lastCases ((Mᵀ * M) * G (Fin.last L)).trace
      (fun l => dMin ^ 2 * ((Mᵀ * D l * M) * G l.castSucc).trace)
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      ((G 0).det * ∏ l : Fin L, (F l).det ^ 2) ^ ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  intro G D F K
  have hG_psd : ∀ k : Fin (L + 1), (G k).PosSemidef := fun k => posSemidef_transpose_mul_self (C k)
  have hD_psd : ∀ l : Fin L, (D l).PosSemidef := fun l => posSemidef_transpose_mul_self (V l)
  have hMTM_psd : (Mᵀ * M).PosSemidef := posSemidef_transpose_mul_self M
  have hK_top : (r : ℝ) * (M.det ^ 2 * (G (Fin.last L)).det) ^ ((1 : ℝ) / (r : ℝ)) ≤ K (Fin.last L) := by
    have htr := posSemidef_trace_mul_ge_r_det hr hMTM_psd (hG_psd (Fin.last L))
    have hdet : (Mᵀ * M).det = M.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    simpa [K, hdet] using htr
  have hK_hid : ∀ l : Fin L,
      dMin ^ 2 * ((r : ℝ) * (M.det ^ 2 * (D l).det * (G l.castSucc).det) ^ ((1 : ℝ) / (r : ℝ))) ≤
        K l.castSucc := fun l => by
    have hMDM_psd : (Mᵀ * D l * M).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hD_psd l).conjTranspose_mul_mul_same M
    have htr := posSemidef_trace_mul_ge_r_det hr hMDM_psd (hG_psd l.castSucc)
    have hdet : (Mᵀ * D l * M).det * (G l.castSucc).det = M.det ^ 2 * (D l).det * (G l.castSucc).det := by
      simp only [Matrix.det_mul, Matrix.det_transpose]; ring
    rw [hdet] at htr
    simpa [K] using mul_le_mul_of_nonneg_left htr (sq_nonneg dMin)
  have hArea : ∀ l : Fin L, (F l).det ^ 2 ≤ (D l).det * (G l.succ).det := fun l => by
    simpa [F, D, G, mul_comm] using gram_areaPairing_sq_le_det_mul_det (C l.succ) (V l)
  exact arbitrary_depth_rank_matrix_amgm_floor hr (fun k => (G k).det) (fun l => (D l).det)
    (fun l => (F l).det) K hd (hG_psd 0).det_nonneg (fun l => (hG_psd l.succ).det_nonneg)
    (fun l => (hD_psd l).det_nonneg) hK_top hK_hid hArea

/-- **Pillar-1 Specialization (`L = 3, r = 2`)**:
exact `8 * |det M| * d_min^(3/2) * (det G₀)^(1/8) * (|A₁| |A₂| |A₃|)^(1/4) ≤ K₀ + K₁ + K₂ + K₃`. -/
theorem depth3_rank2_matrix_amgm_floor
    {detG0 detG1 detG2 detG3 detD1 detD2 detD3 areaF1 areaF2 areaF3 K0 K1 K2 K3 dMin detM : ℝ}
    (hd : 0 ≤ dMin) (hG0 : 0 ≤ detG0) (hG1 : 0 ≤ detG1) (hG2 : 0 ≤ detG2) (hG3 : 0 ≤ detG3)
    (hD1 : 0 ≤ detD1) (hD2 : 0 ≤ detD2) (hD3 : 0 ≤ detD3)
    (hK0 : dMin ^ 2 * (2 * Real.sqrt (detM ^ 2 * detD1 * detG0)) ≤ K0)
    (hK1 : dMin ^ 2 * (2 * Real.sqrt (detM ^ 2 * detD2 * detG1)) ≤ K1)
    (hK2 : dMin ^ 2 * (2 * Real.sqrt (detM ^ 2 * detD3 * detG2)) ≤ K2)
    (hK3 : 2 * Real.sqrt (detM ^ 2 * detG3) ≤ K3)
    (hA1 : areaF1 ^ 2 ≤ detD1 * detG1) (hA2 : areaF2 ^ 2 ≤ detD2 * detG2)
    (hA3 : areaF3 ^ 2 ≤ detD3 * detG3) :
    8 * |detM| * dMin ^ ((3 : ℝ) / 2) * detG0 ^ ((1 : ℝ) / 8) *
      (|areaF1| * |areaF2| * |areaF3|) ^ ((1 : ℝ) / 4) ≤ K0 + K1 + K2 + K3 := by
  let detG : Fin 4 → ℝ := ![detG0, detG1, detG2, detG3]
  let detD : Fin 3 → ℝ := ![detD1, detD2, detD3]
  let areaF : Fin 3 → ℝ := ![areaF1, areaF2, areaF3]
  let K : Fin 4 → ℝ := ![K0, K1, K2, K3]
  have hG_nn : ∀ l : Fin 3, 0 ≤ detG l.succ := fun l => by fin_cases l <;> assumption
  have hD_nn : ∀ l : Fin 3, 0 ≤ detD l := fun l => by fin_cases l <;> assumption
  have hK_top : (2 : ℝ) * (detM ^ 2 * detG (Fin.last 3)) ^ ((1 : ℝ) / (2 : ℝ)) ≤ K (Fin.last 3) := by
    simpa [detG, K, Real.sqrt_eq_rpow] using hK3
  have hK_hid : ∀ l : Fin 3,
      dMin ^ 2 * ((2 : ℝ) * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / (2 : ℝ))) ≤
        K l.castSucc := fun l => by
    fin_cases l
    · simpa [detG, detD, K, Real.sqrt_eq_rpow] using hK0
    · simpa [detG, detD, K, Real.sqrt_eq_rpow] using hK1
    · simpa [detG, detD, K, Real.sqrt_eq_rpow] using hK2
  have hArea : ∀ l : Fin 3, areaF l ^ 2 ≤ detD l * detG l.succ := fun l => by
    fin_cases l
    · simpa [detG, detD, areaF] using hA1
    · simpa [detG, detD, areaF] using hA2
    · simpa [detG, detD, areaF] using hA3
  have hgen := arbitrary_depth_rank_matrix_amgm_floor (L := 3) (r := 2) (by norm_num)
    detG detD areaF K hd hG0 hG_nn hD_nn hK_top hK_hid hArea
  have hsum : ∑ k : Fin 4, K k = K0 + K1 + K2 + K3 := by simp [K, Fin.sum_univ_four]
  have hprod : ∏ l : Fin 3, areaF l ^ 2 = areaF1 ^ 2 * areaF2 ^ 2 * areaF3 ^ 2 := by
    simp [areaF, Fin.prod_univ_three]
  have hM : (detM ^ 2) ^ ((1 : ℝ) / 2) = |detM| := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have hA : (detG0 * (areaF1 ^ 2 * areaF2 ^ 2 * areaF3 ^ 2)) ^ ((1 : ℝ) / 8) =
      detG0 ^ ((1 : ℝ) / 8) * (|areaF1| * |areaF2| * |areaF3|) ^ ((1 : ℝ) / 4) := by
    have hsq : areaF1 ^ 2 * areaF2 ^ 2 * areaF3 ^ 2 = (|areaF1| * |areaF2| * |areaF3|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    rw [Real.mul_rpow hG0 (by positivity), hsq,
      ← Real.rpow_natCast (|areaF1| * |areaF2| * |areaF3|) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsum, hprod] at hgen
  norm_num [detG] at hgen
  rw [hM, hA] at hgen
  linarith

end
end
end Paper.RatchetFlow.MatrixAMGMFloor
