module

public import Paper.Library.RatchetFlow.Spectral.RelLowerSpectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.GeneralDimCocycle — Grassmannian Primal–Dual Pairing & Degree Stratification

General-rank `r` Gram matrices (`gram`, `pairing`, `areaDet`, `grassmannAlign`), GL/shear
invariance, arbitrary-rank Area Cauchy–Schwarz (`areaDet_sq_le_det_gram_mul`), `[0, 1]`
Grassmannian alignment bound (`grassmannAlign_le_one`), and degree stratification scaling.
Re-exports `Paper.Library.RatchetFlow.Spectral.RelLowerSpectrum`.
-/

namespace Paper.Library.RatchetFlow.GeneralDimCocycle

open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Arbitrary Rank `r`, Width `m` Primal–Dual Exterior Pairing & Grassmannian Alignment -/

/-- `r × r` Gram matrix `Xᵀ X` of `r` columns in `ℝ^m`. -/
def gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Xᵀ * X

/-- `r × r` primal–dual pairing matrix `Vᵀ H`. -/
def pairing {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Vᵀ * H

/-- Signed `r`-parallelepiped pairing determinant `det(Vᵀ H)`. -/
def areaDet {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : ℝ := (pairing V H).det

/-- Normalized `GL_r`- and Dinh-gauge-invariant Grassmannian alignment `det(Vᵀ H)² / (det(Vᵀ V) det(Hᵀ H))`. -/
def grassmannAlign {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  areaDet V H ^ 2 / ((gram V).det * (gram H).det)

lemma pairing_mul_right {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ) :
    pairing (V * M_v) (H * M_h) = M_vᵀ * pairing V H * M_h := by
  simp [pairing, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Simultaneous Primal + Dual Arbitrary-Rank `GL_r` Area Determinant Law**:
`areaDet (V * M_v) (H * M_h) = det(M_v) * det(M_h) * areaDet V H`. -/
theorem areaDet_congruence {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ) :
    areaDet (V * M_v) (H * M_h) = M_v.det * M_h.det * areaDet V H := by
  unfold areaDet
  rw [pairing_mul_right, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- **Simultaneous Primal + Dual Upper-Triangular Column-Shear Invariance**:
when `M_v, M_h` are upper-triangular (`j < i → M i j = 0`), `areaDet` depends ONLY on their diagonals. -/
theorem areaDet_upperTriangular_shear {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ)
    (hMv : ∀ i j : Fin r, j < i → M_v i j = 0) (hMh : ∀ i j : Fin r, j < i → M_h i j = 0) :
    areaDet (V * M_v) (H * M_h) =
      (∏ i : Fin r, M_v i i) * (∏ i : Fin r, M_h i i) * areaDet V H := by
  have hMv_tri : M_v.IsUpperTriangular := fun _ _ hij => hMv _ _ hij
  have hMh_tri : M_h.IsUpperTriangular := fun _ _ hij => hMh _ _ hij
  rw [areaDet_congruence, Matrix.det_of_isUpperTriangular hMv_tri, Matrix.det_of_isUpperTriangular hMh_tri]

lemma det_gram_mul_right {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    (gram (X * M)).det = M.det ^ 2 * (gram X).det := by
  have h : gram (X * M) = Mᵀ * gram X * M := by simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- **Exact `GL_r` Invariance of Grassmannian Alignment** (including arbitrary coarse-to-fine shears). -/
theorem grassmannAlign_gl_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ) (hMv : M_v.det ≠ 0) (hMh : M_h.det ≠ 0) :
    grassmannAlign (V * M_v) (H * M_h) = grassmannAlign V H := by
  unfold grassmannAlign
  rw [areaDet_congruence, det_gram_mul_right, det_gram_mul_right]
  have hc : M_v.det ^ 2 * M_h.det ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hMv) (pow_ne_zero 2 hMh)
  calc ((M_v.det * M_h.det * areaDet V H) ^ 2) / ((M_v.det ^ 2 * (gram V).det) * (M_h.det ^ 2 * (gram H).det))
      = ((M_v.det ^ 2 * M_h.det ^ 2) * areaDet V H ^ 2) / ((M_v.det ^ 2 * M_h.det ^ 2) * ((gram V).det * (gram H).det)) := by ring
    _ = areaDet V H ^ 2 / ((gram V).det * (gram H).det) := mul_div_mul_left _ _ hc

lemma grassmannAlign_smul_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    grassmannAlign (a • V) (b • H) = grassmannAlign V H := by
  have hV : a • V = V * (a • (1 : Matrix (Fin r) (Fin r) ℝ)) := by simp [Matrix.mul_smul, Matrix.mul_one]
  have hH : b • H = H * (b • (1 : Matrix (Fin r) (Fin r) ℝ)) := by simp [Matrix.mul_smul, Matrix.mul_one]
  have hda : (a • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := by simp [pow_ne_zero r ha]
  have hdb : (b • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := by simp [pow_ne_zero r hb]
  rw [hV, hH]; exact grassmannAlign_gl_invariant V H _ _ hda hdb

private lemma gram_isHermitian {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : (gram X).IsHermitian :=
  isHermitian_of_transpose_eq <| by simp [gram, Matrix.transpose_mul]

private lemma quadForm_gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (gram X) u = (X *ᵥ u) ⬝ᵥ (X *ᵥ u) := by
  unfold quadForm gram; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma quadForm_gram_nonneg {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    0 ≤ quadForm (gram X) u := by
  rw [quadForm_gram]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma det_gram_nonneg {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : 0 ≤ (gram X).det := by
  have hX := gram_isHermitian X
  rw [isHermitian_det_eq_prod_eigenvalues hX]
  refine Finset.prod_nonneg fun i _ => ?_
  rw [← quad_eigvec hX i]; exact quadForm_gram_nonneg X _

private lemma areaDet_eq_zero_of_det_gram_eq_zero {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (hH : (gram H).det = 0) : areaDet V H = 0 := by
  have hG := gram_isHermitian H
  rw [isHermitian_det_eq_prod_eigenvalues hG, Finset.prod_eq_zero_iff] at hH
  rcases hH with ⟨i, _, hi⟩
  let u := (hG.eigenvectorBasis i).ofLp
  have hq0 : (H *ᵥ u) ⬝ᵥ (H *ᵥ u) = 0 := by
    rw [← quadForm_gram]; change u ⬝ᵥ (gram H *ᵥ u) = 0; rw [quad_eigvec hG i, hi]
  have hHu : H *ᵥ u = 0 := (dot_self_eq_zero_iff (H *ᵥ u)).mp hq0
  have hPu : pairing V H *ᵥ u = 0 := by unfold pairing; rw [← Matrix.mulVec_mulVec, hHu, Matrix.mulVec_zero]
  by_contra hdet; exact eigvec_ne_zero hG i (Matrix.eq_zero_of_mulVec_eq_zero hdet hPu)

/-- **Arbitrary-Rank Area Cauchy–Schwarz** (via Schur complement projection `V_⊥`):
`(det(Vᵀ H))² ≤ det(Vᵀ V) * det(Hᵀ H)` for all `m, r` and all `V, H : Matrix (Fin m) (Fin r) ℝ`. -/
theorem areaDet_sq_le_det_gram_mul {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) :
    areaDet V H ^ 2 ≤ (gram V).det * (gram H).det := by
  by_cases hP : areaDet V H = 0
  · rw [hP, sq, mul_zero]; exact mul_nonneg (det_gram_nonneg V) (det_gram_nonneg H)
  have hH_ne : (gram H).det ≠ 0 := fun h0 => hP (areaDet_eq_zero_of_det_gram_eq_zero V H h0)
  have hH_pos : 0 < (gram H).det := lt_of_le_of_ne (det_gram_nonneg H) hH_ne.symm
  let G := gram H; let Ginv := G⁻¹; let P := pairing V H
  let Vperp := V - H * Ginv * Pᵀ; let Q := P * Ginv * Pᵀ
  have hGGinv : G * Ginv = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hH_ne)
  have hGinv_sym : Ginvᵀ = Ginv := by
    have hGT : Gᵀ = G := (gram_isHermitian H).eq
    rw [Matrix.transpose_nonsing_inv, hGT]
  have hgram_split : gram V = gram Vperp + Q := by
    have hVp_T : Vperpᵀ = Vᵀ - P * Ginv * Hᵀ := by
      simp [Vperp, Matrix.transpose_sub, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc]
    have hVp_gram : gram Vperp = gram V - Q := by
      unfold gram; rw [hVp_T, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : Vᵀ * (H * Ginv * Pᵀ) = Q := by simp [Q, P, pairing, Matrix.mul_assoc]
      have h2 : P * Ginv * Hᵀ * V = Q := by
        have hPT : Hᵀ * V = Pᵀ := by simp [P, pairing, Matrix.transpose_mul]
        calc P * Ginv * Hᵀ * V = P * Ginv * (Hᵀ * V) := by simp [Matrix.mul_assoc]
          _ = Q := by rw [hPT]
      have h3 : P * Ginv * Hᵀ * (H * Ginv * Pᵀ) = Q := by
        calc P * Ginv * Hᵀ * (H * Ginv * Pᵀ) = P * (Ginv * (G * Ginv)) * Pᵀ := by
              simp only [G, gram, Matrix.mul_assoc]
          _ = Q := by rw [hGGinv, Matrix.mul_one]
      rw [h1, h2, h3]; abel
    rw [hVp_gram, sub_add_cancel]
  have hQ_pd : Q.PosDef := by
    refine posDef_of_quad_pos
      (isHermitian_of_transpose_eq <| by simp [Q, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc])
      fun u hu => ?_
    let w := Ginv *ᵥ (Pᵀ *ᵥ u)
    have hGw : G *ᵥ w = Pᵀ *ᵥ u := by
      simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGGinv, Matrix.one_mul]
    have hHw_ne : H *ᵥ w ≠ 0 := fun h0 => by
      have hGw0 : G *ᵥ w = 0 := by dsimp [G, gram]; rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [hGw0] at hGw
      exact hu (Matrix.eq_zero_of_mulVec_eq_zero (by simpa [P, areaDet, Matrix.det_transpose] using hP) hGw.symm)
    have hquad : u ⬝ᵥ (Q *ᵥ u) = (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
      rw [show Q *ᵥ u = P *ᵥ w by simp [Q, w, Matrix.mulVec_mulVec, Matrix.mul_assoc],
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hGw, dotProduct_comm]
      exact quadForm_gram H w
    rw [hquad]
    have hsum : 0 ≤ (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact lt_of_le_of_ne hsum (fun h0 => hHw_ne ((dot_self_eq_zero_iff (H *ᵥ w)).mp h0.symm))
  have hRel : RelLower Q (gram V) 1 := fun u => by
    rw [one_mul, hgram_split, quadForm_add]; linarith [quadForm_gram_nonneg Vperp u]
  have hdet_le := relLower_det_transfer hQ_pd (gram_isHermitian V) zero_le_one hRel
  rw [one_pow, one_mul] at hdet_le
  have hQ_det : Q.det = areaDet V H ^ 2 * Ginv.det := by
    simp only [Q, areaDet, P, Matrix.det_mul, Matrix.det_transpose]; ring
  have hGinv_det : G.det * Ginv.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hGGinv
  rw [hQ_det] at hdet_le
  calc areaDet V H ^ 2 = areaDet V H ^ 2 * (G.det * Ginv.det) := by rw [hGinv_det, mul_one]
    _ = areaDet V H ^ 2 * Ginv.det * G.det := by ring
    _ ≤ (gram V).det * (gram H).det := mul_le_mul_of_nonneg_right hdet_le hH_pos.le

/-- **Exact `[0, 1]` Grassmannian Alignment Bound** across all `m, r` and all `V, H`. -/
theorem grassmannAlign_le_one {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ grassmannAlign V H ∧ grassmannAlign V H ≤ 1 := by
  unfold grassmannAlign
  have hden : 0 ≤ (gram V).det * (gram H).det := mul_nonneg (det_gram_nonneg V) (det_gram_nonneg H)
  refine ⟨div_nonneg (sq_nonneg _) hden, ?_⟩
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (areaDet_sq_le_det_gram_mul V H)

/-- **Arbitrary-Depth Degree Stratification Scaling**:
under uniform weight scaling `w` at cut `ℓ ≤ L + 1` (`H_scaled = w^ℓ H`, `V_scaled = w^(L+1-ℓ) V`),
`gram H` scales by `w^(2ℓ)`, `gram V` by `w^(2(L+1-ℓ))`, `pairing V H` by `w^(L+1)`, and
`grassmannAlign` stays identically invariant for `w ≠ 0`. -/
theorem degree_stratification_scaling {m r : ℕ} (L ℓ : ℕ) (hℓ : ℓ ≤ L + 1)
    (w : ℝ) (V H : Matrix (Fin m) (Fin r) ℝ) :
    let H_scaled := w ^ ℓ • H
    let V_scaled := w ^ (L + 1 - ℓ) • V
    gram H_scaled = (w ^ (2 * ℓ)) • gram H ∧
    gram V_scaled = (w ^ (2 * (L + 1 - ℓ))) • gram V ∧
    pairing V_scaled H_scaled = (w ^ (L + 1)) • pairing V H ∧
    (w ≠ 0 → grassmannAlign V_scaled H_scaled = grassmannAlign V H) := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun hw =>
    grassmannAlign_smul_invariant V H (pow_ne_zero _ hw) (pow_ne_zero _ hw)⟩
  · unfold gram; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_add, two_mul]
  · unfold gram; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_add, two_mul]
  · unfold pairing; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_add, Nat.add_sub_of_le hℓ]

end
end
end Paper.Library.RatchetFlow.GeneralDimCocycle
