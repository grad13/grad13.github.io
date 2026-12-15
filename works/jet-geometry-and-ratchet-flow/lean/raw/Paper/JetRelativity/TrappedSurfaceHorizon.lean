module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

/-!
# Paper.JetRelativity.TrappedSurfaceHorizon — Discrete Primal–Dual Trapped Surfaces & Horizons

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization of GR-3 Theorems `L1`–`L3`
(`0 sorry`, `0 admit`, `0 native_decide`, `0` MVT/P10, `0 *Cert`, standard 3 axioms only):
- `L1`: `bilateral_antiTrapped_invariant_and_ntk_boost` (`S3-GR-3` sharpened `ρ₀`-free floor)
- `L2`: `singular_fiber_no_rank_birth_general_r`
- `L3`: `constructive_metric_birth_schur_floor_general_r` (`S3-GR-2` embedded `hE_par`, allows `Λ_pos = 0`)
-/

namespace Paper.JetRelativity.TrappedSurfaceHorizon

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

def quadForm {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u)
def RelLower {r : ℕ} (G₁ G₂ : Matrix (Fin r) (Fin r) ℝ) (ρ : ℝ) : Prop :=
  ∀ u : Fin r → ℝ, ρ * quadForm G₁ u ≤ quadForm G₂ u
def gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Xᵀ * X
def pairing {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Vᵀ * H
def areaDet {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : ℝ := (pairing V H).det
def grassmannAlign {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  areaDet V H ^ 2 / ((gram V).det * (gram H).det)
def leadingSubmatrix {n : ℕ} (k : ℕ) (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := M.submatrix (Fin.castLE hk) (Fin.castLE hk)
def IsAntiTrappedGr {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) (ρ₀ δ_G δ_D : ℝ) : Prop :=
  (gram H).PosDef ∧ (gram V).PosDef ∧
  δ_G ≤ (gram H).det ∧ δ_D ≤ (gram V).det ∧ ρ₀ ≤ grassmannAlign V H

/-! ## Section 1 — Private Matrix, Spectral Transfer & Trace–Determinant Helpers -/

private lemma quadForm_add {r : ℕ} (G₁ G₂ : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (G₁ + G₂) u = quadForm G₁ u + quadForm G₂ u := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

private lemma quadForm_congruence {r : ℕ} (A G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (A * G * Aᵀ) u = quadForm G (Aᵀ *ᵥ u) := by
  unfold quadForm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma quadForm_bilin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.IsSymm)
    (a b : ℝ) (u v : Fin r → ℝ) : quadForm G (a • u + b • v) =
      a ^ 2 * quadForm G u + 2 * a * b * (u ⬝ᵥ (G *ᵥ v)) + b ^ 2 * quadForm G v := by
  have hsym : v ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq, dotProduct_comm]
  unfold quadForm
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hsym]; ring

private lemma relLower_trans {r : ℕ} {G₁ G₂ G₃ : Matrix (Fin r) (Fin r) ℝ} {ρ₁ ρ₂ : ℝ}
    (h12 : RelLower G₁ G₂ ρ₁) (h23 : RelLower G₂ G₃ ρ₂) (hρ₂ : 0 ≤ ρ₂) :
    RelLower G₁ G₃ (ρ₁ * ρ₂) := fun u =>
  (show (ρ₁ * ρ₂) * quadForm G₁ u = ρ₂ * (ρ₁ * quadForm G₁ u) by ring).le.trans
    ((mul_le_mul_of_nonneg_left (h12 u) hρ₂).trans (h23 u))

private lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun k => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h k (Finset.mem_univ k)),
   fun h => by subst h; simp⟩

private lemma gram_isHermitian {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : (gram X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])

private lemma posSemidef_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian A) fun x => ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma eigvec_dot_self {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) (i : Fin r) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (hA.eigenvectorBasis i)
      (hA.eigenvectorBasis i) = (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp := rfl
  rw [← hinner, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow]

private lemma isHermitian_spectral_real {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin r) (Fin r) ℝ := (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    Uᵀ * U = 1 ∧ U * diagonal hA.eigenvalues * Uᵀ = A := by
  intro U
  have hstar : star U = Uᵀ := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  change A = U * diagonal hA.eigenvalues * star U at hspec; rw [hstar] at hspec
  exact ⟨by simpa [U, hstar] using Unitary.coe_star_mul_self hA.eigenvectorUnitary, hspec.symm⟩

private lemma relLower_posDef {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ) : G₂.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hG₂ fun u hu => by
    simpa [quadForm] using lt_of_lt_of_le (mul_pos hρ (hG₁.dotProduct_mulVec_pos hu)) (hrel u)

private lemma relLower_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 ≤ ρ) (hrel : RelLower G₁ G₂ ρ) :
    ρ ^ r * G₁.det ≤ G₂.det := by
  obtain ⟨hU_mul, hspec⟩ := isHermitian_spectral_real hG₁.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := (hG₁.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let dInv : Fin r → ℝ := fun i => (Real.sqrt (hG₁.isHermitian.eigenvalues i))⁻¹
  let S : Matrix (Fin r) (Fin r) ℝ := U * diagonal dInv
  have hSGS : Sᵀ * G₁ * S = 1 := by
    have hdiag : diagonal dInv * diagonal hG₁.isHermitian.eigenvalues * diagonal dInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; have hp := hG₁.eigenvalues_pos i; dsimp [dInv]
      field_simp [(Real.sqrt_pos.mpr hp).ne']; exact (Real.sq_sqrt hp.le).symm
    have hsp : U * diagonal hG₁.isHermitian.eigenvalues * Uᵀ = G₁ := hspec
    calc Sᵀ * G₁ * S = diagonal dInv * (Uᵀ * U) * diagonal hG₁.isHermitian.eigenvalues *
            (Uᵀ * U) * diagonal dInv := by
          nth_rw 1 [← hsp]; simp only [S, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul, Matrix.mul_one, Matrix.mul_one, hdiag]
  let M : Matrix (Fin r) (Fin r) ℝ := Sᵀ * G₂ * S
  have hG₂T : G₂ᵀ = G₂ := Matrix.isHermitian_iff_isSymm.mp hG₂
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    simp [M, Matrix.IsSymm, Matrix.transpose_mul, hG₂T, Matrix.mul_assoc]
  have hG1S : G₁.det * S.det ^ 2 = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq, mul_comm, mul_left_comm,
      mul_assoc] using congrArg Matrix.det hSGS
  have hS_sq_pos : 0 < S.det ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) fun h0 => by rw [← h0, mul_zero] at hG1S; exact zero_ne_one hG1S
  have heigM : ∀ i : Fin r, ρ ≤ hM.eigenvalues i := fun i => by
    have hq := hrel (S *ᵥ (hM.eigenvectorBasis i).ofLp)
    have hc1 := quadForm_congruence Sᵀ G₁ (hM.eigenvectorBasis i).ofLp
    have hc2 := quadForm_congruence Sᵀ G₂ (hM.eigenvectorBasis i).ofLp
    rw [Matrix.transpose_transpose, hSGS] at hc1; rw [Matrix.transpose_transpose] at hc2
    change quadForm M (hM.eigenvectorBasis i).ofLp = quadForm G₂ (S *ᵥ (hM.eigenvectorBasis i).ofLp) at hc2
    rw [← hc1, ← hc2] at hq
    simp only [quadForm, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis i, dotProduct_smul,
      eigvec_dot_self hM i, smul_eq_mul, mul_one] at hq
    exact hq
  have hpow_le : ρ ^ r ≤ S.det ^ 2 * G₂.det := by
    have hdetM : ∏ i : Fin r, hM.eigenvalues i = M.det := by simpa using hM.det_eq_prod_eigenvalues.symm
    calc ρ ^ r = ∏ _i : Fin r, ρ := by simp
      _ ≤ ∏ i : Fin r, hM.eigenvalues i := Finset.prod_le_prod₀ (fun _ _ => hρ) (fun i _ => heigM i)
      _ = S.det ^ 2 * G₂.det := by rw [hdetM]; simp [M, Matrix.det_mul, Matrix.det_transpose]; ring
  exact le_of_mul_le_mul_right (by calc (ρ ^ r * G₁.det) * S.det ^ 2 = ρ ^ r := by rw [mul_assoc, hG1S, mul_one]
    _ ≤ G₂.det * S.det ^ 2 := by linarith) hS_sq_pos

private lemma relLower_pow_det {r d : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {κ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hκ : 0 ≤ κ) (hrel : RelLower G₁ G₂ (κ ^ d)) :
    κ ^ (r * d) * G₁.det ≤ G₂.det := by
  have htr := relLower_det_transfer hG₁ hG₂ (pow_nonneg hκ d) hrel
  rwa [← pow_mul, mul_comm d r] at htr

private def extendZero {n k : ℕ} (_hk : k ≤ n) (u : Fin k → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) < k then u ⟨i, h⟩ else 0

private lemma sum_castLE_eq {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, ¬ (i : ℕ) < k → f i = 0) :
    ∑ i : Fin n, f i = ∑ j : Fin k, f (Fin.castLE hk j) := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  have hsub : ∑ i ∈ S, f i = ∑ i : Fin n, f i := Finset.sum_subset (Finset.subset_univ S)
    fun i _ hi => hf i fun hlt => hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [← hsub, Finset.sum_image]; intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)

private lemma quadForm_leadingSubmatrix {n k : ℕ} (hk : k ≤ n) (G : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin k → ℝ) : quadForm (leadingSubmatrix k hk G) u = quadForm G (extendZero hk u) := by
  unfold quadForm; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [sum_castLE_eq hk _ fun i hi => by simp [extendZero, hi]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_castLE_eq hk _ fun j hj => by simp [extendZero, hj]]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [extendZero, leadingSubmatrix, Fin.val_castLE, i.isLt, j.isLt]

private lemma posDef_leadingSubmatrix {n k : ℕ} (hk : k ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : (leadingSubmatrix k hk G).PosDef := by
  have hGT : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr ?_) fun u hu => ?_
  · ext i j; simp only [Matrix.transpose_apply, leadingSubmatrix, Matrix.submatrix_apply]
    exact congrFun (congrFun hGT _) _
  · change 0 < quadForm (leadingSubmatrix k hk G) u; rw [quadForm_leadingSubmatrix]
    have h_nz : extendZero hk u ≠ 0 := fun h0 => hu <| funext fun j => by
      simpa [extendZero, j.isLt] using congrFun h0 (Fin.castLE hk j)
    simpa [quadForm] using hG.dotProduct_mulVec_pos h_nz

private lemma posSemidef_trace_mul_ge_r_det {r : ℕ} (hr : 0 < r)
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (r : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) ≤ (A * B).trace := by
  obtain ⟨_, hspec⟩ := isHermitian_spectral_real hA.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let d : Fin r → ℝ := fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  let R : Matrix (Fin r) (Fin r) ℝ := diagonal d * Uᵀ
  have hRTR : Rᵀ * R = A := by
    have hdiag : diagonal d * diagonal d = diagonal hA.isHermitian.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    calc Rᵀ * R = U * (diagonal d * diagonal d) * Uᵀ := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = A := by rw [hdiag]; exact hspec
  let M : Matrix (Fin r) (Fin r) ℝ := R * B * Rᵀ
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same R
  have hM_tr : M.trace = (A * B).trace := by rw [Matrix.trace_mul_comm (R * B) Rᵀ, ← Matrix.mul_assoc Rᵀ R B, hRTR]
  have hM_det : M.det = A.det * B.det := by
    calc M.det = (Rᵀ * R).det * B.det := by simp [M, Matrix.det_mul]; ring
      _ = A.det * B.det := by rw [hRTR]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin r))
    (fun _ => (1 : ℝ) / (r : ℝ)) hM.isHermitian.eigenvalues (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hrpos.ne']) (fun i _ => hM.eigenvalues_nonneg i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hM.eigenvalues_nonneg i),
    show ∏ i : Fin r, hM.isHermitian.eigenvalues i = M.det by simpa using hM.isHermitian.det_eq_prod_eigenvalues.symm,
    hM_det, ← Finset.mul_sum,
    show ∑ i : Fin r, hM.isHermitian.eigenvalues i = M.trace by simpa using hM.isHermitian.trace_eq_sum_eigenvalues.symm,
    hM_tr, one_div_mul_eq_div, le_div_iff₀ hrpos, mul_comm] at hamgm
  exact hamgm

private lemma trace_cong_gram_ge {m r : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin r) ℝ)
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D.PosSemidef) (X : Matrix (Fin m) (Fin r) ℝ) :
    (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) * (D.det * (gram X).det) ^ ((1 : ℝ) / (r : ℝ)) ≤
      ((Mᵀ * D * M) * gram X).trace := by
  have hMDM : (Mᵀ * D * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same M
  have hX_psd : (gram X).PosSemidef := posSemidef_transpose_mul_self X
  have htr := posSemidef_trace_mul_ge_r_det hr hMDM hX_psd
  change (r : ℝ) * ((Mᵀ * D * M).det * (gram X).det) ^ ((1 : ℝ) / (r : ℝ)) ≤
    ((Mᵀ * D * M) * gram X).trace at htr
  rw [show (Mᵀ * D * M).det * (gram X).det = |M.det| ^ 2 * (D.det * (gram X).det) by
      simp only [Matrix.det_mul, Matrix.det_transpose, sq_abs]; ring,
    Real.mul_rpow (sq_nonneg _) (mul_nonneg hD.det_nonneg hX_psd.det_nonneg),
    ← mul_assoc] at htr
  exact htr

/-! ## Section 2 — Trapped-Surface Invariance, Singular No-Go & Metric Birth (`L1`–`L3`) -/

/-- **Thm L1 (`S3-GR-3` sharpened)**: Bilateral Anti-Trapped Forward Invariance, Area-Lock Floor,
Leading-Minor No-Return, & Sharp `ρ₀`-Free Arbitrary-`(L, r, m_k)` Matrix AM–GM NTK Boost. -/
theorem bilateral_antiTrapped_invariant_and_ntk_boost
    {L r : ℕ} (hr : 0 < r) (m : Fin (L + 1) → ℕ)
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    {dMin ρ₀ δ_G δ_D : ℝ} (hd : 0 < dMin) (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (κ_G κ_D : Fin L → ℝ) (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l) (t₀ N : ℕ) (htN : t₀ ≤ N)
    (hInit : ∀ l : Fin L, IsAntiTrappedGr (V t₀ l) (C t₀ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ)) :
    ∀ t, t₀ ≤ t → t ≤ N →
      (∀ l : Fin L, IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D ∧
        (1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det ≤ (gram (C t l.succ)).det ∧
        (1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det ≤ (gram (V t l)).det ∧
        ρ₀ * ((1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det) *
             ((1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det) ≤ areaDet (V t l) (C t l.succ) ^ 2 ∧
        ∀ (k : ℕ) (hk : k ≤ r), (1 + κ_G l) ^ (k * (t - t₀)) *
          (leadingSubmatrix k hk (gram (C t₀ l.succ))).det ≤
          (leadingSubmatrix k hk (gram (C t l.succ))).det) ∧
      ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
        dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
        ((gram (C t 0)).det * ∏ l : Fin L,
            ((1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det) *
            ((1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det)) ^
          ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
        (((Mᵀ * M) * gram (C t (Fin.last L))).trace +
          ∑ l : Fin L, dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace) := by
  have _ := htN; have _ := hδG; have _ := hδD
  have hInv : ∀ d : ℕ, t₀ + d ≤ N → ∀ l : Fin L,
      IsAntiTrappedGr (V (t₀ + d) l) (C (t₀ + d) l.succ) ρ₀ δ_G δ_D ∧
      RelLower (gram (C t₀ l.succ)) (gram (C (t₀ + d) l.succ)) ((1 + κ_G l) ^ d) ∧
      RelLower (gram (V t₀ l)) (gram (V (t₀ + d) l)) ((1 + κ_D l) ^ d) := fun d hdN l => by
    induction d with
    | zero => simpa using ⟨hInit l, fun u => by simp, fun u => by simp⟩
    | succ d ih =>
      have hlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdN
      obtain ⟨hA, hRG, hRD⟩ := ih (Nat.le_of_lt hlt)
      have h1G : 1 ≤ 1 + κ_G l := by linarith [hκG l]
      have h1D : 1 ≤ 1 + κ_D l := by linarith [hκD l]
      have hSG := hStepG (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA
      have hSD := hStepD (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA
      exact ⟨⟨relLower_posDef hA.1 (gram_isHermitian _) (by linarith) hSG,
          relLower_posDef hA.2.1 (gram_isHermitian _) (by linarith) hSD,
          le_trans hA.2.2.1 (le_trans (le_mul_of_one_le_left hA.1.det_pos.le (one_le_pow₀ h1G))
            (relLower_det_transfer hA.1 (gram_isHermitian _) (by linarith) hSG)),
          le_trans hA.2.2.2.1 (le_trans (le_mul_of_one_le_left hA.2.1.det_pos.le (one_le_pow₀ h1D))
            (relLower_det_transfer hA.2.1 (gram_isHermitian _) (by linarith) hSD)),
          hStepAlign (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA⟩,
        by rw [pow_succ]; exact relLower_trans hRG hSG (by linarith),
        by rw [pow_succ]; exact relLower_trans hRD hSD (by linarith)⟩
  intro t ht0 htN'
  set d : ℕ := t - t₀; have htd : t₀ + d = t := Nat.add_sub_of_le ht0
  have hLayer := fun l : Fin L => by
    obtain ⟨hA, hRG, hRD⟩ := hInv d (by rw [htd]; exact htN') l
    rw [htd] at hA hRG hRD
    have hGdet := relLower_pow_det (hInit l).1 (gram_isHermitian _) (by linarith [hκG l]) hRG
    have hDdet := relLower_pow_det (hInit l).2.1 (gram_isHermitian _) (by linarith [hκD l]) hRD
    have hArea : ρ₀ * ((1 + κ_G l) ^ (r * d) * (gram (C t₀ l.succ)).det) *
        ((1 + κ_D l) ^ (r * d) * (gram (V t₀ l)).det) ≤ areaDet (V t l) (C t l.succ) ^ 2 := by
      have hal := hA.2.2.2.2; unfold grassmannAlign at hal
      rw [le_div_iff₀ (mul_pos hA.2.1.det_pos hA.1.det_pos)] at hal
      have hpl := mul_le_mul hGdet hDdet
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le) hA.1.det_pos.le
      nlinarith [hρ₀]
    have hLead : ∀ (k : ℕ) (hk : k ≤ r), (1 + κ_G l) ^ (k * d) *
        (leadingSubmatrix k hk (gram (C t₀ l.succ))).det ≤
        (leadingSubmatrix k hk (gram (C t l.succ))).det := fun k hk =>
      relLower_pow_det (posDef_leadingSubmatrix hk (hInit l).1) (posDef_leadingSubmatrix hk hA.1).isHermitian
        (by linarith [hκG l]) (fun u => by rw [quadForm_leadingSubmatrix, quadForm_leadingSubmatrix]; exact hRG _)
    exact And.intro hA (And.intro hGdet (And.intro hDdet (And.intro hArea hLead)))
  refine ⟨hLayer, ?_⟩
  let detG : Fin (L + 1) → ℝ := fun k => (gram (C t k)).det
  let detD : Fin L → ℝ := fun l => (gram (V t l)).det
  let R : ℝ := (r : ℝ); let N_real : ℝ := ((L + 1 : ℕ) : ℝ); let c : ℝ := (|M.det| ^ 2) ^ ((1 : ℝ) / R)
  have hRpos : 0 < R := Nat.cast_pos.mpr hr; have hNpos : 0 < N_real := by positivity
  have hG_nn : ∀ k, 0 ≤ detG k := fun k => (posSemidef_transpose_mul_self (C t k)).det_nonneg
  have hD_nn : ∀ l, 0 ≤ detD l := fun l => (posSemidef_transpose_mul_self (V t l)).det_nonneg
  let f : Fin (L + 1) → ℝ := Fin.lastCases (detG (Fin.last L) ^ ((1 : ℝ) / R))
    (fun l => dMin ^ 2 * (detD l * detG l.castSucc) ^ ((1 : ℝ) / R))
  let K : Fin (L + 1) → ℝ := Fin.lastCases (((Mᵀ * M) * gram (C t (Fin.last L))).trace)
    (fun l => dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace)
  have hf_nn : ∀ k, 0 ≤ f k := Fin.lastCases
    (by dsimp [f]; rw [Fin.lastCases_last]; exact Real.rpow_nonneg (hG_nn _) _)
    (fun l => by dsimp [f]; rw [Fin.lastCases_castSucc]
                 exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg (hD_nn l) (hG_nn _)) _))
  have hKf : ∀ k : Fin (L + 1), R * c * f k ≤ K k := Fin.lastCases
    (by
      have h1_psd : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := by
        simpa using posSemidef_transpose_mul_self (1 : Matrix (Fin r) (Fin r) ℝ)
      have htr := trace_cong_gram_ge hr M h1_psd (C t (Fin.last L))
      simp only [Matrix.mul_one, Matrix.det_one, one_mul] at htr
      dsimp [K, f, R, c] at htr ⊢; rw [Fin.lastCases_last, Fin.lastCases_last]; linarith)
    (fun l => by
      have hV_psd : (gram (V t l)).PosSemidef := posSemidef_transpose_mul_self (V t l)
      have hm := mul_le_mul_of_nonneg_left (trace_cong_gram_ge hr M hV_psd (C t l.castSucc)) (sq_nonneg dMin)
      dsimp [K, f, R, c] at hm ⊢; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; linarith)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => (1 : ℝ) / N_real) f (fun _ _ => by positivity)
    (by dsimp [N_real]; simp [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity))
    (fun k _ => hf_nn k)
  rw [Real.finsetProd_rpow _ _ (fun k _ => hf_nn k), ← Finset.mul_sum, one_div_mul_eq_div] at hamgm
  let baseProd : ℝ := detG 0 * ∏ l : Fin L,
    ((1 + κ_G l) ^ (r * d) * (gram (C t₀ l.succ)).det) *
    ((1 + κ_D l) ^ (r * d) * (gram (V t₀ l)).det)
  have hbase_nn : 0 ≤ baseProd := mul_nonneg (hG_nn 0) (Finset.prod_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hκG l]) _) (hInit l).1.det_pos.le)
      (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le))
  have hbase_le : baseProd ≤ detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) := by
    have hshift : detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc = detG 0 * ∏ l : Fin L, detG l.succ := by
      have h1 := Fin.prod_univ_castSucc detG; have h2 := Fin.prod_univ_succ detG; linarith
    rw [show detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) =
        detG 0 * ∏ l : Fin L, (detG l.succ * detD l) by
      simp only [Finset.prod_mul_distrib]
      rw [mul_comm (∏ x : Fin L, detD x) (∏ x : Fin L, detG x.castSucc), ← mul_assoc, hshift]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun l _ => mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hκG l]) _) (hInit l).1.det_pos.le)
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le))
      (fun l _ => mul_le_mul (hLayer l).2.1 (hLayer l).2.2.1
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le) (hG_nn _))) (hG_nn 0)
  have hprod_f : ∏ k : Fin (L + 1), f k =
      dMin ^ (2 * L) * (detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) := by
    rw [Fin.prod_univ_castSucc]; simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    conv_lhs =>
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        Real.finsetProd_rpow Finset.univ _ (fun l _ => mul_nonneg (hD_nn l) (hG_nn _)), mul_assoc,
        ← Real.mul_rpow (Finset.prod_nonneg fun l _ => mul_nonneg (hD_nn l) (hG_nn _)) (hG_nn _),
        mul_comm (∏ l : Fin L, detD l * detG l.castSucc) (detG (Fin.last L))]
  have hpow_le : dMin ^ ((2 * (L : ℝ)) / N_real) * baseProd ^ ((1 : ℝ) / (R * N_real)) ≤
      (∏ k : Fin (L + 1), f k) ^ ((1 : ℝ) / N_real) := by
    have h2 := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hbase_nn hbase_le (by positivity : (0 : ℝ) ≤ 1 / R)) (pow_nonneg hd.le (2 * L)))
      (by positivity : (0 : ℝ) ≤ 1 / N_real)
    rw [← hprod_f, Real.mul_rpow (pow_nonneg hd.le (2 * L)) (Real.rpow_nonneg hbase_nn _),
      ← Real.rpow_natCast dMin (2 * L), ← Real.rpow_mul hd.le, ← Real.rpow_mul hbase_nn,
      one_div_mul_one_div] at h2
    simpa [div_eq_mul_inv] using h2
  have hsum_le : N_real * (R * c) * ((∑ k : Fin (L + 1), f k) / N_real) ≤ ∑ k : Fin (L + 1), K k := by
    calc N_real * (R * c) * ((∑ k : Fin (L + 1), f k) / N_real) = R * c * ∑ k, f k := by field_simp [hNpos.ne']
      _ ≤ ∑ k, K k := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hKf k
  have hsumK : ∑ k : Fin (L + 1), K k = (((Mᵀ * M) * gram (C t (Fin.last L))).trace +
      ∑ l : Fin L, dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace) := by
    rw [Fin.sum_univ_castSucc, add_comm]; simp [K]
  have hchain := le_trans (mul_le_mul_of_nonneg_left (le_trans hpow_le hamgm) (by positivity)) hsum_le
  rw [← hsumK]; linarith

/-- **Thm L2**: Arbitrary-Rank Singular-Fiber No-Go Under Pure Relative Error. -/
theorem singular_fiber_no_rank_birth_general_r {r : ℕ}
    (G_cong E : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ)
    (hG_psd : G_cong.PosSemidef) (hE_sym : E.IsSymm) (hdet0 : G_cong.det = 0)
    (hrel : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm G_cong u) :
    (∀ v : Fin r → ℝ, G_cong *ᵥ v = 0 → E *ᵥ v = 0) ∧
    (G_cong + E).det = 0 ∧
    (ε < 1 → (G_cong + E).PosSemidef ∧ ¬ (G_cong + E).PosDef) := by
  have hG_sym : G_cong.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_psd.isHermitian
  have hker : ∀ v : Fin r → ℝ, G_cong *ᵥ v = 0 → E *ᵥ v = 0 := fun v hv => by
    have hGv : quadForm G_cong v = 0 := by simp [quadForm, hv]
    have hEv : quadForm E v = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hGv] using hrel v) (abs_nonneg _))
    have horth : ∀ w : Fin r → ℝ, w ⬝ᵥ (E *ᵥ v) = 0 := fun w => by
      set b : ℝ := 2 * (w ⬝ᵥ (E *ᵥ v)); set K : ℝ := |quadForm E w| + |ε| * quadForm G_cong w
      have hGw_nn : 0 ≤ quadForm G_cong w := by simpa [quadForm] using hG_psd.dotProduct_mulVec_nonneg w
      have hbt : ∀ t : ℝ, |b * t| ≤ K * t ^ 2 := fun t => by
        have ht := hrel (t • w + (1 : ℝ) • v)
        rw [quadForm_bilin hE_sym t 1 w v, quadForm_bilin hG_sym t 1 w v, hGv, hEv,
          show w ⬝ᵥ (G_cong *ᵥ v) = 0 by rw [hv, dotProduct_zero],
          show t ^ 2 * quadForm G_cong w + 2 * t * 1 * 0 + 1 ^ 2 * 0 = t ^ 2 * quadForm G_cong w by ring,
          show t ^ 2 * quadForm E w + 2 * t * 1 * (w ⬝ᵥ (E *ᵥ v)) + 1 ^ 2 * 0 =
            t ^ 2 * quadForm E w + b * t by dsimp [b]; ring] at ht
        have hε := (mul_le_mul_of_nonneg_right (le_abs_self ε) (mul_nonneg (sq_nonneg t) hGw_nn)).trans_eq
          (by ring : |ε| * (t ^ 2 * quadForm G_cong w) = |ε| * quadForm G_cong w * t ^ 2)
        have htri := abs_sub (t ^ 2 * quadForm E w + b * t) (t ^ 2 * quadForm E w)
        rw [add_sub_cancel_left, abs_mul (t ^ 2) (quadForm E w), abs_of_nonneg (sq_nonneg t)] at htri
        dsimp [K]; linarith
      have hb0 : b = 0 := by
        by_contra hne
        have hK1 : 0 < K + 1 := by dsimp [K]; positivity
        let t : ℝ := |b| / (2 * (K + 1)); have ht_pos : 0 < t := div_pos (abs_pos.mpr hne) (by positivity)
        have h1 := hbt t; rw [abs_mul, abs_of_pos ht_pos, sq, ← mul_assoc] at h1
        have h2 := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h1 ht_pos) (by positivity : 0 ≤ 2 * (K + 1))
        rw [show K * t * (2 * (K + 1)) = K * |b| by dsimp [t]; field_simp [hK1.ne']] at h2
        nlinarith [abs_pos.mpr hne]
      dsimp [b] at hb0; linarith
    exact (dot_self_eq_zero_iff (E *ᵥ v)).mp (horth (E *ᵥ v))
  have hdet_sum : (G_cong + E).det = 0 := by
    have hprod0 : ∏ i : Fin r, hG_psd.isHermitian.eigenvalues i = 0 := by
      simpa [hdet0] using hG_psd.isHermitian.det_eq_prod_eigenvalues.symm
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
    let v := (hG_psd.isHermitian.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := fun h0 => by
      have hs := eigvec_dot_self hG_psd.isHermitian i; change v ⬝ᵥ v = 1 at hs
      rw [h0, dotProduct_zero] at hs; exact zero_ne_one hs
    have hv0 : G_cong *ᵥ v = 0 := by simpa [v, hi] using hG_psd.isHermitian.mulVec_eigenvectorBasis i
    by_contra hne; exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hne
      (by rw [Matrix.add_mulVec, hv0, hker v hv0, add_zero]))
  refine ⟨hker, hdet_sum, fun hε => ⟨?_, fun hPD => by linarith [hPD.det_pos, hdet_sum]⟩⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hG_psd.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr hE_sym)) fun u => ?_
  have hGu : 0 ≤ quadForm G_cong u := by simpa [quadForm] using hG_psd.dotProduct_mulVec_nonneg u
  have hEu := (abs_le.mp (hrel u)).1; change 0 ≤ quadForm (G_cong + E) u; rw [quadForm_add]; nlinarith

/-- **Thm L3 (`S3-GR-2` fixed)**: Arbitrary-Rank & Corank Constructive Metric Birth Floor
(Zero Square Roots, allows `Λ_pos = 0`). -/
theorem constructive_metric_birth_schur_floor_general_r {r : ℕ}
    (G_cong E_birth E_err : Matrix (Fin r) (Fin r) ℝ)
    (hG_sym : G_cong.IsSymm) (hE_psd : E_birth.PosSemidef) (hErr_sym : E_err.IsSymm)
    {lam_pos Λ_pos μ_birth ε_abs : ℝ}
    (hlam : 0 < lam_pos) (hΛ : 0 ≤ Λ_pos) (hμ : 0 < μ_birth) (hε : 0 ≤ ε_abs)
    (hsplit : ∀ u : Fin r → ℝ, ∃ u_par u_perp : Fin r → ℝ,
      u = u_par + u_perp ∧ u_par ⬝ᵥ u_perp = 0 ∧ G_cong *ᵥ u_perp = 0 ∧
      lam_pos * (u_par ⬝ᵥ u_par) ≤ quadForm G_cong u_par ∧
      quadForm E_birth u_par ≤ Λ_pos * (u_par ⬝ᵥ u_par))
    (hE_perp : ∀ v : Fin r → ℝ, G_cong *ᵥ v = 0 → μ_birth * (v ⬝ᵥ v) ≤ quadForm E_birth v)
    (hErr_bound : ∀ u : Fin r → ℝ, |quadForm E_err u| ≤ ε_abs * (u ⬝ᵥ u))
    (hHorizon : ε_abs * (lam_pos + Λ_pos) < μ_birth * (lam_pos - ε_abs)) :
    let δ_birth : ℝ := (lam_pos * μ_birth) / (lam_pos + Λ_pos + μ_birth) - ε_abs
    0 < δ_birth ∧ (∀ u : Fin r → ℝ, δ_birth * (u ⬝ᵥ u) ≤ quadForm (G_cong + E_birth + E_err) u) ∧
    (G_cong + E_birth + E_err).PosDef := by
  dsimp only; have _ := hΛ; have _ := hε
  have hq_pos : 0 < lam_pos + Λ_pos + μ_birth := by linarith
  have hδ_pos : 0 < (lam_pos * μ_birth) / (lam_pos + Λ_pos + μ_birth) - ε_abs := by
    rw [sub_pos, lt_div_iff₀ hq_pos]; linarith
  have hFloor : ∀ u : Fin r → ℝ,
      ((lam_pos * μ_birth) / (lam_pos + Λ_pos + μ_birth) - ε_abs) * (u ⬝ᵥ u) ≤
        quadForm (G_cong + E_birth + E_err) u := fun u => by
    obtain ⟨u_par, u_perp, rfl, h_orth, h_ker, hG_par, hE_par⟩ := hsplit u
    set p : ℝ := Λ_pos + μ_birth; set q : ℝ := lam_pos + Λ_pos + μ_birth
    have hpq_pos : 0 < p * q := mul_pos (by linarith) hq_pos
    have hE_sym : E_birth.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE_psd.isHermitian
    have h_norm : (u_par + u_perp) ⬝ᵥ (u_par + u_perp) = u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, h_orth, dotProduct_comm u_perp u_par, h_orth]; ring
    have hG_eq : quadForm G_cong (u_par + u_perp) = quadForm G_cong u_par := by
      have h1 := quadForm_bilin hG_sym 1 1 u_par u_perp; simp only [one_smul, one_pow, one_mul, mul_one] at h1
      rw [h1, show u_par ⬝ᵥ (G_cong *ᵥ u_perp) = 0 by rw [h_ker, dotProduct_zero],
        show quadForm G_cong u_perp = 0 by simp [quadForm, h_ker]]; ring
    have hE_exp : quadForm E_birth (u_par + u_perp) =
        quadForm E_birth u_par + 2 * (u_par ⬝ᵥ (E_birth *ᵥ u_perp)) + quadForm E_birth u_perp := by
      simpa only [one_smul, one_pow, one_mul, mul_one] using quadForm_bilin hE_sym 1 1 u_par u_perp
    have hE_cs : 0 ≤ q ^ 2 * quadForm E_birth u_par +
        2 * p * q * (u_par ⬝ᵥ (E_birth *ᵥ u_perp)) + p ^ 2 * quadForm E_birth u_perp := by
      have heq := quadForm_bilin hE_sym q p u_par u_perp; rw [show 2 * q * p = 2 * p * q by ring] at heq
      rw [← heq]; simpa [quadForm, star_trivial] using hE_psd.dotProduct_mulVec_nonneg (q • u_par + p • u_perp)
    have h_sum_pq : p * lam_pos * μ_birth * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp) ≤
        p * q * (quadForm G_cong (u_par + u_perp) + quadForm E_birth (u_par + u_perp)) := by
      have h1 : 0 ≤ p * q * (quadForm G_cong u_par - lam_pos * (u_par ⬝ᵥ u_par)) :=
        mul_nonneg hpq_pos.le (sub_nonneg.mpr hG_par)
      have h2 : 0 ≤ (q ^ 2 - p * q) * (Λ_pos * (u_par ⬝ᵥ u_par) - quadForm E_birth u_par) :=
        mul_nonneg (by dsimp [p, q]; nlinarith) (sub_nonneg.mpr hE_par)
      have h3 : 0 ≤ (p * q - p ^ 2) * (quadForm E_birth u_perp - μ_birth * (u_perp ⬝ᵥ u_perp)) :=
        mul_nonneg (by dsimp [p, q]; nlinarith) (sub_nonneg.mpr (hE_perp u_perp h_ker))
      have h4 : 0 ≤ (q - p) * lam_pos * μ_birth * (u_par ⬝ᵥ u_par) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [p, q]; linarith) hlam.le) hμ.le)
          (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      have hid : p * q * (quadForm G_cong (u_par + u_perp) + quadForm E_birth (u_par + u_perp)) -
          p * lam_pos * μ_birth * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp) =
          p * q * (quadForm G_cong u_par - lam_pos * (u_par ⬝ᵥ u_par)) +
          (q ^ 2 - p * q) * (Λ_pos * (u_par ⬝ᵥ u_par) - quadForm E_birth u_par) +
          (p * q - p ^ 2) * (quadForm E_birth u_perp - μ_birth * (u_perp ⬝ᵥ u_perp)) +
          (q - p) * lam_pos * μ_birth * (u_par ⬝ᵥ u_par) +
          (q ^ 2 * quadForm E_birth u_par + 2 * p * q * (u_par ⬝ᵥ (E_birth *ᵥ u_perp)) +
            p ^ 2 * quadForm E_birth u_perp) := by
        rw [hG_eq, hE_exp]; dsimp [p, q]; ring
      linarith
    have hGE_lb : (lam_pos * μ_birth / q) * ((u_par + u_perp) ⬝ᵥ (u_par + u_perp)) ≤
        quadForm (G_cong + E_birth) (u_par + u_perp) := by
      rw [quadForm_add, h_norm]; refine le_of_mul_le_mul_left ?_ hpq_pos
      calc p * q * ((lam_pos * μ_birth / q) * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp))
          = p * lam_pos * μ_birth * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp) := by field_simp [hq_pos.ne']
        _ ≤ p * q * (quadForm G_cong (u_par + u_perp) + quadForm E_birth (u_par + u_perp)) := h_sum_pq
    have hErr := (abs_le.mp (hErr_bound (u_par + u_perp))).1; rw [quadForm_add]; linarith
  refine ⟨hδ_pos, hFloor, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr hG_sym).add hE_psd.isHermitian |>.add
      (Matrix.isHermitian_iff_isSymm.mpr hErr_sym)
  · have hpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h0 => hu ((dot_self_eq_zero_iff u).mp h0.symm)
    simpa [quadForm] using lt_of_lt_of_le (mul_pos hδ_pos hpos) (hFloor u)

end
end
end Paper.JetRelativity.TrappedSurfaceHorizon
