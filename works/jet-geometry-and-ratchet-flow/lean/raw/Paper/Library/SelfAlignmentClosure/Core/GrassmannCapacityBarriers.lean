module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# SelfAlignmentClosure.Core: Grassmann Alignment & Under-Capacity Barriers
-/

@[expose] public section
namespace Paper.Library.SelfAlignmentClosure.CoupledOptimizerSelfAlignment

open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Shared Matrix Primitives & Spectral Positivity Helpers -/
def quadForm {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u)
def RelLower {r : ℕ} (G₁ G₂ : Matrix (Fin r) (Fin r) ℝ) (ρ : ℝ) : Prop :=
  ∀ u : Fin r → ℝ, ρ * quadForm G₁ u ≤ quadForm G₂ u
def gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Xᵀ * X
def pairing {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Vᵀ * C
def areaDet {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) : ℝ := (pairing V C).det
def grassmannAlign {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  areaDet V C ^ 2 / ((gram V).det * (gram C).det)
def IsAntiTrappedGr {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) (ρ₀ δ_G δ_D : ℝ) : Prop :=
  (gram C).PosDef ∧ (gram V).PosDef ∧
    δ_G ≤ (gram C).det ∧ δ_D ≤ (gram V).det ∧ ρ₀ ≤ grassmannAlign V C

lemma gram_isHermitian {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : (gram X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])
lemma gram_smul {m r : ℕ} (a : ℝ) (X : Matrix (Fin m) (Fin r) ℝ) : gram (a • X) = a ^ 2 • gram X := by
  simp [gram, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
lemma quadForm_gram_eq_sum_sq {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (gram X) u = ∑ i : Fin m, (X.mulVec u i) ^ 2 := by
  unfold quadForm gram; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]
lemma quadForm_gram_nonneg {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    0 ≤ quadForm (gram X) u := (quadForm_gram_eq_sum_sq X u).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma dotProduct_self_nonneg {r : ℕ} (u : Fin r → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (u i)
lemma quadForm_congruence {r : ℕ} (S G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (Sᵀ * G * S) u = quadForm G (S *ᵥ u) := by
  unfold quadForm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
lemma det_eq_zero_of_mulVec_eq_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    {u : Fin r → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) : M.det = 0 := by
  by_contra hdet; exact hu (by rw [← Matrix.one_mulVec u,
    ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero])
lemma posDef_one {r : ℕ} : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
lemma posDef_det_pos {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) : 0 < G.det := by
  rw [show G.det = ∏ i : Fin r, hG.isHermitian.eigenvalues i by simpa using hG.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ => hG.eigenvalues_pos i
lemma relLower_posDef {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ) : G₂.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hG₂ fun u hu => by
    simpa [quadForm] using lt_of_lt_of_le (mul_pos hρ (hG₁.dotProduct_mulVec_pos hu)) (hrel u)

lemma posDef_spectral {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) :
    ∃ U : Matrix (Fin r) (Fin r) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U * diagonal hG.isHermitian.eigenvalues * Uᵀ = G := by
  let U : Matrix (Fin r) (Fin r) ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hs := hG.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
  change G = U * diagonal hG.isHermitian.eigenvalues * star U at hs
  exact ⟨U, by simpa [U, hstar] using Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary,
    by simpa [U, hstar] using Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary, (hstar ▸ hs).symm⟩

lemma posDef_whitening {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) :
    ∃ P : Matrix (Fin r) (Fin r) ℝ, Pᵀ * G * P = 1 ∧ G.det * P.det ^ 2 = 1 := by
  obtain ⟨U, hUtU, _, hspec⟩ := posDef_spectral hG
  let dInv : Fin r → ℝ := fun i => (Real.sqrt (hG.isHermitian.eigenvalues i))⁻¹
  let P : Matrix (Fin r) (Fin r) ℝ := U * diagonal dInv
  have hPGP : Pᵀ * G * P = 1 := by
    have hdiag : diagonal dInv * diagonal hG.isHermitian.eigenvalues * diagonal dInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg diagonal (funext fun i => ?_); have hp := hG.eigenvalues_pos i
      dsimp [dInv]; field_simp [(Real.sqrt_pos.mpr hp).ne']; exact (Real.sq_sqrt hp.le).symm
    nth_rw 1 [← hspec]; simp only [P, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, ← Matrix.mul_assoc Uᵀ U, hUtU,
      Matrix.one_mul, ← Matrix.mul_assoc, hdiag]
  exact ⟨P, hPGP, by simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq, mul_comm,
    mul_left_comm, mul_assoc] using congrArg Matrix.det hPGP⟩

lemma relLower_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 ≤ ρ) (hrel : RelLower G₁ G₂ ρ) :
    ρ ^ r * G₁.det ≤ G₂.det := by
  obtain ⟨P, hPGP, hG1P⟩ := posDef_whitening hG₁
  let M : Matrix (Fin r) (Fin r) ℝ := Pᵀ * G₂ * P
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    simp [M, Matrix.IsSymm, Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hG₂).eq, Matrix.mul_assoc]
  have hP_sq_pos : 0 < P.det ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun h0 =>
    zero_ne_one (by rw [← h0, mul_zero] at hG1P; exact hG1P)
  have heigM : ∀ i : Fin r, ρ ≤ hM.eigenvalues i := fun i => by
    have hq := hrel (P *ᵥ (hM.eigenvectorBasis i).ofLp)
    rw [← quadForm_congruence P G₁, hPGP, ← quadForm_congruence P G₂] at hq
    have hdot : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
      change @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i) = 1
      rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow]
    simpa [M, quadForm, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis i, dotProduct_smul,
      hdot, smul_eq_mul, mul_one] using hq
  have hpow_le : (ρ ^ r * G₁.det) * P.det ^ 2 ≤ G₂.det * P.det ^ 2 := by
    rw [mul_assoc, hG1P, mul_one, mul_comm G₂.det]
    exact (show ρ ^ r = ∏ _i : Fin r, ρ by simp).le.trans <|
      (Finset.prod_le_prod₀ (fun _ _ => hρ) (fun i _ => heigM i)).trans_eq <| by
        rw [show ∏ i : Fin r, hM.eigenvalues i = M.det by simpa using hM.det_eq_prod_eigenvalues.symm]
        simp [M, Matrix.det_mul, Matrix.det_transpose]; ring
  exact le_of_mul_le_mul_right hpow_le hP_sq_pos

/-! ## Section 1 — Honest Width-`m` Information Capacity Ceiling & Sufficient-Capacity Converse -/
/-- **Under-Capacity Kernel Existence (`m < r`)**: any `m × r` matrix with `m < r` has `C *ᵥ u = 0`. -/
theorem under_capacity_exists_kernel_vec {m r : ℕ} (hcap : m < r) (C : Matrix (Fin m) (Fin r) ℝ) :
    ∃ u : Fin r → ℝ, u ≠ 0 ∧ C *ᵥ u = 0 := by
  have hnot : ¬ Function.Injective C.mulVecLin := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle; omega
  rw [Function.Injective] at hnot; push Not at hnot; rcases hnot with ⟨u, v, huv_eq, huv_ne⟩
  exact ⟨u - v, sub_ne_zero.mpr huv_ne,
    by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using huv_eq⟩

/-- **Under-Capacity Determinant & Grassmannian Collapse (`m < r`)**. -/
theorem under_capacity_pairing_and_align_zero {m r : ℕ} (hcap : m < r)
    (V C : Matrix (Fin m) (Fin r) ℝ) :
    (gram C).det = 0 ∧ (gram V).det = 0 ∧ (pairing V C).det = 0 ∧ grassmannAlign V C = 0 := by
  obtain ⟨u, hu_ne, hCu⟩ := under_capacity_exists_kernel_vec hcap C
  obtain ⟨v, hv_ne, hVv⟩ := under_capacity_exists_kernel_vec hcap V
  have hdetC := det_eq_zero_of_mulVec_eq_zero (gram C) hu_ne
    (by rw [gram, ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero])
  have hdetV := det_eq_zero_of_mulVec_eq_zero (gram V) hv_ne
    (by rw [gram, ← Matrix.mulVec_mulVec, hVv, Matrix.mulVec_zero])
  have hdetP := det_eq_zero_of_mulVec_eq_zero (pairing V C) hu_ne
    (by rw [pairing, ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero])
  exact ⟨hdetC, hdetV, hdetP, by simp [grassmannAlign, areaDet, hdetP]⟩

/-- **Sufficient-Capacity Canonical Orthonormal Witness (`r ≤ m`)**. -/
theorem sufficient_capacity_canonical_witness {m r : ℕ} (hcap : r ≤ m) :
    ∃ C₀ : Matrix (Fin m) (Fin r) ℝ,
      gram C₀ = 1 ∧ (gram C₀).PosDef ∧ (pairing C₀ C₀).det = 1 ∧ grassmannAlign C₀ C₀ = 1 := by
  let C₀ : Matrix (Fin m) (Fin r) ℝ := fun j a => if j.1 = a.1 then 1 else 0
  have hgram : gram C₀ = 1 := by
    ext a b; let ja : Fin m := ⟨a.1, lt_of_lt_of_le a.2 hcap⟩
    rw [gram, Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ja]
    · change C₀ ja a * C₀ ja b = if a = b then 1 else 0; simp [C₀, ja, Fin.ext_iff]
    · intro j _ hne; change C₀ j a * C₀ j b = 0
      simp [C₀, show j.1 ≠ a.1 from fun h => hne (Fin.ext h)]
    · exact fun hmem => (hmem (Finset.mem_univ ja)).elim
  exact ⟨C₀, hgram, hgram ▸ posDef_one, by change (gram C₀).det = 1; rw [hgram, Matrix.det_one],
    by change (gram C₀).det ^ 2 / ((gram C₀).det * (gram C₀).det) = 1; simp [hgram]⟩

end
end Paper.Library.SelfAlignmentClosure.CoupledOptimizerSelfAlignment
