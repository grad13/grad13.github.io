module

public import Paper.Library.Common.LinearAlgebra
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# SelfAlignmentClosure.Core: Frobenius/Gram Algebra & Borel Schur Invariance
-/

@[expose] public section
namespace Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra
noncomputable section
set_option autoImplicit false

/-! ## Shared Matrix, Frobenius & Spectral Primitives -/
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i : Fin m, ∑ j : Fin n, A i j * B i j
def gram {m : ℕ} {ι : Type*} [Fintype ι] (X : Matrix (Fin m) ι ℝ) : Matrix ι ι ℝ := Xᵀ * X
def pairing {m : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : Matrix (Fin m) ι₁ ℝ) (Y : Matrix (Fin m) ι₂ ℝ) : Matrix ι₁ ι₂ ℝ := Xᵀ * Y
def quadForm {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u)
def RelLower {ι : Type*} [Fintype ι] (G₁ G₂ : Matrix ι ι ℝ) (ρ : ℝ) : Prop :=
  ∀ u : ι → ℝ, ρ * quadForm G₁ u ≤ quadForm G₂ u

lemma frobInner_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobInner A A = frobSq A := by simp only [frobInner, frobSq, sq]
lemma frobInner_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : frobInner A B = frobInner B A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma frobInner_sub_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) : frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp only [frobInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma frobInner_sq_le_mul_frobSq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (frobInner A B) ^ 2 ≤ frobSq A * frobSq B := by
  simpa [frobInner, frobSq, Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin m × Fin n)) (fun p : Fin m × Fin n => A p.1 p.2) (fun p : Fin m × Fin n => B p.1 p.2)
lemma frobInner_mul_left {N r C : ℕ}
    (U : Matrix (Fin N) (Fin r) ℝ) (X : Matrix (Fin r) (Fin C) ℝ) (Y : Matrix (Fin N) (Fin C) ℝ) :
    frobInner (U * X) Y = frobInner X (Uᵀ * Y) := by
  calc frobInner (U * X) Y
      = ∑ c : Fin C, ∑ i : Fin N, ∑ a : Fin r, (U i a * X a c) * Y i c := by
          unfold frobInner; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ c : Fin C, ∑ a : Fin r, ∑ i : Fin N, X a c * (U i a * Y i c) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring)
    _ = frobInner X (Uᵀ * Y) := by
          unfold frobInner; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]; exact Finset.sum_comm
lemma frobSq_add_of_orthog {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (horth : frobInner A B = 0) : frobSq (A + B) = frobSq A + frobSq B := by
  have hexp : frobSq (A + B) = frobSq A + frobSq B + 2 * frobInner A B := by
    simp only [frobSq, frobInner, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linarith
lemma frobSq_isometry_of_gram_one {N r C : ℕ}
    (U : Matrix (Fin N) (Fin r) ℝ) (hU : Uᵀ * U = 1) (X : Matrix (Fin r) (Fin C) ℝ) :
    frobSq (U * X) = frobSq X := by
  rw [← frobInner_self, frobInner_mul_left, ← Matrix.mul_assoc, hU, Matrix.one_mul, frobInner_self]
lemma rev_triangle_frobSq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : frobSq B ≤ θ ^ 2 * frobSq A) :
    (1 - θ) ^ 2 * frobSq A ≤ frobSq (A - B) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · have hB0 : ∀ i j, B i j = 0 := fun i j => sq_eq_zero_iff.mp <| le_antisymm
      (((Finset.single_le_sum (fun b _ => sq_nonneg (B i b)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (B a b))
          (Finset.mem_univ i))).trans (by simpa [frobSq] using hB)) (sq_nonneg _)
    simp [show B = 0 from Matrix.ext fun i j => hB0 i j]
  · have hident : θ * (frobSq (A - B) - (1 - θ) ^ 2 * frobSq A) =
        frobSq (θ • A - B) + (1 - θ) * (θ ^ 2 * frobSq A - frobSq B) := by
      simp only [frobSq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    linarith [nonneg_of_mul_nonneg_right (hident.symm ▸
      add_nonneg (frobSq_nonneg _) (mul_nonneg (by linarith) (by linarith))) hθpos]
private lemma gram_isHermitian {m : ℕ} {ι : Type*} [Fintype ι] (X : Matrix (Fin m) ι ℝ) :
    (gram X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])
private lemma gram_posSemidef {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin m) ι ℝ) : (gram X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian X) fun u => ?_
  rw [gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((X *ᵥ u) i)
lemma posSemidef_det_nonneg {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosSemidef) : 0 ≤ G.det := by
  rw [show G.det = ∏ i : Fin r, hG.isHermitian.eigenvalues i by simpa using hG.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun i _ => hG.eigenvalues_nonneg i
private lemma posDef_det_pos {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) : 0 < G.det := by
  rw [show G.det = ∏ i : Fin r, hG.isHermitian.eigenvalues i by simpa using hG.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ => hG.eigenvalues_pos i
lemma det_eq_zero_of_mulVec_eq_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    {u : Fin r → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) : M.det = 0 := by
  by_contra hdet; exact hu (by rw [← Matrix.one_mulVec u,
    ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero])
lemma under_capacity_exists_kernel_vec {m r : ℕ} (hcap : m < r)
    (M : Matrix (Fin m) (Fin r) ℝ) : ∃ u : Fin r → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  have hnot : ¬ Function.Injective M.mulVecLin := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle; omega
  rw [Function.Injective] at hnot; push Not at hnot; rcases hnot with ⟨u, v, huv_eq, huv_ne⟩
  exact ⟨u - v, sub_ne_zero.mpr huv_ne,
    by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using huv_eq⟩

/-! ## Section 1 — Master Theorem A: Multi-Stage Block-Borel & Schur-Complement Invariance -/
def blockCols {m r₁ r₂ : ℕ} (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    Matrix (Fin m) (Fin r₁ ⊕ Fin r₂) ℝ := Matrix.of fun j s => Sum.elim (C₁ j) (C₂ j) s
def schurFine {m r₁ r₂ : ℕ} (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    Matrix (Fin r₂) (Fin r₂) ℝ := gram C₂ - (pairing C₁ C₂)ᵀ * (gram C₁)⁻¹ * pairing C₁ C₂
def orthoFine {m r₁ r₂ : ℕ} (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    Matrix (Fin m) (Fin r₂) ℝ := C₂ - C₁ * (gram C₁)⁻¹ * pairing C₁ C₂

private lemma gram_blockCols_eq_fromBlocks {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    gram (blockCols C₁ C₂) = Matrix.fromBlocks (gram C₁) (pairing C₁ C₂) (pairing C₁ C₂)ᵀ (gram C₂) := by
  ext s₁ s₂; cases s₁ <;> cases s₂ <;> simp [gram, pairing, blockCols, Matrix.mul_apply, Matrix.fromBlocks]
private lemma blockCols_orthoFine_mul_upper {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) :
    blockCols C₁ (orthoFine C₁ C₂) *
      Matrix.fromBlocks (1 : Matrix (Fin r₁) (Fin r₁) ℝ) ((gram C₁)⁻¹ * pairing C₁ C₂)
        (0 : Matrix (Fin r₂) (Fin r₁) ℝ) (1 : Matrix (Fin r₂) (Fin r₂) ℝ) = blockCols C₁ C₂ := by
  ext j s; cases s with
  | inl a => simp [blockCols, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
  | inr b =>
    simp only [blockCols, orthoFine, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
      Sum.elim_inl, Sum.elim_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Matrix.of_apply]
    have hmul : ∑ a₁ : Fin r₁, C₁ j a₁ * ∑ k : Fin r₁, (gram C₁)⁻¹ a₁ k * pairing C₁ C₂ k b =
        ∑ k : Fin r₁, (∑ a₁ : Fin r₁, C₁ j a₁ * (gram C₁)⁻¹ a₁ k) * pairing C₁ C₂ k b := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    linarith

/-- **Orthogonalized Fine-Stage Gram, PSD & Block-`PosDef` Equivalence (`0-P10`)**. -/
theorem orthoFine_orthog_and_gram {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) (hG₁ : (gram C₁).PosDef) :
    pairing C₁ (orthoFine C₁ C₂) = 0 ∧ gram (orthoFine C₁ C₂) = schurFine C₁ C₂ ∧
      (schurFine C₁ C₂).PosSemidef ∧ ((schurFine C₁ C₂).PosDef ↔ (gram (blockCols C₁ C₂)).PosDef) := by
  have huG₁ : IsUnit (gram C₁).det := isUnit_iff_ne_zero.mpr (posDef_det_pos hG₁).ne'
  have hOrth : pairing C₁ (orthoFine C₁ C₂) = 0 := by
    unfold pairing orthoFine
    rw [Matrix.mul_sub, ← Matrix.mul_assoc C₁ᵀ (C₁ * (gram C₁)⁻¹), ← Matrix.mul_assoc C₁ᵀ C₁]
    change C₁ᵀ * C₂ - gram C₁ * (gram C₁)⁻¹ * (C₁ᵀ * C₂) = 0
    rw [Matrix.mul_nonsing_inv (gram C₁) huG₁, Matrix.one_mul, sub_self]
  have hGram : gram (orthoFine C₁ C₂) = schurFine C₁ C₂ := by
    have hZ : (C₁ * (gram C₁)⁻¹ * pairing C₁ C₂)ᵀ * orthoFine C₁ C₂ = 0 := by
      rw [Matrix.mul_assoc C₁, Matrix.transpose_mul, Matrix.mul_assoc]
      change ((gram C₁)⁻¹ * pairing C₁ C₂)ᵀ * pairing C₁ (orthoFine C₁ C₂) = 0; rw [hOrth, Matrix.mul_zero]
    calc gram (orthoFine C₁ C₂) = C₂ᵀ * orthoFine C₁ C₂ := by
          change (C₂ - C₁ * (gram C₁)⁻¹ * pairing C₁ C₂)ᵀ * orthoFine C₁ C₂ = _
          rw [Matrix.transpose_sub, Matrix.sub_mul, hZ, sub_zero]
      _ = schurFine C₁ C₂ := by
          unfold orthoFine schurFine gram pairing
          simp only [Matrix.mul_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hPSD : (schurFine C₁ C₂).PosSemidef := hGram ▸ gram_posSemidef (orthoFine C₁ C₂)
  let M : Matrix (Fin r₁) (Fin r₂) ℝ := (gram C₁)⁻¹ * pairing C₁ C₂
  let U : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ := Matrix.fromBlocks 1 M 0 1
  let U_inv : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ := Matrix.fromBlocks 1 (-M) 0 1
  have hU_inv : U_inv * U = 1 ∧ U * U_inv = 1 := ⟨by simp [U, U_inv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one], by simp [U, U_inv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩
  let D : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ := Matrix.fromBlocks (gram C₁) 0 0 (schurFine C₁ C₂)
  have hCong : gram (blockCols C₁ C₂) = Uᵀ * D * U := by
    calc gram (blockCols C₁ C₂) = Uᵀ * gram (blockCols C₁ (orthoFine C₁ C₂)) * U := by nth_rw 1 [← blockCols_orthoFine_mul_upper C₁ C₂]; simp [U, M, gram, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * D * U := by rw [gram_blockCols_eq_fromBlocks, hOrth, hGram, Matrix.transpose_zero]
  have hQuadD : ∀ w : Fin r₁ ⊕ Fin r₂ → ℝ, w ⬝ᵥ (D *ᵥ w) =
      (w ∘ Sum.inl) ⬝ᵥ (gram C₁ *ᵥ (w ∘ Sum.inl)) + (w ∘ Sum.inr) ⬝ᵥ (schurFine C₁ C₂ *ᵥ (w ∘ Sum.inr)) := fun w => by
    have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by ext s; cases s <;> rfl
    nth_rw 2 [← hw]; simp [D, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply]
  refine ⟨hOrth, hGram, hPSD, ⟨fun hS => ?_, fun hB => ?_⟩⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian _) fun z hz => ?_
    simp only [star_trivial]
    have hUz : U *ᵥ z ≠ 0 := fun h0 => hz (by rw [← Matrix.one_mulVec z, ← hU_inv.1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
    rw [hCong, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hQuadD]
    by_cases h1 : (U *ᵥ z) ∘ Sum.inl = 0
    · have h2 : (U *ᵥ z) ∘ Sum.inr ≠ 0 := fun h2 => hUz <| funext fun s => by
        cases s with | inl a => exact congrFun h1 a | inr b => exact congrFun h2 b
      simpa [h1] using hS.dotProduct_mulVec_pos h2
    · exact add_pos_of_pos_of_nonneg (hG₁.dotProduct_mulVec_pos h1) (hPSD.dotProduct_mulVec_nonneg _)
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian fun u₂ hu₂ => ?_
    simp only [star_trivial]
    let w : Fin r₁ ⊕ Fin r₂ → ℝ := Sum.elim 0 u₂
    let z : Fin r₁ ⊕ Fin r₂ → ℝ := U_inv *ᵥ w
    have hw_ne : w ≠ 0 := fun h0 => hu₂ <| funext fun b => congrFun h0 (Sum.inr b)
    have hUz : U *ᵥ z = w := by dsimp [z]; rw [Matrix.mulVec_mulVec, hU_inv.2, Matrix.one_mulVec]
    have hz_ne : z ≠ 0 := fun h0 => hw_ne (by rw [← hUz, h0, Matrix.mulVec_zero])
    have hpos := hB.dotProduct_mulVec_pos hz_ne; simp only [star_trivial] at hpos
    rw [hCong, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hUz, hQuadD] at hpos
    simpa [w] using hpos

/-- **Block-Gram Schur Determinant Factorization (`0-P10`)**: `det(gram [C₁ | C₂]) = det G₁₁ · det G_{2|1}`. -/
theorem block_gram_det_eq_mul_schurFine {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ) (hG₁ : (gram C₁).PosDef) :
    gram (blockCols C₁ C₂) = Matrix.fromBlocks (gram C₁) (pairing C₁ C₂) (pairing C₁ C₂)ᵀ (gram C₂) ∧
      (gram (blockCols C₁ C₂)).det = (gram C₁).det * (schurFine C₁ C₂).det := by
  obtain ⟨hOrth, hGram, _, _⟩ := orthoFine_orthog_and_gram C₁ C₂ hG₁
  let U : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ := Matrix.fromBlocks 1 ((gram C₁)⁻¹ * pairing C₁ C₂) 0 1
  have hCong : gram (blockCols C₁ C₂) = Uᵀ * Matrix.fromBlocks (gram C₁) 0 0 (schurFine C₁ C₂) * U := by
    calc gram (blockCols C₁ C₂) = Uᵀ * gram (blockCols C₁ (orthoFine C₁ C₂)) * U := by nth_rw 1 [← blockCols_orthoFine_mul_upper C₁ C₂]; simp [U, gram, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * Matrix.fromBlocks (gram C₁) 0 0 (schurFine C₁ C₂) * U := by rw [gram_blockCols_eq_fromBlocks, hOrth, hGram, Matrix.transpose_zero]
  refine ⟨gram_blockCols_eq_fromBlocks C₁ C₂, ?_⟩
  rw [hCong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, show U.det = 1 by simp [U], Matrix.det_fromBlocks_zero₂₁]; ring

/-- **Master Theorem A — Multi-Stage Block-Borel & Schur-Complement Invariance (`0-P10`)**:
Under `C₁' = C₁ * A₁` (`det A₁ ≠ 0`) and `C₂' = C₁ * S + C₂ * A₂`, an **arbitrary** inter-stage shear
`S : Matrix (Fin r₁) (Fin r₂) ℝ` cancels **identically** from `orthoFine`, `schurFine`, and `det(gram [C₁'|C₂'])`. -/
theorem multi_stage_borel_schur_invariance {m r₁ r₂ : ℕ}
    (C₁ : Matrix (Fin m) (Fin r₁) ℝ) (C₂ : Matrix (Fin m) (Fin r₂) ℝ)
    (A₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (A₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (S : Matrix (Fin r₁) (Fin r₂) ℝ) (hG₁ : (gram C₁).PosDef) (hA₁ : A₁.det ≠ 0) :
    let C₁' := C₁ * A₁
    let C₂' := C₁ * S + C₂ * A₂
    (gram C₁').PosDef ∧ orthoFine C₁' C₂' = orthoFine C₁ C₂ * A₂ ∧
      schurFine C₁' C₂' = A₂ᵀ * schurFine C₁ C₂ * A₂ ∧
      (schurFine C₁' C₂').det = A₂.det ^ 2 * (schurFine C₁ C₂).det ∧
      (gram (blockCols C₁' C₂')).det = A₁.det ^ 2 * A₂.det ^ 2 * (gram (blockCols C₁ C₂)).det := by
  intro C₁' C₂'
  have huA₁ : IsUnit A₁.det := isUnit_iff_ne_zero.mpr hA₁
  have huA₁T : IsUnit A₁ᵀ.det := by simpa [Matrix.det_transpose] using huA₁
  have huG₁ : IsUnit (gram C₁).det := isUnit_iff_ne_zero.mpr (posDef_det_pos hG₁).ne'
  have hGramC₁' : gram C₁' = A₁ᵀ * gram C₁ * A₁ := by simp [C₁', gram, Matrix.transpose_mul, Matrix.mul_assoc]
  have hG₁' : (gram C₁').PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian C₁') fun u hu => by
    simp only [star_trivial]
    have hAu : A₁ *ᵥ u ≠ 0 := fun h0 => hu (by
      rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul A₁ huA₁, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
    rw [hGramC₁', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa [star_trivial] using hG₁.dotProduct_mulVec_pos hAu
  have huG₁' : IsUnit (gram C₁').det := isUnit_iff_ne_zero.mpr (posDef_det_pos hG₁').ne'
  have hInv : (gram C₁')⁻¹ = A₁⁻¹ * (gram C₁)⁻¹ * (A₁ᵀ)⁻¹ := by
    have hR : gram C₁' * (A₁⁻¹ * (gram C₁)⁻¹ * (A₁ᵀ)⁻¹) = 1 := by
      calc gram C₁' * (A₁⁻¹ * (gram C₁)⁻¹ * (A₁ᵀ)⁻¹)
          = A₁ᵀ * gram C₁ * (A₁ * A₁⁻¹) * (gram C₁)⁻¹ * (A₁ᵀ)⁻¹ := by rw [hGramC₁']; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv A₁ huA₁, Matrix.mul_one, Matrix.mul_assoc A₁ᵀ,
                      Matrix.mul_nonsing_inv (gram C₁) huG₁, Matrix.mul_one, Matrix.mul_nonsing_inv A₁ᵀ huA₁T]
    calc (gram C₁')⁻¹ = (gram C₁')⁻¹ * (gram C₁' * (A₁⁻¹ * (gram C₁)⁻¹ * (A₁ᵀ)⁻¹)) := by rw [hR, Matrix.mul_one]
      _ = A₁⁻¹ * (gram C₁)⁻¹ * (A₁ᵀ)⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (gram C₁') huG₁', Matrix.one_mul]
  have hProj : C₁' * (gram C₁')⁻¹ * C₁'ᵀ = C₁ * (gram C₁)⁻¹ * C₁ᵀ := by
    calc C₁' * (gram C₁')⁻¹ * C₁'ᵀ = C₁ * (A₁ * A₁⁻¹) * (gram C₁)⁻¹ * ((A₁ᵀ)⁻¹ * A₁ᵀ) * C₁ᵀ := by simp only [C₁', hInv, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C₁ * (gram C₁)⁻¹ * C₁ᵀ := by rw [Matrix.mul_nonsing_inv A₁ huA₁, Matrix.mul_one, Matrix.nonsing_inv_mul A₁ᵀ huA₁T, Matrix.mul_one]
  have hProjC₁ : (C₁ * (gram C₁)⁻¹ * C₁ᵀ) * C₁ = C₁ := by
    rw [Matrix.mul_assoc _ C₁ᵀ C₁]; change C₁ * (gram C₁)⁻¹ * gram C₁ = C₁
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (gram C₁) huG₁, Matrix.mul_one]
  have hOrthoEq : orthoFine C₁' C₂' = orthoFine C₁ C₂ * A₂ := by
    unfold orthoFine pairing; rw [← Matrix.mul_assoc (C₁' * (gram C₁')⁻¹) C₁'ᵀ C₂', hProj]
    dsimp [C₂']; rw [Matrix.mul_add, ← Matrix.mul_assoc (C₁ * (gram C₁)⁻¹ * C₁ᵀ) C₁ S, hProjC₁,
      ← Matrix.mul_assoc (C₁ * (gram C₁)⁻¹ * C₁ᵀ) C₂ A₂, Matrix.sub_mul,
      ← Matrix.mul_assoc (C₁ * (gram C₁)⁻¹) C₁ᵀ C₂]; abel
  have hSchurEq : schurFine C₁' C₂' = A₂ᵀ * schurFine C₁ C₂ * A₂ := by
    rw [← (orthoFine_orthog_and_gram C₁' C₂' hG₁').2.1, hOrthoEq, ← (orthoFine_orthog_and_gram C₁ C₂ hG₁).2.1]; simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSchurDet : (schurFine C₁' C₂').det = A₂.det ^ 2 * (schurFine C₁ C₂).det := by
    rw [hSchurEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hBlockDet : (gram (blockCols C₁' C₂')).det = A₁.det ^ 2 * A₂.det ^ 2 * (gram (blockCols C₁ C₂)).det := by
    rw [(block_gram_det_eq_mul_schurFine C₁' C₂' hG₁').2, (block_gram_det_eq_mul_schurFine C₁ C₂ hG₁).2,
      hSchurDet, hGramC₁', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  exact ⟨hG₁', hOrthoEq, hSchurEq, hSchurDet, hBlockDet⟩

end
end Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
