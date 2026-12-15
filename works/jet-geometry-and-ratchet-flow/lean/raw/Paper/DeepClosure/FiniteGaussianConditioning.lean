module

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Paper.DeepClosure.FiniteGaussianConditioning — Finite-`m` Two-Sided Projection & Onsager Algebra

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, `0` P10 reach,
standard 3 axioms only) of the exact finite-dimensional projection algebra underlying Attack
Vector 2 (Theorems 1.1, 1.2, and 1.3(2)):
- `twoSidedCondMat`: two-sided subspace-conditioned matrix reconstructed from right observations
  `A = W Q_V` and left observations `B = Wᵀ Q_U` along column-orthonormal frames `(Q_V, Q_U)`
  (handling arbitrary `m, k₁, k₂ : ℕ`, including `k₁ = 0` or `k₂ = 0`, with zero `0 × 0` inverse
  degeneracy).
- `two_sided_proj_orthogonal_decomp`: exact four-block decomposition
  `W = W_cond + Π_U^⊥ W Π_V^⊥`, observation reproduction `(W_cond Q_V = W Q_V, W_condᵀ Q_U = Wᵀ Q_U)`,
  residual nullspace annihilation, Frobenius inner-product orthogonality
  `Tr(W_condᵀ (Π_U^⊥ M Π_V^⊥)) = 0`, and exact three-term query split
  `W h = W_cond (Π_V h) + Q_U (Wᵀ Q_U)ᵀ (Π_V^⊥ h) + Π_U^⊥ W (Π_V^⊥ h)`.
- `gram_schmidt_onsager_cancellation`: exact cancellation of `(Vᵀ V)⁻¹` ill-conditioning under any
  invertible Gram–Schmidt triangular/change-of-basis factor `V = Q_V R` (`IsUnit R.det`),
  `A (Vᵀ V)⁻¹ Vᵀ = W Q_V Q_Vᵀ` and `(A (Vᵀ V)⁻¹ Vᵀ) h = ∑_r ⟨q_r, h⟩ (W q_r)`.
-/

namespace Paper.DeepClosure

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Orthogonal projector `Π_Q = Q Qᵀ` onto the column space of a column-orthonormal matrix `Q`. -/
def colOrthProj {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Q * Qᵀ

/-- Complementary orthogonal projector `Π_Q^⊥ = I_m - Q Qᵀ`. -/
def colOrthProjPerp {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - colOrthProj Q

/-- Two-sided conditioned matrix reconstructed from right observations `A = W Q_V` and left
observations `B = Wᵀ Q_U` along column-orthonormal frames `Q_V` (`m × k₁`) and `Q_U` (`m × k₂`):
`W_cond(A, B) = A Q_Vᵀ + Q_U Bᵀ - Q_U (Q_Uᵀ A) Q_Vᵀ`. -/
def twoSidedCondMat {m k1 k2 : ℕ}
    (QV : Matrix (Fin m) (Fin k1) ℝ) (QU : Matrix (Fin m) (Fin k2) ℝ)
    (A : Matrix (Fin m) (Fin k1) ℝ) (B : Matrix (Fin m) (Fin k2) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * QVᵀ + QU * Bᵀ - QU * (QUᵀ * A) * QVᵀ

private lemma colOrthProj_transpose {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) :
    (colOrthProj Q)ᵀ = colOrthProj Q := by
  simp [colOrthProj, Matrix.transpose_mul]

private lemma colOrthProjPerp_transpose {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) :
    (colOrthProjPerp Q)ᵀ = colOrthProjPerp Q := by
  simp [colOrthProjPerp, Matrix.transpose_sub, colOrthProj_transpose]

private lemma colOrthProj_mul_basis {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProj Q * Q = Q := by
  calc colOrthProj Q * Q = Q * (Qᵀ * Q) := by simp [colOrthProj, Matrix.mul_assoc]
    _ = Q := by rw [hQ, Matrix.mul_one]

private lemma colOrthProjPerp_mul_basis {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProjPerp Q * Q = 0 := by
  simp [colOrthProjPerp, Matrix.sub_mul, colOrthProj_mul_basis hQ]

private lemma colOrthProj_idem {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProj Q * colOrthProj Q = colOrthProj Q := by
  calc colOrthProj Q * colOrthProj Q = (colOrthProj Q * Q) * Qᵀ := by
        simp [colOrthProj, Matrix.mul_assoc]
    _ = colOrthProj Q := by rw [colOrthProj_mul_basis hQ]; rfl

private lemma colOrthProj_mul_perp {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProj Q * colOrthProjPerp Q = 0 := by
  simp [colOrthProjPerp, Matrix.mul_sub, colOrthProj_idem hQ]

private lemma colOrthProjPerp_mul_proj {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProjPerp Q * colOrthProj Q = 0 := by
  simp [colOrthProjPerp, Matrix.sub_mul, colOrthProj_idem hQ]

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

/-- **Theorem 1.3(2) (Exact Elimination of `(Vᵀ V)⁻¹` Ill-Conditioning via Gram–Schmidt)**:
Whenever `V = Q_V R` with column-orthonormal `Q_V` (`Q_Vᵀ Q_V = I_{k₁}`), nonsingular factor `R`
(`IsUnit R.det`, covering every invertible upper-triangular Gram–Schmidt factor), and raw
observation matrix `A = W V`, the inverse `(Vᵀ V)⁻¹` cancels identically:
`A (Vᵀ V)⁻¹ Vᵀ = W Q_V Q_Vᵀ`, and for every query `h : Fin m → ℝ` and coordinate `i : Fin m`,
`((A (Vᵀ V)⁻¹ Vᵀ) h)_i = ∑_{r=1}^{k₁} ⟨q_r, h⟩ (W q_r)_i`. -/
theorem gram_schmidt_onsager_cancellation {m k1 : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (QV V A : Matrix (Fin m) (Fin k1) ℝ)
    (R : Matrix (Fin k1) (Fin k1) ℝ)
    (hQV : QVᵀ * QV = 1) (hR : IsUnit R.det)
    (hV : V = QV * R) (hA : A = W * V) :
    A * (Vᵀ * V)⁻¹ * Vᵀ = W * QV * QVᵀ ∧
    ∀ (h : Fin m → ℝ) (i : Fin m),
      ((A * (Vᵀ * V)⁻¹ * Vᵀ).mulVec h) i =
        ∑ r : Fin k1, (∑ j : Fin m, QV j r * h j) * (∑ j : Fin m, W i j * QV j r) := by
  have hRt : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose]; exact hR
  have hVtV : Vᵀ * V = Rᵀ * R := by
    calc Vᵀ * V = (Rᵀ * QVᵀ) * (QV * R) := by rw [hV, Matrix.transpose_mul]
      _ = Rᵀ * (QVᵀ * QV) * R := by simp [Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQV, Matrix.mul_one]
  have hRtR_det : IsUnit (Rᵀ * R).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact hR.mul hR
  have hRtR_right : (Rᵀ * R) * (R⁻¹ * (Rᵀ)⁻¹) = 1 := by
    calc (Rᵀ * R) * (R⁻¹ * (Rᵀ)⁻¹)
        = Rᵀ * (R * R⁻¹) * (Rᵀ)⁻¹ := by simp [Matrix.mul_assoc]
      _ = Rᵀ * (Rᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Rᵀ hRt
  have hRtR_inv : (Rᵀ * R)⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by
    calc (Rᵀ * R)⁻¹ = (Rᵀ * R)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Rᵀ * R)⁻¹ * ((Rᵀ * R) * (R⁻¹ * (Rᵀ)⁻¹)) := by rw [hRtR_right]
      _ = ((Rᵀ * R)⁻¹ * (Rᵀ * R)) * (R⁻¹ * (Rᵀ)⁻¹) := by simp [Matrix.mul_assoc]
      _ = R⁻¹ * (Rᵀ)⁻¹ := by rw [Matrix.nonsing_inv_mul (Rᵀ * R) hRtR_det, Matrix.one_mul]
  have hmat : A * (Vᵀ * V)⁻¹ * Vᵀ = W * QV * QVᵀ := by
    rw [hA, hVtV, hV, hRtR_inv, Matrix.transpose_mul]
    calc W * (QV * R) * (R⁻¹ * (Rᵀ)⁻¹) * (Rᵀ * QVᵀ)
        = W * QV * (R * R⁻¹) * ((Rᵀ)⁻¹ * Rᵀ) * QVᵀ := by simp [Matrix.mul_assoc]
      _ = W * QV * QVᵀ := by
          rw [Matrix.mul_nonsing_inv R hR, Matrix.nonsing_inv_mul Rᵀ hRt,
            Matrix.mul_one, Matrix.mul_one]
  refine ⟨hmat, ?_⟩
  intro h i
  rw [hmat, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end
end
end Paper.DeepClosure
