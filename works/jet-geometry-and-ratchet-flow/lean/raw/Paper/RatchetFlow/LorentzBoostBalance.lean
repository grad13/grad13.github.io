module

public import Mathlib.Tactic

/-!
# Paper.RatchetFlow.LorentzBoostBalance — Generalized Lorentzian Boost, Inter-Layer Balance & Dinh Trace Defect

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization at **full finite generality**
(arbitrary finite rank `r : ℕ`, arbitrary finite widths `m, m_in, m_mid, m_out, b : ℕ`,
0 `sorry`, 0 `admit`, 0 MVT / 0 P10, standard 3 axioms only):
1. **Arbitrary-Rank `r` Matrix Hyperbolic Boost Lorentz Cancellation**:
   `boost_lorentz_metric_cancellation` (`Bᵀ J B = diag(-G0⁻¹ + η² Rᵀ R, I_r - η² R G0 Rᵀ)`).
2. **Exact Arbitrary-Dimension Inter-Layer Matrix Balance Conservation**:
   `interlayer_matrix_balance_conservation`.
3. **Exact Dinh-Invariant Trace Alignment Defect**:
   `trace_gram_mul_sub_trace_sq_eq_commutator` and `trace_sq_le_trace_gram_mul`.
-/

namespace Paper.RatchetFlow.LorentzBoostBalance

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary-Rank `r` Matrix Hyperbolic Boost Lorentz Cancellation -/

/-- Inverse of a symmetric invertible `r × r` matrix is automatically symmetric. -/
lemma inv_transpose_eq_self {r : ℕ}
    {G0 G0_inv : Matrix (Fin r) (Fin r) ℝ} (hG0_sym : G0ᵀ = G0) (hG0_mul : G0 * G0_inv = 1) :
    G0_invᵀ = G0_inv := by
  calc G0_invᵀ = G0_invᵀ * 1 := (Matrix.mul_one _).symm
    _ = G0_invᵀ * (G0 * G0_inv) := by rw [hG0_mul]
    _ = (G0_invᵀ * G0ᵀ) * G0_inv := by rw [hG0_sym, Matrix.mul_assoc]
    _ = (G0 * G0_inv)ᵀ * G0_inv := by rw [← Matrix.transpose_mul]
    _ = G0_inv := by rw [hG0_mul, Matrix.transpose_one, Matrix.one_mul]

/-- **Arbitrary-Rank `r` Matrix Hyperbolic Boost Lorentz Cancellation**:
`Bᵀ J B = diag(-G0⁻¹ + η² Rᵀ R, I_r - η² R G0 Rᵀ)` with zero linear-in-`η` cross terms. -/
theorem boost_lorentz_metric_cancellation {r : ℕ}
    (G0 G0_inv R : Matrix (Fin r) (Fin r) ℝ)
    (hG0_sym : G0ᵀ = G0) (hG0_mul : G0 * G0_inv = 1) (hG0_inv_mul : G0_inv * G0 = 1) (η : ℝ) :
    let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks 1 (η • (G0 * Rᵀ)) (η • R) 1
    let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks (-G0_inv) 0 0 1
    Bᵀ * J * B =
      Matrix.fromBlocks (-G0_inv + (η ^ 2) • (Rᵀ * R)) 0 0 (1 - (η ^ 2) • (R * G0 * Rᵀ)) := by
  intro B J
  have hBT : Bᵀ = Matrix.fromBlocks 1 (η • Rᵀ) (η • (R * G0)) 1 := by
    dsimp [B]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hG0_sym]
  have hBTJ : Bᵀ * J = Matrix.fromBlocks (-G0_inv) (η • Rᵀ) (-(η • R)) 1 := by
    rw [hBT]; dsimp [J]; rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc, hG0_mul]
  rw [hBTJ]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.neg_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  · rw [Matrix.neg_mul, mul_smul_comm, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul,
      Matrix.mul_one, neg_add_cancel]
  · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
  · rw [Matrix.neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, sq, Matrix.one_mul,
      Matrix.mul_assoc, sub_eq_neg_add]

/-! ## Section 2 — Exact Arbitrary-Dimension Inter-Layer Matrix Balance Conservation -/

/-- Exact first-order inter-layer balance cross-term identity: `W₂ᵀ dW₂ = dW₁ W₁ᵀ = η • (P₁ H₁ᵀ)`. -/
lemma interlayer_cross_term_eq {m_in m_mid m_out b : ℕ}
    (W1 : Matrix (Fin m_mid) (Fin m_in) ℝ) (W2 : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (H0 : Matrix (Fin m_in) (Fin b) ℝ) (P2 : Matrix (Fin m_out) (Fin b) ℝ) (η : ℝ) :
    let H1 := W1 * H0; let P1 := W2ᵀ * P2
    let dW2 := η • (P2 * H1ᵀ); let dW1 := η • (P1 * H0ᵀ)
    W2ᵀ * dW2 = η • (P1 * H1ᵀ) ∧ dW1 * W1ᵀ = η • (P1 * H1ᵀ) := by
  intro H1 P1 dW2 dW1
  exact ⟨by dsimp [dW2, P1]; rw [Matrix.mul_smul, ← Matrix.mul_assoc],
    by dsimp [dW1, H1]; rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.transpose_mul]⟩

/-- **Exact Arbitrary-Dimension Inter-Layer Matrix Balance Conservation**:
to all finite step-size orders in `η`, `(W₂ + dW₂)ᵀ(W₂ + dW₂) - (W₁ + dW₁)(W₁ + dW₁)ᵀ = (W₂ᵀ W₂ - W₁ W₁ᵀ) + (dW₂ᵀ dW₂ - dW₁ dW₁ᵀ)`. -/
theorem interlayer_matrix_balance_conservation {m_in m_mid m_out b : ℕ}
    (W1 : Matrix (Fin m_mid) (Fin m_in) ℝ) (W2 : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (H0 : Matrix (Fin m_in) (Fin b) ℝ) (P2 : Matrix (Fin m_out) (Fin b) ℝ) (η : ℝ) :
    let H1 := W1 * H0; let P1 := W2ᵀ * P2
    let dW2 := η • (P2 * H1ᵀ); let dW1 := η • (P1 * H0ᵀ)
    (W2 + dW2)ᵀ * (W2 + dW2) - (W1 + dW1) * (W1 + dW1)ᵀ =
      (W2ᵀ * W2 - W1 * W1ᵀ) + (dW2ᵀ * dW2 - dW1 * dW1ᵀ) := by
  intro H1 P1 dW2 dW1
  obtain ⟨h2, h1⟩ := interlayer_cross_term_eq W1 W2 H0 P2 η
  have hcross1 : W2ᵀ * dW2 = dW1 * W1ᵀ := h2.trans h1.symm
  have hcross2 : dW2ᵀ * W2 = W1 * dW1ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hcross1
  have hexp2 : (W2 + dW2)ᵀ * (W2 + dW2) = W2ᵀ * W2 + W2ᵀ * dW2 + dW2ᵀ * W2 + dW2ᵀ * dW2 := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hexp1 : (W1 + dW1) * (W1 + dW1)ᵀ = W1 * W1ᵀ + W1 * dW1ᵀ + dW1 * W1ᵀ + dW1 * dW1ᵀ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  rw [hexp2, hexp1, hcross1, hcross2]; abel

/-! ## Section 3 — Exact Dinh-Invariant Trace Alignment Defect -/

/-- **Exact Dinh-Invariant Trace Alignment Defect Identity**:
`Tr((Hᵀ H)(Pᵀ P)) - Tr((Pᵀ H)²) = (1/2) ‖H Pᵀ - P Hᵀ‖_F²`. -/
theorem trace_gram_mul_sub_trace_sq_eq_commutator {m r : ℕ}
    (H P : Matrix (Fin m) (Fin r) ℝ) :
    ((Hᵀ * H) * (Pᵀ * P)).trace - ((Pᵀ * H) * (Pᵀ * H)).trace =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ((H * Pᵀ - P * Hᵀ) i j) ^ 2 := by
  let A : Matrix (Fin m) (Fin m) ℝ := H * Pᵀ
  have hAT : Aᵀ = P * Hᵀ := by dsimp [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr1 : ((Hᵀ * H) * (Pᵀ * P)).trace = (Aᵀ * A).trace := by
    calc ((Hᵀ * H) * (Pᵀ * P)).trace = (((Hᵀ * H) * Pᵀ) * P).trace := by rw [← Matrix.mul_assoc]
      _ = (P * ((Hᵀ * H) * Pᵀ)).trace := Matrix.trace_mul_comm _ P
      _ = (Aᵀ * A).trace := by rw [hAT]; simp only [A, Matrix.mul_assoc]
  have htr2 : ((Pᵀ * H) * (Pᵀ * H)).trace = (A * A).trace := by
    calc ((Pᵀ * H) * (Pᵀ * H)).trace = ((Pᵀ * H * Pᵀ) * H).trace := by simp only [Matrix.mul_assoc]
      _ = (H * (Pᵀ * H * Pᵀ)).trace := Matrix.trace_mul_comm _ H
      _ = (A * A).trace := by simp only [A, Matrix.mul_assoc]
  have hfrob1 : (Aᵀ * A).trace = ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 := by
    unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  have hfrob2 : (A * A).trace = ∑ i : Fin m, ∑ j : Fin m, A i j * A j i := by
    unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply]
  have hsum_sym : (∑ i : Fin m, ∑ j : Fin m, A j i ^ 2) = ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 :=
    Finset.sum_comm
  have hpt : ∀ i j : Fin m,
      ((H * Pᵀ - P * Hᵀ) i j) ^ 2 = (A i j ^ 2 + A j i ^ 2) - 2 * (A i j * A j i) := fun i j => by
    simp only [Matrix.sub_apply, ← hAT, Matrix.transpose_apply]; ring
  have hcomm_sum :
      ∑ i : Fin m, ∑ j : Fin m, ((H * Pᵀ - P * Hᵀ) i j) ^ 2 =
        2 * (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) - 2 * (∑ i : Fin m, ∑ j : Fin m, A i j * A j i) := by
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_sym, ← Finset.mul_sum]; ring
  rw [htr1, htr2, hfrob1, hfrob2, hcomm_sum]; ring

/-- Nonnegativity corollary: `Tr((Pᵀ H)²) ≤ Tr((Hᵀ H)(Pᵀ P))`. -/
theorem trace_sq_le_trace_gram_mul {m r : ℕ} (H P : Matrix (Fin m) (Fin r) ℝ) :
    ((Pᵀ * H) * (Pᵀ * H)).trace ≤ ((Hᵀ * H) * (Pᵀ * P)).trace := by
  have hid := trace_gram_mul_sub_trace_sq_eq_commutator H P
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ((H * Pᵀ - P * Hᵀ) i j) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

end
end
end Paper.RatchetFlow.LorentzBoostBalance
