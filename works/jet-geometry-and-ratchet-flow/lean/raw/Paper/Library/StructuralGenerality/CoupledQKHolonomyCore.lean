module

public import Paper.Library.StructuralGenerality.CoupledQKAttentionAlignment
import Mathlib.Tactic

/-! # Unpaired Two-Batch Bilinear Holonomy & Anticommutator Saddle-Escape Core (`0-P10`)
Reusable saddle-trapping, positive-definite anticommutator non-degeneracy, and unpaired
two-batch (`S₁ ≠ S₂`, `(S₁ + S₂).PosDef`) discrete holonomy escape lemmas for general
two-sided bilinear factorizations `(L, R, A, B)`. -/
@[expose] public section
namespace Paper.Library.StructuralGenerality.CoupledQKHolonomyCore

open Matrix
open scoped BigOperators Matrix
open Paper.Library.StructuralGenerality.CoupledQKAttentionAlignment
noncomputable section
set_option autoImplicit false

/-- **Two-Sided Symmetric-Drive Anti-Bonding Saddle Trapping (`A + B = 0` Forever)**. -/
theorem bilinear_full_batch_saddle_trapped_forever {T_L T_R d r : ℕ} (η s : ℝ) (L : Matrix (Fin T_L) (Fin d) ℝ)
    (R : Matrix (Fin T_R) (Fin d) ℝ) (G_S : Matrix (Fin T_L) (Fin T_R) ℝ) (hM_symm : (Lᵀ * G_S * R)ᵀ = Lᵀ * G_S * R)
    (AB₀ : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) (hdead : qkBonding AB₀ = 0) (t : ℕ) :
    let AB_t := Nat.iterate (bilinearStep η s L R G_S) t AB₀
    qkBonding AB_t = 0 ∧ AB_t.2 = -AB_t.1 ∧ ∀ u : Fin r → ℝ, quadForm (AB_t.2ᵀ * AB_t.1) u ≤ 0 := by
  have hstep : ∀ P : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ,
      qkBonding P = 0 → qkBonding (bilinearStep η s L R G_S P) = 0 := fun P h0 => by
    rw [((bilinear_two_sided_isomorphism η s L R G_S P).2.1 hM_symm).1, h0, Matrix.mul_zero]
  have hiter : ∀ (k : ℕ) (P : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ),
      qkBonding P = 0 → qkBonding (Nat.iterate (bilinearStep η s L R G_S) k P) = 0 := fun k => by
    induction k with | zero => exact fun _ h => h | succ k ih => exact fun P h => ih _ (hstep P h)
  intro AB_t; have hB0 : qkBonding AB_t = 0 := hiter t AB₀ hdead
  have hK : AB_t.2 = -AB_t.1 := eq_neg_of_add_eq_zero_right hB0
  refine ⟨hB0, hK, fun u => ?_⟩
  have hq : quadForm (AB_t.2ᵀ * AB_t.1) u = -quadForm (gram AB_t.1) u := by simp [gram, hK, quadForm, Matrix.neg_mulVec, dotProduct_neg]
  linarith [quadForm_gram_nonneg AB_t.1 u]

/-- **Positive-Definite Anticommutator Non-Degeneracy (`S_m * K_m + K_m * S_m = 0 ↔ K_m = 0`)**. -/
theorem posDef_anticommutator_eq_zero_iff {n : ℕ}
    {S_m : Matrix (Fin n) (Fin n) ℝ} (hS : S_m.PosDef) (K_m : Matrix (Fin n) (Fin n) ℝ) :
    S_m * K_m + K_m * S_m = 0 ↔ K_m = 0 := by
  refine ⟨fun hanti => ?_, fun hK => by simp [hK]⟩
  obtain ⟨U, hUtU, hUUt, hspec⟩ := posDef_spectral hS
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal hS.isHermitian.eigenvalues; let K' : Matrix (Fin n) (Fin n) ℝ := Uᵀ * K_m * U
  have hDK : D * K' + K' * D = 0 := by
    have h0 : Uᵀ * (S_m * K_m + K_m * S_m) * U = 0 := by rw [hanti, Matrix.mul_zero, Matrix.zero_mul]
    rw [← hspec] at h0
    have hlhs : Uᵀ * ((U * D * Uᵀ) * K_m + K_m * (U * D * Uᵀ)) * U = D * K' + K' * D := by
      rw [Matrix.mul_add, Matrix.add_mul]; congr 1
      · simp only [K', D, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      · simp only [K', D, Matrix.mul_assoc, hUtU, Matrix.mul_one]
    exact hlhs ▸ h0
  have hK'0 : K' = 0 := by
    ext i j; have hij := congrFun (congrFun hDK i) j
    simp only [D, Matrix.add_apply, Matrix.zero_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    rw [Matrix.zero_apply]; nlinarith [add_pos (hS.eigenvalues_pos i) (hS.eigenvalues_pos j)]
  calc K_m = (U * Uᵀ) * K_m * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = U * K' * Uᵀ := by simp [K', Matrix.mul_assoc]
    _ = 0 := by rw [hK'0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Unpaired Symmetric–Skew Operator Non-Degeneracy (`S₁ ≠ S₂`, `(S₁ + S₂).PosDef`)**. -/
theorem unpaired_symm_skew_op_ne_zero {n : ℕ} {S₁ S₂ K_m : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hS12 : (S₁ + S₂).PosDef)
    (hK : K_mᵀ = -K_m) (hKne : K_m ≠ 0) : S₂ * K_m + K_m * S₁ ≠ 0 := fun h0 => by
  have hskew : (S₁ + S₂) * K_m + K_m * (S₁ + S₂) = (S₂ * K_m + K_m * S₁) - (S₂ * K_m + K_m * S₁)ᵀ := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hS₁, hS₂, hK,
      Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg]; abel
  rw [h0, Matrix.transpose_zero, sub_self] at hskew
  exact hKne ((posDef_anticommutator_eq_zero_iff hS12 K_m).mp hskew)

/-- **`2 × 2` Symmetric–Skew Anticommutator Identity (`S_m * K_m + K_m * S_m = tr(S_m) • K_m`)**. -/
theorem two_by_two_symm_skew_anticommutator
    (S_m K_m : Matrix (Fin 2) (Fin 2) ℝ) (hS : S_mᵀ = S_m) (hK : K_mᵀ = -K_m) :
    S_m * K_m + K_m * S_m = S_m.trace • K_m ∧ (S_m.PosDef → K_m ≠ 0 → (S_m * K_m + K_m * S_m).det ≠ 0) := by
  have hS10 : S_m 1 0 = S_m 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have hK00 : K_m 0 0 = 0 := by linarith [show K_m 0 0 = -K_m 0 0 from congrFun (congrFun hK 0) 0]
  have hK11 : K_m 1 1 = 0 := by linarith [show K_m 1 1 = -K_m 1 1 from congrFun (congrFun hK 1) 1]
  have hK10 : K_m 1 0 = -K_m 0 1 := by simpa using congrFun (congrFun hK 0) 1
  have hanti : S_m * K_m + K_m * S_m = S_m.trace • K_m := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, hS10, hK00, hK11, hK10] <;> ring
  refine ⟨hanti, fun hSpos hKne => ?_⟩
  have hK01_ne : K_m 0 1 ≠ 0 := fun h0 => hKne (by ext i j; fin_cases i <;> fin_cases j <;> simp [hK00, hK11, hK10, h0])
  let e0 : Fin 2 → ℝ := ![1, 0]; let e1 : Fin 2 → ℝ := ![0, 1]
  have h0 : 0 < S_m 0 0 := by
    simpa [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hSpos.dotProduct_mulVec_pos (show e0 ≠ 0 from fun h => one_ne_zero (congrFun h 0))
  have h1 : 0 < S_m 1 1 := by
    simpa [e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hSpos.dotProduct_mulVec_pos (show e1 ≠ 0 from fun h => one_ne_zero (congrFun h 1))
  have htr_pos : 0 < S_m.trace := by simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith
  rw [hanti, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two, hK00, hK11, hK10]
  exact (mul_pos (sq_pos_of_pos htr_pos) (by simpa [sq] using sq_pos_of_ne_zero hK01_ne)).ne'

private lemma bilinear_two_batch_bonding_calc {T_L₁ T_R₁ T_L₂ T_R₂ d r : ℕ} (η s : ℝ)
    (La : Matrix (Fin T_L₁) (Fin d) ℝ) (Ra : Matrix (Fin T_R₁) (Fin d) ℝ) (Ga : Matrix (Fin T_L₁) (Fin T_R₁) ℝ)
    (Lb : Matrix (Fin T_L₂) (Fin d) ℝ) (Rb : Matrix (Fin T_R₂) (Fin d) ℝ) (Gb : Matrix (Fin T_L₂) (Fin T_R₂) ℝ)
    (Sa Sb K' : Matrix (Fin d) (Fin d) ℝ) (A B : Matrix (Fin d) (Fin r) ℝ)
    (hSa : Saᵀ = Sa) (hSb : Sbᵀ = Sb) (hK' : K'ᵀ = -K') (hBA : B = -A)
    (h1 : Laᵀ * Ga * Ra = Sa + K') (h2 : Lbᵀ * Gb * Rb = Sb - K') :
    qkBonding (bilinearStep η s Lb Rb Gb (bilinearStep η s La Ra Ga (A, B))) =
      -(2 * (η * s) ^ 2) • ((Sb * K' + K' * Sa) * A) := by
  have h1t : Raᵀ * Gaᵀ * La = Sa - K' :=
    (show Raᵀ * Gaᵀ * La = (Laᵀ * Ga * Ra)ᵀ by simp [Matrix.transpose_mul, Matrix.mul_assoc]).trans
      (by rw [h1, Matrix.transpose_add, hSa, hK', sub_eq_add_neg])
  have h2t : Rbᵀ * Gbᵀ * Lb = Sb + K' :=
    (show Rbᵀ * Gbᵀ * Lb = (Lbᵀ * Gb * Rb)ᵀ by simp [Matrix.transpose_mul, Matrix.mul_assoc]).trans
      (by rw [h2, Matrix.transpose_sub, hSb, hK', sub_neg_eq_add])
  simp only [qkBonding, bilinearStep, hBA, h1, h1t, h2, h2t]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_neg, Matrix.mul_smul, smul_add, smul_sub, smul_neg, smul_smul]
  ext i a; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **General Two-Sided Unpaired Two-Batch (`S₁ ≠ S₂`) Discrete Holonomy Saddle Escape**. -/
theorem bilinear_unpaired_two_batch_holonomy_saddle_escape {T_L₁ T_R₁ T_L₂ T_R₂ d r : ℕ}
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (L₁ : Matrix (Fin T_L₁) (Fin d) ℝ) (R₁ : Matrix (Fin T_R₁) (Fin d) ℝ) (G₁ : Matrix (Fin T_L₁) (Fin T_R₁) ℝ)
    (L₂ : Matrix (Fin T_L₂) (Fin d) ℝ) (R₂ : Matrix (Fin T_R₂) (Fin d) ℝ) (G₂ : Matrix (Fin T_L₂) (Fin T_R₂) ℝ)
    {S₁ S₂ K_m : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hS12 : (S₁ + S₂).PosDef)
    (hK : K_mᵀ = -K_m) (hKne : K_m ≠ 0) (hB₁ : L₁ᵀ * G₁ * R₁ = S₁ + K_m) (hB₂ : L₂ᵀ * G₂ * R₂ = S₂ - K_m)
    (A B : Matrix (Fin d) (Fin r) ℝ) (hdead : qkBonding (A, B) = 0) :
    let AB_12 := bilinearStep η s L₂ R₂ G₂ (bilinearStep η s L₁ R₁ G₁ (A, B))
    let AB_21 := bilinearStep η s L₁ R₁ G₁ (bilinearStep η s L₂ R₂ G₂ (A, B))
    qkBonding AB_12 = -(2 * (η * s) ^ 2) • ((S₂ * K_m + K_m * S₁) * A) ∧
      qkBonding AB_21 = (2 * (η * s) ^ 2) • ((S₁ * K_m + K_m * S₂) * A) ∧
      ((S₂ * K_m + K_m * S₁).det ≠ 0 →
        (A ≠ 0 → qkBonding AB_12 ≠ 0) ∧ ((gram A).PosDef → (gram (qkBonding AB_12)).PosDef)) ∧
      ((gram Aᵀ).PosDef → qkBonding AB_12 ≠ 0) := by
  intro AB_12 AB_21; have hBA : B = -A := eq_neg_of_add_eq_zero_right hdead
  have h12 := bilinear_two_batch_bonding_calc η s L₁ R₁ G₁ L₂ R₂ G₂ S₁ S₂ K_m A B hS₁ hS₂ hK hBA hB₁ hB₂
  have h21 : qkBonding AB_21 = (2 * (η * s) ^ 2) • ((S₁ * K_m + K_m * S₂) * A) := by
    have hc := bilinear_two_batch_bonding_calc η s L₂ R₂ G₂ L₁ R₁ G₁ S₂ S₁ (-K_m) A B hS₂ hS₁
      (by rw [Matrix.transpose_neg, hK]) hBA (by simpa [sub_eq_add_neg] using hB₂) (by simpa [sub_neg_eq_add] using hB₁)
    have hneg : (S₁ * -K_m + -K_m * S₂) * A = -((S₁ * K_m + K_m * S₂) * A) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, Matrix.neg_mul]
    dsimp only [AB_21]; rw [hc, hneg]; ext i a; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let H : Matrix (Fin d) (Fin d) ℝ := S₂ * K_m + K_m * S₁
  have hH_ne : H ≠ 0 := unpaired_symm_skew_op_ne_zero hS₁ hS₂ hS12 hK hKne
  have hc_ne : -(2 * (η * s) ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity : 0 < 2 * (η * s) ^ 2).ne'
  refine ⟨h12, h21, fun hHdet => ⟨fun hA_ne hB0 => ?_, fun hA_pos => ?_⟩, fun hAt_pos hB0 => hH_ne ?_⟩
  · dsimp only [AB_12] at hB0; rw [h12] at hB0; have hHA : H * A = 0 := (smul_eq_zero.mp hB0).resolve_left hc_ne
    have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr hHdet
    exact hA_ne (by rw [← Matrix.one_mul A, ← Matrix.nonsing_inv_mul H hHu, Matrix.mul_assoc, hHA, Matrix.mul_zero])
  · dsimp only [AB_12]; rw [h12]; refine posDef_gram_of_mulVec_ne_zero _ fun u hu => ?_
    have hAu : A *ᵥ u ≠ 0 := fun h0 => by
      have hp := hA_pos.dotProduct_mulVec_pos hu
      rw [gram, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero] at hp; exact lt_irrefl 0 hp
    have hHAu : (H * A) *ᵥ u ≠ 0 := by
      rw [← Matrix.mulVec_mulVec]; exact fun h0 => hHdet (det_eq_zero_of_mulVec_eq_zero H hAu h0)
    rw [Matrix.smul_mulVec]; exact smul_ne_zero hc_ne hHAu
  · dsimp only [AB_12] at hB0; rw [h12] at hB0; have hHA : H * A = 0 := (smul_eq_zero.mp hB0).resolve_left hc_ne
    have hHG : H * gram Aᵀ = 0 := by rw [gram, Matrix.transpose_transpose, ← Matrix.mul_assoc, hHA, Matrix.zero_mul]
    have hGu : IsUnit (gram Aᵀ).det := isUnit_iff_ne_zero.mpr (posDef_det_pos hAt_pos).ne'
    rw [← Matrix.mul_one H, ← Matrix.mul_nonsing_inv (gram Aᵀ) hGu, ← Matrix.mul_assoc, hHG, Matrix.zero_mul]

end
end Paper.Library.StructuralGenerality.CoupledQKHolonomyCore
