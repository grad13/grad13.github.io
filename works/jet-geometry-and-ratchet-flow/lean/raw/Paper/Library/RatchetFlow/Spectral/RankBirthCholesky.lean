module

public import Paper.Library.RatchetFlow.CocycleRankHandoff
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.Spectral.RankBirthCholesky — Rank-Birth Cone Handoff, Cholesky Pullback & Sequential Schur

Two-stage rank-birth -> open SPD cone handoff (`singular_fiber_no_rank_birth_under_relative_error`,
`constructive_birth_enters_open_cone`), normalized Cholesky pullback equivalence
(`relLowerBound_iff_cholesky_pullback`), and general `C > 3` sequential principal-minor Schur
shear-invariance (`general_C_sequential_schur_shear_invariance`).
-/

namespace Paper.Library.RatchetFlow.CocycleRankHandoff

open Matrix hiding single
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Two-Stage Rank-Birth → Open-Cone Handoff -/

/-- Quadratic form `[u, v] G [u, v]ᵀ` on `2 × 2` matrices. -/
def quad2 (G : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) : ℝ :=
  G 0 0 * u ^ 2 + (G 0 1 + G 1 0) * u * v + G 1 1 * v ^ 2

/-- Strict positive definiteness for symmetric `2 × 2` matrices (`gCC > 0 ∧ det G > 0`). -/
def IsSPD2 (G : Matrix (Fin 2) (Fin 2) ℝ) : Prop := G.IsSymm ∧ 0 < G 0 0 ∧ 0 < G.det

private lemma symm2_apply {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) : G 1 0 = G 0 1 :=
  (congr_fun (congr_fun hG 1) 0).symm

lemma quad2_eq_dotProduct (G : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) :
    quad2 G u v = ![u, v] ⬝ᵥ (G *ᵥ ![u, v]) := by
  simp [quad2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

lemma quad2_symm {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) (u v : ℝ) :
    quad2 G u v = G 0 0 * u ^ 2 + 2 * G 0 1 * u * v + G 1 1 * v ^ 2 := by
  unfold quad2; rw [symm2_apply hG]; ring

private lemma det_fin_two_symm {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) :
    G.det = G 0 0 * G 1 1 - G 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, symm2_apply hG]; ring

/-- **Exact No-Go on `ker G(0)`**: on a rank-1 singular fiber, any symmetric `E` obeying
`∀ u v, |quad2 E u v| ≤ ε * quad2 G u v` vanishes on `ker G` and keeps `(G + E).det = 0`. -/
theorem singular_fiber_no_rank_birth_under_relative_error
    (G E : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (hG_sym : G.IsSymm) (hE_sym : E.IsSymm) (hG00 : 0 < G 0 0) (hG_det : G.det = 0)
    (hrel : ∀ u v : ℝ, |quad2 E u v| ≤ ε * quad2 G u v) :
    let r := G 0 1 / G 0 0
    quad2 E (-r) 1 = 0 ∧ E 0 1 = r * E 0 0 ∧ E 1 1 = r ^ 2 * E 0 0 ∧
    (G + E).det = 0 ∧ (ε < 1 → 0 < (G + E) 0 0 ∧ ¬ IsSPD2 (G + E)) := by
  intro r
  have hG11 : G 1 1 = G 0 0 * r ^ 2 := by
    have := det_fin_two_symm hG_sym; rw [hG_det] at this; dsimp [r]; field_simp [hG00.ne']; linarith
  have hG01 : G 0 1 = G 0 0 * r := by dsimp [r]; field_simp [hG00.ne']
  have hQG : ∀ u v : ℝ, quad2 G u v = G 0 0 * (u + r * v) ^ 2 := fun u v => by
    rw [quad2_symm hG_sym, hG01, hG11]; ring
  have hker : quad2 E (-r) 1 = 0 := by
    have h0 := hrel (-r) 1; rw [hQG (-r) 1] at h0
    simp only [mul_one, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h0
    exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  have hE01 : E 0 1 = r * E 0 0 := by
    set b : ℝ := 2 * (E 0 1 - r * E 0 0); set C : ℝ := |E 0 0| + |ε| * G 0 0
    have hC1 : 0 < C + 1 := by dsimp [C]; positivity
    have hb_bound : ∀ t : ℝ, |b * t| ≤ C * t ^ 2 := fun t => by
      have ht := hrel (-r + t) 1
      have hqt : quad2 E (-r + t) 1 = E 0 0 * t ^ 2 + b * t := by
        have hk := hker; rw [quad2_symm hE_sym] at hk ⊢; dsimp [b]; linarith
      rw [hqt, hQG, show G 0 0 * (-r + t + r * 1) ^ 2 = G 0 0 * t ^ 2 by ring] at ht
      have hε : ε * (G 0 0 * t ^ 2) ≤ |ε| * G 0 0 * t ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self ε) (mul_nonneg hG00.le (sq_nonneg t))).trans_eq
          (by ring)
      have htri : |b * t| ≤ |E 0 0 * t ^ 2 + b * t| + |E 0 0| * t ^ 2 := by
        calc |b * t| = |(E 0 0 * t ^ 2 + b * t) - E 0 0 * t ^ 2| := by congr 1; ring
          _ ≤ |E 0 0 * t ^ 2 + b * t| + |E 0 0 * t ^ 2| := abs_sub _ _
          _ = |E 0 0 * t ^ 2 + b * t| + |E 0 0| * t ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      dsimp [C]; nlinarith
    have hb_zero : b = 0 := by
      by_contra hne
      let t : ℝ := |b| / (2 * (C + 1))
      have ht_pos : 0 < t := div_pos (abs_pos.mpr hne) (by positivity)
      have hbt := hb_bound t; rw [abs_mul, abs_of_pos ht_pos] at hbt
      have hdiv : |b| ≤ C * t := le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hbt) ht_pos
      have hmul : |b| * (2 * (C + 1)) ≤ C * |b| :=
        (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq
          (by dsimp [t]; field_simp [hC1.ne'])
      dsimp [C] at hmul; nlinarith [abs_pos.mpr hne, abs_nonneg (E 0 0), abs_nonneg ε]
    dsimp [b] at hb_zero; linarith
  have hE11 : E 1 1 = r ^ 2 * E 0 0 := by
    have hk := hker; rw [quad2_symm hE_sym, hE01] at hk; linarith
  have hdet_sum : (G + E).det = 0 := by
    rw [det_fin_two_symm (hG_sym.add hE_sym)]
    simp only [Matrix.add_apply]; rw [hG01, hG11, hE01, hE11]; ring
  refine ⟨hker, hE01, hE11, hdet_sum, fun hε => ?_⟩
  have h1 : -(ε * G 0 0) ≤ E 0 0 :=
    (abs_le.mp (by have h := hrel 1 0; rw [quad2_symm hE_sym, quad2_symm hG_sym] at h; simpa using h)).1
  exact ⟨by simp only [Matrix.add_apply]; nlinarith, fun hspd => by linarith [hspd.2.2, hdet_sum]⟩

/-- **Stage (i) Constructive Metric Birth Enters the Open SPD Cone**. -/
theorem constructive_birth_enters_open_cone
    (G E_birth : Matrix (Fin 2) (Fin 2) ℝ)
    (hG_sym : G.IsSymm) (hE_sym : E_birth.IsSymm) (hG00 : 0 < G 0 0) (hG_det : G.det = 0)
    (hE00 : 0 ≤ E_birth 0 0) (hE_det : 0 ≤ E_birth.det)
    (hker_pos : 0 < quad2 E_birth (-(G 0 1 / G 0 0)) 1) :
    (G + E_birth).det = G 0 0 * quad2 E_birth (-(G 0 1 / G 0 0)) 1 + E_birth.det ∧
    IsSPD2 (G + E_birth) := by
  have hsum_sym : (G + E_birth).IsSymm := hG_sym.add hE_sym
  have hG11 : G 1 1 = G 0 1 ^ 2 / G 0 0 := by
    have := det_fin_two_symm hG_sym; rw [hG_det] at this; field_simp [hG00.ne']; linarith
  have hdet_id : (G + E_birth).det =
      G 0 0 * quad2 E_birth (-(G 0 1 / G 0 0)) 1 + E_birth.det := by
    rw [det_fin_two_symm hsum_sym, det_fin_two_symm hE_sym, quad2_symm hE_sym]
    simp only [Matrix.add_apply]; rw [hG11]; field_simp [hG00.ne']; ring
  exact ⟨hdet_id, hsum_sym, by simp; linarith, by rw [hdet_id]; nlinarith⟩

/-! ## Section 3 — Figure 2 Normalized Pullback Equivalence & General `C > 3` Sequential Schur Invariance -/

/-- Exact upper-triangular Cholesky factor `R` of a `2 × 2` SPD matrix `G` (`Rᵀ * R = G`). -/
def choleskyFactor2 (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.sqrt (G 0 0), G 0 1 / Real.sqrt (G 0 0)], ![0, Real.sqrt (G.det / G 0 0)]]

/-- Exact inverse `R⁻¹` of `choleskyFactor2 G`. -/
def choleskyInv2 (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / Real.sqrt (G 0 0), -(G 0 1) / (G 0 0 * Real.sqrt (G.det / G 0 0))],
    ![0, 1 / Real.sqrt (G.det / G 0 0)]]

lemma choleskyFactor2_sq {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : IsSPD2 G) :
    (choleskyFactor2 G)ᵀ * choleskyFactor2 G = G := by
  have hs1 : 0 < Real.sqrt (G 0 0) := Real.sqrt_pos.mpr hG.2.1
  have hsq1 : Real.sqrt (G 0 0) ^ 2 = G 0 0 := Real.sq_sqrt hG.2.1.le
  have hsq2 : Real.sqrt (G.det / G 0 0) ^ 2 = G.det / G 0 0 :=
    Real.sq_sqrt (div_pos hG.2.2 hG.2.1).le
  have hdet := det_fin_two_symm hG.1
  rw [mat2_mul, mat2_transpose]; ext i j
  fin_cases i <;> fin_cases j <;> simp [choleskyFactor2, symm2_apply hG.1]
  · rw [← sq, hsq1]
  · field_simp [hs1.ne']
  · field_simp [hs1.ne']
  · rw [← sq, ← sq, div_pow, hsq1, hsq2, hdet]; field_simp [hG.2.1.ne']; ring

lemma choleskyInv2_mul {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : IsSPD2 G) :
    choleskyInv2 G * choleskyFactor2 G = 1 ∧ choleskyFactor2 G * choleskyInv2 G = 1 := by
  have hs1 : 0 < Real.sqrt (G 0 0) := Real.sqrt_pos.mpr hG.2.1
  have hs2 : 0 < Real.sqrt (G.det / G 0 0) := Real.sqrt_pos.mpr (div_pos hG.2.2 hG.2.1)
  have hsq1 : Real.sqrt (G 0 0) ^ 2 = G 0 0 := Real.sq_sqrt hG.2.1.le
  constructor <;> (
    rw [mat2_mul]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [choleskyFactor2, choleskyInv2]
    all_goals (field_simp [hs1.ne', hs2.ne', hG.2.1.ne']; try rw [hsq1])
    all_goals ring)

private lemma quad2_congruence_apply (R G : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quad2 (Rᵀ * G * R) x y = quad2 G ((R *ᵥ ![x, y]) 0) ((R *ᵥ ![x, y]) 1) := by
  have hvec : ![((R *ᵥ ![x, y]) 0), ((R *ᵥ ![x, y]) 1)] = R *ᵥ ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [quad2_eq_dotProduct, quad2_eq_dotProduct, hvec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Figure 2 Normalized Pullback Equivalence**:
`∀ u v, ρ * quad2 G₁ u v ≤ quad2 G₂ u v ↔ ∀ x y, ρ * (x² + y²) ≤ quad2 (R⁻¹ᵀ G₂ R⁻¹) x y`. -/
theorem relLowerBound_iff_cholesky_pullback
    (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (hG₁ : IsSPD2 G₁) :
    (∀ u v : ℝ, ρ * quad2 G₁ u v ≤ quad2 G₂ u v) ↔
    (∀ x y : ℝ, ρ * (x ^ 2 + y ^ 2) ≤ quad2 ((choleskyInv2 G₁)ᵀ * G₂ * choleskyInv2 G₁) x y) := by
  let R := choleskyFactor2 G₁; let Rinv := choleskyInv2 G₁
  obtain ⟨hinvL, hinvR⟩ := choleskyInv2_mul hG₁; have hsq : Rᵀ * R = G₁ := choleskyFactor2_sq hG₁
  have hnorm : ∀ x y : ℝ, quad2 G₁ ((Rinv *ᵥ ![x, y]) 0) ((Rinv *ᵥ ![x, y]) 1) = x ^ 2 + y ^ 2 := by
    intro x y
    have hmat : Rinvᵀ * G₁ * Rinv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc Rinvᵀ * G₁ * Rinv = (Rinvᵀ * Rᵀ) * (R * Rinv) := by rw [← hsq]; simp only [Matrix.mul_assoc]
        _ = (R * Rinv)ᵀ * (R * Rinv) := by rw [Matrix.transpose_mul]
        _ = 1 := by rw [hinvR, Matrix.transpose_one, Matrix.one_mul]
    rw [← quad2_congruence_apply Rinv G₁ x y, hmat]; simp [quad2]
  constructor
  · intro h x y; rw [quad2_congruence_apply, ← hnorm x y]; exact h _ _
  · intro h u v
    let w := R *ᵥ ![u, v]
    have hw : Rinv *ᵥ ![w 0, w 1] = ![u, v] := by
      rw [show ![w 0, w 1] = R *ᵥ ![u, v] by ext i; fin_cases i <;> rfl,
        Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
    have huv := h (w 0) (w 1)
    rw [quad2_congruence_apply, congr_fun hw 0, congr_fun hw 1] at huv
    have hid : w 0 ^ 2 + w 1 ^ 2 = quad2 G₁ u v := by
      rw [← hnorm (w 0) (w 1), congr_fun hw 0, congr_fun hw 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at huv; rw [hid] at huv; exact huv

/-- Leading `k × k` principal submatrix of an `n × n` matrix (`k ≤ n`). -/
def leadingSubmatrix {n : ℕ} (k : ℕ) (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := M.submatrix (Fin.castLE hk) (Fin.castLE hk)

private lemma sum_eq_sum_castLE {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ p : Fin n, k ≤ (p : ℕ) → f p = 0) :
    ∑ p : Fin n, f p = ∑ p' : Fin k, f (Fin.castLE hk p') := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  have hsub : ∑ p ∈ S, f p = ∑ p : Fin n, f p := by
    refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp => hf p ?_
    by_contra hlt
    exact hp (Finset.mem_image.mpr ⟨⟨p.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [← hsub, Finset.sum_image]
  intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- **General `C > 3` Sequential Principal-Minor Schur Shear-Invariance**
(under entrywise lower-triangular congruence `A G Aᵀ`). -/
theorem general_C_sequential_schur_shear_invariance {n : ℕ}
    (G A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j : Fin n, i < j → A i j = 0) :
    (∀ (k : ℕ) (hk : k ≤ n),
      (leadingSubmatrix k hk (A * G * Aᵀ)).det =
        (∏ i : Fin k, A (Fin.castLE hk i) (Fin.castLE hk i)) ^ 2 *
          (leadingSubmatrix k hk G).det) ∧
    (∀ (k : ℕ) (hk : k < n),
      (leadingSubmatrix k (Nat.le_of_lt hk) G).det ≠ 0 →
      (∏ i : Fin k, A (Fin.castLE (Nat.le_of_lt hk) i) (Fin.castLE (Nat.le_of_lt hk) i)) ≠ 0 →
      (leadingSubmatrix (k + 1) hk (A * G * Aᵀ)).det /
          (leadingSubmatrix k (Nat.le_of_lt hk) (A * G * Aᵀ)).det =
        (A ⟨k, hk⟩ ⟨k, hk⟩) ^ 2 *
          ((leadingSubmatrix (k + 1) hk G).det /
            (leadingSubmatrix k (Nat.le_of_lt hk) G).det)) := by
  have hminor : ∀ (k : ℕ) (hk : k ≤ n),
      (leadingSubmatrix k hk (A * G * Aᵀ)).det =
        (∏ i : Fin k, A (Fin.castLE hk i) (Fin.castLE hk i)) ^ 2 *
          (leadingSubmatrix k hk G).det := fun k hk => by
    have hcomm : leadingSubmatrix k hk (A * G * Aᵀ) =
        leadingSubmatrix k hk A * leadingSubmatrix k hk G * (leadingSubmatrix k hk A)ᵀ := by
      ext i j; simp only [leadingSubmatrix, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [sum_eq_sum_castLE hk _ fun q hq => by
        rw [hA (Fin.castLE hk j) q (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hq)), mul_zero]]
      refine Finset.sum_congr rfl fun q' _ => congrArg (· * _) ?_
      exact sum_eq_sum_castLE hk _ fun p hp => by
        rw [hA (Fin.castLE hk i) p (Fin.lt_def.mpr (lt_of_lt_of_le i.isLt hp)), zero_mul]
    have hAk : (leadingSubmatrix k hk A).IsLowerTriangular :=
      fun i j hij => hA (Fin.castLE hk i) (Fin.castLE hk j) hij
    have hdetA : (leadingSubmatrix k hk A).det =
        ∏ i : Fin k, A (Fin.castLE hk i) (Fin.castLE hk i) :=
      Matrix.det_of_isLowerTriangular (leadingSubmatrix k hk A) hAk
    rw [hcomm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetA]
    simp only [leadingSubmatrix]; ring
  refine ⟨hminor, fun k hk hG_ne hA_ne => ?_⟩
  have hk_le : k ≤ n := Nat.le_of_lt hk
  rw [hminor (k + 1) hk, hminor k hk_le]
  have hprod_split :
      (∏ i : Fin (k + 1), A (Fin.castLE hk i) (Fin.castLE hk i)) =
        (∏ i : Fin k, A (Fin.castLE hk_le i) (Fin.castLE hk_le i)) * A ⟨k, hk⟩ ⟨k, hk⟩ := by
    rw [Fin.prod_univ_castSucc]; rfl
  rw [hprod_split]; field_simp [hG_ne, hA_ne]

end
end
end Paper.Library.RatchetFlow.CocycleRankHandoff
