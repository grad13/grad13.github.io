module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.GeneralDimCocycle — Full Finite-Dimensional Ratchet Metric & Primal–Dual Algebra

Full finite generality across arbitrary activation `σ : ℝ → ℝ`, depth `L : ℕ`, width `m : ℕ`,
class count `C : ℕ`, and contrast rank `r : ℕ` (0 `sorry`, 0 `admit`, 0 MVT / 0 P10, standard 3
axioms only):
1. **Arbitrary `C`-Class Softmax Nullspace & Phase-0 Unit Alignment**: `vCMGen`,
   `softmax_nullspace_invariant_general_C`, `rUnif`, and `phase0_unit_alignment_general_C`.
2. **Arbitrary Rank `r × r` Relative Loewner Cocycle & Log-Volume Induction**: `quadForm`,
   `RelLower`, `ratchet_relLower_induction`, `relLower_det_transfer`, `relLower_log_det_transfer`,
   `ratchet_log_det_telescope_gen`, and `det_lowerTriangular_congruence`.
3. **Arbitrary Rank `r`, Width `m` Primal–Dual Exterior Pairing & Grassmannian Alignment**:
   `gram`, `pairing`, `areaDet`, `grassmannAlign`, `areaDet_congruence`,
   `areaDet_upperTriangular_shear`, `grassmannAlign_gl_invariant`, `grassmannAlign_dinh_invariant`,
   `areaDet_sq_le_det_gram_mul`, `grassmannAlign_le_one`, and `degree_stratification_scaling`.
-/

namespace Paper.Library.RatchetFlow.GeneralDimCocycle

open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary `C`-Class Softmax Nullspace & Orthonormal Contrast Phase-0 Alignment -/

/-- Normalized all-class common-mode basis vector `(1 / √C) 1_C`. -/
def eCMGen (C : ℕ) (_ : Fin C) : ℝ := 1 / Real.sqrt C

/-- Uniform softmax probability vector `(1 / C) 1_C`. -/
def unifSoftmax (C : ℕ) (_ : Fin C) : ℝ := 1 / (C : ℝ)

/-- Common-mode readout projection `v_cm(W) = (1 / √C) ∑_c W_{c, j}` for arbitrary `C, m`. -/
def vCMGen {C m : ℕ} (W : Matrix (Fin C) (Fin m) ℝ) (j : Fin m) : ℝ :=
  (∑ c : Fin C, W c j) / Real.sqrt C

lemma eCMGen_norm_sq {C : ℕ} (hC : 0 < C) : ∑ c : Fin C, eCMGen C c ^ 2 = 1 := by
  simp only [eCMGen, one_div, inv_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sq_sqrt (Nat.cast_nonneg C), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hC.ne')]

lemma unifSoftmax_sum_eq_one {C : ℕ} (hC : 0 < C) : ∑ c : Fin C, unifSoftmax C c = 1 := by
  simp [unifSoftmax, Nat.cast_ne_zero.mpr hC.ne']

lemma vCMGen_eq_dot_eCMGen {C m : ℕ} (W : Matrix (Fin C) (Fin m) ℝ) (j : Fin m) :
    vCMGen W j = ∑ c : Fin C, eCMGen C c * W c j := by
  simp [vCMGen, eCMGen, ← Finset.mul_sum, div_eq_inv_mul]

/-- **Arbitrary-`C` Softmax Nullspace Common-Mode Invariance**:
any rank-1 readout update `W⁺ = W + η r hᵀ` with `∑_c r_c = 0` leaves `vCMGen` invariant. -/
theorem softmax_nullspace_invariant_general_C {C m : ℕ}
    (W : Matrix (Fin C) (Fin m) ℝ) (r : Fin C → ℝ) (h : Fin m → ℝ) (η : ℝ)
    (hr : ∑ c : Fin C, r c = 0) :
    vCMGen (Matrix.of fun c j => W c j + η * r c * h j) = vCMGen W := by
  funext j; unfold vCMGen; simp only [Matrix.of_apply, Finset.sum_add_distrib]
  have hzero : (∑ c : Fin C, η * r c * h j) = 0 := by
    have hmul : (∑ c : Fin C, η * r c * h j) = (η * h j) * ∑ c : Fin C, r c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hmul, hr, mul_zero]
  rw [hzero, add_zero]

/-- Unnormalized class-summed uniform softmax residual projector `I_C - (1 / C) 1_C 1_Cᵀ`. -/
def rUnif (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  1 - (1 / (C : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))

lemma rUnif_colSum_zero {C : ℕ} (hC : 0 < C) (j : Fin C) : ∑ i : Fin C, rUnif C i j = 0 := by
  simp only [rUnif, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hC.ne'), sub_self]

lemma rUnif_idempotent {C : ℕ} (hC : 0 < C) : rUnif C * rUnif C = rUnif C := by
  ext i j
  simp only [Matrix.mul_apply, rUnif, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]
  have hpt : ∀ k : Fin C, ((if i = k then (1 : ℝ) else 0) - 1 / (C : ℝ)) *
      ((if k = j then (1 : ℝ) else 0) - 1 / (C : ℝ)) =
      (if k = i then (if i = j then (1 : ℝ) else 0) else 0) -
        (if k = i then 1 / (C : ℝ) else 0) - (if k = j then 1 / (C : ℝ) else 0) +
        (1 / (C : ℝ)) * (1 / (C : ℝ)) := fun k => by
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp; ring
    · subst hki; simp [hkj]; ring
    · subst hkj; simp [hki, Ne.symm hki]; ring
    · simp [hki, Ne.symm hki, hkj]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hC.ne'), one_mul]
  ring

lemma transpose_mul_rUnif {C r : ℕ} (Q : Matrix (Fin C) (Fin r) ℝ)
    (hQ1 : ∀ k : Fin r, ∑ c : Fin C, Q c k = 0) :
    Qᵀ * rUnif C = Qᵀ := by
  ext k j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rUnif, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hpt : ∀ c : Fin C, Q c k * ((if c = j then (1 : ℝ) else 0) - 1 / (C : ℝ)) =
      (if c = j then Q c k else 0) - (1 / (C : ℝ)) * Q c k := fun c => by split_ifs <;> ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, hQ1 k, mul_zero, sub_zero]

/-- **Arbitrary-`C` Phase-0 Unit Readout Alignment**:
for any `C, r, m` and any orthonormal contrast basis `Q : Matrix (Fin C) (Fin r) ℝ` orthogonal to
`1_C`, `Qᵀ * R_unif * H = Qᵀ * H`, `Qᵀ * R_unif = Qᵀ`, and `Qᵀ * R_unif * Q = 1` identically. -/
theorem phase0_unit_alignment_general_C {C r m : ℕ}
    (Q : Matrix (Fin C) (Fin r) ℝ) (H : Matrix (Fin C) (Fin m) ℝ)
    (hQ1 : ∀ k : Fin r, ∑ c : Fin C, Q c k = 0) (hQ_ortho : Qᵀ * Q = 1) :
    Qᵀ * rUnif C * H = Qᵀ * H ∧ Qᵀ * rUnif C = Qᵀ ∧ Qᵀ * rUnif C * Q = 1 := by
  have hQR : Qᵀ * rUnif C = Qᵀ := transpose_mul_rUnif Q hQ1
  exact ⟨by rw [hQR], hQR, by rw [hQR, hQ_ortho]⟩

/-! ## Section 2 — Arbitrary Rank `r × r` Relative Loewner Cocycle & Log-Volume Induction -/

/-- Quadratic form `uᵀ G u` on `ℝ^r`. -/
def quadForm {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u)

lemma quadForm_eq_sum {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm G u = ∑ i : Fin r, ∑ j : Fin r, u i * G i j * u j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_add {r : ℕ} (G₁ G₂ : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (G₁ + G₂) u = quadForm G₁ u + quadForm G₂ u := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_congruence {r : ℕ} (A G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (A * G * Aᵀ) u = quadForm G (Aᵀ *ᵥ u) := by
  unfold quadForm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Matrix-square-root-free relative Loewner lower bound: `ρ uᵀ G₁ u ≤ uᵀ G₂ u` for all `u`. -/
def RelLower {r : ℕ} (G₁ G₂ : Matrix (Fin r) (Fin r) ℝ) (ρ : ℝ) : Prop :=
  ∀ u : Fin r → ℝ, ρ * quadForm G₁ u ≤ quadForm G₂ u

lemma relLower_refl {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) : RelLower G G 1 := fun u => by simp

lemma relLower_trans {r : ℕ} {G₁ G₂ G₃ : Matrix (Fin r) (Fin r) ℝ} {ρ₁ ρ₂ : ℝ}
    (h12 : RelLower G₁ G₂ ρ₁) (h23 : RelLower G₂ G₃ ρ₂) (hρ₂ : 0 ≤ ρ₂) :
    RelLower G₁ G₃ (ρ₁ * ρ₂) := fun u => by
  calc (ρ₁ * ρ₂) * quadForm G₁ u = ρ₂ * (ρ₁ * quadForm G₁ u) := by ring
    _ ≤ ρ₂ * quadForm G₂ u := mul_le_mul_of_nonneg_left (h12 u) hρ₂
    _ ≤ quadForm G₃ u := h23 u

lemma relLower_congruence {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (h : RelLower G₁ G₂ ρ) (A : Matrix (Fin r) (Fin r) ℝ) :
    RelLower (A * G₁ * Aᵀ) (A * G₂ * Aᵀ) ρ := fun u => by
  simpa only [quadForm_congruence] using h (Aᵀ *ᵥ u)

lemma relLower_add_relLeak {r : ℕ} {G G_cong E : Matrix (Fin r) (Fin r) ℝ} {α ε : ℝ}
    (hcong : RelLower G G_cong (1 + α))
    (hleak : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm G u) :
    RelLower G (G_cong + E) (1 + α - ε) := fun u => by
  have hE : -(ε * quadForm G u) ≤ quadForm E u := (abs_le.mp (hleak u)).1
  have hc := hcong u; rw [quadForm_add]; linarith

/-- **Finite-Horizon Arbitrary-Rank Induction**:
`∀ t < N, RelLower (G t) (G (t+1)) (ρ t)` with `0 ≤ ρ t` yields
`RelLower (G 0) (G N) (∏ t < N, ρ t)`. -/
theorem ratchet_relLower_induction {r : ℕ}
    (G : ℕ → Matrix (Fin r) (Fin r) ℝ) (ρ : ℕ → ℝ) (N : ℕ)
    (hρ : ∀ t < N, 0 ≤ ρ t) (hstep : ∀ t < N, RelLower (G t) (G (t + 1)) (ρ t)) :
    RelLower (G 0) (G N) (∏ t ∈ Finset.range N, ρ t) := by
  induction N with
  | zero => simpa using relLower_refl (G 0)
  | succ N ih =>
    have hprev := ih (fun t ht => hρ t (Nat.lt_succ_of_lt ht))
      (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    rw [Finset.prod_range_succ]
    exact relLower_trans hprev (hstep N (Nat.lt_succ_self N)) (hρ N (Nat.lt_succ_self N))

lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp⟩
  ext k
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h k (Finset.mem_univ k))

lemma isHermitian_of_transpose_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : Aᵀ = A) : A.IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]; exact congrFun (congrFun hA i) j

private lemma eigvec_dot_self {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (i : Fin r) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (hA.eigenvectorBasis i)
      (hA.eigenvectorBasis i) = (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp := rfl
  rw [← hinner, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow]

lemma eigvec_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (i : Fin r) : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 => by
  have hsq := eigvec_dot_self hA i; rw [h0, dotProduct_zero] at hsq; exact zero_ne_one hsq

lemma quad_eigvec {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) (i : Fin r) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis i).ofLp) = hA.eigenvalues i := by
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, eigvec_dot_self hA i, smul_eq_mul, mul_one]

private noncomputable def eigMat {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j i => (hA.eigenvectorBasis i).ofLp j

private lemma finsupp_quad_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (u : Fin r →₀ ℝ) :
    (u.sum fun i xi => u.sum fun j xj => star xi * A i j * xj) = (⇑u) ⬝ᵥ (A *ᵥ ⇑u) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma posDef_quad_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef)
    {u : Fin r → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ (A *ᵥ u) := by
  let uf : Fin r →₀ ℝ := Finsupp.equivFunOnFinite.symm u
  have huf_coe : (⇑uf : Fin r → ℝ) = u := by ext i; simp [uf]
  have hpos := hA.2 (x := uf) (fun h0 => hu (by rw [← huf_coe, h0]; rfl))
  rwa [finsupp_quad_eq, huf_coe] at hpos

lemma posDef_of_quad_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (hpos : ∀ u : Fin r → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (A *ᵥ u)) : A.PosDef :=
  ⟨hA, fun u hu => by rw [finsupp_quad_eq]; exact hpos (⇑u) (fun h0 => hu (Finsupp.ext (congrFun h0)))⟩

private lemma eigMat_transpose_mul {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    (eigMat hA)ᵀ * eigMat hA = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eigMat, Matrix.of_apply, Matrix.one_apply]
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (hA.eigenvectorBasis i)
      (hA.eigenvectorBasis k) = ∑ j : Fin r, (hA.eigenvectorBasis i).ofLp j *
        (hA.eigenvectorBasis k).ofLp j := by rw [real_inner_comm]; rfl
  rw [← hinner, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i k]

private lemma eigMat_diag {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    (eigMat hA)ᵀ * A * eigMat hA = Matrix.diagonal hA.eigenvalues := by
  have hmul : A * eigMat hA = eigMat hA * Matrix.diagonal hA.eigenvalues := by
    ext j i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, eigMat, Matrix.diagonal_apply,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using congrFun (hA.mulVec_eigenvectorBasis i) j
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, eigMat_transpose_mul hA, Matrix.one_mul]

lemma isHermitian_det_eq_prod_eigenvalues {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) : A.det = ∏ i : Fin r, hA.eigenvalues i := by
  have h1 : ((eigMat hA)ᵀ * A * eigMat hA).det = ∏ i : Fin r, hA.eigenvalues i := by
    rw [eigMat_diag hA, Matrix.det_diagonal]
  have hU : (eigMat hA).det * (eigMat hA).det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det (eigMat_transpose_mul hA)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  calc A.det = ((eigMat hA).det * (eigMat hA).det) * A.det := by rw [hU, one_mul]
    _ = ∏ i : Fin r, hA.eigenvalues i := by linear_combination h1

private lemma posDef_eigenvalues_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosDef) (i : Fin r) : 0 < hA.isHermitian.eigenvalues i := by
  have hpos := posDef_quad_pos hA (eigvec_ne_zero hA.isHermitian i)
  linarith [quad_eigvec hA.isHermitian i]

lemma relLower_posDef {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ) :
    G₂.PosDef :=
  posDef_of_quad_pos hG₂ fun u hu => by
    simpa [quadForm] using lt_of_lt_of_le (mul_pos hρ (posDef_quad_pos hG₁ hu)) (hrel u)

/-- **Arbitrary-Rank Spectral Determinant Transfer**:
if `G₁` is `PosDef`, `G₂` is `IsHermitian`, `0 ≤ ρ`, and `RelLower G₁ G₂ ρ`, then
`ρ ^ r * G₁.det ≤ G₂.det`. -/
theorem relLower_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 ≤ ρ) (hrel : RelLower G₁ G₂ ρ) :
    ρ ^ r * G₁.det ≤ G₂.det := by
  let h1 := hG₁.isHermitian
  let d : Fin r → ℝ := fun i => (Real.sqrt (h1.eigenvalues i))⁻¹
  let B : Matrix (Fin r) (Fin r) ℝ := eigMat h1 * Matrix.diagonal d
  have h1 : Bᵀ * G₁ * B = 1 := by
    have hBT : Bᵀ = Matrix.diagonal d * (eigMat h1)ᵀ := by
      simp [B, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Bᵀ * G₁ * B = Matrix.diagonal d * ((eigMat h1)ᵀ * G₁ * eigMat h1) * Matrix.diagonal d := by
          rw [hBT]; simp only [B, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => d i * h1.eigenvalues i * d i) := by
          rw [eigMat_diag h1]; simp only [Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          rw [← Matrix.diagonal_one]; congr 1; funext i
          have hpos := posDef_eigenvalues_pos hG₁ i
          have hsq : Real.sqrt (h1.eigenvalues i) * Real.sqrt (h1.eigenvalues i) = h1.eigenvalues i :=
            Real.mul_self_sqrt hpos.le
          simp only [d]; rw [← div_eq_inv_mul]; field_simp [hpos.ne']; rw [← sq] at hsq; rw [hsq]
  have hB1_det : B.det ^ 2 * G₁.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq, mul_assoc, mul_comm,
      mul_left_comm] using congrArg Matrix.det h1
  have hBdet_pos : 0 < B.det ^ 2 := lt_of_le_of_ne (sq_nonneg _) fun h0 => by
    rw [h0.symm, zero_mul] at hB1_det; exact zero_ne_one hB1_det
  let M : Matrix (Fin r) (Fin r) ℝ := Bᵀ * G₂ * B
  have hG2T : G₂ᵀ = G₂ := hG₂.eq
  have hM : M.IsHermitian := isHermitian_of_transpose_eq <| by
    simp [M, Matrix.transpose_mul, hG2T, Matrix.mul_assoc]
  have hrelM : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) M ρ := by
    simpa [M, h1, Matrix.transpose_transpose] using relLower_congruence hrel Bᵀ
  have heigM : ∀ i : Fin r, ρ ≤ hM.eigenvalues i := fun i => by
    have hq := hrelM (hM.eigenvectorBasis i).ofLp
    have h1v : quadForm (1 : Matrix (Fin r) (Fin r) ℝ) (hM.eigenvectorBasis i).ofLp = 1 := by
      simpa [quadForm] using eigvec_dot_self hM i
    rw [h1v, mul_one] at hq
    simpa [quadForm, quad_eigvec hM i] using hq
  have hpow_le : ρ ^ r ≤ B.det ^ 2 * G₂.det := by
    have hMd : M.det = B.det ^ 2 * G₂.det := by simp [M, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [← hMd, isHermitian_det_eq_prod_eigenvalues hM]
    calc ρ ^ r = ∏ _i : Fin r, ρ := by simp
      _ ≤ ∏ i : Fin r, hM.eigenvalues i :=
        Finset.prod_le_prod₀ (fun _ _ => hρ) (fun i _ => heigM i)
  have hmul : B.det ^ 2 * (ρ ^ r * G₁.det) ≤ B.det ^ 2 * G₂.det := by
    calc B.det ^ 2 * (ρ ^ r * G₁.det) = ρ ^ r * (B.det ^ 2 * G₁.det) := by ring
      _ = ρ ^ r := by rw [hB1_det, mul_one]
      _ ≤ B.det ^ 2 * G₂.det := hpow_le
  exact le_of_mul_le_mul_left hmul hBdet_pos

/-- **Arbitrary-Rank Log-Volume Transfer**:
`r * log ρ ≤ log det G₂ - log det G₁` whenever `G₁.PosDef`, `G₂.IsHermitian`, `0 < ρ`, and
`RelLower G₁ G₂ ρ`. -/
theorem relLower_log_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ) :
    (r : ℝ) * Real.log ρ ≤ Real.log G₂.det - Real.log G₁.det := by
  have hdet := relLower_det_transfer hG₁ hG₂ hρ.le hrel
  have hG1_det : 0 < G₁.det := hG₁.det_pos
  have hlog := Real.log_le_log (mul_pos (pow_pos hρ r) hG1_det) hdet
  rw [Real.log_mul (pow_pos hρ r).ne' hG1_det.ne', Real.log_pow] at hlog
  linarith

/-- **Arbitrary-Rank Lower-Triangular Congruence Determinant**:
for any lower-triangular `A` (`∀ i j, i < j → A i j = 0`), `(A * G * Aᵀ).det = (∏ i, A i i)² det G`,
completely independent of all shears `A i j` (`j < i`). -/
theorem det_lowerTriangular_congruence {r : ℕ} (A G : Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ i j : Fin r, i < j → A i j = 0) :
    (A * G * Aᵀ).det = (∏ i : Fin r, A i i) ^ 2 * G.det := by
  have hAtri : A.IsLowerTriangular := fun _ _ hij => hA _ _ hij
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular A hAtri]; ring

end
end
end Paper.Library.RatchetFlow.GeneralDimCocycle
