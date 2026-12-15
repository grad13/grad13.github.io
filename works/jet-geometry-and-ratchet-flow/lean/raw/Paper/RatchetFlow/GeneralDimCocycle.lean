module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

/-!
# Paper.RatchetFlow.GeneralDimCocycle — Full Finite-Dimensional Ratchet Metric & Primal–Dual Algebra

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

namespace Paper.RatchetFlow.GeneralDimCocycle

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

private lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp⟩
  ext k
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h k (Finset.mem_univ k))

private lemma isHermitian_of_transpose_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : Aᵀ = A) : A.IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]; exact congrFun (congrFun hA i) j

private lemma eigvec_dot_self {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (i : Fin r) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin r)) _ (hA.eigenvectorBasis i)
      (hA.eigenvectorBasis i) = (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp := rfl
  rw [← hinner, real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow]

private lemma eigvec_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (i : Fin r) : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 => by
  have hsq := eigvec_dot_self hA i; rw [h0, dotProduct_zero] at hsq; exact zero_ne_one hsq

private lemma quad_eigvec {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) (i : Fin r) :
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

private lemma posDef_of_quad_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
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

private lemma isHermitian_det_eq_prod_eigenvalues {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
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

/-- **Finite-Horizon Arbitrary-Rank Log-Volume Telescope**:
along a Ratchet trajectory from `(G 0).PosDef`, `G N` stays `PosDef` and
`r * ∑_{t < N} log(ρ t) ≤ log det G(N) - log det G(0)`. -/
theorem ratchet_log_det_telescope_gen {r : ℕ}
    (G : ℕ → Matrix (Fin r) (Fin r) ℝ) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).PosDef) (hGN : (G N).IsHermitian)
    (hρ : ∀ t < N, 0 < ρ t) (hstep : ∀ t < N, RelLower (G t) (G (t + 1)) (ρ t)) :
    (G N).PosDef ∧
    (∏ t ∈ Finset.range N, ρ t) ^ r * (G 0).det ≤ (G N).det ∧
    (r : ℝ) * ∑ t ∈ Finset.range N, Real.log (ρ t) ≤ Real.log (G N).det - Real.log (G 0).det := by
  have hrel := ratchet_relLower_induction G ρ N (fun t ht => (hρ t ht).le) hstep
  have hprod_pos : 0 < ∏ t ∈ Finset.range N, ρ t :=
    Finset.prod_pos fun t ht => hρ t (Finset.mem_range.mp ht)
  have hlog := relLower_log_det_transfer hG0 hGN hprod_pos hrel
  rw [Real.log_prod (fun t ht => (hρ t (Finset.mem_range.mp ht)).ne')] at hlog
  exact ⟨relLower_posDef hG0 hGN hprod_pos hrel, relLower_det_transfer hG0 hGN hprod_pos.le hrel, hlog⟩

/-- **Arbitrary-Rank Lower-Triangular Congruence Determinant**:
for any lower-triangular `A` (`∀ i j, i < j → A i j = 0`), `(A * G * Aᵀ).det = (∏ i, A i i)² det G`,
completely independent of all shears `A i j` (`j < i`). -/
theorem det_lowerTriangular_congruence {r : ℕ} (A G : Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ i j : Fin r, i < j → A i j = 0) :
    (A * G * Aᵀ).det = (∏ i : Fin r, A i i) ^ 2 * G.det := by
  have hAtri : A.IsLowerTriangular := fun _ _ hij => hA _ _ hij
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular A hAtri]; ring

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

private lemma grassmannAlign_smul_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    grassmannAlign (a • V) (b • H) = grassmannAlign V H := by
  have hV : a • V = V * (a • (1 : Matrix (Fin r) (Fin r) ℝ)) := by simp [Matrix.mul_smul, Matrix.mul_one]
  have hH : b • H = H * (b • (1 : Matrix (Fin r) (Fin r) ℝ)) := by simp [Matrix.mul_smul, Matrix.mul_one]
  have hda : (a • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := by simp [pow_ne_zero r ha]
  have hdb : (b • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := by simp [pow_ne_zero r hb]
  rw [hV, hH]; exact grassmannAlign_gl_invariant V H _ _ hda hdb

/-- **Exact Layerwise Dinh-Gauge Invariance**: `grassmannAlign (λ V) (λ⁻¹ H) = grassmannAlign V H`. -/
theorem grassmannAlign_dinh_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    grassmannAlign (lam • V) (lam⁻¹ • H) = grassmannAlign V H :=
  grassmannAlign_smul_invariant V H hlam (inv_ne_zero hlam)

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
end Paper.RatchetFlow.GeneralDimCocycle
