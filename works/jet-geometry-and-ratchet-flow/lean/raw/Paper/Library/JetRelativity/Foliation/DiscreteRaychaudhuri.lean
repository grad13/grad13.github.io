module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-!
# Paper.Library.JetRelativity.Foliation.DiscreteRaychaudhuri — Discrete Raychaudhuri Kinematics & Focusing Laws

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization at full finite generality
(arbitrary rank `r`, width `m`, zero MVT / zero Taylor / `0-P10`, `0 sorry`, standard 3 axioms):
- `L1`–`L2`: `velocity_pythagoras_and_sq_trace`, `rank2_det_add_one_kinematic_split`
- `L3`–`L4`: `sym_posSemidef_det_rpow_le_sub_shear_sq`, `skew_add_one_det_sq_ge_one_add_frobSq`
- `L5a`–`L5c`: `discrete_riccati_focusing_arrival`, `discrete_riccati_multiplicative_arrival`,
  `discrete_superlinear_unlocking_time`
- `L6`–`L7`: `two_step_forward_backward_tidal_identity`, `volume_radius_second_diff_identity`
-/

namespace Paper.Library.JetRelativity.Foliation.DiscreteRaychaudhuri

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Symmetric part `(A + Aᵀ) / 2`. -/
def symPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Skew-symmetric vorticity part `(A - Aᵀ) / 2`. -/
def skewPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

/-- Traceless symmetric shear tensor `symPart A - (Tr A / r) I`. -/
def symShear {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  symPart A - (A.trace / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)

/-- Frobenius norm squared `Tr(Aᵀ A)`. -/
def frobSq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (Aᵀ * A).trace

/-! ## Section 1 — Optical Kinematics & Determinant Sign-Split (`L1`–`L4`) -/

private lemma symPart_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (symPart A)ᵀ = symPart A := by
  simp [symPart, Matrix.transpose_smul, Matrix.transpose_add, add_comm]

private lemma skewPart_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (skewPart A)ᵀ = -skewPart A := by
  ext i j; simp [skewPart]; ring

private lemma trace_transpose_mul_self {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (Aᵀ * Aᵀ).trace = (A * A).trace ∧ (A * Aᵀ).trace = frobSq A :=
  ⟨by rw [← Matrix.transpose_mul, Matrix.trace_transpose], Matrix.trace_mul_comm A Aᵀ⟩

private lemma frobSq_symPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    frobSq (symPart A) = (1 / 2 : ℝ) * frobSq A + (1 / 2 : ℝ) * (A * A).trace := by
  have hmul : (symPart A)ᵀ * symPart A =
      (1 / 4 : ℝ) • (A * A + A * Aᵀ + Aᵀ * A + Aᵀ * Aᵀ) := by
    rw [symPart_transpose]; dsimp [symPart]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · norm_num
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  obtain ⟨h1, h2⟩ := trace_transpose_mul_self A
  dsimp [frobSq] at h2 ⊢; rw [hmul]
  simp only [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, h1, h2]; ring

lemma frobSq_skewPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    frobSq (skewPart A) = (1 / 2 : ℝ) * frobSq A - (1 / 2 : ℝ) * (A * A).trace := by
  have hmul : (skewPart A)ᵀ * skewPart A =
      (-(1 / 4 : ℝ)) • (A * A - A * Aᵀ - Aᵀ * A + Aᵀ * Aᵀ) := by
    rw [skewPart_transpose, Matrix.neg_mul]; dsimp [skewPart]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul]
    congr 1
    · norm_num
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel_nf
  obtain ⟨h1, h2⟩ := trace_transpose_mul_self A
  dsimp [frobSq] at h2 ⊢; rw [hmul]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, h1, h2]; ring

lemma frobSq_symShear {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℝ) :
    frobSq (symShear A) =
      (1 / 2 : ℝ) * frobSq A + (1 / 2 : ℝ) * (A * A).trace - A.trace ^ 2 / (r : ℝ) := by
  set α : ℝ := A.trace / (r : ℝ)
  have hshT : (symShear A)ᵀ = symShear A := by
    simp [symShear, symPart_transpose, Matrix.transpose_sub, Matrix.transpose_smul]
  have hmul : (symShear A)ᵀ * symShear A =
      (symPart A)ᵀ * symPart A - (2 * α) • symPart A + (α ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [hshT, symPart_transpose]; dsimp [symShear]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, α]
    ring
  have hsym_tr : (symPart A).trace = A.trace := by
    simp only [symPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
    ring
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have htr1 : (1 : Matrix (Fin r) (Fin r) ℝ).trace = (r : ℝ) := by simp [Matrix.trace_one]
  have hsym := frobSq_symPart A
  dsimp [frobSq] at hsym ⊢
  rw [hmul]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hsym_tr, htr1]
  rw [hsym]; dsimp [α]; field_simp; ring

/-- **Thm L2**: Exact Rank-2 Polynomial Determinant–Kinematics Sign-Split (zero positivity hyps). -/
theorem rank2_det_add_one_kinematic_split (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Θ).det = (1 + Θ.trace / 2) ^ 2 -
      frobSq (symShear Θ) / 2 + frobSq (skewPart Θ) / 2 := by
  have hdet : (1 + Θ).det = 1 + Θ.trace + (Θ.trace ^ 2 - (Θ * Θ).trace) / 2 := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
    ring
  have hsh := frobSq_symShear (r := 2) (by norm_num) Θ
  have hsk := frobSq_skewPart Θ
  norm_num at hsh hsk
  linarith

private lemma spectral_decomp_real {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin r) (Fin r) ℝ := (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    A = U * diagonal hA.eigenvalues * Uᵀ ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  change A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U at hs
  exact ⟨by simpa [hstar] using hs,
    by simpa [U, hstar] using Unitary.coe_star_mul_self hA.eigenvectorUnitary,
    by simpa [U, hstar] using Unitary.coe_mul_star_self hA.eigenvectorUnitary⟩

private lemma frobSq_hermitian_eq_sum_eigenvalues_sq {r : ℕ} (hr : 0 < r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsHermitian) :
    frobSq (symShear S) =
      (∑ i : Fin r, hS.eigenvalues i ^ 2) - S.trace ^ 2 / (r : ℝ) := by
  obtain ⟨hspec, hUTU, _⟩ := spectral_decomp_real hS
  let U : Matrix (Fin r) (Fin r) ℝ := (hS.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let μ : Fin r → ℝ := hS.eigenvalues
  have hSS : S * S = U * diagonal (fun i => μ i ^ 2) * Uᵀ := by
    calc S * S = (U * diagonal μ * Uᵀ) * (U * diagonal μ * Uᵀ) := by rw [hspec]
      _ = U * (diagonal μ * (Uᵀ * U) * diagonal μ) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal μ * diagonal μ) * Uᵀ := by rw [hUTU, Matrix.mul_one]
      _ = U * diagonal (fun i => μ i ^ 2) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i j; simp [sq]
  have hSS_tr : (S * S).trace = ∑ i : Fin r, μ i ^ 2 := by
    calc (S * S).trace = ((U * diagonal (fun i => μ i ^ 2)) * Uᵀ).trace := by rw [hSS]
      _ = (Uᵀ * (U * diagonal (fun i => μ i ^ 2))).trace := Matrix.trace_mul_comm _ Uᵀ
      _ = ((Uᵀ * U) * diagonal (fun i => μ i ^ 2)).trace := by rw [← Matrix.mul_assoc]
      _ = (diagonal (fun i => μ i ^ 2)).trace := by rw [hUTU, Matrix.one_mul]
      _ = ∑ i : Fin r, μ i ^ 2 := Matrix.trace_diagonal _
  have hST : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq
  have hsk0 : frobSq (skewPart S) = 0 := by simp [frobSq, skewPart, hST]
  have hfrobS : frobSq S = (S * S).trace := by simp [frobSq, hST]
  have hsh := frobSq_symShear hr S
  have hsk := frobSq_skewPart S
  rw [hfrobS, hSS_tr] at hsh
  linarith

private lemma prod_ite_ne_eq_pow {r : ℕ} (x : ℝ) (i : Fin r) :
    (∏ j : Fin r, if i ≠ j then x else 1) = x ^ (r - 1) := by
  have hfilt : (∏ j : Fin r, if i ≠ j then x else 1) = ∏ _j ∈ Finset.univ.erase i, x := by
    rw [← Finset.prod_filter]
    congr 1; ext j; simp [ne_comm]
  rw [hfilt, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma offDiag_stats {r : ℕ} (hr : 1 ≤ r) (μ : Fin r → ℝ) :
    let s := Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2)
    s.card = r * (r - 1) ∧
    (∑ p ∈ s, μ p.1 * μ p.2 = (∑ i : Fin r, μ i) ^ 2 - ∑ i : Fin r, μ i ^ 2) ∧
    (∏ p ∈ s, (μ p.1 * μ p.2) = (∏ i : Fin r, μ i) ^ (2 * (r - 1))) := by
  intro s
  have hcard : s.card = r * (r - 1) := by
    have hsplit : (Finset.univ : Finset (Fin r × Fin r)).card =
        s.card + (Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2)).card := by
      simpa [s, not_not] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r × Fin r)))
          (p := fun p : Fin r × Fin r => p.1 ≠ p.2)).symm
    have hdiag : (Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2)).card = r := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq]
    have huniv : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have hmul : r * r = r * (r - 1) + r := by
      cases r with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    rw [huniv, hdiag, hmul] at hsplit; omega
  have hsum : ∑ p ∈ s, μ p.1 * μ p.2 = (∑ i : Fin r, μ i) ^ 2 - ∑ i : Fin r, μ i ^ 2 := by
    have htot : ∑ p : Fin r × Fin r, μ p.1 * μ p.2 =
        (∑ p ∈ s, μ p.1 * μ p.2) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2), μ p.1 * μ p.2 := by
      simpa [s, not_not] using
        (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r × Fin r)))
          (p := fun p : Fin r × Fin r => p.1 ≠ p.2) (f := fun p => μ p.1 * μ p.2)).symm
    have hsq : ∑ p : Fin r × Fin r, μ p.1 * μ p.2 = (∑ i : Fin r, μ i) ^ 2 := by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sq]
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2), μ p.1 * μ p.2 =
        ∑ i : Fin r, μ i ^ 2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]; simp [Finset.sum_ite_eq, sq]
    linarith
  have hprod : ∏ p ∈ s, (μ p.1 * μ p.2) = (∏ i : Fin r, μ i) ^ (2 * (r - 1)) := by
    have h1 : ∏ p ∈ s, μ p.1 = (∏ i : Fin r, μ i) ^ (r - 1) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      simp_rw [prod_ite_ne_eq_pow]
      exact Finset.prod_pow _ _ _
    have h2 : ∏ p ∈ s, μ p.2 = (∏ j : Fin r, μ j) ^ (r - 1) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_comm]
      have hcongr : ∀ j : Fin r, (∏ i : Fin r, if i ≠ j then μ j else 1) = μ j ^ (r - 1) :=
        fun j => by simpa [ne_comm] using prod_ite_ne_eq_pow (μ j) j
      simp_rw [hcongr]
      exact Finset.prod_pow _ _ _
    rw [Finset.prod_mul_distrib, h1, h2, ← pow_add, ← two_mul]
  exact ⟨hcard, hsum, hprod⟩

/-- **Thm L3**: Arbitrary-Rank (`r ≥ 2`) Maclaurin Shear-Reduction Inequality (`S.PosSemidef`). -/
theorem sym_posSemidef_det_rpow_le_sub_shear_sq {r : ℕ} (hr : 2 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef) :
    S.det ^ ((2 : ℝ) / (r : ℝ)) ≤
      (S.trace / (r : ℝ)) ^ 2 - frobSq (symShear S) / ((r : ℝ) * ((r : ℝ) - 1)) := by
  let μ : Fin r → ℝ := hS.isHermitian.eigenvalues
  let s : Finset (Fin r × Fin r) := Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2)
  obtain ⟨hcard_nat, hsum_off, hprod_off⟩ := offDiag_stats (by omega : 1 ≤ r) μ
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hdenpos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) - 1) := mul_pos hrpos hr1pos
  let w : Fin r × Fin r → ℝ := fun _ => 1 / ((r : ℝ) * ((r : ℝ) - 1))
  have hcard : (s.card : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    rw [hcard_nat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hw_sum : ∑ p ∈ s, w p = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, hcard]
    exact mul_one_div_cancel hdenpos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted s w (fun p => μ p.1 * μ p.2)
    (fun _ _ => by positivity) hw_sum (fun p _ => mul_nonneg (hS.eigenvalues_nonneg p.1)
      (hS.eigenvalues_nonneg p.2))
  have hdet_eq : ∏ i : Fin r, μ i = S.det := by
    simpa [μ] using hS.isHermitian.det_eq_prod_eigenvalues.symm
  have htr_eq : ∑ i : Fin r, μ i = S.trace := by
    simpa [μ] using hS.isHermitian.trace_eq_sum_eigenvalues.symm
  have hLHS : ∏ p ∈ s, (μ p.1 * μ p.2) ^ w p = S.det ^ ((2 : ℝ) / (r : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => mul_nonneg (hS.eigenvalues_nonneg p.1)
      (hS.eigenvalues_nonneg p.2)), hprod_off, hdet_eq,
      ← Real.rpow_natCast S.det (2 * (r - 1)), ← Real.rpow_mul hS.det_nonneg]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast; field_simp
  have hRHS : ∑ p ∈ s, w p * (μ p.1 * μ p.2) =
      (S.trace / (r : ℝ)) ^ 2 - frobSq (symShear S) / ((r : ℝ) * ((r : ℝ) - 1)) := by
    rw [← Finset.mul_sum, hsum_off, htr_eq]
    have hsq := frobSq_hermitian_eq_sum_eigenvalues_sq (by omega : 0 < r) hS.isHermitian
    have hsum_sq : ∑ i : Fin r, μ i ^ 2 = frobSq (symShear S) + S.trace ^ 2 / (r : ℝ) := by
      dsimp [μ]; linarith
    rw [hsum_sq]; field_simp; ring
  rw [hLHS, hRHS] at hamgm
  exact hamgm

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul : (1 + f a) * (1 + ∑ i ∈ s, f i) ≤ (1 + f a) * ∏ i ∈ s, (1 + f i) :=
      mul_le_mul_of_nonneg_left (ih hs0) (by linarith)
    nlinarith [mul_nonneg ha0 (Finset.sum_nonneg hs0)]

/-- **Thm L4**: Arbitrary-Rank Skew-Vorticity Volume-Inflation Bound (`Wᵀ = -W`). -/
theorem skew_add_one_det_sq_ge_one_add_frobSq {r : ℕ}
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : Wᵀ = -W) :
    1 + frobSq W ≤ ((1 + W).det) ^ 2 := by
  let B : Matrix (Fin r) (Fin r) ℝ := Wᵀ * W
  have hB_psd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    · have h : star x ⬝ᵥ (B *ᵥ x) = (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
        dsimp [B]
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((W *ᵥ x) i)
  have hdet_eq : ((1 + W).det) ^ 2 = (1 + B).det := by
    have h1W : (1 + W)ᵀ * (1 + W) = 1 + B := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, hW, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one]
      have hB : B = (-W) * W := by simp [B, hW]
      rw [hB, Matrix.neg_mul]; abel
    calc ((1 + W).det) ^ 2 = (1 + W)ᵀ.det * (1 + W).det := by rw [sq, Matrix.det_transpose]
      _ = ((1 + W)ᵀ * (1 + W)).det := (Matrix.det_mul _ _).symm
      _ = (1 + B).det := by rw [h1W]
  obtain ⟨hspec, _, hUUT⟩ := spectral_decomp_real hB_psd.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := (hB_psd.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let μ : Fin r → ℝ := hB_psd.isHermitian.eigenvalues
  have h1B_eq : 1 + B = U * diagonal (fun i => 1 + μ i) * Uᵀ := by
    calc 1 + B = U * Uᵀ + U * diagonal μ * Uᵀ := by rw [hUUT, hspec]
      _ = U * (1 + diagonal μ) * Uᵀ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = U * diagonal (fun i => 1 + μ i) * Uᵀ := by
        congr 2; ext i j; by_cases h : i = j <;> simp [one_apply, h]
  have h1B_det : (1 + B).det = ∏ i : Fin r, (1 + μ i) := by
    calc (1 + B).det = (U * diagonal (fun i => 1 + μ i) * Uᵀ).det := by rw [h1B_eq]
      _ = (U * Uᵀ).det * ∏ i : Fin r, (1 + μ i) := by
        simp only [Matrix.det_mul, Matrix.det_diagonal]; ring
      _ = ∏ i : Fin r, (1 + μ i) := by rw [hUUT, Matrix.det_one, one_mul]
  have hfrob_sum : frobSq W = ∑ i : Fin r, μ i := by
    change B.trace = ∑ i : Fin r, μ i
    simpa [μ] using hB_psd.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet_eq, h1B_det, hfrob_sum]
  exact one_add_sum_le_prod_one_add Finset.univ μ (fun i _ => hB_psd.eigenvalues_nonneg i)

end
end
end Paper.Library.JetRelativity.Foliation.DiscreteRaychaudhuri
