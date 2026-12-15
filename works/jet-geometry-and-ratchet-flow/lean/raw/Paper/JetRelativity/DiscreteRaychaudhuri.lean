module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-!
# Paper.JetRelativity.DiscreteRaychaudhuri — Discrete Raychaudhuri Kinematics & Focusing Laws

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization at full finite generality
(arbitrary rank `r`, width `m`, zero MVT / zero Taylor / `0-P10`, `0 sorry`, standard 3 axioms):
- `L1`–`L2`: `velocity_pythagoras_and_sq_trace`, `rank2_det_add_one_kinematic_split`
- `L3`–`L4`: `sym_posSemidef_det_rpow_le_sub_shear_sq`, `skew_add_one_det_sq_ge_one_add_frobSq`
- `L5a`–`L5c`: `discrete_riccati_focusing_arrival`, `discrete_riccati_multiplicative_arrival`,
  `discrete_superlinear_unlocking_time`
- `L6`–`L7`: `two_step_forward_backward_tidal_identity`, `volume_radius_second_diff_identity`
-/

namespace Paper.JetRelativity.DiscreteRaychaudhuri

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

private lemma frobSq_skewPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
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

private lemma frobSq_symShear {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℝ) :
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

/-- **Thm L1**: Exact Discrete Optical Pythagorean & Squared-Trace Sign-Split (arbitrary `r > 0`). -/
theorem velocity_pythagoras_and_sq_trace {r : ℕ} (hr : 0 < r)
    (Θ : Matrix (Fin r) (Fin r) ℝ) :
    frobSq Θ = Θ.trace ^ 2 / (r : ℝ) + frobSq (symShear Θ) + frobSq (skewPart Θ) ∧
    -(Θ * Θ).trace = -(Θ.trace ^ 2 / (r : ℝ)) - frobSq (symShear Θ) + frobSq (skewPart Θ) := by
  have hsh := frobSq_symShear hr Θ
  have hsk := frobSq_skewPart Θ
  constructor <;> linarith

/-- **Thm L2**: Exact Rank-2 Polynomial Determinant–Kinematics Sign-Split (zero positivity hyps). -/
theorem rank2_det_add_one_kinematic_split (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Θ).det = (1 + Θ.trace / 2) ^ 2 -
      frobSq (symShear Θ) / 2 + frobSq (skewPart Θ) / 2 := by
  have hdet : (1 + Θ).det = 1 + Θ.trace + (Θ.trace ^ 2 - (Θ * Θ).trace) / 2 := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
    ring
  have hL1 := (velocity_pythagoras_and_sq_trace (r := 2) (by norm_num) Θ).2
  norm_num at hL1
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
  have hL1 := (velocity_pythagoras_and_sq_trace hr S).1
  rw [hsk0, add_zero, hfrobS, hSS_tr] at hL1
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

/-! ## Section 2 — Discrete Hawking–Penrose Riccati & Superlinear Unlocking (`L5a`–`L5c`) -/

/-- **Thm L5a**: Euler Discrete Riccati Focusing Arrival Time (guarded `hstep`, zero `c * u 0` cap). -/
theorem discrete_riccati_focusing_arrival (u : ℕ → ℝ) (c ε : ℝ)
    (hc : 0 < c) (hε0 : 0 < ε) (hεu : ε < u 0)
    (hstep : ∀ t, ε < u t → u (t + 1) - u t ≤ -(c * u t ^ 2)) :
    ∃ t : ℕ, t ≤ Nat.ceil ((1 / ε - 1 / u 0) / c) ∧ u t ≤ ε := by
  let N : ℕ := Nat.ceil ((1 / ε - 1 / u 0) / c)
  by_contra hnone
  have hgt : ∀ t : ℕ, t ≤ N → ε < u t := fun t ht => lt_of_not_ge fun hle => hnone ⟨t, ht, hle⟩
  have hN_pos : 0 < N :=
    Nat.ceil_pos.mpr (div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hε0 hεu)) hc)
  have hinc : ∀ t : ℕ, t < N → c < 1 / u (t + 1) - 1 / u t := fun t ht => by
    have hut : 0 < u t := lt_trans hε0 (hgt t ht.le)
    have hut1 : 0 < u (t + 1) := lt_trans hε0 (hgt (t + 1) ht)
    have hmul : u (t + 1) ≤ u t * (1 - c * u t) := by linarith [hstep t (hgt t ht.le)]
    have h1cu_pos : 0 < 1 - c * u t := by
      by_contra hle
      have : u t * (1 - c * u t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hut.le (le_of_not_gt hle)
      linarith
    have hinv_le : 1 / (u t * (1 - c * u t)) ≤ 1 / u (t + 1) :=
      one_div_le_one_div_of_le hut1 hmul
    have hid : 1 / (u t * (1 - c * u t)) - 1 / u t = c / (1 - c * u t) := by
      rw [div_sub_div _ _ (mul_ne_zero hut.ne' h1cu_pos.ne') hut.ne',
        div_eq_div_iff (mul_pos (mul_pos hut h1cu_pos) hut).ne' h1cu_pos.ne']
      ring
    have hccu : 0 < c * c * u t := mul_pos (mul_pos hc hc) hut
    have hgap : c < c / (1 - c * u t) := (lt_div_iff₀ h1cu_pos).mpr (by linarith)
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN_pos.ne')
    (fun t ht => hinc t (Finset.mem_range.mp ht))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun t => 1 / u t) N] at hsum
  have hN_c : 1 / ε - 1 / u 0 ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have huN_pos : 0 < u N := lt_trans hε0 (hgt N le_rfl)
  have huN_lt : u N < ε := (one_div_lt_one_div hε0 huN_pos).mp (by linarith)
  linarith [hgt N le_rfl]

/-- **Thm L5b**: Multiplicative Discrete Riccati Focusing Bound. -/
theorem discrete_riccati_multiplicative_arrival (u : ℕ → ℝ) (c ε : ℝ)
    (hc : 0 < c) (hε0 : 0 < ε) (hεu : ε < u 0)
    (hu_nn : ∀ t, 0 ≤ u t)
    (hstep : ∀ t, u (t + 1) ≤ u t / (1 + c * u t)) :
    let N := Nat.ceil ((1 / ε - 1 / u 0) / c)
    u N ≤ ε := by
  dsimp only
  set N : ℕ := Nat.ceil ((1 / ε - 1 / u 0) / c)
  have hinv_ind : ∀ k : ℕ, u k = 0 ∨ (0 < u k ∧ 1 / u 0 + (k : ℝ) * c ≤ 1 / u k) := by
    intro k
    induction k with
    | zero => right; exact ⟨lt_trans hε0 hεu, by simp⟩
    | succ k ih =>
      rcases eq_or_lt_of_le (hu_nn (k + 1)) with hk1_0 | hk1_pos
      · left; exact hk1_0.symm
      · right; refine ⟨hk1_pos, ?_⟩
        rcases ih with hk0 | ⟨hk_pos, hrec⟩
        · exfalso; have hs := hstep k; rw [hk0] at hs; norm_num at hs; linarith
        · have hden_pos : 0 < 1 + c * u k := by positivity
          have hinv_le : (1 + c * u k) / u k ≤ 1 / u (k + 1) := by
            rw [le_div_iff₀ hk1_pos]
            calc (1 + c * u k) / u k * u (k + 1)
                ≤ (1 + c * u k) / u k * (u k / (1 + c * u k)) :=
                  mul_le_mul_of_nonneg_left (hstep k) (div_nonneg hden_pos.le hk_pos.le)
              _ = 1 := by field_simp
          have hid : (1 + c * u k) / u k = 1 / u k + c := by field_simp
          push_cast; linarith
  rcases hinv_ind N with hN0 | ⟨hN_pos, hN_rec⟩
  · linarith
  · have hNc : 1 / ε ≤ 1 / u 0 + (N : ℝ) * c := by
      linarith [(div_le_iff₀ hc).mp (Nat.le_ceil ((1 / ε - 1 / u 0) / c))]
    exact (one_div_le_one_div hε0 hN_pos).mp (le_trans hNc hN_rec)

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmul : (∑ k ∈ Finset.range K, q ^ k) * (1 - q) = 1 - q ^ K := by
    have := geom_sum_mul q K
    linarith
  exact (le_div_iff₀ h1q).mpr (by linarith [pow_nonneg hq0 K])

/-- **Thm L5c**: Dyadic Superlinear Unlocking Arrival Time (`p > 1`, arbitrary `c > 0`, `0 < y 0 < Y`). -/
theorem discrete_superlinear_unlocking_time (y : ℕ → ℝ) (c p Y : ℝ)
    (hc : 0 < c) (hp : 1 < p) (hy0 : 0 < y 0) (hyY : y 0 < Y)
    (hstep : ∀ t, y t < Y → y t + c * y t ^ p ≤ y (t + 1)) :
    ∃ T : ℕ, (T : ℝ) ≤ (Nat.ceil (Real.logb 2 (Y / y 0)) : ℝ) +
      1 / (c * y 0 ^ (p - 1) * (1 - (2 : ℝ) ^ (-(p - 1)))) ∧ Y ≤ y T := by
  let K : ℕ := Nat.ceil (Real.logb 2 (Y / y 0))
  let w : ℕ → ℝ := fun k => (2 : ℝ) ^ k * y 0
  let δ : ℕ → ℝ := fun k => c * (w k) ^ p
  let N : ℕ → ℕ := fun k => Nat.ceil (w k / δ k)
  have hw_pos : ∀ k, 0 < w k := fun k => mul_pos (by positivity) hy0
  have hδ_pos : ∀ k, 0 < δ k := fun k => mul_pos hc (Real.rpow_pos_of_pos (hw_pos k) p)
  have hband : ∀ k t₀ : ℕ, (Y ≤ y t₀ ∨ w k ≤ y t₀) →
      ∃ t₁ : ℕ, t₁ ≤ t₀ + N k ∧ (Y ≤ y t₁ ∨ w (k + 1) ≤ y t₁) := by
    intro k t₀ h0
    rcases h0 with hY | hw0
    · exact ⟨t₀, Nat.le_add_right t₀ (N k), Or.inl hY⟩
    · by_cases hhit : ∃ j : ℕ, j ≤ N k ∧ Y ≤ y (t₀ + j)
      · rcases hhit with ⟨j, hj, hyj⟩; exact ⟨t₀ + j, Nat.add_le_add_left hj t₀, Or.inl hyj⟩
      · refine ⟨t₀ + N k, le_rfl, Or.inr ?_⟩
        have hlt : ∀ j : ℕ, j ≤ N k → y (t₀ + j) < Y := fun j hj =>
          lt_of_not_ge fun hge => hhit ⟨j, hj, hge⟩
        have hprog : ∀ j : ℕ, j ≤ N k → w k + (j : ℝ) * δ k ≤ y (t₀ + j) := by
          intro j hj
          induction j with
          | zero => simpa using hw0
          | @succ j ih =>
            have hj_le : j ≤ N k := Nat.le_of_succ_le hj
            have hwy : w k ≤ y (t₀ + j) := by
              linarith [ih hj_le, mul_nonneg (Nat.cast_nonneg j) (hδ_pos k).le]
            have hrpow : (w k) ^ p ≤ (y (t₀ + j)) ^ p :=
              Real.rpow_le_rpow (hw_pos k).le hwy (by linarith : 0 ≤ p)
            have hmul : δ k ≤ c * (y (t₀ + j)) ^ p := mul_le_mul_of_nonneg_left hrpow hc.le
            rw [← Nat.add_assoc]
            push_cast; linarith [ih hj_le, hstep (t₀ + j) (hlt j hj_le), hmul]
        have hN_ge : w k ≤ (N k : ℝ) * δ k := (div_le_iff₀ (hδ_pos k)).mp (Nat.le_ceil _)
        have hw_next : w (k + 1) = w k + w k := by dsimp [w]; rw [pow_succ']; ring
        linarith [hprog (N k) le_rfl]
  have hwalk : ∀ k : ℕ, ∃ t : ℕ, (t : ℝ) ≤ ∑ i ∈ Finset.range k, (N i : ℝ) ∧
      (Y ≤ y t ∨ w k ≤ y t) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, Or.inr (by simp [w])⟩
    | succ k ih =>
      rcases ih with ⟨t₀, ht₀, hstate⟩
      obtain ⟨t₁, ht₁, hstate₁⟩ := hband k t₀ hstate
      have hcast : (t₁ : ℝ) ≤ (t₀ : ℝ) + (N k : ℝ) := by exact_mod_cast ht₁
      exact ⟨t₁, by rw [Finset.sum_range_succ]; linarith, hstate₁⟩
  obtain ⟨T, hT_sum, hT_state⟩ := hwalk K
  have hYK : Y ≤ w K := by
    have heq : (2 : ℝ) ^ Real.logb 2 (Y / y 0) = Y / y 0 :=
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos (lt_trans hy0 hyY) hy0)
    have hrpow : Y / y 0 ≤ (2 : ℝ) ^ K := by
      rw [← heq, ← Real.rpow_natCast (2 : ℝ) K]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    exact (div_le_iff₀ hy0).mp hrpow
  let q : ℝ := (2 : ℝ) ^ (-(p - 1))
  have hN_le : ∀ k : ℕ, (N k : ℝ) ≤ 1 + q ^ k / (c * y 0 ^ (p - 1)) := fun k => by
    have hceil_lt : (N k : ℝ) < w k / δ k + 1 :=
      Nat.ceil_lt_add_one (div_pos (hw_pos k) (hδ_pos k)).le
    have h2_eq : ((2 : ℝ) ^ k) ^ p = (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) * (p - 1)) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hy_eq : y 0 ^ p = y 0 * y 0 ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hy0, Real.rpow_one]
    have hq_eq : q ^ k = ((2 : ℝ) ^ ((k : ℝ) * (p - 1)))⁻¹ := by
      dsimp [q]
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), neg_mul,
        mul_comm (p - 1) (k : ℝ), Real.rpow_neg (by norm_num)]
    have hwp : w k ^ p = ((2 : ℝ) ^ k) ^ p * y 0 ^ p := Real.mul_rpow (by positivity) hy0.le
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2kp_ne : (2 : ℝ) ^ ((k : ℝ) * (p - 1)) ≠ 0 := by positivity
    have hc_ne : c ≠ 0 := hc.ne'
    have hyp_ne : y 0 ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hratio_eq : w k / δ k = q ^ k / (c * y 0 ^ (p - 1)) := by
      dsimp [w, δ]; rw [hwp, h2_eq, hy_eq, hq_eq]; field_simp
    linarith
  have hq1 : q < 1 := by
    simpa [q] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hsum_le : ∑ k ∈ Finset.range K, (N k : ℝ) ≤
      (K : ℝ) + 1 / (c * y 0 ^ (p - 1) * (1 - q)) := by
    calc ∑ k ∈ Finset.range K, (N k : ℝ)
        ≤ ∑ k ∈ Finset.range K, (1 + q ^ k / (c * y 0 ^ (p - 1))) :=
          Finset.sum_le_sum fun k _ => hN_le k
      _ = (K : ℝ) + (∑ k ∈ Finset.range K, q ^ k) / (c * y 0 ^ (p - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.sum_div]
      _ ≤ (K : ℝ) + (1 / (1 - q)) / (c * y 0 ^ (p - 1)) := by
        gcongr; exact geom_sum_le_inv_one_sub (Real.rpow_nonneg (by norm_num) _) hq1 K
      _ = (K : ℝ) + 1 / (c * y 0 ^ (p - 1) * (1 - q)) := by rw [div_div, mul_comm (1 - q)]
  exact ⟨T, le_trans hT_sum hsum_le, hT_state.elim id (le_trans hYK)⟩

/-! ## Section 3 — 2-Step Tidal Acceleration & Volume-Radius Identity (`L6`–`L7`) -/

/-- **Thm L6**: Exact 2-Step Forward–Backward Tidal Acceleration Identity (`BUG-GR2-1` fixed). -/
theorem two_step_forward_backward_tidal_identity {m r : ℕ}
    (H₀ H₁ H₂ : Matrix (Fin m) (Fin r) ℝ) (G₁Inv : Matrix (Fin r) (Fin r) ℝ)
    (hG₁ : G₁Inv * (H₁ᵀ * H₁) = 1) :
    (G₁Inv * (H₁ᵀ * H₂) - 1) - (1 - G₁Inv * (H₁ᵀ * H₀)) =
      G₁Inv * (H₁ᵀ * (H₂ - (2 : ℝ) • H₁ + H₀)) := by
  have hrhs : G₁Inv * (H₁ᵀ * (H₂ - (2 : ℝ) • H₁ + H₀)) =
      G₁Inv * (H₁ᵀ * H₂) - (2 : ℝ) • (G₁Inv * (H₁ᵀ * H₁)) + G₁Inv * (H₁ᵀ * H₀) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
  rw [hrhs, hG₁, two_smul]
  abel

/-- **Thm L7**: Exact Volume-Radius 2nd-Difference Expansion Identity (zero Taylor). -/
theorem volume_radius_second_diff_identity {r : ℕ} (hr : 0 < r)
    {V₀ V₁ V₂ θ₀ θ₁ : ℝ} (hV₀ : 0 < V₀) (h1θ₀ : 0 < 1 + θ₀ / (r : ℝ))
    (hV₁ : V₁ = (1 + θ₀ / (r : ℝ)) * V₀) (hV₂ : V₂ = (1 + θ₁ / (r : ℝ)) * V₁) :
    (V₂ - 2 * V₁ + V₀) / V₁ =
      (θ₁ - θ₀) / (r : ℝ) + (θ₀ / (r : ℝ)) ^ 2 / (1 + θ₀ / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h1θ₀_ne : 1 + θ₀ / (r : ℝ) ≠ 0 := h1θ₀.ne'
  have hrθ_ne : (r : ℝ) + θ₀ ≠ 0 := by
    have hmul : (r : ℝ) + θ₀ = (r : ℝ) * (1 + θ₀ / (r : ℝ)) := by field_simp
    rw [hmul]; exact mul_ne_zero hr_ne h1θ₀_ne
  have hV₀_ne : V₀ ≠ 0 := hV₀.ne'
  rw [hV₂, hV₁]; field_simp; ring

end
end
end Paper.JetRelativity.DiscreteRaychaudhuri
