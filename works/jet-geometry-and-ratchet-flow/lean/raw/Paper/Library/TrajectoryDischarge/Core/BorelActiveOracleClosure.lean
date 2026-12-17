module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.JetWaveletClosure.OrderKMotherWavelet
public import Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure

/-!
# TrajectoryDischarge.Core: Borel Schur Bridge & Normalized Anti-Lazy Closure
-/

@[expose] public section
namespace Paper.Library.TrajectoryDischarge.BorelSpikeActiveClosure
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
(frobInner gram pairing blockCols schurFine orthoFine multi_stage_borel_schur_invariance)
open Paper.Library.SelfAlignmentClosure.RMSNormWaveletSpikeImmunity (kernelDual subsetProj subsetProj_add_compl)
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (OrderKJetMotherWavelet symSecant)
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure
  (coupled_gn_residual_step_and_product ce_harmonic_residual_telescoping_log_bound)
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Constant-Secant Tail Borel–Schur Bridge & Sharp Converses (`I-16`) -/
private lemma gram_posDef_of_det_ne_zero {N r₁ : ℕ} (C₁ : Matrix (Fin N) (Fin r₁) ℝ)
    (hdet : (gram C₁).det ≠ 0) : (gram C₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])) fun u hu => ?_
  simp only [star_trivial]
  have hCu_ne : C₁ *ᵥ u ≠ 0 := fun h0 => hu (by
    have hGu : gram C₁ *ᵥ u = 0 := by rw [gram, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul (gram C₁) (isUnit_iff_ne_zero.mpr hdet),
      ← Matrix.mulVec_mulVec, hGu, Matrix.mulVec_zero])
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hCu_ne
  rw [gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ => sq_nonneg ((C₁ *ᵥ u) i)) (Finset.mem_univ i₀))

/-- **Theorem 1A (`I-16`: Constant-Secant Tail Borel–Schur 1-Step Backprop & Shear Bridge)**. -/
theorem constant_secant_tail_borel_schur_bridge {N d r₁ r₂ : ℕ}
    (H_prev : Matrix (Fin N) (Fin d) ℝ) (Q₂ : Matrix (Fin N) (Fin r₂) ℝ) (s : Fin N → ℝ) (s_bar : ℝ)
    {ε_tail : ℝ} (_hε : 0 ≤ ε_tail) (hs_tail : ∀ i : Fin N, |s i - s_bar| ≤ ε_tail)
    (hOrth_prev : H_prevᵀ * Q₂ = 0) (hOrth_one : ∀ b : Fin r₂, ∑ i : Fin N, Q₂ i b = 0) :
    let s_tilde : Fin N → ℝ := fun i => s i - s_bar
    (H_prevᵀ * Matrix.diagonal s * Q₂ = H_prevᵀ * Matrix.diagonal s_tilde * Q₂ ∧
      frobSq (H_prevᵀ * Matrix.diagonal s * Q₂) ≤ ε_tail ^ 2 * frobSq H_prev * frobSq Q₂ ∧
      (ε_tail = 0 → H_prevᵀ * Matrix.diagonal s * Q₂ = 0 ∧ frobSq (H_prevᵀ * Matrix.diagonal s * Q₂) = 0)) ∧
    (∀ (α β : ℝ) (w : Fin d → ℝ) (b : Fin r₂), ∑ i : Fin N, (α * (H_prev *ᵥ w) i + β) * Q₂ i b = 0) ∧
    (∀ (C₁ : Matrix (Fin N) (Fin r₁) ℝ) (C₂ : Matrix (Fin N) (Fin r₂) ℝ)
        (A₂ : Matrix (Fin r₂) (Fin r₂) ℝ) (S : Matrix (Fin r₁) (Fin r₂) ℝ), (gram C₁).det ≠ 0 →
      orthoFine C₁ (C₁ * S + C₂ * A₂) = orthoFine C₁ C₂ * A₂ ∧
        schurFine C₁ (C₁ * S + C₂ * A₂) = A₂ᵀ * schurFine C₁ C₂ * A₂) := by
  intro s_tilde
  have hDiag : Matrix.diagonal s = s_bar • (1 : Matrix (Fin N) (Fin N) ℝ) + Matrix.diagonal s_tilde := by
    ext i j; by_cases hij : i = j <;> [ (subst hij; simp [s_tilde]);
      simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] ]
  have hCancel : H_prevᵀ * Matrix.diagonal s * Q₂ = H_prevᵀ * Matrix.diagonal s_tilde * Q₂ := by
    rw [hDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hOrth_prev, smul_zero, zero_add]
  have hEntrySq : ∀ (k : Fin d) (b : Fin r₂), ((H_prevᵀ * Matrix.diagonal s_tilde * Q₂) k b) ^ 2 ≤
      (∑ i : Fin N, (H_prev i k) ^ 2) * (ε_tail ^ 2 * ∑ i : Fin N, (Q₂ i b) ^ 2) := fun k b => by
    rw [show (H_prevᵀ * Matrix.diagonal s_tilde * Q₂) k b = ∑ i : Fin N, H_prev i k * (s_tilde i * Q₂ i b) by
      rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => H_prev i k) (fun i => s_tilde i * Q₂ i b)).trans
      (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_; rw [mul_pow, ← sq_abs (s_tilde i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hs_tail i) 2) (sq_nonneg _)
  have hFrob : frobSq (H_prevᵀ * Matrix.diagonal s * Q₂) ≤ ε_tail ^ 2 * frobSq H_prev * frobSq Q₂ := by
    rw [hCancel]; unfold frobSq
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => hEntrySq k b).trans_eq ?_
    have hH : ∑ k : Fin d, ∑ i : Fin N, (H_prev i k) ^ 2 = ∑ i : Fin N, ∑ k : Fin d, (H_prev i k) ^ 2 := Finset.sum_comm
    have hQ : ∑ b : Fin r₂, ∑ i : Fin N, (Q₂ i b) ^ 2 = ∑ i : Fin N, ∑ b : Fin r₂, (Q₂ i b) ^ 2 := Finset.sum_comm
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hH, hQ]; ring
  have hZero : ε_tail = 0 → H_prevᵀ * Matrix.diagonal s * Q₂ = 0 ∧ frobSq (H_prevᵀ * Matrix.diagonal s * Q₂) = 0 := fun h0 => by
    have hst0 : Matrix.diagonal s_tilde = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
        exact abs_nonpos_iff.mp (h0 ▸ hs_tail i)
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hM0 : H_prevᵀ * Matrix.diagonal s * Q₂ = 0 := by rw [hCancel, hst0, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨hM0, by simp [hM0, frobSq]⟩
  have hFwd : ∀ (α β : ℝ) (w : Fin d → ℝ) (b : Fin r₂), ∑ i : Fin N, (α * (H_prev *ᵥ w) i + β) * Q₂ i b = 0 := fun α β w b => by
    have hlin : ∑ i : Fin N, (H_prev *ᵥ w) i * Q₂ i b = 0 := by
      calc ∑ i : Fin N, (H_prev *ᵥ w) i * Q₂ i b = ∑ k : Fin d, w k * ∑ i : Fin N, H_prev i k * Q₂ i b := by
              simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k : Fin d, w k * (H_prevᵀ * Q₂) k b := by simp [Matrix.mul_apply]
        _ = 0 := by simp [hOrth_prev]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hlin, hOrth_one b]; ring
  refine ⟨⟨hCancel, hFrob, hZero⟩, hFwd, fun C₁ C₂ A₂ S hdet => ?_⟩
  have hInv := multi_stage_borel_schur_invariance C₁ C₂ (1 : Matrix (Fin r₁) (Fin r₁) ℝ) A₂ S
    (gram_posDef_of_det_ne_zero C₁ hdet) (by simp)
  exact ⟨by simpa [Matrix.mul_one] using hInv.2.1, by simpa [Matrix.mul_one] using hInv.2.2.1⟩

def xorInputMatrix : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1; -1, -1]
def xorContrastVec : Fin 4 → ℝ := ![1, -1, -1, 1]
def signFlipSlopeVec : Fin 4 → ℝ := ![1, 1, 0, 0]
def quadraticTailCounterfn (u : ℝ) : ℝ := u ^ 2

/-- **Converse 1B (`sign_flipping_kink_xor_spike_converse`)**. -/
theorem sign_flipping_kink_xor_spike_converse :
    let Q_xor : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ => xorContrastVec i
    xorInputMatrixᵀ *ᵥ xorContrastVec = 0 ∧ xorInputMatrixᵀ * Q_xor = 0 ∧ ∑ i : Fin 4, xorContrastVec i = 0 ∧
      ((xorInputMatrixᵀ * Matrix.diagonal signFlipSlopeVec) *ᵥ xorContrastVec) 1 = 2 ∧
      (xorInputMatrixᵀ * Matrix.diagonal signFlipSlopeVec) *ᵥ xorContrastVec ≠ 0 ∧
      xorInputMatrixᵀ * Matrix.diagonal signFlipSlopeVec * Q_xor ≠ 0 := by
  intro Q_xor
  have hXv : xorInputMatrixᵀ *ᵥ xorContrastVec = 0 := by
    ext k; fin_cases k <;> simp [xorInputMatrix, xorContrastVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hXQ : xorInputMatrixᵀ * Q_xor = 0 := by
    ext k b; fin_cases k <;> fin_cases b <;> simp [Q_xor, xorInputMatrix, xorContrastVec, Matrix.mul_apply, Fin.sum_univ_four]
  have hVal : ((xorInputMatrixᵀ * Matrix.diagonal signFlipSlopeVec) *ᵥ xorContrastVec) 1 = 2 := by
    simp [xorInputMatrix, xorContrastVec, signFlipSlopeVec, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_four]; norm_num
  have hNeMat : xorInputMatrixᵀ * Matrix.diagonal signFlipSlopeVec * Q_xor ≠ 0 := fun h0 => by
    have h1 : (xorInputMatrixᵀ * Matrix.diagonal signFlipSlopeVec * Q_xor) 1 0 = 2 := by
      simpa [Q_xor, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four] using hVal
    rw [h0] at h1; norm_num at h1
  exact ⟨hXv, hXQ, by simp [xorContrastVec, Fin.sum_univ_four], hVal,
    fun h0 => by have h1 := congrFun h0 1; norm_num [hVal] at h1, hNeMat⟩

/-- **Converse 1C (Degree-2 Tail Backprop Spike Blowup)** via `quadraticTailCounterfn`. -/
theorem quadratic_tail_spike_blowup_converse (R : ℝ) :
    let z : Fin 4 → ℝ := ![R, 0, 0, 0]
    let sec : Fin 4 → ℝ := fun i => if z i = 0 then 0 else quadraticTailCounterfn (z i) / z i
    ((xorInputMatrixᵀ * Matrix.diagonal sec) *ᵥ xorContrastVec) 0 = R := by
  intro z sec
  simp only [xorInputMatrix, xorContrastVec, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
    dotProduct, Fin.sum_univ_four, sec, z, quadraticTailCounterfn]
  by_cases hR : R = 0
  · simp [hR]
  · simp [hR, sq, mul_div_cancel_right₀ R hR]

/-! ## Section 2 — `(T, η, N, m)`-Free Active-Shell Quadratic-to-Harmonic Closure (`I-17`) -/
/-- **Theorem 2A (`active_oracle_n_free_residual_floor`)**: `‖U_hatᵀ R_hat‖_F² ≥ γ_margin² q²` (zero `1/N` loss). -/
theorem active_oracle_n_free_residual_floor {N r_task C : ℕ} (hN : 0 < N)
    (U_hat : Matrix (Fin N) (Fin r_task) ℝ) (_hU : U_hatᵀ * U_hat = 1) (p : Fin N → Fin C → ℝ) (y : Fin N → Fin C)
    (hp_nn : ∀ (i : Fin N) (c : Fin C), 0 ≤ p i c) (hp_sum : ∀ i : Fin N, ∑ c : Fin C, p i c = 1)
    (F_bar : Matrix (Fin r_task) (Fin C) ℝ) (hF_unit : frobSq F_bar = 1) {γ_margin : ℝ} (hγ : 0 < γ_margin)
    (hMargin : ∀ (i : Fin N) (c : Fin C), c ≠ y i →
      γ_margin ≤ Real.sqrt (N : ℝ) * ((U_hat * F_bar) i (y i) - (U_hat * F_bar) i c)) :
    let R_hat : Matrix (Fin N) (Fin C) ℝ :=
      Matrix.of fun i c => (1 / Real.sqrt (N : ℝ)) * (p i c - if c = y i then 1 else 0)
    let q : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, (1 - p i (y i))
    γ_margin ^ 2 * q ^ 2 ≤ frobSq (U_hatᵀ * R_hat) := by
  intro R_hat q
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let M : Matrix (Fin N) (Fin C) ℝ := U_hat * F_bar
  have hSample : ∀ i : Fin N, (1 - p i (y i)) * γ_margin ≤ (N : ℝ) * (-∑ c : Fin C, M i c * R_hat i c) := fun i => by
    have hterm : ∀ c : Fin C, Real.sqrt (N : ℝ) * (M i c * R_hat i c) = M i c * (p i c - if c = y i then 1 else 0) :=
      fun c => by dsimp [R_hat]; field_simp [hsqrt_pos.ne']
    have hpt : ∀ c : Fin C, M i c * (p i c - if c = y i then 1 else 0) = p i c * M i c - (if c = y i then M i c else 0) :=
      fun _ => by split_ifs <;> ring
    have hId1 : Real.sqrt (N : ℝ) * (-∑ c : Fin C, M i c * R_hat i c) = ∑ c : Fin C, p i c * (M i (y i) - M i c) := by
      calc Real.sqrt (N : ℝ) * (-∑ c : Fin C, M i c * R_hat i c) = -∑ c : Fin C, Real.sqrt (N : ℝ) * (M i c * R_hat i c) := by rw [mul_neg, Finset.mul_sum]
        _ = (∑ c : Fin C, p i c) * M i (y i) - ∑ c : Fin C, p i c * M i c := by simp_rw [hterm, hpt, Finset.sum_sub_distrib]; simp [hp_sum i]
        _ = ∑ c : Fin C, p i c * (M i (y i) - M i c) := by rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hId2 : (N : ℝ) * (-∑ c : Fin C, M i c * R_hat i c) = ∑ c : Fin C, p i c * (Real.sqrt (N : ℝ) * (M i (y i) - M i c)) := by
      nth_rw 1 [← Real.mul_self_sqrt hN_pos.le]; rw [mul_assoc, hId1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hL : (1 - p i (y i)) * γ_margin = ∑ c : Fin C, (if c = y i then 0 else p i c * γ_margin) := by
      simp_rw [show ∀ c : Fin C, (if c = y i then (0 : ℝ) else p i c * γ_margin) =
        p i c * γ_margin - if c = y i then p i c * γ_margin else 0 from fun _ => by split_ifs <;> ring,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum i]; simp [sub_mul]
    rw [hId2, hL]; refine Finset.sum_le_sum fun c _ => ?_
    by_cases hcy : c = y i <;> [ (subst hcy; simp); (simp only [hcy, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hMargin i c hcy) (hp_nn i c)) ]
  have hq_nn : 0 ≤ q := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
    linarith [(Finset.single_le_sum (fun c _ => hp_nn i c) (Finset.mem_univ (y i))).trans_eq (hp_sum i)])
  have hAdj : frobInner M R_hat = frobInner F_bar (U_hatᵀ * R_hat) := by
    calc frobInner (U_hat * F_bar) R_hat
        = ∑ c : Fin C, ∑ i : Fin N, ∑ a : Fin r_task, (U_hat i a * F_bar a c) * R_hat i c := by
            unfold frobInner; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ c : Fin C, ∑ a : Fin r_task, ∑ i : Fin N, F_bar a c * (U_hat i a * R_hat i c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      _ = frobInner F_bar (U_hatᵀ * R_hat) := by
            unfold frobInner; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]; exact Finset.sum_comm
  have hDual : γ_margin * q ≤ -frobInner F_bar (U_hatᵀ * R_hat) := by
    rw [← hAdj]; refine le_of_mul_le_mul_left ?_ hN_pos
    have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hSample i
    have hL : (N : ℝ) * (γ_margin * q) = ∑ i : Fin N, (1 - p i (y i)) * γ_margin := by dsimp [q]; rw [← Finset.sum_mul]; field_simp [hN_pos.ne']
    have hR : (N : ℝ) * (-frobInner M R_hat) = ∑ i : Fin N, (N : ℝ) * (-∑ c : Fin C, M i c * R_hat i c) := by
      unfold frobInner; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_neg_distrib]
    linarith
  have hCS : (frobInner F_bar (U_hatᵀ * R_hat)) ^ 2 ≤ frobSq F_bar * frobSq (U_hatᵀ * R_hat) := by
    simpa [frobInner, frobSq, Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin r_task × Fin C)) (fun x => F_bar x.1 x.2) (fun x => (U_hatᵀ * R_hat) x.1 x.2)
  have h1 := pow_le_pow_left₀ (mul_nonneg hγ.le hq_nn) hDual 2
  nlinarith [hF_unit, show (-frobInner F_bar (U_hatᵀ * R_hat)) ^ 2 = (frobInner F_bar (U_hatᵀ * R_hat)) ^ 2 by ring]

/-- **Theorem 2B (`quadratic_drop_implies_harmonic_decay`)**. -/
theorem quadratic_drop_implies_harmonic_decay (a : ℕ → ℝ) (τ : ℕ) {η c : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hpos : ∀ t < τ, 0 < a (t + 1)) (hdrop : ∀ t < τ, a (t + 1) ≤ a t - η * c * (a t) ^ 2) :
    ∀ t ≤ τ, 1 / a 0 + η * c * (t : ℝ) ≤ 1 / a t ∧ a t ≤ a 0 / (1 + η * (c * a 0) * (t : ℝ)) := by
  have hmono : ∀ s < τ, 0 < a s ∧ a (s + 1) ≤ a s := fun s hs => by
    have hsq : 0 ≤ η * c * (a s) ^ 2 := mul_nonneg (mul_pos hη hc).le (sq_nonneg _)
    exact ⟨by linarith [hpos s hs, hdrop s hs], by linarith [hdrop s hs]⟩
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht_le; have ht : t < τ := Nat.lt_of_succ_le ht_le
    have ha0 : 0 < a 0 := (hmono 0 (Nat.zero_lt_of_lt ht_le)).1
    have hat : 0 < a t := (hmono t ht).1; have hat1 : 0 < a (t + 1) := hpos t ht; have hle_step : a (t + 1) ≤ a t := (hmono t ht).2
    have hrec_step : η * c ≤ 1 / a (t + 1) - 1 / a t := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hat1 hat)
      rw [show (1 / a (t + 1) - 1 / a t) * (a (t + 1) * a t) = a t - a (t + 1) by field_simp [hat1.ne', hat.ne']]; nlinarith [hdrop t ht]
    have hinv : 1 / a 0 + η * c * ((t + 1 : ℕ) : ℝ) ≤ 1 / a (t + 1) := by have hprev := (ih (Nat.le_of_lt ht)).1; push_cast; linarith
    refine ⟨hinv, (le_div_iff₀ (by positivity : 0 < 1 + η * (c * a 0) * ((t + 1 : ℕ) : ℝ))).mpr ?_⟩
    have hmul := mul_le_mul_of_nonneg_left
      ((show (1 + η * (c * a 0) * ((t + 1 : ℕ) : ℝ)) / a 0 = 1 / a 0 + η * c * ((t + 1 : ℕ) : ℝ) by field_simp [ha0.ne']).le.trans hinv) hat1.le
    rw [show a (t + 1) * ((1 + η * (c * a 0) * ((t + 1 : ℕ) : ℝ)) / a 0) =
        (a (t + 1) * (1 + η * (c * a 0) * ((t + 1 : ℕ) : ℝ))) / a 0 by ring,
      show a (t + 1) * (1 / a (t + 1)) = 1 by field_simp [hat1.ne']] at hmul
    exact (div_le_one ha0).mp hmul

/-- **Theorem 2C (`normalized_antilazy_nm_free_polynomial_closure`)**. -/
theorem normalized_antilazy_nm_free_polynomial_closure {n p : ℕ}
    (J : ℕ → Matrix (Fin n) (Fin p) ℝ) (H_res : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Δ ξ : ℕ → (Fin p → ℝ)) (lam_max r_ce ℓ : ℕ → ℝ) {η c_act C_H C_src ε_goal e_0 : ℝ} (τ_hit : ℕ)
    (hτ : 1 ≤ τ_hit) (hη : 0 < η) (hc : 0 < c_act) (hη_mild : η * (c_act * ℓ 0) ≤ 1)
    (hCH : 0 ≤ C_H) (hCsrc : 0 ≤ C_src) (he0 : 0 ≤ e_0) (hε : 0 < ε_goal) (hεL : ε_goal ≤ ℓ 0)
    (hΔ0 : Δ 0 = 0) (hℓ_pos : ∀ t < τ_hit, 0 < ℓ (t + 1))
    (hℓ_drop : ∀ t < τ_hit, ℓ (t + 1) ≤ ℓ t - η * c_act * (ℓ t) ^ 2)
    (hpre_hit : ε_goal < ℓ (τ_hit - 1)) (hlam : ∀ t < τ_hit, 0 ≤ lam_max t)
    (hr_nn : ∀ t < τ_hit, 0 ≤ r_ce t) (hr_le : ∀ t < τ_hit, r_ce t ≤ Real.sqrt 2 * ℓ t)
    (hJ : ∀ t < τ_hit, ∀ w : Fin n → ℝ, vecNormSq ((J t)ᵀ *ᵥ w) ≤ lam_max t * vecNormSq w)
    (hstep_gn : ∀ t < τ_hit, η * lam_max t ≤ 2)
    (hH : ∀ t < τ_hit, ∀ v : Fin p → ℝ, vecNorm (H_res t *ᵥ v) ≤ C_H * r_ce t * vecNorm v)
    (hξ : ∀ t < τ_hit, vecNorm (ξ t) ≤ η * C_src * r_ce t * e_0)
    (hrec : ∀ t < τ_hit, Δ (t + 1) = (Δ t - η • (((J t)ᵀ * J t) *ᵥ Δ t)) + η • (H_res t *ᵥ Δ t) + ξ t) :
    (∑ t ∈ Finset.range τ_hit, η * r_ce t ≤ (Real.sqrt 2 / c_act) * (2 * Real.log (ℓ 0 / ε_goal) + 1)) ∧
    vecNorm (Δ τ_hit) ≤ Real.exp (Real.sqrt 2 * C_H / c_act) *
      ((ℓ 0 / ε_goal) ^ (2 * Real.sqrt 2 * C_H / c_act)) *
      (C_src * ((Real.sqrt 2 / c_act) * (2 * Real.log (ℓ 0 / ε_goal) + 1)) * e_0) := by
  have hℓ0_pos : 0 < ℓ 0 := lt_of_lt_of_le hε hεL; have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let μ_act : ℝ := c_act * ℓ 0; have hμ_pos : 0 < μ_act := mul_pos hc hℓ0_pos
  let τ' : ℕ := τ_hit - 1; have hτ_eq : τ_hit = τ' + 1 := (Nat.sub_add_cancel hτ).symm; have hτ'_lt : τ' < τ_hit := by omega
  have hharm_all := quadratic_drop_implies_harmonic_decay ℓ τ_hit hη hc hℓ_pos hℓ_drop
  have hℓ_τ' : ℓ τ' ≤ ℓ 0 / (1 + η * μ_act * (τ' : ℝ)) := (hharm_all τ' hτ'_lt.le).2
  have hden_ge1 : 1 ≤ 1 + η * μ_act * (τ' : ℝ) := by linarith [mul_nonneg (mul_pos hη hμ_pos).le (Nat.cast_nonneg τ')]
  have hhit_τ' : 1 + η * μ_act * (τ' : ℝ) ≤ (Real.sqrt 2 * ℓ 0) / (Real.sqrt 2 * ε_goal) := by
    have h1 := ((lt_div_iff₀ (lt_of_lt_of_le one_pos hden_ge1)).mp (lt_of_lt_of_le hpre_hit hℓ_τ')).le
    have h2 : 1 + η * μ_act * (τ' : ℝ) ≤ ℓ 0 / ε_goal := (le_div_iff₀ hε).mpr (by linarith)
    exact h2.trans_eq (by field_simp [hs2_pos.ne', hε.ne'])
  have hr_harm : ∀ t < τ', r_ce t ≤ (Real.sqrt 2 * ℓ 0) / (1 + η * μ_act * (t : ℝ)) := fun t ht => by
    have ht_hit : t < τ_hit := lt_trans ht hτ'_lt
    exact (hr_le t ht_hit).trans ((mul_le_mul_of_nonneg_left (hharm_all t ht_hit.le).2 hs2_pos.le).trans_eq (by ring))
  have hpre_sum := ce_harmonic_residual_telescoping_log_bound r_ce τ' hη hμ_pos hη_mild
    (mul_pos hs2_pos hε) (mul_le_mul_of_nonneg_left hεL hs2_pos.le) (fun t ht => hr_nn t (lt_trans ht hτ'_lt)) hr_harm hhit_τ'
  rw [show (2 * (Real.sqrt 2 * ℓ 0) / μ_act) * Real.log ((Real.sqrt 2 * ℓ 0) / (Real.sqrt 2 * ε_goal)) =
      (2 * Real.sqrt 2 / c_act) * Real.log (ℓ 0 / ε_goal) by
    dsimp [μ_act]; rw [show (Real.sqrt 2 * ℓ 0) / (Real.sqrt 2 * ε_goal) = ℓ 0 / ε_goal by field_simp [hs2_pos.ne', hε.ne']]
    field_simp [hc.ne', hℓ0_pos.ne']] at hpre_sum
  have hlast : η * r_ce τ' ≤ Real.sqrt 2 / c_act := by
    have hℓ_le0 : ℓ τ' ≤ ℓ 0 := hℓ_τ'.trans (div_le_self hℓ0_pos.le hden_ge1)
    calc η * r_ce τ' ≤ η * (Real.sqrt 2 * ℓ 0) :=
            (mul_le_mul_of_nonneg_left (hr_le τ' hτ'_lt) hη.le).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ_le0 hs2_pos.le) hη.le)
      _ = (Real.sqrt 2 / c_act) * (η * (c_act * ℓ 0)) := by field_simp [hc.ne']
      _ ≤ Real.sqrt 2 / c_act := (mul_le_mul_of_nonneg_left hη_mild (div_nonneg hs2_pos.le hc.le)).trans_eq (mul_one _)
  set B : ℝ := (Real.sqrt 2 / c_act) * (2 * Real.log (ℓ 0 / ε_goal) + 1)
  have hbud : ∑ t ∈ Finset.range τ_hit, η * r_ce t ≤ B := by
    have hBeq : B = (2 * Real.sqrt 2 / c_act) * Real.log (ℓ 0 / ε_goal) + Real.sqrt 2 / c_act := by dsimp [B]; ring
    rw [hτ_eq, Finset.sum_range_succ, hBeq]; linarith
  have hprod := coupled_gn_residual_step_and_product J H_res Δ ξ lam_max r_ce τ_hit hη.le hCH hCsrc he0 hΔ0 hlam hr_nn hJ hstep_gn hH hξ hrec
  have hS_nn : 0 ≤ ∑ t ∈ Finset.range τ_hit, η * r_ce t := Finset.sum_nonneg fun t ht => mul_nonneg hη.le (hr_nn t (Finset.mem_range.mp ht))
  have hexp_le : Real.exp (C_H * ∑ t ∈ Finset.range τ_hit, η * r_ce t) ≤
      Real.exp (Real.sqrt 2 * C_H / c_act) * ((ℓ 0 / ε_goal) ^ (2 * Real.sqrt 2 * C_H / c_act)) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbud hCH)).trans_eq ?_
    rw [Real.rpow_def_of_pos (div_pos hℓ0_pos hε), ← Real.exp_add]; congr 1; dsimp [B]; ring
  exact ⟨hbud, hprod.trans (mul_le_mul hexp_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbud hCsrc) he0)
    (mul_nonneg (mul_nonneg hCsrc hS_nn) he0) ((Real.exp_pos _).le.trans hexp_le))⟩

end
end Paper.Library.TrajectoryDischarge.BorelSpikeActiveClosure
