module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.JetRelativity.Foliation.DiscreteADMFoliation
public import Paper.Library.JetRelativity.Foliation.DiscreteRaychaudhuri
public import Paper.Library.JetRelativity.Foliation.TrappedSurfaceHorizon
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-!
# Chapter 14 Part 1 — Discrete ADM Foliation, Raychaudhuri Focusing & Anti-Trapped Horizon

Assembles the Sec 14.5 foliation, focusing, and anti-trapped horizon monograph theorems from
`Paper.Library.JetRelativity.Foliation`:
- `adm_borel_triad_exact_evolution`
- `velocity_pythagoras_and_sq_trace`
- `discrete_riccati_focusing_arrival`
- `bilateral_antiTrapped_invariant_and_ntk_boost`
-/

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.DiscreteADMRaychaudhuri

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

section ADM
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetRelativity.Foliation.DiscreteADMFoliation

/-- **Thm 1**: Exact Borel-Triangular ADM Evolution, Discrete Lie Derivative, & All-Order Shift Gauge Invariance. -/
theorem adm_borel_triad_exact_evolution {r m : ℕ}
    (H H' : Matrix (Fin m) (Fin r) ℝ)
    (N : Fin r → ℝ) (hN_sum : ∀ i j : Fin r, N i + N j ≠ 0)
    (B : Matrix (Fin r) (Fin r) ℝ) (hB_low : ∀ i j : Fin r, i ≤ j → B i j = 0) :
    let G := Hᵀ * H
    let G' := H'ᵀ * H'
    let D_N := Matrix.diagonal N
    let L := 1 + B
    let A := D_N * L
    let R := H' - H * Aᵀ
    let E := (H * Aᵀ)ᵀ * R + Rᵀ * (H * Aᵀ) + Rᵀ * R
    let K := discreteExtrinsicCurv N B G G'
    discreteLieDeriv B G = B * G + G * Bᵀ + B * G * Bᵀ ∧
    G' - G = discreteLieDeriv B G + (D_N * K + K * D_N) ∧
    Kᵀ = K ∧
    G' = A * G * Aᵀ + E ∧
    ∀ (k : ℕ) (hk : k ≤ r),
      let sub := fun (M : Matrix (Fin r) (Fin r) ℝ) =>
        M.submatrix (Fin.castLE hk) (Fin.castLE hk)
      (sub (L * G * Lᵀ)).det = (sub G).det ∧
      (sub (A * G * Aᵀ)).det = (∏ j : Fin k, N (Fin.castLE hk j) ^ 2) * (sub G).det := by
  intro G G' D_N L A R E K
  have hLie : discreteLieDeriv B G = B * G + G * Bᵀ + B * G * Bᵀ := by
    simp only [discreteLieDeriv, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  have hG_sym : Gᵀ = G := by dsimp [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG'_sym : G'ᵀ = G' := by dsimp [G']; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hLie_sym : (discreteLieDeriv B G)ᵀ = discreteLieDeriv B G := by
    dsimp [discreteLieDeriv]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG_sym, ← Matrix.mul_assoc]
  refine ⟨hLie, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, D_N, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hKij : N i * K i j + K i j * N j = G' i j - (G i j + discreteLieDeriv B G i j) := by
      rw [show N i * K i j + K i j * N j = K i j * (N i + N j) by ring]
      exact div_mul_cancel₀ _ (hN_sum i j)
    rw [hKij]; ring
  · ext i j
    simp only [Matrix.transpose_apply, K, discreteExtrinsicCurv, Matrix.of_apply, Matrix.add_apply]
    rw [show G' j i = G' i j from by simpa using congrArg (· i j) hG'_sym,
      show G j i = G i j from by simpa using congrArg (· i j) hG_sym,
      show discreteLieDeriv B G j i = discreteLieDeriv B G i j from by
        simpa using congrArg (· i j) hLie_sym,
      add_comm (N j) (N i)]
  · have hH' : H' = H * Aᵀ + R := by dsimp [R]; abel
    calc G' = (H * Aᵀ + R)ᵀ * (H * Aᵀ + R) := by rw [← hH']
      _ = (H * Aᵀ)ᵀ * (H * Aᵀ) + (H * Aᵀ)ᵀ * R + Rᵀ * (H * Aᵀ) + Rᵀ * R := by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
      _ = A * G * Aᵀ + E := by
        dsimp [G, E]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        abel
  · intro k hk sub
    have hL_low : ∀ i j : Fin r, i < j → L i j = 0 := fun i j hij => by
      simp [L, Matrix.one_apply_ne hij.ne, hB_low i j hij.le]
    have hA_low : ∀ i j : Fin r, i < j → A i j = 0 := fun i j hij => by
      dsimp [A, D_N]; rw [Matrix.diagonal_mul, hL_low i j hij, mul_zero]
    constructor
    · rw [show sub (L * G * Lᵀ) = (L * G * Lᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk) from rfl,
        submatrix_lowerTri_congr_det hk L G hL_low]
      have hLdiag : ∀ j : Fin k, L (Fin.castLE hk j) (Fin.castLE hk j) = 1 := fun j => by
        simp [L, hB_low _ _ le_rfl]
      simp [hLdiag, sub]
    · rw [show sub (A * G * Aᵀ) = (A * G * Aᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk) from rfl,
        submatrix_lowerTri_congr_det hk A G hA_low]
      have hAdiag : ∀ j : Fin k, A (Fin.castLE hk j) (Fin.castLE hk j) = N (Fin.castLE hk j) :=
        fun j => by simp [A, D_N, L, Matrix.diagonal_mul, hB_low _ _ le_rfl]
      simp [hAdiag, sub]


end ADM

section Raychaudhuri
open Paper.Library.JetRelativity.Foliation.DiscreteRaychaudhuri

/-- **Thm L1**: Exact Discrete Optical Pythagorean & Squared-Trace Sign-Split (arbitrary `r > 0`). -/
theorem velocity_pythagoras_and_sq_trace {r : ℕ} (hr : 0 < r)
    (Θ : Matrix (Fin r) (Fin r) ℝ) :
    frobSq Θ = Θ.trace ^ 2 / (r : ℝ) + frobSq (symShear Θ) + frobSq (skewPart Θ) ∧
    -(Θ * Θ).trace = -(Θ.trace ^ 2 / (r : ℝ)) - frobSq (symShear Θ) + frobSq (skewPart Θ) := by
  have hsh := frobSq_symShear hr Θ
  have hsk := frobSq_skewPart Θ
  constructor <;> linarith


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


end Raychaudhuri

section Horizon
open Paper.Library.JetRelativity.Foliation.TrappedSurfaceHorizon

/-- **Thm L1 (`S3-GR-3` sharpened)**: Bilateral Anti-Trapped Forward Invariance, Area-Lock Floor,
Leading-Minor No-Return, & Sharp `ρ₀`-Free Arbitrary-`(L, r, m_k)` Matrix AM–GM NTK Boost. -/
theorem bilateral_antiTrapped_invariant_and_ntk_boost
    {L r : ℕ} (hr : 0 < r) (m : Fin (L + 1) → ℕ)
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    {dMin ρ₀ δ_G δ_D : ℝ} (hd : 0 < dMin) (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (κ_G κ_D : Fin L → ℝ) (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l) (t₀ N : ℕ) (htN : t₀ ≤ N)
    (hInit : ∀ l : Fin L, IsAntiTrappedGr (V t₀ l) (C t₀ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ)) :
    ∀ t, t₀ ≤ t → t ≤ N →
      (∀ l : Fin L, IsAntiTrappedGr (V t l) (C t l.succ) ρ₀ δ_G δ_D ∧
        (1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det ≤ (gram (C t l.succ)).det ∧
        (1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det ≤ (gram (V t l)).det ∧
        ρ₀ * ((1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det) *
             ((1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det) ≤ areaDet (V t l) (C t l.succ) ^ 2 ∧
        ∀ (k : ℕ) (hk : k ≤ r), (1 + κ_G l) ^ (k * (t - t₀)) *
          (leadingSubmatrix k hk (gram (C t₀ l.succ))).det ≤
          (leadingSubmatrix k hk (gram (C t l.succ))).det) ∧
      ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
        dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
        ((gram (C t 0)).det * ∏ l : Fin L,
            ((1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det) *
            ((1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det)) ^
          ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
        (((Mᵀ * M) * gram (C t (Fin.last L))).trace +
          ∑ l : Fin L, dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace) := by
  have _ := htN; have _ := hδG; have _ := hδD
  have hInv : ∀ d : ℕ, t₀ + d ≤ N → ∀ l : Fin L,
      IsAntiTrappedGr (V (t₀ + d) l) (C (t₀ + d) l.succ) ρ₀ δ_G δ_D ∧
      RelLower (gram (C t₀ l.succ)) (gram (C (t₀ + d) l.succ)) ((1 + κ_G l) ^ d) ∧
      RelLower (gram (V t₀ l)) (gram (V (t₀ + d) l)) ((1 + κ_D l) ^ d) := fun d hdN l => by
    induction d with
    | zero => simpa using ⟨hInit l, fun u => by simp, fun u => by simp⟩
    | succ d ih =>
      have hlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdN
      obtain ⟨hA, hRG, hRD⟩ := ih (Nat.le_of_lt hlt)
      have h1G : 1 ≤ 1 + κ_G l := by linarith [hκG l]
      have h1D : 1 ≤ 1 + κ_D l := by linarith [hκD l]
      have hSG := hStepG (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA
      have hSD := hStepD (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA
      exact ⟨⟨relLower_posDef hA.1 (gram_isHermitian _) (by linarith) hSG,
          relLower_posDef hA.2.1 (gram_isHermitian _) (by linarith) hSD,
          le_trans hA.2.2.1 (le_trans (le_mul_of_one_le_left hA.1.det_pos.le (one_le_pow₀ h1G))
            (relLower_det_transfer hA.1 (gram_isHermitian _) (by linarith) hSG)),
          le_trans hA.2.2.2.1 (le_trans (le_mul_of_one_le_left hA.2.1.det_pos.le (one_le_pow₀ h1D))
            (relLower_det_transfer hA.2.1 (gram_isHermitian _) (by linarith) hSD)),
          hStepAlign (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA⟩,
        by rw [pow_succ]; exact relLower_trans hRG hSG (by linarith),
        by rw [pow_succ]; exact relLower_trans hRD hSD (by linarith)⟩
  intro t ht0 htN'
  set d : ℕ := t - t₀; have htd : t₀ + d = t := Nat.add_sub_of_le ht0
  have hLayer := fun l : Fin L => by
    obtain ⟨hA, hRG, hRD⟩ := hInv d (by rw [htd]; exact htN') l
    rw [htd] at hA hRG hRD
    have hGdet := relLower_pow_det (hInit l).1 (gram_isHermitian _) (by linarith [hκG l]) hRG
    have hDdet := relLower_pow_det (hInit l).2.1 (gram_isHermitian _) (by linarith [hκD l]) hRD
    have hArea : ρ₀ * ((1 + κ_G l) ^ (r * d) * (gram (C t₀ l.succ)).det) *
        ((1 + κ_D l) ^ (r * d) * (gram (V t₀ l)).det) ≤ areaDet (V t l) (C t l.succ) ^ 2 := by
      have hal := hA.2.2.2.2; unfold grassmannAlign at hal
      rw [le_div_iff₀ (mul_pos hA.2.1.det_pos hA.1.det_pos)] at hal
      have hpl := mul_le_mul hGdet hDdet
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le) hA.1.det_pos.le
      nlinarith [hρ₀]
    have hLead : ∀ (k : ℕ) (hk : k ≤ r), (1 + κ_G l) ^ (k * d) *
        (leadingSubmatrix k hk (gram (C t₀ l.succ))).det ≤
        (leadingSubmatrix k hk (gram (C t l.succ))).det := fun k hk =>
      relLower_pow_det (posDef_leadingSubmatrix hk (hInit l).1) (posDef_leadingSubmatrix hk hA.1).isHermitian
        (by linarith [hκG l]) (fun u => by rw [quadForm_leadingSubmatrix, quadForm_leadingSubmatrix]; exact hRG _)
    exact And.intro hA (And.intro hGdet (And.intro hDdet (And.intro hArea hLead)))
  refine ⟨hLayer, ?_⟩
  let detG : Fin (L + 1) → ℝ := fun k => (gram (C t k)).det
  let detD : Fin L → ℝ := fun l => (gram (V t l)).det
  let R : ℝ := (r : ℝ); let N_real : ℝ := ((L + 1 : ℕ) : ℝ); let c : ℝ := (|M.det| ^ 2) ^ ((1 : ℝ) / R)
  have hRpos : 0 < R := Nat.cast_pos.mpr hr; have hNpos : 0 < N_real := by positivity
  have hG_nn : ∀ k, 0 ≤ detG k := fun k => (posSemidef_transpose_mul_self (C t k)).det_nonneg
  have hD_nn : ∀ l, 0 ≤ detD l := fun l => (posSemidef_transpose_mul_self (V t l)).det_nonneg
  let f : Fin (L + 1) → ℝ := Fin.lastCases (detG (Fin.last L) ^ ((1 : ℝ) / R))
    (fun l => dMin ^ 2 * (detD l * detG l.castSucc) ^ ((1 : ℝ) / R))
  let K : Fin (L + 1) → ℝ := Fin.lastCases (((Mᵀ * M) * gram (C t (Fin.last L))).trace)
    (fun l => dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace)
  have hf_nn : ∀ k, 0 ≤ f k := Fin.lastCases
    (by dsimp [f]; rw [Fin.lastCases_last]; exact Real.rpow_nonneg (hG_nn _) _)
    (fun l => by dsimp [f]; rw [Fin.lastCases_castSucc]
                 exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg (hD_nn l) (hG_nn _)) _))
  have hKf : ∀ k : Fin (L + 1), R * c * f k ≤ K k := Fin.lastCases
    (by
      have h1_psd : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := by
        simpa using posSemidef_transpose_mul_self (1 : Matrix (Fin r) (Fin r) ℝ)
      have htr := trace_cong_gram_ge hr M h1_psd (C t (Fin.last L))
      simp only [Matrix.mul_one, Matrix.det_one, one_mul] at htr
      dsimp [K, f, R, c] at htr ⊢; rw [Fin.lastCases_last, Fin.lastCases_last]; linarith)
    (fun l => by
      have hV_psd : (gram (V t l)).PosSemidef := posSemidef_transpose_mul_self (V t l)
      have hm := mul_le_mul_of_nonneg_left (trace_cong_gram_ge hr M hV_psd (C t l.castSucc)) (sq_nonneg dMin)
      dsimp [K, f, R, c] at hm ⊢; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; linarith)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => (1 : ℝ) / N_real) f (fun _ _ => by positivity)
    (by dsimp [N_real]; simp [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity))
    (fun k _ => hf_nn k)
  rw [Real.finsetProd_rpow _ _ (fun k _ => hf_nn k), ← Finset.mul_sum, one_div_mul_eq_div] at hamgm
  let baseProd : ℝ := detG 0 * ∏ l : Fin L,
    ((1 + κ_G l) ^ (r * d) * (gram (C t₀ l.succ)).det) *
    ((1 + κ_D l) ^ (r * d) * (gram (V t₀ l)).det)
  have hbase_nn : 0 ≤ baseProd := mul_nonneg (hG_nn 0) (Finset.prod_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hκG l]) _) (hInit l).1.det_pos.le)
      (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le))
  have hbase_le : baseProd ≤ detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) := by
    have hshift : detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc = detG 0 * ∏ l : Fin L, detG l.succ := by
      have h1 := Fin.prod_univ_castSucc detG; have h2 := Fin.prod_univ_succ detG; linarith
    rw [show detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) =
        detG 0 * ∏ l : Fin L, (detG l.succ * detD l) by
      simp only [Finset.prod_mul_distrib]
      rw [mul_comm (∏ x : Fin L, detD x) (∏ x : Fin L, detG x.castSucc), ← mul_assoc, hshift]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun l _ => mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hκG l]) _) (hInit l).1.det_pos.le)
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le))
      (fun l _ => mul_le_mul (hLayer l).2.1 (hLayer l).2.2.1
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (hInit l).2.1.det_pos.le) (hG_nn _))) (hG_nn 0)
  have hprod_f : ∏ k : Fin (L + 1), f k =
      dMin ^ (2 * L) * (detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) := by
    rw [Fin.prod_univ_castSucc]; simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    conv_lhs =>
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        Real.finsetProd_rpow Finset.univ _ (fun l _ => mul_nonneg (hD_nn l) (hG_nn _)), mul_assoc,
        ← Real.mul_rpow (Finset.prod_nonneg fun l _ => mul_nonneg (hD_nn l) (hG_nn _)) (hG_nn _),
        mul_comm (∏ l : Fin L, detD l * detG l.castSucc) (detG (Fin.last L))]
  have hpow_le : dMin ^ ((2 * (L : ℝ)) / N_real) * baseProd ^ ((1 : ℝ) / (R * N_real)) ≤
      (∏ k : Fin (L + 1), f k) ^ ((1 : ℝ) / N_real) := by
    have h2 := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hbase_nn hbase_le (by positivity : (0 : ℝ) ≤ 1 / R)) (pow_nonneg hd.le (2 * L)))
      (by positivity : (0 : ℝ) ≤ 1 / N_real)
    rw [← hprod_f, Real.mul_rpow (pow_nonneg hd.le (2 * L)) (Real.rpow_nonneg hbase_nn _),
      ← Real.rpow_natCast dMin (2 * L), ← Real.rpow_mul hd.le, ← Real.rpow_mul hbase_nn,
      one_div_mul_one_div] at h2
    simpa [div_eq_mul_inv] using h2
  have hsum_le : N_real * (R * c) * ((∑ k : Fin (L + 1), f k) / N_real) ≤ ∑ k : Fin (L + 1), K k := by
    calc N_real * (R * c) * ((∑ k : Fin (L + 1), f k) / N_real) = R * c * ∑ k, f k := by field_simp [hNpos.ne']
      _ ≤ ∑ k, K k := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hKf k
  have hsumK : ∑ k : Fin (L + 1), K k = (((Mᵀ * M) * gram (C t (Fin.last L))).trace +
      ∑ l : Fin L, dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace) := by
    rw [Fin.sum_univ_castSucc, add_comm]; simp [K]
  have hchain := le_trans (mul_le_mul_of_nonneg_left (le_trans hpow_le hamgm) (by positivity)) hsum_le
  rw [← hsumK]; linarith


end Horizon

end
end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.DiscreteADMRaychaudhuri
