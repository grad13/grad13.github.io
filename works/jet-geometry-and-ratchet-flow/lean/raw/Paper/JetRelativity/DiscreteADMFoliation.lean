module

public import Mathlib.Tactic

/-!
# Paper.JetRelativity.DiscreteADMFoliation — Discrete ADM 3+1 Foliation & Constraints

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization at **full finite generality**
(arbitrary activation `σ : ℝ → ℝ`, arbitrary finite rank `r`, widths `m`, class count `C`,
batch size `I`, `0 sorry`, `0 admit`, `0` MVT / `0` P10, standard 3 axioms only).
-/

namespace Paper.JetRelativity.DiscreteADMFoliation

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

def discreteLieDeriv {r : ℕ} (B G : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 + B) * G * (1 + B)ᵀ - G

def discreteExtrinsicCurv {r : ℕ} (N : Fin r → ℝ) (B G G' : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => (G' i j - (G + discreteLieDeriv B G) i j) / (N i + N j)

def angularMomentum {m r : ℕ} (H P : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  H * Pᵀ - P * Hᵀ

def frobSq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2

def chordSecant (σ σ' : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if u = v then σ' u else (σ v - σ u) / (v - u)

def jensenTwoJet {C m' : ℕ} (σ : ℝ → ℝ) (z : Fin C → Fin m' → ℝ)
    (S : Finset (Fin C)) : Fin m' → ℝ :=
  fun j => (∑ c ∈ S, σ (z c j)) / (S.card : ℝ) - σ ((∑ c ∈ S, z c j) / (S.card : ℝ))

def eulerHomogDefect {m_mid m_out I : ℕ}
    (σ σ' : ℝ → ℝ) (w : Fin I → ℝ) (δ_next : Fin I → Fin m_out → ℝ)
    (W_curr : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (z_prev : Fin I → Fin m_mid → ℝ) : Matrix (Fin m_mid) (Fin m_mid) ℝ :=
  Matrix.of fun a b =>
    ∑ u : Fin I, w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) *
      (σ (z_prev u b) - σ' (z_prev u a) * z_prev u b)

private lemma submatrix_lowerTri_mul {r k : ℕ} (hk : k ≤ r)
    (M X : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j : Fin r, i < j → M i j = 0) :
    (M * X).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      M.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        X.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  calc (∑ m : Fin r, M (Fin.castLE hk i) m * X m (Fin.castLE hk j))
      = ∑ m ∈ Finset.univ.image (Fin.castLE hk),
          M (Fin.castLE hk i) m * X m (Fin.castLE hk j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
          have hmk : k ≤ m.val := by
            by_contra hlt
            exact hm (Finset.mem_image.mpr ⟨⟨m.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
          have him : Fin.castLE hk i < m := Fin.lt_def.mpr (Nat.lt_of_lt_of_le i.isLt hmk)
          rw [hM _ _ him, zero_mul]
    _ = ∑ m' : Fin k, M (Fin.castLE hk i) (Fin.castLE hk m') *
          X (Fin.castLE hk m') (Fin.castLE hk j) :=
          Finset.sum_image fun a _ b _ hab => Fin.castLE_injective hk hab

private lemma submatrix_lowerTri_congr_det {r k : ℕ} (hk : k ≤ r)
    (M G : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j : Fin r, i < j → M i j = 0) :
    ((M * G * Mᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      (∏ j : Fin k, M (Fin.castLE hk j) (Fin.castLE hk j) ^ 2) *
        (G.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  let f := Fin.castLE hk
  have hGM : (G * Mᵀ).submatrix f f = G.submatrix f f * (M.submatrix f f)ᵀ := by
    have hT : (G * Mᵀ).submatrix f f = ((M * Gᵀ).submatrix f f)ᵀ := by
      ext i j; simp [f, Matrix.mul_apply, mul_comm]
    rw [hT, submatrix_lowerTri_mul hk M Gᵀ hM, Matrix.transpose_mul]
    ext i j; simp [f, Matrix.mul_apply, mul_comm]
  have hsub : (M * G * Mᵀ).submatrix f f =
      M.submatrix f f * G.submatrix f f * (M.submatrix f f)ᵀ := by
    rw [Matrix.mul_assoc, submatrix_lowerTri_mul hk M (G * Mᵀ) hM, hGM, Matrix.mul_assoc]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_of_isLowerTriangular (M.submatrix f f) (fun i j hij => hM (f i) (f j) hij)]
  simp only [Matrix.submatrix_apply, f]
  rw [mul_right_comm _ (G.submatrix (Fin.castLE hk) (Fin.castLE hk)).det, ← sq,
    Finset.prod_pow]

private lemma add_smul_mul_transpose_add_smul {p q s : ℕ}
    (X1 Y1 : Matrix (Fin p) (Fin q) ℝ) (X2 Y2 : Matrix (Fin s) (Fin q) ℝ) (η : ℝ) :
    (X1 + η • Y1) * (X2 + η • Y2)ᵀ =
      X1 * X2ᵀ + η • (X1 * Y2ᵀ + Y1 * X2ᵀ) + (η ^ 2) • (Y1 * Y2ᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [smul_add, sq]; abel

private lemma gram_add_smul {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (X + η • Y)ᵀ * (X + η • Y) =
      Xᵀ * X + η • (Xᵀ * Y + Yᵀ * X) + (η ^ 2) • (Yᵀ * Y) := by
  simpa [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose] using
    add_smul_mul_transpose_add_smul Xᵀ Yᵀ Xᵀ Yᵀ η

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

private lemma frobSq_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobSq Mᵀ = frobSq M := by
  unfold frobSq
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (s := (Finset.univ : Finset (Fin q))) (t := (Finset.univ : Finset (Fin p)))
      (f := fun j i => M i j ^ 2))

private lemma trace_transpose_mul_self {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Mᵀ * M).trace = frobSq M := by
  unfold Matrix.trace Matrix.diag frobSq
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]; exact Finset.sum_comm

private lemma frobSq_sub_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) * frobSq (A - Aᵀ) = (Aᵀ * A).trace - (A * A).trace := by
  have htr2 : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, A i j * A j i := by
    unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply]
  have hsym : (∑ i : Fin n, ∑ j : Fin n, A j i ^ 2) = frobSq A := by
    unfold frobSq; exact Finset.sum_comm
  have hpt : ∀ i j : Fin n, ((A - Aᵀ) i j) ^ 2 = (A i j ^ 2 + A j i ^ 2) - 2 * (A i j * A j i) :=
    fun i j => by simp only [Matrix.sub_apply, Matrix.transpose_apply]; ring
  have hsum : frobSq (A - Aᵀ) = 2 * frobSq A - 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * A j i := by
    unfold frobSq at hsym ⊢
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym, ← Finset.mul_sum]; ring
  rw [trace_transpose_mul_self A, htr2, hsum]; unfold frobSq; ring

/-- **Thm 2**: Exact Arbitrary-Rank Symplectic Angular Momentum & Channel-Skew Identity. -/
theorem adm_discrete_momentum_symplectic_identity {r m : ℕ}
    (H P : Matrix (Fin m) (Fin r) ℝ) :
    let G := Hᵀ * H; let D := Pᵀ * P; let F := Pᵀ * H; let J := angularMomentum H P
    (G * D).trace - (F * F).trace = (1 / 2 : ℝ) * frobSq J ∧
    0 ≤ (G * D).trace - (F * F).trace ∧
    (G * D).trace - (Fᵀ * F).trace = (1 / 2 : ℝ) * frobSq J - (1 / 2 : ℝ) * frobSq (F - Fᵀ) := by
  intro G D F J
  let A : Matrix (Fin m) (Fin m) ℝ := H * Pᵀ
  have hAT : Aᵀ = P * Hᵀ := by dsimp [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAJ : A - Aᵀ = J := by dsimp [J, angularMomentum]; rw [hAT]
  have htr1 : (G * D).trace = (Aᵀ * A).trace := by
    calc (G * D).trace = (((Hᵀ * H) * Pᵀ) * P).trace := by dsimp [G, D]; rw [← Matrix.mul_assoc]
      _ = (P * ((Hᵀ * H) * Pᵀ)).trace := Matrix.trace_mul_comm _ P
      _ = (Aᵀ * A).trace := by rw [hAT]; simp only [A, Matrix.mul_assoc]
  have htr2 : (F * F).trace = (A * A).trace := by
    calc (F * F).trace = ((Pᵀ * H * Pᵀ) * H).trace := by dsimp [F]; simp only [Matrix.mul_assoc]
      _ = (H * (Pᵀ * H * Pᵀ)).trace := Matrix.trace_mul_comm _ H
      _ = (A * A).trace := by simp only [A, Matrix.mul_assoc]
  have h1 : (G * D).trace - (F * F).trace = (1 / 2 : ℝ) * frobSq J := by
    rw [htr1, htr2, ← hAJ, frobSq_sub_transpose_eq A]
  have h2 : 0 ≤ (G * D).trace - (F * F).trace := by
    rw [h1]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨h1, h2, by linarith [frobSq_sub_transpose_eq F]⟩

private lemma quadForm_gram_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (u : Fin q → ℝ) :
    0 ≤ u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
  have hdot : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]; simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Thm 3**: Exact Generalized Square-Root-Free Variational Gauss–Codazzi Step (`dotProduct` fixed). -/
theorem adm_discrete_gauss_codazzi_schur_step {r m : ℕ}
    (H P P_perp H_next P_next R_H R_P : Matrix (Fin m) (Fin r) ℝ)
    (A A_star A_next M_HH M_HP M_PH M_PP : Matrix (Fin r) (Fin r) ℝ)
    (hSplit : P = H * A + P_perp)
    (hH_step : H_next = H * M_HH + P * M_HP + R_H)
    (hP_step : P_next = H * M_PH + P * M_PP + R_P)
    (hCompat : (M_HH + A * M_HP) * A_star = M_PH + A * M_PP)
    (hOrth : H_nextᵀ * (P_next - H_next * A_next) = 0) :
    let res := P_perp * (M_PP - M_HP * A_star) + R_P - R_H * A_star
    let Sigma_next := (P_next - H_next * A_next)ᵀ * (P_next - H_next * A_next)
    P_next - H_next * A_star = res ∧
    (∀ u : Fin r → ℝ, u ⬝ᵥ (Sigma_next *ᵥ u) ≤ u ⬝ᵥ ((resᵀ * res) *ᵥ u)) ∧
    frobSq (P_next - H_next * A_next) ≤ frobSq res := by
  intro res Sigma_next
  have h1 : P_next - H_next * A_star = res := by
    have hH_exp : H_next * A_star =
        H * ((M_HH + A * M_HP) * A_star) + P_perp * (M_HP * A_star) + R_H * A_star := by
      rw [hH_step, hSplit]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    have hP_exp : P_next = H * (M_PH + A * M_PP) + P_perp * M_PP + R_P := by
      rw [hP_step, hSplit]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    rw [hP_exp, hH_exp, hCompat]
    dsimp [res]; rw [Matrix.mul_sub]; abel
  let Q_next := P_next - H_next * A_next
  let Δ := H_next * (A_next - A_star)
  have hres_split : res = Q_next + Δ := by
    rw [← h1]; dsimp [Q_next, Δ]; rw [Matrix.mul_sub]; abel
  have hQ_orth : Q_nextᵀ * H_next = 0 := by
    simpa [Q_next, Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hOrth
  have hgram : resᵀ * res = Sigma_next + Δᵀ * Δ := by
    have hQΔ : Q_nextᵀ * Δ = 0 := by dsimp [Δ]; rw [← Matrix.mul_assoc, hQ_orth, Matrix.zero_mul]
    have hΔQ : Δᵀ * Q_next = 0 := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hQΔ
    rw [hres_split, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQΔ, hΔQ]
    dsimp [Sigma_next, Q_next]; abel
  refine ⟨h1, ?_, ?_⟩
  · intro u; rw [hgram, Matrix.add_mulVec, dotProduct_add]; linarith [quadForm_gram_nonneg Δ u]
  · rw [← trace_transpose_mul_self Q_next, ← trace_transpose_mul_self res, hgram, Matrix.trace_add,
      trace_transpose_mul_self, trace_transpose_mul_self]
    have hnn : 0 ≤ frobSq Δ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

/-- **Thm 4**: Arbitrary-Rank L = 1 Boost Lorentzian Trace Law & Exact Finite-η² Violation. -/
theorem adm_lorentzian_trace_and_angular_momentum_step {r m : ℕ}
    (G0 G0_inv R : Matrix (Fin r) (Fin r) ℝ)
    (hG0_sym : G0ᵀ = G0) (hG0_inv_sym : G0_invᵀ = G0_inv) (hG0_mul : G0 * G0_inv = 1)
    (H1 P1 : Matrix (Fin m) (Fin r) ℝ) (η_tilde : ℝ) :
    let H1' := H1 + η_tilde • (P1 * R * G0)
    let P1' := P1 + η_tilde • (H1 * Rᵀ)
    let G1 := H1ᵀ * H1; let D1 := P1ᵀ * P1
    let G1' := H1'ᵀ * H1'; let D1' := P1'ᵀ * P1'
    let K1 := (Rᵀ * R * G1).trace
    let K0 := (Rᵀ * D1 * R * G0).trace
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (η_tilde • (G0 * Rᵀ)) (η_tilde • R) 1)ᵀ *
      Matrix.fromBlocks (-G0_inv) 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) *
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (η_tilde • (G0 * Rᵀ)) (η_tilde • R) 1 =
      Matrix.fromBlocks (-G0_inv + η_tilde ^ 2 • (Rᵀ * R)) 0 0 (1 - η_tilde ^ 2 • (R * G0 * Rᵀ)) ∧
    (D1' - G0_inv * G1').trace - (D1 - G0_inv * G1).trace = η_tilde ^ 2 * (K1 - K0) ∧
    angularMomentum H1' P1' - angularMomentum H1 P1 =
      η_tilde • (H1 * (R - Rᵀ) * H1ᵀ + P1 * (R * G0 - G0 * Rᵀ) * P1ᵀ) +
        η_tilde ^ 2 • (P1 * R * G0 * R * H1ᵀ - H1 * Rᵀ * G0 * Rᵀ * P1ᵀ) := by
  intro H1' P1' G1 D1 G1' D1' K1 K0
  have hG0_inv_mul : G0_inv * G0 = 1 := by
    simpa [Matrix.transpose_mul, hG0_sym, hG0_inv_sym] using congrArg Matrix.transpose hG0_mul
  refine ⟨?_, ?_, ?_⟩
  · let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks 1 (η_tilde • (G0 * Rᵀ)) (η_tilde • R) 1
    let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks (-G0_inv) 0 0 1
    have hBT : Bᵀ = Matrix.fromBlocks 1 (η_tilde • Rᵀ) (η_tilde • (R * G0)) 1 := by
      dsimp [B]; rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hG0_sym]
    have hBTJ : Bᵀ * J = Matrix.fromBlocks (-G0_inv) (η_tilde • Rᵀ) (-(η_tilde • R)) 1 := by
      rw [hBT]; simp only [J, Matrix.fromBlocks_multiply]
      congr 1 <;> simp [Matrix.mul_assoc, hG0_mul]
    rw [hBTJ, Matrix.fromBlocks_multiply]; congr 1
    · rw [Matrix.neg_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    · rw [Matrix.neg_mul, mul_smul_comm, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul,
        Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, sq, Matrix.one_mul,
        Matrix.mul_assoc, sub_eq_neg_add]
  · have hD1' : D1' = D1 + η_tilde • (P1ᵀ * (H1 * Rᵀ) + (H1 * Rᵀ)ᵀ * P1) +
        (η_tilde ^ 2) • ((H1 * Rᵀ)ᵀ * (H1 * Rᵀ)) := gram_add_smul P1 (H1 * Rᵀ) η_tilde
    have hG1' : G1' = G1 + η_tilde • (H1ᵀ * (P1 * R * G0) + (P1 * R * G0)ᵀ * H1) +
        (η_tilde ^ 2) • ((P1 * R * G0)ᵀ * (P1 * R * G0)) := gram_add_smul H1 (P1 * R * G0) η_tilde
    have htr_Dlin1 : (P1ᵀ * (H1 * Rᵀ)).trace = (R * H1ᵀ * P1).trace := by
      rw [← Matrix.trace_transpose (P1ᵀ * (H1 * Rᵀ))]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have htr_Glin1 : (G0_inv * (H1ᵀ * (P1 * R * G0))).trace = (R * H1ᵀ * P1).trace := by
      calc (G0_inv * (H1ᵀ * (P1 * R * G0))).trace
          = ((G0_inv * H1ᵀ * P1 * R) * G0).trace := by simp only [Matrix.mul_assoc]
        _ = (G0 * (G0_inv * H1ᵀ * P1 * R)).trace := Matrix.trace_mul_comm _ G0
        _ = (H1ᵀ * (P1 * R)).trace := by simp only [← Matrix.mul_assoc, hG0_mul, Matrix.one_mul]
        _ = ((H1ᵀ * P1) * R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (H1ᵀ * P1)).trace := Matrix.trace_mul_comm (H1ᵀ * P1) R
        _ = (R * H1ᵀ * P1).trace := by simp only [Matrix.mul_assoc]
    have htr_Glin2 : (G0_inv * ((P1 * R * G0)ᵀ * H1)).trace = ((H1 * Rᵀ)ᵀ * P1).trace := by
      have hT : (P1 * R * G0)ᵀ * H1 = G0 * Rᵀ * P1ᵀ * H1 := by
        simp [Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc]
      have hcyc : (Rᵀ * P1ᵀ * H1).trace = (R * H1ᵀ * P1).trace := by
        rw [← Matrix.trace_transpose (Rᵀ * P1ᵀ * H1), Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc H1ᵀ P1 R,
          Matrix.trace_mul_comm (H1ᵀ * P1) R, Matrix.mul_assoc]
      rw [hT, show G0_inv * (G0 * Rᵀ * P1ᵀ * H1) = (G0_inv * G0) * (Rᵀ * P1ᵀ * H1) by
        simp only [Matrix.mul_assoc], hG0_inv_mul, Matrix.one_mul, hcyc]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have htr_K1 : ((H1 * Rᵀ)ᵀ * (H1 * Rᵀ)).trace = K1 := by
      calc ((H1 * Rᵀ)ᵀ * (H1 * Rᵀ)).trace = ((R * G1) * Rᵀ).trace := by
            simp [G1, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Rᵀ * (R * G1)).trace := Matrix.trace_mul_comm _ Rᵀ
        _ = K1 := by dsimp [K1]; simp only [Matrix.mul_assoc]
    have htr_K0 : (G0_inv * ((P1 * R * G0)ᵀ * (P1 * R * G0))).trace = K0 := by
      have hT : (P1 * R * G0)ᵀ * (P1 * R * G0) = G0 * (Rᵀ * D1 * R * G0) := by
        simp [D1, Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc]
      rw [hT, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul]
    rw [hD1', hG1', Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add]
    rw [htr_Dlin1, htr_Glin1, htr_Glin2, htr_K1, htr_K0]; ring
  · have hHP : H1' * P1'ᵀ = H1 * P1ᵀ +
        η_tilde • (H1 * (R * H1ᵀ) + P1 * R * G0 * P1ᵀ) +
        (η_tilde ^ 2) • (P1 * R * G0 * R * H1ᵀ) := by
      simpa [H1', P1', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        add_smul_mul_transpose_add_smul H1 (P1 * R * G0) P1 (H1 * Rᵀ) η_tilde
    have hPH : P1' * H1'ᵀ = P1 * H1ᵀ +
        η_tilde • (P1 * (G0 * Rᵀ * P1ᵀ) + H1 * Rᵀ * H1ᵀ) +
        (η_tilde ^ 2) • (H1 * Rᵀ * G0 * Rᵀ * P1ᵀ) := by
      simpa [H1', P1', Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc] using
        add_smul_mul_transpose_add_smul P1 (H1 * Rᵀ) H1 (P1 * R * G0) η_tilde
    dsimp [angularMomentum]; rw [hHP, hPH]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_sub, smul_add]; abel

private lemma sum_eAB_mul {C : ℕ} (A B : Finset (Fin C)) (hDisj : Disjoint A B)
    (hA : 0 < A.card) (hB : 0 < B.card) (f : Fin C → ℝ) :
    let a : ℝ := (A.card : ℝ)
    let b : ℝ := (B.card : ℝ)
    let e_AB : Fin C → ℝ := fun c =>
      if c ∈ A then Real.sqrt (b / (a * (a + b)))
      else if c ∈ B then -Real.sqrt (a / (b * (a + b))) else 0
    ∑ c : Fin C, e_AB c * f c =
      Real.sqrt (a * b / (a + b)) * ((∑ c ∈ A, f c) / a - (∑ c ∈ B, f c) / b) := by
  intro a b e_AB
  have ha : 0 < a := Nat.cast_pos.mpr hA
  have hb : 0 < b := Nat.cast_pos.mpr hB
  let cA : ℝ := Real.sqrt (b / (a * (a + b)))
  let cB : ℝ := Real.sqrt (a / (b * (a + b)))
  have hpt : ∀ c : Fin C, e_AB c * f c =
      (if c ∈ A then cA * f c else 0) + (if c ∈ B then (-cB) * f c else 0) := by
    intro c; dsimp [e_AB, cA, cB]
    by_cases hcA : c ∈ A
    · simp [hcA, Finset.disjoint_left.mp hDisj hcA]
    · by_cases hcB : c ∈ B <;> simp [hcA, hcB]
  have hsum : ∑ c : Fin C, e_AB c * f c = cA * (∑ c ∈ A, f c) - cB * (∑ c ∈ B, f c) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    ring
  have hsq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x * Real.sqrt (y / (x * (x + y))) = Real.sqrt (x * y / (x + y)) := by
    nth_rw 1 [← Real.sqrt_sq hx.le]
    rw [← Real.sqrt_mul (sq_nonneg x)]
    congr 1; field_simp [hx.ne', (add_pos hx hy).ne']
  have hsqA : a * cA = Real.sqrt (a * b / (a + b)) := by dsimp [cA]; exact hsq a b ha hb
  have hsqB : b * cB = Real.sqrt (a * b / (a + b)) := by
    dsimp [cB]; rw [mul_comm a b, add_comm a b]; exact hsq b a hb ha
  rw [hsum]
  calc cA * (∑ c ∈ A, f c) - cB * (∑ c ∈ B, f c)
      = (a * cA) * ((∑ c ∈ A, f c) / a) - (b * cB) * ((∑ c ∈ B, f c) / b) := by
        field_simp [ha.ne', hb.ne']
    _ = Real.sqrt (a * b / (a + b)) * ((∑ c ∈ A, f c) / a - (∑ c ∈ B, f c) / b) := by
        rw [hsqA, hsqB]; ring

/-- **Thm 5**: Activation-Universal Binary Tree-Haar Depth Pushforward (Zero MVT). -/
theorem adm_universal_tree_pushforward {C m_in m_out : ℕ}
    (σ σ' : ℝ → ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ)
    (h_in : Fin C → Fin m_in → ℝ)
    (A B : Finset (Fin C)) (hDisj : Disjoint A B) (hA : 0 < A.card) (hB : 0 < B.card) :
    let a : ℝ := (A.card : ℝ); let b : ℝ := (B.card : ℝ)
    let e_AB : Fin C → ℝ := fun c =>
      if c ∈ A then Real.sqrt (b / (a * (a + b)))
      else if c ∈ B then -Real.sqrt (a / (b * (a + b))) else 0
    let z : Fin C → Fin m_out → ℝ := fun c => W *ᵥ h_in c
    let z_bar_A : Fin m_out → ℝ := fun j => (∑ c ∈ A, z c j) / a
    let z_bar_B : Fin m_out → ℝ := fun j => (∑ c ∈ B, z c j) / b
    let h_in_AB : Fin m_in → ℝ := fun i => ∑ c : Fin C, e_AB c * h_in c i
    let h_out_AB : Fin m_out → ℝ := fun j => ∑ c : Fin C, e_AB c * σ (z c j)
    ∀ j : Fin m_out,
      h_out_AB j =
        chordSecant σ σ' (z_bar_B j) (z_bar_A j) * (W *ᵥ h_in_AB) j +
          Real.sqrt (a * b / (a + b)) * (jensenTwoJet σ z A j - jensenTwoJet σ z B j) := by
  intro a b e_AB z z_bar_A z_bar_B h_in_AB h_out_AB j
  have hWh : (W *ᵥ h_in_AB) j = ∑ c : Fin C, e_AB c * z c j := by
    simp only [Matrix.mulVec, dotProduct, h_in_AB, z]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
  have hlin : (W *ᵥ h_in_AB) j = Real.sqrt (a * b / (a + b)) * (z_bar_A j - z_bar_B j) := by
    rw [hWh]; exact sum_eAB_mul A B hDisj hA hB (fun c => z c j)
  have hout : h_out_AB j =
      Real.sqrt (a * b / (a + b)) * ((∑ c ∈ A, σ (z c j)) / a - (∑ c ∈ B, σ (z c j)) / b) :=
    sum_eAB_mul A B hDisj hA hB (fun c => σ (z c j))
  have hsec : σ (z_bar_A j) - σ (z_bar_B j) =
      chordSecant σ σ' (z_bar_B j) (z_bar_A j) * (z_bar_A j - z_bar_B j) := by
    dsimp [chordSecant]
    by_cases h : z_bar_B j = z_bar_A j
    · simp [h]
    · simp only [h, ↓reduceIte]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))).symm
  rw [hout, hlin]
  dsimp [jensenTwoJet, a, b, z_bar_A, z_bar_B] at *
  linear_combination Real.sqrt (a * b / (a + b)) * hsec

private lemma quadForm_gram_le_frobSq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (u : Fin q → ℝ) :
    u ⬝ᵥ ((Mᵀ * M) *ᵥ u) ≤ frobSq M * (u ⬝ᵥ u) := by
  have hdot : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = ∑ c : Fin p, (∑ i : Fin q, M c i * u i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, ← sq]
  rw [hdot, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  simpa [dotProduct, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) (fun i => M c i) u

/-- **Thm 6**: Exact Nonlinear Bianchi / Balance Propagation & Sharp `S3-UPGRADE-4` Ceiling (`dotProduct` fixed). -/
theorem adm_bianchi_balance_propagation {m_in m_mid m_out I : ℕ}
    (σ σ' : ℝ → ℝ) (η : ℝ) (w : Fin I → ℝ)
    (W_prev : Matrix (Fin m_mid) (Fin m_in) ℝ)
    (W_curr : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (h_prev : Fin I → Fin m_in → ℝ) (δ_next : Fin I → Fin m_out → ℝ) :
    let z_prev : Fin I → Fin m_mid → ℝ := fun u => W_prev *ᵥ h_prev u
    let h_mid : Fin I → Fin m_mid → ℝ := fun u i => σ (z_prev u i)
    let δ_mid : Fin I → Fin m_mid → ℝ := fun u i =>
      σ' (z_prev u i) * (∑ c : Fin m_out, W_curr c i * δ_next u c)
    let g_prev : Matrix (Fin m_mid) (Fin m_in) ℝ :=
      Matrix.of fun i k => ∑ u : Fin I, w u * δ_mid u i * h_prev u k
    let g_curr : Matrix (Fin m_out) (Fin m_mid) ℝ :=
      Matrix.of fun c i => ∑ u : Fin I, w u * δ_next u c * h_mid u i
    let B := W_currᵀ * W_curr - W_prev * W_prevᵀ
    let B' := (W_curr + η • g_curr)ᵀ * (W_curr + η • g_curr) -
              (W_prev + η • g_prev) * (W_prev + η • g_prev)ᵀ
    let C_mom := eulerHomogDefect σ σ' w δ_next W_curr z_prev
    B' - B = η • (C_mom + C_momᵀ) + η ^ 2 • (g_currᵀ * g_curr - g_prev * g_prevᵀ) ∧
    (σ = id → σ' = (fun _ => 1) → C_mom = 0) ∧
    (σ = (fun x => max x 0) → σ' = (fun x => if 0 < x then 1 else 0) → C_mom.trace = 0) ∧
    (∀ u : Fin m_mid → ℝ,
      |u ⬝ᵥ ((g_currᵀ * g_curr - g_prev * g_prevᵀ) *ᵥ u)| ≤
        (frobSq g_curr + frobSq g_prev) * (u ⬝ᵥ u)) := by
  intro z_prev h_mid δ_mid g_prev g_curr B B' C_mom
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC : W_currᵀ * g_curr - g_prev * W_prevᵀ = C_mom := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        g_curr, g_prev, Matrix.of_apply, h_mid, δ_mid, C_mom, eulerHomogDefect]
      have h1 : (∑ c : Fin m_out, W_curr c a * ∑ u : Fin I, w u * δ_next u c * σ (z_prev u b)) =
          ∑ u : Fin I, w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) * σ (z_prev u b) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc (∑ c : Fin m_out, W_curr c a * (w u * δ_next u c * σ (z_prev u b)))
            = ∑ c : Fin m_out, (w u * (W_curr c a * δ_next u c)) * σ (z_prev u b) :=
              Finset.sum_congr rfl fun c _ => by ring
          _ = (∑ c : Fin m_out, w u * (W_curr c a * δ_next u c)) * σ (z_prev u b) :=
              (Finset.sum_mul _ _ _).symm
      have h2 : (∑ k : Fin m_in,
          (∑ u : Fin I, w u * (σ' (z_prev u a) * ∑ c : Fin m_out, W_curr c a * δ_next u c) *
            h_prev u k) * W_prev b k) =
          ∑ u : Fin I, w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) *
            (σ' (z_prev u a) * z_prev u b) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hz : z_prev u b = ∑ k : Fin m_in, W_prev b k * h_prev u k := by
          simp [z_prev, Matrix.mulVec, dotProduct]
        have hrew : ∀ k : Fin m_in,
            w u * (σ' (z_prev u a) * ∑ c : Fin m_out, W_curr c a * δ_next u c) *
              h_prev u k * W_prev b k =
            (w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) * σ' (z_prev u a)) *
              (W_prev b k * h_prev u k) := fun k => by ring
        simp_rw [hrew, ← Finset.mul_sum, ← hz]
        ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hCT : g_currᵀ * W_curr - W_prev * g_prevᵀ = C_momᵀ := by
      rw [← hC, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
    have hB' : B' = B + η • ((W_currᵀ * g_curr - g_prev * W_prevᵀ) +
        (g_currᵀ * W_curr - W_prev * g_prevᵀ)) +
        η ^ 2 • (g_currᵀ * g_curr - g_prev * g_prevᵀ) := by
      dsimp [B', B]
      rw [gram_add_smul W_curr g_curr η, add_smul_mul_transpose_add_smul W_prev g_prev W_prev g_prev η]
      simp only [smul_add, smul_sub]; abel
    rw [hB', hC, hCT]; abel
  · rintro rfl rfl; ext a b; simp [C_mom, eulerHomogDefect]
  · rintro rfl rfl
    have hrelu : ∀ x : ℝ, max x 0 - (if 0 < x then x else 0) = 0 := fun x => by
      by_cases hx : 0 < x
      · simp [hx, max_eq_left hx.le]
      · simp [hx, max_eq_right (not_lt.mp hx)]
    simp [Matrix.trace, Matrix.diag, C_mom, eulerHomogDefect, hrelu]
  · intro u
    rw [Matrix.sub_mulVec, dotProduct_sub]
    have hc1 := quadForm_gram_nonneg g_curr u
    have hc2 := quadForm_gram_le_frobSq g_curr u
    have hp1 : 0 ≤ u ⬝ᵥ ((g_prev * g_prevᵀ) *ᵥ u) := by
      simpa [Matrix.transpose_transpose] using quadForm_gram_nonneg g_prevᵀ u
    have hp2 : u ⬝ᵥ ((g_prev * g_prevᵀ) *ᵥ u) ≤ frobSq g_prev * (u ⬝ᵥ u) := by
      simpa [Matrix.transpose_transpose, frobSq_transpose] using quadForm_gram_le_frobSq g_prevᵀ u
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end
end Paper.JetRelativity.DiscreteADMFoliation
