module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

/-! # Two-Sided Bilinear & Coupled `(W_Q, W_K)` Attention Alignment Primitives (`0-P10`)
Pure-Mathlib (`v4.35.0`), `0-P10` primitives for two-sided bilinear matrix factorizations
`bilinearMap s L R A B = s • (L * A * Bᵀ * Rᵀ)`—unifying Self-Attention (`L = R = X`),
Cross-Attention (`L = X_dec, R = X_enc`), and LoRA / Value–Output adapters (`L = 1, R = 1`)—with
exact Fréchet gradients, pushforward isomorphisms, and one-step zero-score/uniform-attention
breakout. -/
@[expose] public section
namespace Paper.Library.StructuralGenerality.CoupledQKAttentionAlignment

open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Shared Primitives, Two-Sided Bilinear Factorization & Architecture Specializations -/
def quadForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u)
def gram {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Yᵀ * Y
def pairing {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Vᵀ * C
def areaDet {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) : ℝ := (pairing V C).det
def grassmannAlign {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) : ℝ := areaDet V C ^ 2 / ((gram V).det * (gram C).det)
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := Matrix.trace (Aᵀ * B)
def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := frobInner A A

/-- General two-sided bilinear factorization `s • (L * A * Bᵀ * Rᵀ)`, coupled step, and projection. -/
def bilinearMap {T_L T_R d r : ℕ} (s : ℝ) (L : Matrix (Fin T_L) (Fin d) ℝ) (R : Matrix (Fin T_R) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin T_L) (Fin T_R) ℝ := s • (L * A * Bᵀ * Rᵀ)
def bilinearStep {T_L T_R d r : ℕ} (η s : ℝ) (L : Matrix (Fin T_L) (Fin d) ℝ)
    (R : Matrix (Fin T_R) (Fin d) ℝ) (G_S : Matrix (Fin T_L) (Fin T_R) ℝ)
    (AB : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ :=
  (AB.1 + (η * s) • (Lᵀ * G_S * R * AB.2), AB.2 + (η * s) • (Rᵀ * G_Sᵀ * L * AB.1))
def bilinearProj {T_L T_R d r : ℕ} (L : Matrix (Fin T_L) (Fin d) ℝ) (R : Matrix (Fin T_R) (Fin d) ℝ)
    (AB : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin T_L) (Fin r) ℝ × Matrix (Fin T_R) (Fin r) ℝ := (L * AB.1, R * AB.2)
def qkBonding {m r : ℕ} (AB : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) := AB.1 + AB.2
def qkAntiBonding {m r : ℕ} (AB : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) := AB.1 - AB.2

/-- Self-Attention (`L = R = X`), Cross-Attention (`X_dec, X_enc`), and LoRA (`L = R = 1`). -/
abbrev attnScore {T_tok d_model d_k : ℕ} (s : ℝ) (X : Matrix (Fin T_tok) (Fin d_model) ℝ) (W_Q W_K : Matrix (Fin d_model) (Fin d_k) ℝ) := bilinearMap s X X W_Q W_K
abbrev qkWeightStep {T_tok d_model d_k : ℕ} (η s : ℝ) (X : Matrix (Fin T_tok) (Fin d_model) ℝ)
    (G_S : Matrix (Fin T_tok) (Fin T_tok) ℝ)
    (QK : Matrix (Fin d_model) (Fin d_k) ℝ × Matrix (Fin d_model) (Fin d_k) ℝ) := bilinearStep η s X X G_S QK
abbrev tokProj {T_tok d_model d_k : ℕ} (X : Matrix (Fin T_tok) (Fin d_model) ℝ)
    (QK : Matrix (Fin d_model) (Fin d_k) ℝ × Matrix (Fin d_model) (Fin d_k) ℝ) := bilinearProj X X QK
abbrev crossAttnScore {T_dec T_enc d_model d_k : ℕ} (s : ℝ) (X_dec : Matrix (Fin T_dec) (Fin d_model) ℝ)
    (X_enc : Matrix (Fin T_enc) (Fin d_model) ℝ) (W_Q W_K : Matrix (Fin d_model) (Fin d_k) ℝ) := bilinearMap s X_dec X_enc W_Q W_K
abbrev crossQKStep {T_dec T_enc d_model d_k : ℕ} (η s : ℝ) (X_dec : Matrix (Fin T_dec) (Fin d_model) ℝ) (X_enc : Matrix (Fin T_enc) (Fin d_model) ℝ)
    (G_S : Matrix (Fin T_dec) (Fin T_enc) ℝ) (QK : Matrix (Fin d_model) (Fin d_k) ℝ × Matrix (Fin d_model) (Fin d_k) ℝ) := bilinearStep η s X_dec X_enc G_S QK
abbrev loraMap {d r : ℕ} (s : ℝ) (A B : Matrix (Fin d) (Fin r) ℝ) :=
  bilinearMap s (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) A B
abbrev loraStep {d r : ℕ} (η s : ℝ) (G_S : Matrix (Fin d) (Fin d) ℝ)
    (AB : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) :=
  bilinearStep η s (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) G_S AB

lemma gram_isHermitian {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) : (gram Y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])
lemma quadForm_gram_eq_sum_sq {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (gram Y) u = ∑ i : Fin m, (Y.mulVec u i) ^ 2 := by
  unfold quadForm gram; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; simp [dotProduct, sq]
lemma quadForm_gram_nonneg {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    0 ≤ quadForm (gram Y) u := (quadForm_gram_eq_sum_sq Y u).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma det_eq_zero_of_mulVec_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) : M.det = 0 := by
  by_contra hdet; exact hu (by rw [← Matrix.one_mulVec u,
    ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero])
lemma posDef_det_pos {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) : 0 < G.det := by
  rw [show G.det = ∏ i : Fin n, hG.isHermitian.eigenvalues i by simpa using hG.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ => hG.eigenvalues_pos i
lemma posDef_gram_of_mulVec_ne_zero {m r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ)
    (hinj : ∀ u : Fin r → ℝ, u ≠ 0 → Y *ᵥ u ≠ 0) : (gram Y).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian Y) fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hinj u hu)
    rw [star_trivial, show u ⬝ᵥ (gram Y *ᵥ u) = quadForm (gram Y) u from rfl, quadForm_gram_eq_sum_sq]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum (fun j _ => sq_nonneg (Y.mulVec u j)) (Finset.mem_univ i))
lemma posDef_spectral {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U * diagonal hG.isHermitian.eigenvalues * Uᵀ = G := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar : star U = Uᵀ := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hs := hG.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
  change G = U * diagonal hG.isHermitian.eigenvalues * star U at hs
  exact ⟨U, by simpa [U, hstar] using Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary,
    by simpa [U, hstar] using Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary, (hstar ▸ hs).symm⟩
private lemma frobSq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  simp only [frobSq, frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]; exact Finset.sum_comm
private lemma frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A :=
  (frobSq_eq_sum_sq A).symm ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma frobSq_pos_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 0 < frobSq A := by
  have hex : ∃ i j, A i j ≠ 0 := by by_contra h; exact hA (Matrix.ext fun i j => Classical.not_not.mp fun hij => h ⟨i, j, hij⟩)
  rcases hex with ⟨i, j, hij⟩; rw [frobSq_eq_sum_sq]; exact lt_of_lt_of_le (sq_pos_of_ne_zero hij) <|
    (Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg (A l k)) (Finset.mem_univ i))
private lemma trace_mul_transpose_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (A * Aᵀ) = frobSq A := by rw [Matrix.trace_mul_comm]; rfl

/-! ## Section 1 — Two-Sided `(L, R)` Calculus-Free Fréchet Gradient & Pushforward Isomorphism -/
/-- **Two-Sided Bilinear Exact First-Jet Fréchet Decomposition (Zero Calculus)**. -/
theorem bilinearStep_exact_frechet_gradient {T_L T_R d r : ℕ} (s : ℝ) (L : Matrix (Fin T_L) (Fin d) ℝ)
    (R : Matrix (Fin T_R) (Fin d) ℝ) (G_S : Matrix (Fin T_L) (Fin T_R) ℝ) (A B ΔA ΔB : Matrix (Fin d) (Fin r) ℝ) :
    Matrix.trace (G_Sᵀ * bilinearMap s L R (A + ΔA) (B + ΔB)) - Matrix.trace (G_Sᵀ * bilinearMap s L R A B) =
      frobInner (s • (Lᵀ * G_S * R * B)) ΔA + frobInner (s • (Rᵀ * G_Sᵀ * L * A)) ΔB +
        s * Matrix.trace (G_Sᵀ * (L * ΔA * ΔBᵀ * Rᵀ)) := by
  have hA : frobInner (s • (Lᵀ * G_S * R * B)) ΔA = s * Matrix.trace (G_Sᵀ * (L * ΔA * Bᵀ * Rᵀ)) := by
    simp only [frobInner, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1; simpa [Matrix.transpose_mul, Matrix.mul_assoc] using Matrix.trace_mul_comm (Bᵀ * Rᵀ) (G_Sᵀ * L * ΔA)
  have hB : frobInner (s • (Rᵀ * G_Sᵀ * L * A)) ΔB = s * Matrix.trace (G_Sᵀ * (L * A * ΔBᵀ * Rᵀ)) := by
    simp only [frobInner, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1; rw [← Matrix.trace_transpose]
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using Matrix.trace_mul_comm (ΔBᵀ * Rᵀ) (G_Sᵀ * L * A)
  rw [hA, hB]; simp only [bilinearMap, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]; ring

/-- **Self-Attention Exact Bilinear Gradient Specialization (`L = R = X`)**. -/
theorem qkWeightStep_exact_bilinear_gradient {T_tok d_model d_k : ℕ} (s : ℝ) (X : Matrix (Fin T_tok) (Fin d_model) ℝ)
    (G_S : Matrix (Fin T_tok) (Fin T_tok) ℝ) (W_Q W_K ΔQ ΔK : Matrix (Fin d_model) (Fin d_k) ℝ) :
    Matrix.trace (G_Sᵀ * attnScore s X (W_Q + ΔQ) (W_K + ΔK)) - Matrix.trace (G_Sᵀ * attnScore s X W_Q W_K) =
      frobInner (s • (Xᵀ * G_S * X * W_K)) ΔQ + frobInner (s • (Xᵀ * G_Sᵀ * X * W_Q)) ΔK +
        s * Matrix.trace (G_Sᵀ * (X * ΔQ * ΔKᵀ * Xᵀ)) :=
  bilinearStep_exact_frechet_gradient s X X G_S W_Q W_K ΔQ ΔK

/-- **General Two-Sided `(L, R)` Pushforward & Bonding/Anti-Bonding Isomorphism**. -/
theorem bilinear_two_sided_isomorphism {T_L T_R d r : ℕ} (η s : ℝ)
    (L : Matrix (Fin T_L) (Fin d) ℝ) (R : Matrix (Fin T_R) (Fin d) ℝ) (G_S : Matrix (Fin T_L) (Fin T_R) ℝ)
    (AB : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) :
    let G_L := L * Lᵀ; let G_R := R * Rᵀ; let M := Lᵀ * G_S * R
    bilinearProj L R (bilinearStep η s L R G_S AB) =
        ((bilinearProj L R AB).1 + (η * s) • (G_L * G_S * (bilinearProj L R AB).2),
         (bilinearProj L R AB).2 + (η * s) • (G_R * G_Sᵀ * (bilinearProj L R AB).1)) ∧
      (Mᵀ = M → qkBonding (bilinearStep η s L R G_S AB) = (1 + (η * s) • M) * qkBonding AB ∧
        qkAntiBonding (bilinearStep η s L R G_S AB) = (1 - (η * s) • M) * qkAntiBonding AB) ∧
      (M = 1 → ∀ t : ℕ,
        qkBonding (Nat.iterate (bilinearStep η s L R G_S) t AB) = (1 + η * s) ^ t • qkBonding AB ∧
          qkAntiBonding (Nat.iterate (bilinearStep η s L R G_S) t AB) = (1 - η * s) ^ t • qkAntiBonding AB) := by
  intro G_L G_R M
  have hpush : bilinearProj L R (bilinearStep η s L R G_S AB) =
      ((bilinearProj L R AB).1 + (η * s) • (G_L * G_S * (bilinearProj L R AB).2),
       (bilinearProj L R AB).2 + (η * s) • (G_R * G_Sᵀ * (bilinearProj L R AB).1)) := by
    simp [bilinearProj, bilinearStep, G_L, G_R, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  have hwmode : ∀ P : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ, Mᵀ = M →
      qkBonding (bilinearStep η s L R G_S P) = (1 + (η * s) • M) * qkBonding P ∧
        qkAntiBonding (bilinearStep η s L R G_S P) = (1 - (η * s) • M) * qkAntiBonding P := by
    intro P hM; have hMt : Rᵀ * G_Sᵀ * L = M := by simpa [M, Matrix.transpose_mul, Matrix.mul_assoc] using hM
    have hMd : Lᵀ * G_S * R = M := rfl
    exact ⟨by simp only [qkBonding, bilinearStep, hMt, hMd, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add]; abel,
      by simp only [qkAntiBonding, bilinearStep, hMt, hMd, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub]; abel⟩
  refine ⟨hpush, hwmode AB, fun hM1 t => ?_⟩
  have hMs : Mᵀ = M := by simp [hM1]
  induction t with | zero => simp | succ t ih =>
    rw [Function.iterate_succ_apply']; obtain ⟨hB, hA⟩ := hwmode (Nat.iterate (bilinearStep η s L R G_S) t AB) hMs
    rw [hB, hA, hM1, ih.1, ih.2]
    exact ⟨by ext i a; simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ']; ring,
      by ext i a; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_succ']; ring⟩

/-- **Self-Attention Token-Space Pushforward & Bonding/Anti-Bonding Isomorphism (`L = R = X`)**. -/
theorem qk_token_isomorphism {T_tok d_model d_k : ℕ} (η s : ℝ) (X : Matrix (Fin T_tok) (Fin d_model) ℝ)
    (G_S : Matrix (Fin T_tok) (Fin T_tok) ℝ) (QK : Matrix (Fin d_model) (Fin d_k) ℝ × Matrix (Fin d_model) (Fin d_k) ℝ) :
    let G_X := X * Xᵀ; let M := Xᵀ * G_S * X
    tokProj X (qkWeightStep η s X G_S QK) =
        ((tokProj X QK).1 + (η * s) • (G_X * G_S * (tokProj X QK).2),
         (tokProj X QK).2 + (η * s) • (G_X * G_Sᵀ * (tokProj X QK).1)) ∧
      (Mᵀ = M → qkBonding (qkWeightStep η s X G_S QK) = (1 + (η * s) • M) * qkBonding QK ∧
        qkAntiBonding (qkWeightStep η s X G_S QK) = (1 - (η * s) • M) * qkAntiBonding QK) ∧
      (G_Sᵀ = G_S →
        qkBonding (tokProj X (qkWeightStep η s X G_S QK)) = (1 + (η * s) • (G_X * G_S)) * qkBonding (tokProj X QK) ∧
          qkAntiBonding (tokProj X (qkWeightStep η s X G_S QK)) = (1 - (η * s) • (G_X * G_S)) * qkAntiBonding (tokProj X QK)) ∧
      (M = 1 → ∀ t : ℕ,
        qkBonding (Nat.iterate (qkWeightStep η s X G_S) t QK) = (1 + η * s) ^ t • qkBonding QK ∧
          qkAntiBonding (Nat.iterate (qkWeightStep η s X G_S) t QK) = (1 - η * s) ^ t • qkAntiBonding QK) := by
  intro G_X M; obtain ⟨hpush, hw, hiter⟩ := bilinear_two_sided_isomorphism η s X X G_S QK
  refine ⟨hpush, hw, fun hGS => ?_, hiter⟩; dsimp only [tokProj, qkWeightStep, G_X]; rw [hpush]
  exact ⟨by simp only [qkBonding, hGS, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add]; abel,
    by simp only [qkAntiBonding, hGS, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub]; abel⟩

/-! ## Section 2 — General Two-Sided `(L, R)` One-Step Orthogonality & Zero-Score Breakout -/
private lemma gram_add_smul_of_orth {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℝ) (α : ℝ)
    (hAB : Aᵀ * B = 0) (hBA : Bᵀ * A = 0) : gram (A + α • B) = gram A + α ^ 2 • gram B := by
  simp [gram, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hAB, hBA, smul_smul, sq]

/-- **Exact One-Step Two-Sided Bilinear Output Expansion (Valid for Rectangular `T_L × T_R`)**. -/
theorem bilinear_one_step_score_expansion {T_L T_R d r : ℕ} (η s : ℝ) (L : Matrix (Fin T_L) (Fin d) ℝ)
    (R : Matrix (Fin T_R) (Fin d) ℝ) (G_S : Matrix (Fin T_L) (Fin T_R) ℝ) (A B : Matrix (Fin d) (Fin r) ℝ) :
    let AB₁ := bilinearStep η s L R G_S (A, B); let Q₀ := L * A; let K₀ := R * B; let G_L := L * Lᵀ; let G_R := R * Rᵀ
    bilinearMap s L R AB₁.1 AB₁.2 =
      bilinearMap s L R A B + (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_R + G_L * G_S * K₀ * K₀ᵀ) +
        (η ^ 2 * s ^ 3) • (G_L * G_S * K₀ * Q₀ᵀ * G_S * G_R) := by
  intro AB₁ Q₀ K₀ G_L G_R; have hGR_t : G_Rᵀ = G_R := by simp [G_R, Matrix.transpose_mul]
  have hQ₁ : L * AB₁.1 = Q₀ + (η * s) • (G_L * G_S * K₀) := by
    simp [AB₁, Q₀, K₀, G_L, bilinearStep, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  have hK₁t : (R * AB₁.2)ᵀ = K₀ᵀ + (η * s) • (Q₀ᵀ * G_S * G_R) := by
    have hK₁ : R * AB₁.2 = K₀ + (η * s) • (G_R * G_Sᵀ * Q₀) := by
      simp [AB₁, Q₀, K₀, G_R, bilinearStep, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hK₁]; simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hGR_t, Matrix.mul_assoc]
  have hS : ∀ X Y : Matrix (Fin d) (Fin r) ℝ, bilinearMap s L R X Y = s • ((L * X) * (R * Y)ᵀ) :=
    fun X Y => by simp [bilinearMap, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hS AB₁.1 AB₁.2, hS A B, hQ₁, hK₁t]
  simp only [Q₀, K₀, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Two-Sided `(L, R)` One-Step Orthogonality Healing & Rectangular Zero-Score Breakout**. -/
theorem bilinear_zero_score_one_step_breakout {T_L T_R d r : ℕ} {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (L : Matrix (Fin T_L) (Fin d) ℝ) (R : Matrix (Fin T_R) (Fin d) ℝ) (G_S : Matrix (Fin T_L) (Fin T_R) ℝ) (A B : Matrix (Fin d) (Fin r) ℝ) :
    let AB₁ := bilinearStep η s L R G_S (A, B); let Q₀ := L * A; let K₀ := R * B; let G_L := L * Lᵀ; let G_R := R * Rᵀ
    (Lᵀ * G_S * R = 1 → Bᵀ * A = 0 → (gram (A + B)).PosDef →
      AB₁.2ᵀ * AB₁.1 = (η * s) • (gram A + gram B) ∧ (AB₁.2ᵀ * AB₁.1).PosDef ∧
        0 < (AB₁.2ᵀ * AB₁.1).det ∧ (gram AB₁.1).PosDef ∧ (gram AB₁.2).PosDef ∧ 0 < grassmannAlign AB₁.2 AB₁.1) ∧
    (bilinearMap s L R A B = 0 →
      Q₀ * K₀ᵀ = 0 ∧ K₀ * Q₀ᵀ = 0 ∧
        bilinearMap s L R AB₁.1 AB₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_R + G_L * G_S * K₀ * K₀ᵀ) +
          (η ^ 2 * s ^ 3) • (G_L * G_S * K₀ * Q₀ᵀ * G_S * G_R) ∧
        bilinearMap s L R AB₁.1 AB₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_R + G_L * G_S * K₀ * K₀ᵀ) ∧
        (G_L = 1 → G_R = 1 →
          frobInner G_S (bilinearMap s L R AB₁.1 AB₁.2) = (η * s ^ 2) * (frobSq (Q₀ᵀ * G_S) + frobSq (G_S * K₀)) ∧
            ((Q₀ᵀ * G_S ≠ 0 ∨ G_S * K₀ ≠ 0) →
              0 < frobInner G_S (bilinearMap s L R AB₁.1 AB₁.2) ∧ bilinearMap s L R AB₁.1 AB₁.2 ≠ 0))) := by
  intro AB₁ Q₀ K₀ G_L G_R; have hα : 0 < η * s := mul_pos hη hs
  refine ⟨fun hdrive horth hbond => ?_, fun hzero => ?_⟩
  · have hMt : Rᵀ * G_Sᵀ * L = 1 := by simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hdrive
    have hAB0 : Aᵀ * B = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
    have hA1 : AB₁.1 = A + (η * s) • B := by simp [AB₁, bilinearStep, hdrive]
    have hB1 : AB₁.2 = B + (η * s) • A := by simp [AB₁, bilinearStep, hMt]
    have hsum_eq : gram (A + B) = gram A + gram B := by simpa using gram_add_smul_of_orth A B 1 hAB0 horth
    have hpair1 : AB₁.2ᵀ * AB₁.1 = (η * s) • (gram A + gram B) := by
      simp [gram, hA1, hB1, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, horth, hAB0, smul_add, add_comm]
    have hpair_pos : (AB₁.2ᵀ * AB₁.1).PosDef := by
      rw [hpair1, ← hsum_eq]; exact Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])) fun u hu => by
          simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hα (hbond.dotProduct_mulVec_pos hu)
    have hcombo : ∀ X Y : Matrix (Fin d) (Fin r) ℝ, gram X + gram Y = gram (A + B) →
        (gram X + (η * s) ^ 2 • gram Y).PosDef := fun X Y hXY =>
      Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])) fun u hu => by
          let c : ℝ := min 1 ((η * s) ^ 2)
          have hpos := mul_pos (lt_min one_pos (sq_pos_of_pos hα)) (hbond.dotProduct_mulVec_pos hu)
          have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 ((η * s) ^ 2)) (quadForm_gram_nonneg X u)
          have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 ((η * s) ^ 2)) (quadForm_gram_nonneg Y u)
          rw [← hXY] at hpos; simp only [star_trivial, quadForm, Matrix.add_mulVec, Matrix.smul_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul] at hpos h1 h2 ⊢; linarith
    have hg1 : (gram AB₁.1).PosDef := (hA1 ▸ gram_add_smul_of_orth A B (η * s) hAB0 horth) ▸ hcombo A B hsum_eq.symm
    have hg2 : (gram AB₁.2).PosDef :=
      (hB1 ▸ gram_add_smul_of_orth B A (η * s) horth hAB0) ▸ hcombo B A (add_comm (gram B) (gram A) ▸ hsum_eq.symm)
    have hdetP : 0 < (AB₁.2ᵀ * AB₁.1).det := posDef_det_pos hpair_pos
    exact ⟨hpair1, hpair_pos, hdetP, hg1, hg2, div_pos (sq_pos_of_pos hdetP) (mul_pos (posDef_det_pos hg2) (posDef_det_pos hg1))⟩
  · have hQK_tok : Q₀ * K₀ᵀ = 0 := (smul_eq_zero.mp (show s • (Q₀ * K₀ᵀ) = 0 by
      simpa [bilinearMap, Q₀, K₀, Matrix.transpose_mul, Matrix.mul_assoc] using hzero)).resolve_left hs.ne'
    have hKQ_tok : K₀ * Q₀ᵀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQK_tok
    have hfull : bilinearMap s L R AB₁.1 AB₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_R + G_L * G_S * K₀ * K₀ᵀ) +
        (η ^ 2 * s ^ 3) • (G_L * G_S * K₀ * Q₀ᵀ * G_S * G_R) := by
      simpa [AB₁, Q₀, K₀, G_L, G_R, hzero] using bilinear_one_step_score_expansion η s L R G_S A B
    have hlin : bilinearMap s L R AB₁.1 AB₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_R + G_L * G_S * K₀ * K₀ᵀ) := by
      have hkill : G_L * G_S * K₀ * Q₀ᵀ * G_S * G_R = 0 := by
        calc G_L * G_S * K₀ * Q₀ᵀ * G_S * G_R = (G_L * G_S) * (K₀ * Q₀ᵀ) * (G_S * G_R) := by simp [Matrix.mul_assoc]
          _ = 0 := by rw [hKQ_tok, Matrix.mul_zero, Matrix.zero_mul]
      simpa [hkill] using hfull
    refine ⟨hQK_tok, hKQ_tok, hfull, hlin, fun hGL1 hGR1 => ?_⟩
    have htr : frobInner G_S (bilinearMap s L R AB₁.1 AB₁.2) = (η * s ^ 2) * (frobSq (Q₀ᵀ * G_S) + frobSq (G_S * K₀)) := by
      rw [hlin, hGL1, hGR1, Matrix.mul_one, Matrix.one_mul]
      have ht1 : Matrix.trace (G_Sᵀ * (Q₀ * Q₀ᵀ * G_S)) = frobSq (Q₀ᵀ * G_S) := by simp [frobSq, frobInner, Matrix.transpose_mul, Matrix.mul_assoc]
      have ht2 : Matrix.trace (G_Sᵀ * (G_S * K₀ * K₀ᵀ)) = frobSq (G_S * K₀) := by
        simpa [frobSq, frobInner, Matrix.transpose_mul, Matrix.mul_assoc] using Matrix.trace_mul_comm (G_Sᵀ * G_S * K₀) K₀ᵀ
      simp only [frobInner, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, ht1, ht2, smul_eq_mul]
    refine ⟨htr, fun hne => ?_⟩
    have hpos : 0 < frobInner G_S (bilinearMap s L R AB₁.1 AB₁.2) := by
      rw [htr]; refine mul_pos (mul_pos hη (sq_pos_of_pos hs)) ?_
      rcases hne with h1 | h2; · linarith [frobSq_pos_of_ne_zero h1, frobSq_nonneg (G_S * K₀)]
      · linarith [frobSq_nonneg (Q₀ᵀ * G_S), frobSq_pos_of_ne_zero h2]
    exact ⟨hpos, fun hS0 => by simp [frobInner, hS0] at hpos⟩

/-- **Self-Attention Uniform-Attention & Head-Orthogonality One-Step Breakout (`L = R = X`)**. -/
theorem uniform_attention_one_step_breakout {T_tok d_model d_k : ℕ} {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (X : Matrix (Fin T_tok) (Fin d_model) ℝ) (G_S : Matrix (Fin T_tok) (Fin T_tok) ℝ) (W_Q W_K : Matrix (Fin d_model) (Fin d_k) ℝ) :
    let QK₁ := qkWeightStep η s X G_S (W_Q, W_K); let Q₀ := X * W_Q; let K₀ := X * W_K; let G_X := X * Xᵀ
    (Xᵀ * G_S * X = 1 → W_Kᵀ * W_Q = 0 → (gram (W_Q + W_K)).PosDef →
      QK₁.2ᵀ * QK₁.1 = (η * s) • (gram W_Q + gram W_K) ∧ (QK₁.2ᵀ * QK₁.1).PosDef ∧
        0 < (QK₁.2ᵀ * QK₁.1).det ∧ (gram QK₁.1).PosDef ∧ (gram QK₁.2).PosDef ∧ 0 < grassmannAlign QK₁.2 QK₁.1) ∧
    (attnScore s X W_Q W_K = 0 →
      Q₀ * K₀ᵀ = 0 ∧ K₀ * Q₀ᵀ = 0 ∧
        attnScore s X QK₁.1 QK₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_X + G_X * G_S * K₀ * K₀ᵀ) +
          (η ^ 2 * s ^ 3) • (G_X * G_S * K₀ * Q₀ᵀ * G_S * G_X) ∧
        attnScore s X QK₁.1 QK₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_X + G_X * G_S * K₀ * K₀ᵀ) ∧
        (G_X = 1 → G_S = 1 →
          Matrix.trace (attnScore s X QK₁.1 QK₁.2) = (η * s ^ 2) * (frobSq Q₀ + frobSq K₀) ∧
            ((Q₀ ≠ 0 ∨ K₀ ≠ 0) → 0 < Matrix.trace (attnScore s X QK₁.1 QK₁.2) ∧ attnScore s X QK₁.1 QK₁.2 ≠ 0))) := by
  intro QK₁ Q₀ K₀ G_X; obtain ⟨hhead, htok⟩ := bilinear_zero_score_one_step_breakout hη hs X X G_S W_Q W_K
  refine ⟨hhead, fun hunif => ?_⟩; obtain ⟨hQK, hKQ, hfull, hlin, _⟩ := htok hunif
  refine ⟨hQK, hKQ, hfull, hlin, fun hGX1 hGS1 => ?_⟩
  have htr : Matrix.trace (attnScore s X QK₁.1 QK₁.2) = (η * s ^ 2) * (frobSq Q₀ + frobSq K₀) := by
    rw [show attnScore s X QK₁.1 QK₁.2 = (η * s ^ 2) • (Q₀ * Q₀ᵀ * G_S * G_X + G_X * G_S * K₀ * K₀ᵀ) from hlin, hGX1, hGS1]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, trace_mul_transpose_self, smul_eq_mul]
  refine ⟨htr, fun hne => ?_⟩
  have hpos : 0 < Matrix.trace (attnScore s X QK₁.1 QK₁.2) := by
    rw [htr]; refine mul_pos (mul_pos hη (sq_pos_of_pos hs)) ?_
    rcases hne with hQ | hK; · linarith [frobSq_pos_of_ne_zero hQ, frobSq_nonneg K₀]
    · linarith [frobSq_nonneg Q₀, frobSq_pos_of_ne_zero hK]
  exact ⟨hpos, fun h0 => by simp [h0] at hpos⟩

end
end Paper.Library.StructuralGenerality.CoupledQKAttentionAlignment
