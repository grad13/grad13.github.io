module

public import Paper.Library.JetRelativity.Curvature.CoherentPrivateCurvatureCore
public import Mathlib.Tactic

/-!
# Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit — Coherent–Private Metric Split & Quadratic Weyl Birth

5-way pairwise orthogonality (`blockSymMat_five_way_pairwise_orth`), 1-step Schur-projection
coupling (`schur_complement_one_step_coupling`), coherent–private Weyl tensor
(`coherentPrivateWeyl_ricci_eq_zero`, `coherentPrivateWeyl_normSq`), and exact quadratic Weyl
birth (`weyl_quadratic_priv_birth_p2`).
-/

namespace Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Theorem 8 (`S3-GR-4`): 5-Way Coherent–Private Metric Increment Split -/

def blockMat {r p : ℕ} (A : Fin r → Fin r → ℝ) (B : Fin p → Fin p → ℝ)
    (C : Fin p → Fin r → ℝ) (D : Fin r → Fin p → ℝ) : Fin (r + p) → Fin (r + p) → ℝ :=
  Fin.addCases (fun i => Fin.addCases (fun j => A i j) (fun j => D i j))
    (fun i => Fin.addCases (fun j => C i j) (fun j => B i j))

def blockSymMat {r p : ℕ} (Mcc : SymMat r) (Mpp : SymMat p) (Mcp : Fin p → Fin r → ℝ) : SymMat (r + p) where
  val := blockMat Mcc.val Mpp.val Mcp (fun i j => Mcp j i)
  symm i j := by
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> simp [blockMat, Mcc.symm, Mpp.symm]

def blockScalar {r p : ℕ} (Mcc : SymMat r) (Mpp : SymMat p) : SymMat (r + p) :=
  let c := (matTrace Mcc + matTrace Mpp) / ((r : ℝ) + p)
  blockSymMat (smulSymMat c (SymMat.id r)) (smulSymMat c (SymMat.id p)) 0

def blockGap {r p : ℕ} (Mcc : SymMat r) (Mpp : SymMat p) : SymMat (r + p) :=
  let g := ((p : ℝ) * matTrace Mcc - (r : ℝ) * matTrace Mpp) / ((r : ℝ) + p)
  blockSymMat (smulSymMat (g / (r : ℝ)) (SymMat.id r)) (smulSymMat (-g / (p : ℝ)) (SymMat.id p)) 0

def blockHier {r p : ℕ} (Mcc : SymMat r) : SymMat (r + p) := blockSymMat (tracelessMat Mcc) (zeroSymMat p) 0
def blockMix {r p : ℕ} (Mcp : Fin p → Fin r → ℝ) : SymMat (r + p) := blockSymMat (zeroSymMat r) (zeroSymMat p) Mcp
def blockPriv0 {r p : ℕ} (Mpp : SymMat p) : SymMat (r + p) := blockSymMat (zeroSymMat r) (tracelessMat Mpp) 0

lemma matFrobInner_blockSymMat {r p : ℕ} (A₁ A₂ : SymMat r) (B₁ B₂ : SymMat p) (C₁ C₂ : Fin p → Fin r → ℝ) :
    matFrobInner (blockSymMat A₁ B₁ C₁) (blockSymMat A₂ B₂ C₂) =
      matFrobInner A₁ A₂ + 2 * (∑ a : Fin p, ∑ b : Fin r, C₁ a b * C₂ a b) + matFrobInner B₁ B₂ := by
  dsimp [matFrobInner, blockSymMat, blockMat]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib]
  rw [show (∑ i : Fin r, ∑ j : Fin p, C₁ j i * C₂ j i) = ∑ a : Fin p, ∑ b : Fin r, C₁ a b * C₂ a b from
    Finset.sum_comm]; ring

/-- All 10 pairwise Frobenius inner products among the 5 block components vanish identically. -/
theorem blockSymMat_five_way_pairwise_orth {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (Mcc : SymMat r) (Mpp : SymMat p) (Mcp : Fin p → Fin r → ℝ) :
    let S := blockScalar Mcc Mpp; let G := blockGap Mcc Mpp
    let H := blockHier Mcc (p := p); let X := blockMix Mcp; let P := blockPriv0 (r := r) Mpp
    matFrobInner S G = 0 ∧ matFrobInner S H = 0 ∧ matFrobInner S X = 0 ∧ matFrobInner S P = 0 ∧
    matFrobInner G H = 0 ∧ matFrobInner G X = 0 ∧ matFrobInner G P = 0 ∧ matFrobInner H X = 0 ∧
    matFrobInner H P = 0 ∧ matFrobInner X P = 0 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hid_self : ∀ k : ℕ, matFrobInner (SymMat.id k) (SymMat.id k) = (k : ℝ) := fun k => by
    rw [matFrobInner_id_right, matTrace_id]
  have htr_id_sym : ∀ (k : ℕ) (hk : 0 < k) (A : SymMat k),
      matFrobInner (SymMat.id k) (tracelessMat A) = 0 := fun _ hk A => by
    rw [matFrobInner_id_left, matTrace_tracelessMat hk A]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp [blockScalar, blockGap, blockHier, blockMix, blockPriv0]; rw [matFrobInner_blockSymMat]
    simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]
    try simp only [matFrobInner_zero_left, matFrobInner_zero_right, matFrobInner_smul_left,
      matFrobInner_smul_right, hid_self, htr_id_sym r hr, htr_id_sym p hp, mul_zero, add_zero]
    try (field_simp; ring)

/-! ## Section 4 — Theorem 9 (`S3-GR-4`): Root-Free 1-Step Schur-Projection Coupling Identity -/

/-- **Thm 9 (`S3-GR-4` added — GR-4 Thm 2.4(1))**: Root-Free 1-Step Schur-Projection Coupling Identity.
Requires metric-increment symmetry `hMcc_sym : Mccᵀ = Mcc` for `(Gcc + Mcc)ᵀ = Gcc + Mcc`. -/
theorem schur_complement_one_step_coupling {r p : ℕ}
    (Gcc Gcc_inv Mcc Gcc_next_inv : Matrix (Fin r) (Fin r) ℝ)
    (Gpp Mpp : Matrix (Fin p) (Fin p) ℝ) (Gcp Mcp : Matrix (Fin p) (Fin r) ℝ)
    (hGcc_sym : Gccᵀ = Gcc) (hMcc_sym : Mccᵀ = Mcc) (hGcc_inv_sym : Gcc_invᵀ = Gcc_inv)
    (hGcc_mul : Gcc_inv * Gcc = 1) (hNext_mul_r : (Gcc + Mcc) * Gcc_next_inv = 1)
    (hNext_mul_l : Gcc_next_inv * (Gcc + Mcc) = 1) :
    let X := Gcp * Gcc_inv; let S := Gpp - Gcp * Gcc_inv * Gcpᵀ
    let S_next := (Gpp + Mpp) - (Gcp + Mcp) * Gcc_next_inv * (Gcp + Mcp)ᵀ
    let Mhat_cp := Mcp - X * Mcc; let Mhat_pp := Mpp - Mcp * Xᵀ - X * Mcpᵀ + X * Mcc * Xᵀ
    S_next - S = Mhat_pp - Mhat_cp * Gcc_next_inv * Mhat_cpᵀ := by
  intro X S S_next Mhat_cp Mhat_pp; let A := Gcc + Mcc; let B := Gcp + Mcp
  have hXT : Xᵀ = Gcc_inv * Gcpᵀ := by dsimp [X]; rw [Matrix.transpose_mul, hGcc_inv_sym]
  have hXG : X * Gcc = Gcp := by dsimp [X]; rw [Matrix.mul_assoc, hGcc_mul, Matrix.mul_one]
  have hMcp_eq : Mhat_cp = B - X * A := by dsimp [Mhat_cp, A, B]; rw [Matrix.mul_add, hXG]; abel
  have hAT : Aᵀ = A := by dsimp [A]; rw [Matrix.transpose_add, hGcc_sym, hMcc_sym]
  have hquad : Mhat_cp * Gcc_next_inv * Mhat_cpᵀ = B * Gcc_next_inv * Bᵀ - B * Xᵀ - X * Bᵀ + X * A * Xᵀ := by
    rw [hMcp_eq, Matrix.transpose_sub, Matrix.transpose_mul, hAT]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (X * A) * Gcc_next_inv * Bᵀ = X * Bᵀ := by rw [Matrix.mul_assoc X A Gcc_next_inv, hNext_mul_r, Matrix.mul_one]
    have h2 : B * Gcc_next_inv * (A * Xᵀ) = B * Xᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Gcc_next_inv A Xᵀ, hNext_mul_l, Matrix.one_mul]
    have h3 : (X * A) * Gcc_next_inv * (A * Xᵀ) = X * A * Xᵀ := by
      rw [Matrix.mul_assoc X A Gcc_next_inv, hNext_mul_r, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [h1, h2, h3]; abel
  have hMhat_pp_eq : Mhat_pp = Mpp - B * Xᵀ - X * Bᵀ + Gcp * Gcc_inv * Gcpᵀ + X * A * Xᵀ := by
    have hMcp_sub : Mcp = B - X * Gcc := by dsimp [B]; rw [hXG]; abel
    have hMcpT_sub : Mcpᵀ = Bᵀ - Gcpᵀ := by rw [hMcp_sub, Matrix.transpose_sub, show (X * Gcc)ᵀ = Gcpᵀ by rw [hXG]]
    dsimp [Mhat_pp]; rw [hMcpT_sub, hMcp_sub, show Mcc = A - Gcc by dsimp [A]; abel]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hXG]
    rw [show X * Gcpᵀ = Gcp * Gcc_inv * Gcpᵀ by dsimp [X]]; abel
  dsimp [S_next, S]
  change (Gpp + Mpp) - B * Gcc_next_inv * Bᵀ - (Gpp - Gcp * Gcc_inv * Gcpᵀ) = _
  rw [hMhat_pp_eq, hquad]; abel

/-! ## Section 5 — GR-4 Cor 2.2(2) `W_cp(r, p)` & Thm 2.5(3) `BUG-GR4-2` -/

def coherentProjVec (r p : ℕ) : Fin (r + p) → ℝ := Fin.addCases (fun _ => 1) (fun _ => 0)
def privateProjVec (r p : ℕ) : Fin (r + p) → ℝ := Fin.addCases (fun _ => 0) (fun _ => 1)
def coherentProj (r p : ℕ) : SymMat (r + p) := diagSymMat (coherentProjVec r p)
def privateProj (r p : ℕ) : SymMat (r + p) := diagSymMat (privateProjVec r p)

/-- Canonical `(r, p)` coherent-vs-private Weyl family `W_cp(r, p)` (GR-4 Cor 2.2(2)). -/
def coherentPrivateWeyl (r p : ℕ) : AlgCurvTensor (r + p) :=
  let P := coherentProj r p; let Q := privateProj r p
  subCurv (addCurv (smulCurv ((p : ℝ) * ((p : ℝ) - 1)) (kulkarniNomizu P P))
                   (smulCurv ((r : ℝ) * ((r : ℝ) - 1)) (kulkarniNomizu Q Q)))
          (smulCurv (2 * ((r : ℝ) - 1) * ((p : ℝ) - 1)) (kulkarniNomizu P Q))

theorem coherentPrivateWeyl_ricci_eq_zero (r p : ℕ) (j l : Fin (r + p)) :
    (ricci (coherentPrivateWeyl r p).toSym2Bivector).val j l = 0 := by
  let P := coherentProj r p; let Q := privateProj r p
  have htrP : matTrace P = (r : ℝ) := by dsimp [matTrace, P, coherentProj, diagSymMat, coherentProjVec]; simp [Fin.sum_univ_add]
  have htrQ : matTrace Q = (p : ℝ) := by dsimp [matTrace, Q, privateProj, diagSymMat, privateProjVec]; simp [Fin.sum_univ_add]
  have hpc_sq : ∀ x, coherentProjVec r p x * coherentProjVec r p x = coherentProjVec r p x := fun x =>
    Fin.addCases (fun _ => by simp [coherentProjVec]) (fun _ => by simp [coherentProjVec]) x
  have hqp_sq : ∀ x, privateProjVec r p x * privateProjVec r p x = privateProjVec r p x := fun x =>
    Fin.addCases (fun _ => by simp [privateProjVec]) (fun _ => by simp [privateProjVec]) x
  have hpcqp : ∀ x, coherentProjVec r p x * privateProjVec r p x = 0 := fun x =>
    Fin.addCases (fun _ => by simp [coherentProjVec, privateProjVec])
      (fun _ => by simp [coherentProjVec, privateProjVec]) x
  have hPP := diagSymMat_idem_mul_sum hpc_sq j l
  have hQQ := diagSymMat_idem_mul_sum hqp_sq j l
  have hPQ := diagSymMat_orth_mul_sum hpcqp j l
  dsimp [ricci, coherentPrivateWeyl, subCurv, addCurv, smulCurv]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ((p : ℝ) * ((p : ℝ) - 1)) * (ricci (kulkarniNomizu P P).toSym2Bivector).val j l +
    ((r : ℝ) * ((r : ℝ) - 1)) * (ricci (kulkarniNomizu Q Q).toSym2Bivector).val j l -
    (2 * ((r : ℝ) - 1) * ((p : ℝ) - 1)) * (ricci (kulkarniNomizu P Q).toSym2Bivector).val j l = 0
  rw [ricci_kulkarniNomizu, ricci_kulkarniNomizu, ricci_kulkarniNomizu, htrP, htrQ]
  dsimp [P, Q, coherentProj, privateProj]; rw [hPP, hQQ, hPQ]; ring

theorem coherentPrivateWeyl_normSq (r p : ℕ) :
    bivFrobNormSq (coherentPrivateWeyl r p).toSym2Bivector =
      8 * (r : ℝ) * ((r : ℝ) - 1) * (p : ℝ) * ((p : ℝ) - 1) *
        ((r : ℝ) + (p : ℝ) - 1) * ((r : ℝ) + (p : ℝ) - 2) := by
  dsimp [bivFrobNormSq, coherentPrivateWeyl, coherentProj, privateProj]
  simp only [bivFrobInner_sub_left, bivFrobInner_sub_right, bivFrobInner_add_left,
    bivFrobInner_add_right, bivFrobInner_smul_left, bivFrobInner_smul_right,
    bivFrobInner_diag_pair]
  simp [coherentProjVec, privateProjVec, Fin.sum_univ_add]; ring

/-- **`BUG-GR4-2` (GR-4 Thm 2.5(3))**: Exact Quadratic Weyl Birth at `p = 2, r ≥ 2`. -/
theorem weyl_quadratic_priv_birth_p2 {r : ℕ} (hr : 2 ≤ r) (ε : ℝ) :
    let d : Fin (r + 2) → ℝ := Fin.addCases (fun _ => 0) (fun k => if k = 0 then ε else -ε)
    let M : SymMat (r + 2) := diagSymMat d
    let T : AlgCurvTensor (r + 2) := smulCurv (1 / 2 : ℝ) (kulkarniNomizu M M)
    bivFrobNormSq (weylPart T).toSym2Bivector = 4 * ((r : ℝ) - 1) / ((r : ℝ) + 1) * ε ^ 4 := by
  intro d M T
  have hd2 : (∑ i : Fin (r + 2), d i * d i) = 2 * ε ^ 2 := by
    dsimp [d]; rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp; ring
  have hd4 : (∑ i : Fin (r + 2), d i * d i * d i * d i) = 2 * ε ^ 4 := by
    dsimp [d]; rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp; ring
  have htrM : matTrace M = 0 := by dsimp [matTrace, M, diagSymMat, d]; rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp
  have hricT : ∀ j l : Fin (r + 2), (ricci T.toSym2Bivector).val j l = if j = l then -(d j ^ 2) else 0 := by
    intro j l; dsimp [ricci, T, smulCurv]; rw [← Finset.mul_sum]
    change (1 / 2 : ℝ) * (ricci (kulkarniNomizu M M).toSym2Bivector).val j l = _
    rw [ricci_kulkarniNomizu, htrM]
    dsimp [M]; simp_rw [Finset.sum_add_distrib, diagSymMat_mul_sum]
    by_cases hjl : j = l
    · simp [hjl, sq]; ring
    · simp [hjl]
  have hscalT : scalarCurv T.toSym2Bivector = -(2 * ε ^ 2) := by
    dsimp [scalarCurv, matTrace]; simp [hricT, sq, hd2]
  have hRic_norm : matFrobNormSq (ricci T.toSym2Bivector) = 2 * ε ^ 4 := by
    dsimp [matFrobNormSq, matFrobInner]; simp_rw [hricT, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simpa [pow_succ, mul_assoc] using hd4
  have hRic0_norm : matFrobNormSq (tracelessMat (ricci T.toSym2Bivector)) =
      2 * (r : ℝ) / ((r : ℝ) + 2) * ε ^ 4 := by
    have hdec := matFrobNormSq_decomp (by omega : 0 < r + 2) (ricci T.toSym2Bivector)
    rw [hRic_norm, show matTrace (ricci T.toSym2Bivector) = -(2 * ε ^ 2) from hscalT] at hdec
    have hr0 : (r : ℝ) + 2 ≠ 0 := by positivity
    push_cast at hdec; field_simp at hdec ⊢; linarith
  have hT_norm : bivFrobNormSq T.toSym2Bivector = 4 * ε ^ 4 := by
    dsimp [bivFrobNormSq, T]; rw [bivFrobInner_smul_left, bivFrobInner_smul_right]
    dsimp [M]; rw [bivFrobInner_diag_pair, hd2, hd4]; ring
  rw [weylPart_normSq_pythagoras (by omega : 3 ≤ r + 2) T, hT_norm, hscalT, hRic0_norm]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  have hrm : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [show ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 from by push_cast; ring,
    show (r : ℝ) + 2 - 1 = (r : ℝ) + 1 from by ring, show (r : ℝ) + 2 - 2 = (r : ℝ) from by ring]
  field_simp; ring

end
end
end Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit
