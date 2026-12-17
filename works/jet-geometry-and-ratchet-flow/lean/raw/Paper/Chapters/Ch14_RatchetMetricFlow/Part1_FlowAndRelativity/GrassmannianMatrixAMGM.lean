module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.RatchetFlow.GeneralDimCocycle
public import Paper.Library.RatchetFlow.LorentzBoostBalance
public import Paper.Library.RatchetFlow.MatrixAMGMFloor
public import Paper.Library.RatchetFlow.WaveletKurtosisPinching
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# Chapter 14 Part 1 — General-Rank Ratchet Flow, Lorentz Boost, Grassmannian Alignment & Matrix AM–GM

Assembles the core Sec 14.4 monograph theorems from `Paper.Library.RatchetFlow`:
- `ratchet_log_det_telescope_gen`
- `boost_lorentz_metric_cancellation`
- `grassmannAlign_dinh_invariant`
- `arbitrary_depth_rank_gram_amgm_floor`
- `m2_two_zone_wavelet_ipr_contraction`
-/

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.GrassmannianMatrixAMGM

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.RatchetFlow.GeneralDimCocycle
open Paper.Library.RatchetFlow.LorentzBoostBalance
open Paper.Library.RatchetFlow.MatrixAMGMFloor
open Paper.Library.RatchetFlow.WaveletKurtosisPinching

@[expose] public section
noncomputable section
set_option autoImplicit false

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


/-- **Arbitrary-Rank `r` Matrix Hyperbolic Boost Lorentz Cancellation**:
`Bᵀ J B = diag(-G0⁻¹ + η² Rᵀ R, I_r - η² R G0 Rᵀ)` with zero linear-in-`η` cross terms. -/
theorem boost_lorentz_metric_cancellation {r : ℕ}
    (G0 G0_inv R : Matrix (Fin r) (Fin r) ℝ)
    (hG0_sym : G0ᵀ = G0) (hG0_mul : G0 * G0_inv = 1) (hG0_inv_mul : G0_inv * G0 = 1) (η : ℝ) :
    let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks 1 (η • (G0 * Rᵀ)) (η • R) 1
    let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks (-G0_inv) 0 0 1
    Bᵀ * J * B =
      Matrix.fromBlocks (-G0_inv + (η ^ 2) • (Rᵀ * R)) 0 0 (1 - (η ^ 2) • (R * G0 * Rᵀ)) := by
  intro B J
  have hBT : Bᵀ = Matrix.fromBlocks 1 (η • Rᵀ) (η • (R * G0)) 1 := by
    dsimp [B]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hG0_sym]
  have hBTJ : Bᵀ * J = Matrix.fromBlocks (-G0_inv) (η • Rᵀ) (-(η • R)) 1 := by
    rw [hBT]; dsimp [J]; rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc, hG0_mul]
  rw [hBTJ]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.neg_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  · rw [Matrix.neg_mul, mul_smul_comm, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul,
      Matrix.mul_one, neg_add_cancel]
  · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
  · rw [Matrix.neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, sq, Matrix.one_mul,
      Matrix.mul_assoc, sub_eq_neg_add]


/-- **Exact Layerwise Dinh-Gauge Invariance**: `grassmannAlign (λ V) (λ⁻¹ H) = grassmannAlign V H`. -/
theorem grassmannAlign_dinh_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    grassmannAlign (lam • V) (lam⁻¹ • H) = grassmannAlign V H :=
  grassmannAlign_smul_invariant V H hlam (inv_ne_zero hlam)


/-- **Matrix-Level Arbitrary-Depth `L`, Arbitrary-Rank `r` AM–GM Self-Boosting NTK Floor**. -/
theorem arbitrary_depth_rank_gram_amgm_floor {L r m : ℕ} (hr : 0 < r)
    (C : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ) (V : Fin L → Matrix (Fin m) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) {dMin : ℝ} (hd : 0 ≤ dMin) :
    let G : Fin (L + 1) → Matrix (Fin r) (Fin r) ℝ := fun k => (C k)ᵀ * C k
    let D : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * V l
    let F : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * C l.succ
    let K : Fin (L + 1) → ℝ := Fin.lastCases ((Mᵀ * M) * G (Fin.last L)).trace
      (fun l => dMin ^ 2 * ((Mᵀ * D l * M) * G l.castSucc).trace)
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      ((G 0).det * ∏ l : Fin L, (F l).det ^ 2) ^ ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  intro G D F K
  have hG_psd : ∀ k : Fin (L + 1), (G k).PosSemidef := fun k => posSemidef_transpose_mul_self (C k)
  have hD_psd : ∀ l : Fin L, (D l).PosSemidef := fun l => posSemidef_transpose_mul_self (V l)
  have hMTM_psd : (Mᵀ * M).PosSemidef := posSemidef_transpose_mul_self M
  have hK_top : (r : ℝ) * (M.det ^ 2 * (G (Fin.last L)).det) ^ ((1 : ℝ) / (r : ℝ)) ≤ K (Fin.last L) := by
    have htr := posSemidef_trace_mul_ge_r_det hr hMTM_psd (hG_psd (Fin.last L))
    have hdet : (Mᵀ * M).det = M.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    simpa [K, hdet] using htr
  have hK_hid : ∀ l : Fin L,
      dMin ^ 2 * ((r : ℝ) * (M.det ^ 2 * (D l).det * (G l.castSucc).det) ^ ((1 : ℝ) / (r : ℝ))) ≤
        K l.castSucc := fun l => by
    have hMDM_psd : (Mᵀ * D l * M).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hD_psd l).conjTranspose_mul_mul_same M
    have htr := posSemidef_trace_mul_ge_r_det hr hMDM_psd (hG_psd l.castSucc)
    have hdet : (Mᵀ * D l * M).det * (G l.castSucc).det = M.det ^ 2 * (D l).det * (G l.castSucc).det := by
      simp only [Matrix.det_mul, Matrix.det_transpose]; ring
    rw [hdet] at htr
    simpa [K] using mul_le_mul_of_nonneg_left htr (sq_nonneg dMin)
  have hArea : ∀ l : Fin L, (F l).det ^ 2 ≤ (D l).det * (G l.succ).det := fun l => by
    simpa [F, D, G, mul_comm] using gram_areaPairing_sq_le_det_mul_det (C l.succ) (V l)
  exact arbitrary_depth_rank_matrix_amgm_floor hr (fun k => (G k).det) (fun l => (D l).det)
    (fun l => (F l).det) K hd (hG_psd 0).det_nonneg (fun l => (hG_psd l.succ).det_nonneg)
    (fun l => (hD_psd l).det_nonneg) hK_top hK_hid hArea


/-- **Two-Zone `(M2)` Wavelet IPR Contraction**:
For an `(M2)` mother wavelet `W` with active-zone gain `1 + α * W.κ_wave` on `|z j| ≤ R_act`
and tail-zone gain `1 + α * W.φ_tail R_tail` on `R_tail ≤ |z j|`, the two-zone radially damped
update strictly preserves positivity of the `ℓ₂` norm and contracts `IPR_4(z⁺) ≤ IPR_4(z)`. -/
theorem m2_two_zone_wavelet_ipr_contraction (W : OrderKJetMotherWavelet) {m : ℕ}
    (z : Fin m → ℝ) (α R_act R_tail : ℝ)
    (hα : 0 ≤ α) (_hR_act : 0 ≤ R_act) (_hR_lt : R_act < R_tail) (_hZ_tail : W.Z_tail ≤ R_tail)
    (hz_zone : ∀ j : Fin m, |z j| ≤ R_act ∨ R_tail ≤ |z j|)
    (htail_reg : ∀ j : Fin m, R_tail ≤ |z j| →
      W.φ_tail R_tail ≤ W.κ_wave ∧
        (1 + α * W.κ_wave) * R_act ≤ (1 + α * W.φ_tail R_tail) * R_tail)
    (hz : 0 < ∑ j : Fin m, z j ^ 2) :
    let c : Fin m → ℝ := fun j => if |z j| ≤ R_act then 1 + α * W.κ_wave else 1 + α * W.φ_tail R_tail
    0 < ∑ j : Fin m, (c j * z j) ^ 2 ∧
      (∑ j : Fin m, (c j * z j) ^ 4) / (∑ j : Fin m, (c j * z j) ^ 2) ^ 2 ≤
        (∑ j : Fin m, z j ^ 4) / (∑ j : Fin m, z j ^ 2) ^ 2 := by
  dsimp only
  let c : Fin m → ℝ := fun j =>
    if |z j| ≤ R_act then 1 + α * W.κ_wave else 1 + α * W.φ_tail R_tail
  have hact_ge1 : 1 ≤ 1 + α * W.κ_wave := by
    have := mul_nonneg hα W.hκ_pos.le
    linarith
  have htail_ge1 : 1 ≤ 1 + α * W.φ_tail R_tail := by
    have := mul_nonneg hα (W.hφ_nonneg R_tail)
    linarith
  have hact_nn : 0 ≤ 1 + α * W.κ_wave := by linarith
  have htail_nn : 0 ≤ 1 + α * W.φ_tail R_tail := by linarith
  have hc_ge_one : ∀ j : Fin m, 1 ≤ c j := fun j => by
    dsimp [c]
    split_ifs <;> assumption
  have hc_anti : ∀ i j : Fin m, z i ^ 2 ≤ z j ^ 2 → c j ≤ c i := fun i j hij => by
    have habs : |z i| ≤ |z j| := sq_le_sq.mp hij
    dsimp [c]
    by_cases hi : |z i| ≤ R_act <;> by_cases hj : |z j| ≤ R_act
    · simp [hi, hj]
    · simp only [hi, ↓reduceIte, hj]
      have htail_j : R_tail ≤ |z j| := (hz_zone j).resolve_left hj
      exact add_le_add_right (mul_le_mul_of_nonneg_left (htail_reg j htail_j).1 hα) 1
    · exfalso; exact hi (habs.trans hj)
    · simp [hi, hj]
  have hc_mono : ∀ i j : Fin m, z i ^ 2 ≤ z j ^ 2 → (c i * z i) ^ 2 ≤ (c j * z j) ^ 2 :=
    fun i j hij => by
      have habs : |z i| ≤ |z j| := sq_le_sq.mp hij
      have hnonneg : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := fun x y hx hxy =>
        pow_le_pow_left₀ hx hxy 2
      have hci_nn : 0 ≤ c i := le_trans zero_le_one (hc_ge_one i)
      have hcj_nn : 0 ≤ c j := le_trans zero_le_one (hc_ge_one j)
      have hsq_abs : ∀ k : Fin m, (c k * z k) ^ 2 = (c k * |z k|) ^ 2 := fun k => by
        rw [mul_pow, mul_pow, sq_abs]
      rw [hsq_abs i, hsq_abs j]
      refine hnonneg _ _ (mul_nonneg hci_nn (abs_nonneg _)) ?_
      dsimp [c]
      by_cases hi : |z i| ≤ R_act <;> by_cases hj : |z j| ≤ R_act
      · simp only [hi, ↓reduceIte, hj]
        exact mul_le_mul_of_nonneg_left habs hact_nn
      · simp only [hi, ↓reduceIte, hj]
        have htail_j : R_tail ≤ |z j| := (hz_zone j).resolve_left hj
        calc (1 + α * W.κ_wave) * |z i|
            ≤ (1 + α * W.κ_wave) * R_act := mul_le_mul_of_nonneg_left hi hact_nn
          _ ≤ (1 + α * W.φ_tail R_tail) * R_tail := (htail_reg j htail_j).2
          _ ≤ (1 + α * W.φ_tail R_tail) * |z j| := mul_le_mul_of_nonneg_left htail_j htail_nn
      · exfalso; exact hi (habs.trans hj)
      · simp only [hi, ↓reduceIte, hj]
        exact mul_le_mul_of_nonneg_left habs htail_nn
  exact (radially_damped_ipr_contraction z c hc_ge_one hc_anti hc_mono hz).2

end
end

end Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.GrassmannianMatrixAMGM
