module

public import Paper.Library.BareRandomInit.SquareOperatorNorm
public import Paper.Library.BareRandomInit.KhintchineConeGram
public import Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade
public import Paper.Library.RatchetFlow.GeneralDimCocycle

/-!
# `Paper.Library.BareRandomInit.BottomUpFAPeeling` — 1-Hop Self-Echo, Depth-Invariant Pairing & FA Peeling

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus/limits/`MeasureTheory`,
`0` concrete activation tokens) jet-geometric resolution of bare multilayer random-init bootstrap:
1. Exact neuron-independent isotropic diagonal `(σ² / m) ∑_j d_j²` and `O(√(log(m/δ) / m))`
   sub-Gaussian off-diagonal decay of the 1-hop backward–forward self-echo `W_ℓ(0) D_{ℓ-1}² W_ℓ(0)ᵀ`.
2. Depth-invariant 1-jet primal–dual pairing `pairing (V_k) (ΔZ_k) = gram (V_0) * M_0` opening
   strictly positive Grassmannian alignment `grassmannAlign (V_k) (ΔZ_k) > 0` across all `k ≤ L`.
3. High-probability random-init cone hit discharging into `OrderKJetMotherWavelet.bottom_up_fa_peeling_cascade`,
   plus deterministic all-sign random-init `{±1}²` parity 2-jet mother-wavelet extraction.
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.BottomUpFAPeeling

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet (jetK_le_pow_two_mul_exists_jet2)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.KhintchineConeGram
open Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade
open Paper.Library.RatchetFlow.GeneralDimCocycle (gram pairing areaDet grassmannAlign
  det_gram_nonneg areaDet_sq_le_det_gram_mul)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Exact Isotropic Diagonal & Sub-Gaussian Off-Diagonal of the 1-Hop Self-Echo -/

/-- 1-hop backward–forward secant self-echo matrix `W * (Matrix.diagonal d)² * Wᵀ`. -/
def oneHopSelfEcho {m p : ℕ} (W : Matrix (Fin m) (Fin p) ℝ) (d : Fin p → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  W * (Matrix.diagonal d * Matrix.diagonal d) * Wᵀ

private lemma oneHopSelfEcho_apply {m p : ℕ} (W : Matrix (Fin m) (Fin p) ℝ)
    (d : Fin p → ℝ) (i i' : Fin m) :
    oneHopSelfEcho W d i i' = ∑ j : Fin p, W i j * W i' j * (d j) ^ 2 := by
  unfold oneHopSelfEcho
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **1-Hop Self-Echo Isotropic Diagonal & Sub-Gaussian Off-Diagonal Suppression**:
For an `m × p` (`0 < p`) i.i.d. Rademacher matrix `W = radMatrix m p σ ω` and any secant vector
`d : Fin p → ℝ`:
1. Every diagonal entry `(W D² Wᵀ)_{i, i}` is **deterministically and identically** equal to
   `(σ² / p) ∑_j d_j²` (zero neuron-to-neuron diagonal anisotropy across all `ω`).
2. Every off-diagonal entry `i ≠ i'` concentrates around `0` with sub-Gaussian tail
   `ℙ[|(W D² Wᵀ)_{i, i'}| ≥ τ] ≤ 2 exp(- p² τ² / (2 σ⁴ B_4))` whenever `∑_j d_j⁴ ≤ B_4`. -/
theorem radMatrix_one_hop_self_echo_isotropic_and_offdiag {m p : ℕ} (hp : 0 < p)
    {σ B_4 τ : ℝ} (hσ : 0 < σ) (hB_4 : 0 < B_4) (hτ : 0 ≤ τ)
    (d : Fin p → ℝ) (hd_4 : ∑ j : Fin p, (d j) ^ 4 ≤ B_4) :
    (∀ (ω : Fin m → RadVec p) (i : Fin m),
      oneHopSelfEcho (radMatrix m p σ ω) d i i =
        (σ ^ 2 / (p : ℝ)) * ∑ j : Fin p, (d j) ^ 2) ∧
    (∀ i i' : Fin m, i ≠ i' →
      unifProb (fun ω : Fin m → RadVec p =>
        τ ≤ |oneHopSelfEcho (radMatrix m p σ ω) d i i'|) ≤
          2 * Real.exp (-((p : ℝ) ^ 2 * τ ^ 2 / (2 * σ ^ 4 * B_4)))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  refine ⟨fun ω i => ?_, fun i i' hii' => ?_⟩
  · rw [oneHopSelfEcho_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [radMatrix, Matrix.of_apply, radRow]
    have hsq : (radSign (ω i j) * (σ / Real.sqrt (p : ℝ))) *
        (radSign (ω i j) * (σ / Real.sqrt (p : ℝ))) = σ ^ 2 / (p : ℝ) := by
      calc (radSign (ω i j) * (σ / Real.sqrt (p : ℝ))) *
              (radSign (ω i j) * (σ / Real.sqrt (p : ℝ)))
          = (radSign (ω i j)) ^ 2 * ((σ / Real.sqrt (p : ℝ)) ^ 2) := by ring
        _ = σ ^ 2 / (p : ℝ) := by rw [radSign_sq, one_mul, div_pow, Real.sq_sqrt hp_pos.le]
    rw [hsq]
  · classical
    let eqv := Equiv.piSplitAt i (fun _ : Fin m => RadVec p)
    let i'_sub : { r : Fin m // r ≠ i } := ⟨i', hii'.symm⟩
    let a_of : RadVec p → (Fin p → ℝ) := fun w' j =>
      (σ ^ 2 / (p : ℝ)) * (radSign (w' j) * (d j) ^ 2)
    have ha_norm : ∀ w' : RadVec p, vecNormSq (a_of w') ≤ (σ ^ 4 / (p : ℝ) ^ 2) * B_4 := fun w' => by
      have heq : vecNormSq (a_of w') = (σ ^ 4 / (p : ℝ) ^ 2) * ∑ j : Fin p, (d j) ^ 4 := by
        unfold vecNormSq a_of; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs2 := radSign_sq (w' j)
        calc ((σ ^ 2 / (p : ℝ)) * (radSign (w' j) * (d j) ^ 2)) ^ 2
            = (σ ^ 4 / (p : ℝ) ^ 2) * ((radSign (w' j)) ^ 2 * (d j) ^ 4) := by ring
          _ = (σ ^ 4 / (p : ℝ) ^ 2) * (d j) ^ 4 := by rw [hs2, one_mul]
      rw [heq]; exact mul_le_mul_of_nonneg_left hd_4 (by positivity)
    set C_bd : ℝ := (σ ^ 4 / (p : ℝ) ^ 2) * B_4
    have hC_pos : 0 < C_bd := by dsimp [C_bd]; positivity
    have hrow_tail : ∀ w' : RadVec p,
        ((Finset.univ.filter (fun w : RadVec p =>
          τ ≤ |∑ j : Fin p, radSign (w j) * a_of w' j|)).card : ℝ) ≤
        (Fintype.card (RadVec p) : ℝ) * (2 * Real.exp (-(τ ^ 2 / (2 * C_bd)))) := fun w' => by
      set l : ℝ := τ / C_bd
      have hl_nn : 0 ≤ l := div_nonneg hτ hC_pos.le
      have hone : ∀ s : ℝ, s ^ 2 = 1 →
          unifProb (fun w : RadVec p => τ ≤ ∑ j : Fin p, radSign (w j) * (s * a_of w' j)) ≤
            Real.exp (-(τ ^ 2 / (2 * C_bd))) := fun s hs2 => by
        have hsn : vecNormSq (fun j => s * a_of w' j) ≤ C_bd := by
          have heq : vecNormSq (fun j => s * a_of w' j) = vecNormSq (a_of w') := by
            unfold vecNormSq; simp_rw [mul_pow, hs2, one_mul]
          rw [heq]; exact ha_norm w'
        refine (unifProb_chernoff_exp_le _ hl_nn).trans ?_
        refine (mul_le_mul_of_nonneg_left
          ((radVec_mgf_le_exp_half_normSq _ l).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsn (by positivity))))
          (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]; congr 1; dsimp [l]; field_simp [hC_pos.ne']; ring
      have hcov : ∀ w : RadVec p, τ ≤ |∑ j : Fin p, radSign (w j) * a_of w' j| →
          (τ ≤ ∑ j : Fin p, radSign (w j) * ((1 : ℝ) * a_of w' j)) ∨
          (τ ≤ ∑ j : Fin p, radSign (w j) * ((-1 : ℝ) * a_of w' j)) := fun w hw => by
        rcases le_abs.mp hw with h1 | h2
        · exact Or.inl (by simpa using h1)
        · exact Or.inr (by simpa [mul_comm (-1 : ℝ), ← Finset.sum_neg_distrib] using h2)
      have hp : unifProb (fun w : RadVec p => τ ≤ |∑ j : Fin p, radSign (w j) * a_of w' j|) ≤
          2 * Real.exp (-(τ ^ 2 / (2 * C_bd))) := by
        refine (unifProb_mono hcov).trans ((unifProb_or_le _ _).trans ?_)
        linarith [hone 1 (by norm_num), hone (-1) (by norm_num)]
      have hN : (0 : ℝ) < (Fintype.card (RadVec p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [unifProb_eq_card_filter] at hp
      exact (div_le_iff₀ hN).mp hp |>.trans_eq (mul_comm _ _)
    have hval : ∀ ω : Fin m → RadVec p,
        oneHopSelfEcho (radMatrix m p σ ω) d i i' =
          ∑ j : Fin p, radSign ((eqv ω).1 j) * a_of ((eqv ω).2 i'_sub) j := fun ω => by
      rw [oneHopSelfEcho_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (eqv ω).1 = ω i := rfl
      have h2 : (eqv ω).2 i'_sub = ω i' := rfl
      rw [h1, h2]; simp only [radMatrix, Matrix.of_apply, radRow, a_of]
      have hsq : (σ / Real.sqrt (p : ℝ)) * (σ / Real.sqrt (p : ℝ)) = σ ^ 2 / (p : ℝ) := by
        rw [← sq, div_pow, Real.sq_sqrt hp_pos.le]
      calc (radSign (ω i j) * (σ / Real.sqrt (p : ℝ))) *
              (radSign (ω i' j) * (σ / Real.sqrt (p : ℝ))) * (d j) ^ 2
          = ((σ / Real.sqrt (p : ℝ)) * (σ / Real.sqrt (p : ℝ))) *
              (radSign (ω i j) * (radSign (ω i' j) * (d j) ^ 2)) := by ring
        _ = radSign (ω i j) * ((σ ^ 2 / (p : ℝ)) * (radSign (ω i' j) * (d j) ^ 2)) := by
            rw [hsq]; ring
    rw [unifProb_eq_card_filter]
    have hcard_Omega : (Fintype.card (Fin m → RadVec p) : ℝ) =
        (Fintype.card ({ r : Fin m // r ≠ i } → RadVec p) : ℝ) *
          (Fintype.card (RadVec p) : ℝ) := by
      have hc := (Fintype.card_congr eqv).trans (Fintype.card_prod _ _)
      rw [Nat.mul_comm] at hc; exact_mod_cast hc
    have hcard_filter : ((Finset.univ.filter (fun ω : Fin m → RadVec p =>
        τ ≤ |oneHopSelfEcho (radMatrix m p σ ω) d i i'|)).card : ℝ) =
        ∑ rest : ({ r : Fin m // r ≠ i } → RadVec p),
          ((Finset.univ.filter (fun w : RadVec p =>
            τ ≤ |∑ j : Fin p, radSign (w j) * a_of (rest i'_sub) j|)).card : ℝ) := by
      have hbij : (Finset.univ.filter (fun ω : Fin m → RadVec p =>
          τ ≤ |oneHopSelfEcho (radMatrix m p σ ω) d i i'|)).card =
          (Finset.univ.filter (fun q : RadVec p × ({ r : Fin m // r ≠ i } → RadVec p) =>
            τ ≤ |∑ j : Fin p, radSign (q.1 j) * a_of (q.2 i'_sub) j|)).card := by
        refine Finset.card_bij (fun ω _ => eqv ω)
          (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hm := (Finset.mem_filter.mp hω).2; rwa [hval ω] at hm⟩)
          (fun _ _ _ _ h => eqv.injective h)
          (fun q hq => ⟨eqv.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hval (eqv.symm q), Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2⟩,
            Equiv.apply_symm_apply eqv q⟩)
      rw [hbij]
      have hfib : (Finset.univ.filter (fun q : RadVec p × ({ r : Fin m // r ≠ i } → RadVec p) =>
          τ ≤ |∑ j : Fin p, radSign (q.1 j) * a_of (q.2 i'_sub) j|)).card =
          ∑ rest : ({ r : Fin m // r ≠ i } → RadVec p),
            (Finset.univ.filter (fun w : RadVec p =>
              τ ≤ |∑ j : Fin p, radSign (w j) * a_of (rest i'_sub) j|)).card := by
        simp only [Finset.card_filter]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact_mod_cast hfib
    have hden_pos : (0 : ℝ) < (Fintype.card (Fin m → RadVec p) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [hcard_filter, div_le_iff₀ hden_pos, hcard_Omega]
    refine (Finset.sum_le_sum fun rest _ => hrow_tail (rest i'_sub)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hexp_eq : τ ^ 2 / (2 * C_bd) = (p : ℝ) ^ 2 * τ ^ 2 / (2 * σ ^ 4 * B_4) := by
      dsimp [C_bd]; field_simp [hp_pos.ne', hσ.ne', hB_4.ne']
    rw [hexp_eq]; ring

/-! ## Section 2 — Depth-Invariant 1-Jet Primal–Dual Pairing Across Bare `m × m` Stacks -/

/-- Backward 1-jet dual sensitivity recursion `V_k = D_k W_{k+1}ᵀ V_{k+1}` from `V_top` at `k = L`
down to Layer 1 (`k = 0`) across `L` bare `m × m` square hidden matrices. -/
def dualBackChain {m r_task : ℕ} :
    {L : ℕ} → (Fin L → Matrix (Fin m) (Fin m) ℝ) → (Fin L → Fin m → ℝ) →
      Matrix (Fin m) (Fin r_task) ℝ → Fin (L + 1) → Matrix (Fin m) (Fin r_task) ℝ
  | 0, _, _, V_top => fun _ => V_top
  | _ + 1, W_sq, d_sec, V_top =>
      let V_rest := dualBackChain (fun l => W_sq l.succ) (fun l => d_sec l.succ) V_top
      Fin.cases (Matrix.diagonal (d_sec 0) * (W_sq 0)ᵀ * V_rest 0) V_rest

/-- Forward 1-jet primal pushforward `ΔZ_{k+1} = W_{k+1} D_k ΔZ_k` from `ΔZ_0` at Layer 1 (`k = 0`)
up to `k = L` across `L` bare `m × m` square hidden matrices. -/
def primalFwdChain {m r_task : ℕ} :
    {L : ℕ} → (Fin L → Matrix (Fin m) (Fin m) ℝ) → (Fin L → Fin m → ℝ) →
      Matrix (Fin m) (Fin r_task) ℝ → Fin (L + 1) → Matrix (Fin m) (Fin r_task) ℝ
  | 0, _, _, ΔZ_0 => fun _ => ΔZ_0
  | _ + 1, W_sq, d_sec, ΔZ_0 =>
      Fin.cases ΔZ_0 (primalFwdChain (fun l => W_sq l.succ) (fun l => d_sec l.succ)
        (W_sq 0 * Matrix.diagonal (d_sec 0) * ΔZ_0))

private lemma pairing_dualBack_primalFwd_const {m r_task : ℕ} :
    ∀ {L : ℕ} (W_sq : Fin L → Matrix (Fin m) (Fin m) ℝ) (d_sec : Fin L → Fin m → ℝ)
      (V_top ΔZ_0 : Matrix (Fin m) (Fin r_task) ℝ) (k : Fin (L + 1)),
      pairing (dualBackChain W_sq d_sec V_top k) (primalFwdChain W_sq d_sec ΔZ_0 k) =
        pairing (dualBackChain W_sq d_sec V_top 0) ΔZ_0
  | 0, _, _, _, _, _ => rfl
  | _ + 1, W_sq, d_sec, V_top, ΔZ_0, k => by
      refine Fin.cases rfl (fun l => ?_) k
      simp only [dualBackChain, primalFwdChain, Fin.cases_zero, Fin.cases_succ]
      rw [pairing_dualBack_primalFwd_const (fun j => W_sq j.succ) (fun j => d_sec j.succ)
        V_top (W_sq 0 * Matrix.diagonal (d_sec 0) * ΔZ_0) l]
      unfold pairing
      simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- **Depth-Invariant 1-Jet Primal–Dual Pairing & Non-Degenerate Grassmannian Cone Opening**:
Across any bare stack of `L` square `m × m` matrices `W_sq` and diagonal secant layers `d_sec`:
1. When Layer 1 takes an aligned 1-jet valley step `ΔZ_0 = (V_0) * M_0`, the primal–dual pairing
   matrix `F_k := (V_k)ᵀ (ΔZ_k)` is **identically equal to `gram (V_0) * M_0` at every hidden layer
   `k = 0, ..., L`** (zero depth decay of the exact pairing identity).
2. Whenever `(gram (V_0)).det ≠ 0` and `M_0.det ≠ 0`, every hidden layer `k = 0, ..., L` simultaneously
   opens non-zero exterior pairing `areaDet (V_k) (ΔZ_k) ≠ 0` and strictly positive Grassmannian
   valley-cone alignment `0 < grassmannAlign (V_k) (ΔZ_k) ≤ 1`. -/
theorem depth_invariant_one_jet_primal_dual_pairing {m r_task L : ℕ}
    (W_sq : Fin L → Matrix (Fin m) (Fin m) ℝ) (d_sec : Fin L → Fin m → ℝ)
    (V_top : Matrix (Fin m) (Fin r_task) ℝ) (M_0 : Matrix (Fin r_task) (Fin r_task) ℝ) :
    let V := dualBackChain W_sq d_sec V_top
    let ΔZ := primalFwdChain W_sq d_sec (V 0 * M_0)
    (∀ k : Fin (L + 1), pairing (V k) (ΔZ k) = gram (V 0) * M_0) ∧
    (∀ k : Fin (L + 1), areaDet (V k) (ΔZ k) = (gram (V 0)).det * M_0.det) ∧
    ((gram (V 0)).det ≠ 0 → M_0.det ≠ 0 →
      ∀ k : Fin (L + 1),
        areaDet (V k) (ΔZ k) ≠ 0 ∧
        0 < grassmannAlign (V k) (ΔZ k) ∧ grassmannAlign (V k) (ΔZ k) ≤ 1) := by
  intro V ΔZ
  have hpair : ∀ k : Fin (L + 1), pairing (V k) (ΔZ k) = gram (V 0) * M_0 := fun k => by
    dsimp [V, ΔZ]
    rw [pairing_dualBack_primalFwd_const W_sq d_sec V_top (dualBackChain W_sq d_sec V_top 0 * M_0) k]
    unfold pairing gram; simp [Matrix.mul_assoc]
  have hdet : ∀ k : Fin (L + 1), areaDet (V k) (ΔZ k) = (gram (V 0)).det * M_0.det := fun k => by
    unfold areaDet; rw [hpair k, Matrix.det_mul]
  refine ⟨hpair, hdet, fun hG0 hM0 k => ?_⟩
  have harea_ne : areaDet (V k) (ΔZ k) ≠ 0 := by rw [hdet k]; exact mul_ne_zero hG0 hM0
  have harea_sq_pos : 0 < areaDet (V k) (ΔZ k) ^ 2 := sq_pos_of_ne_zero harea_ne
  have hcs := areaDet_sq_le_det_gram_mul (V k) (ΔZ k)
  have hden_pos : 0 < (gram (V k)).det * (gram (ΔZ k)).det := lt_of_lt_of_le harea_sq_pos hcs
  refine ⟨harea_ne, ?_, (div_le_one hden_pos).mpr hcs⟩
  unfold grassmannAlign; exact div_pos harea_sq_pos hden_pos

/-! ## Section 3 — High-Probability FA Peeling Discharge & Random-Init `{±1}²` Parity 2-Jet -/

