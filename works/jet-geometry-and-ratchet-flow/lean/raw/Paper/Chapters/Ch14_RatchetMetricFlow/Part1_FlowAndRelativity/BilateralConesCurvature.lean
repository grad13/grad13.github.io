module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.JetRelativity.Curvature.MemorizationEventHorizon
public import Paper.Library.JetRelativity.Curvature.DiscreteRicciWeyl
public import Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Chapter 14 Part 1 — Coherent Generalization Cone, Ricci–Weyl Pythagoras & 5-Way Metric Split

Assembles the Sec 14.5 generalization-cone and curvature-decomposition monograph theorems from
`Paper.Library.JetRelativity.Curvature`:
- `coherent_generalization_cone_vs_memorization_horizon`
- `ricci_weyl_orthogonal_pythagoras`
- `blockSymMat_five_way_orthogonal_pythagoras`
-/

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.BilateralConesCurvature

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

section Cone
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetRelativity.Curvature.MemorizationEventHorizon

/-- **Thm L4 (`S3-GR-1` fixed)**: Coherent Generalization Interior vs. Tight Denominator-`C`
Memorization Event Horizon. -/
theorem coherent_generalization_cone_vs_memorization_horizon
    (C : ℕ) (hC : 2 ≤ C)
    (C_clean P_priv M_cl r_cl r_priv θ_clean θ_priv θ_priv_low : ℕ → ℝ)
    {η w_cl ρ_noise K_cl_max K_priv_min r_priv_min γ_mem δ_gap θ_max τ_mem : ℝ}
    (hη : 0 < η) (hw : 0 < w_cl) (hρ : 0 < ρ_noise)
    (hKcl : 0 < K_cl_max) (hKpriv : 0 < K_priv_min) (hrN : 0 < r_priv_min)
    (hClean_decay : ∀ t, r_cl t ≤ Real.sqrt 2 * ((C - 1 : ℕ) : ℝ) * Real.exp (-M_cl t))
    (hPriv_floor : ∀ t, r_priv_min ≤ r_priv t)
    (hClean_cap : ∀ t, θ_clean t ≤ K_cl_max * η * (w_cl / (C : ℝ)) * r_cl t)
    (hPriv_low : ∀ t, K_priv_min * η * ρ_noise * r_priv t ≤ θ_priv_low t)
    (hθ_pos : ∀ t, 0 < 1 + θ_clean t) (hθ_le : ∀ t, θ_clean t ≤ θ_max)
    (hP_nn : ∀ t, 0 ≤ P_priv t) (hC_pos : ∀ t, 0 < C_clean t) :
    (∀ t₀ t₁ : ℕ, t₀ ≤ t₁ →
      (∀ t, t₀ ≤ t → t < t₁ → 0 ≤ 1 + θ_priv t ∧ θ_priv t ≤ θ_clean t - δ_gap ∧
        (1 + θ_clean t) * C_clean t ≤ C_clean (t + 1) ∧ P_priv (t + 1) ≤ (1 + θ_priv t) * P_priv t) →
      0 ≤ δ_gap →
      P_priv t₁ / C_clean t₁ ≤
        Real.exp (-((t₁ - t₀ : ℕ) : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀)) ∧
    (∀ t : ℕ,
      Real.log (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ) * K_cl_max * w_cl /
        ((C : ℝ) * K_priv_min * ρ_noise * r_priv_min)) < M_cl t →
      θ_clean t < θ_priv_low t) ∧
    (∀ T_sat K : ℕ, 0 < γ_mem → 0 < P_priv T_sat → 0 < τ_mem →
      (∀ t, T_sat ≤ t → t < T_sat + K →
        C_clean (t + 1) ≤ (1 + θ_clean t) * C_clean t ∧
        (1 + θ_priv_low t) * P_priv t ≤ P_priv (t + 1) ∧
        (1 + γ_mem) * (1 + θ_clean t) ≤ 1 + θ_priv_low t) →
      Real.log (τ_mem / (P_priv T_sat / C_clean T_sat)) / Real.log (1 + γ_mem) ≤ (K : ℝ) →
      τ_mem ≤ P_priv (T_sat + K) / C_clean (T_sat + K)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t₀ t₁ ht01 hstep hδ
    have hind : ∀ k : ℕ, t₀ + k ≤ t₁ → P_priv (t₀ + k) / C_clean (t₀ + k) ≤
        Real.exp (-(k : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀) := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk
        obtain ⟨hpriv_nn, hgap, hC_step, hP_step⟩ := hstep (t₀ + k) (Nat.le_add_right t₀ k) hlt
        have hα := hθ_pos (t₀ + k)
        have hratio : (1 + θ_priv (t₀ + k)) / (1 + θ_clean (t₀ + k)) ≤ Real.exp (-δ_gap / (1 + θ_max)) := by
          have h1 : (1 + θ_priv (t₀ + k)) / (1 + θ_clean (t₀ + k)) ≤ 1 - δ_gap / (1 + θ_clean (t₀ + k)) := by
            rw [div_le_iff₀ hα]; field_simp [hα.ne']; linarith
          have h2 : δ_gap / (1 + θ_max) ≤ δ_gap / (1 + θ_clean (t₀ + k)) :=
            div_le_div_of_nonneg_left hδ hα (by linarith [hθ_le (t₀ + k)])
          have h3 := Real.add_one_le_exp (-δ_gap / (1 + θ_max)); nth_rw 1 [neg_div] at h3; linarith
        have hdiv : P_priv (t₀ + k + 1) / C_clean (t₀ + k + 1) ≤
            ((1 + θ_priv (t₀ + k)) / (1 + θ_clean (t₀ + k))) * (P_priv (t₀ + k) / C_clean (t₀ + k)) := by
          have hle := div_le_div₀ (mul_nonneg hpriv_nn (hP_nn _)) hP_step (mul_pos hα (hC_pos _)) hC_step
          rwa [mul_div_mul_comm] at hle
        calc P_priv (t₀ + k + 1) / C_clean (t₀ + k + 1)
            ≤ Real.exp (-δ_gap / (1 + θ_max)) *
                (Real.exp (-(k : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀)) :=
              le_trans hdiv (mul_le_mul hratio (ih (Nat.le_of_lt hlt)) (div_nonneg (hP_nn _) (hC_pos _).le)
                (Real.exp_pos _).le)
          _ = Real.exp (-((k + 1 : ℕ) : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀) := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
    have hfin := hind (t₁ - t₀) (Nat.add_sub_of_le ht01).le; rwa [Nat.add_sub_of_le ht01] at hfin
  · intro t hM
    have hCm1 : (0 : ℝ) < ((C - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hC)
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    let X : ℝ := Real.sqrt 2 * ((C - 1 : ℕ) : ℝ) * K_cl_max * w_cl /
      ((C : ℝ) * K_priv_min * ρ_noise * r_priv_min)
    have hX : 0 < X := by positivity
    have hexp_lt : Real.exp (-M_cl t) < X⁻¹ := by
      calc Real.exp (-M_cl t) < Real.exp (-Real.log X) := Real.exp_lt_exp.mpr (by linarith)
        _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX]
    have hclean_lt : K_cl_max * η * (w_cl / (C : ℝ)) * r_cl t < K_priv_min * η * ρ_noise * r_priv_min := by
      have hpre : 0 < K_cl_max * η * (w_cl / (C : ℝ)) * (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ)) := by positivity
      calc K_cl_max * η * (w_cl / (C : ℝ)) * r_cl t
          ≤ (K_cl_max * η * (w_cl / (C : ℝ)) * (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ))) * Real.exp (-M_cl t) := by
            nlinarith [hClean_decay t, show 0 ≤ K_cl_max * η * (w_cl / (C : ℝ)) by positivity]
        _ < (K_cl_max * η * (w_cl / (C : ℝ)) * (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ))) * X⁻¹ :=
            mul_lt_mul_of_pos_left hexp_lt hpre
        _ = K_priv_min * η * ρ_noise * r_priv_min := by
            dsimp [X]; field_simp [hCpos.ne', hCm1.ne', hKcl.ne', hw.ne', hKpriv.ne', hρ.ne', hrN.ne']
    have hpriv := le_trans (mul_le_mul_of_nonneg_left (hPriv_floor t) (by positivity)) (hPriv_low t)
    linarith [hClean_cap t]
  · intro T_sat K hγ hP0 hτ hstep hK
    have hind : ∀ j : ℕ, j ≤ K → (1 + γ_mem) ^ j * (P_priv T_sat / C_clean T_sat) ≤
        P_priv (T_sat + j) / C_clean (T_sat + j) := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt := Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj) T_sat
        obtain ⟨hC_step, hP_step, hγ_step⟩ := hstep (T_sat + j) (Nat.le_add_right T_sat j) hlt
        have hα := hθ_pos (T_sat + j)
        have hP_mul : (1 + γ_mem) * ((1 + θ_clean (T_sat + j)) * P_priv (T_sat + j)) ≤
            P_priv (T_sat + j + 1) := by
          have := mul_le_mul_of_nonneg_right hγ_step (hP_nn (T_sat + j)); linarith
        have hdiv : (1 + γ_mem) * (P_priv (T_sat + j) / C_clean (T_sat + j)) ≤
            P_priv (T_sat + j + 1) / C_clean (T_sat + j + 1) := by
          have hle := div_le_div₀ (hP_nn (T_sat + j + 1)) hP_mul (hC_pos (T_sat + j + 1)) hC_step
          calc (1 + γ_mem) * (P_priv (T_sat + j) / C_clean (T_sat + j))
              = (1 + γ_mem) * ((1 + θ_clean (T_sat + j)) * P_priv (T_sat + j)) /
                  ((1 + θ_clean (T_sat + j)) * C_clean (T_sat + j)) := by
                field_simp [hα.ne', (hC_pos (T_sat + j)).ne']
            _ ≤ P_priv (T_sat + j + 1) / C_clean (T_sat + j + 1) := hle
        calc (1 + γ_mem) ^ (j + 1) * (P_priv T_sat / C_clean T_sat)
            = (1 + γ_mem) * ((1 + γ_mem) ^ j * (P_priv T_sat / C_clean T_sat)) := by rw [pow_succ']; ring
          _ ≤ P_priv (T_sat + j + 1) / C_clean (T_sat + j + 1) :=
              le_trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hj)) (by linarith)) hdiv
    have hr0 : 0 < P_priv T_sat / C_clean T_sat := div_pos hP0 (hC_pos T_sat)
    have hlog_le : Real.log (τ_mem / (P_priv T_sat / C_clean T_sat)) ≤ Real.log ((1 + γ_mem) ^ K) := by
      rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos (by linarith))).mp hK
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hτ hr0), Real.exp_log (pow_pos (by linarith) K)] at hexp_le
    exact le_trans ((div_le_iff₀ hr0).mp hexp_le) (hind K le_rfl)


end Cone

section RicciWeyl
open Paper.Library.JetRelativity.Curvature.DiscreteRicciWeyl

/-- **Thm 3**: Exact Orthogonal Ricci–Weyl Decomposition & Frobenius Pythagoras (`n ≥ 3`). -/
theorem ricci_weyl_orthogonal_pythagoras {n : ℕ} (hn : 3 ≤ n) (R : AlgCurvTensor n) :
    (R.val = fun i j k l =>
      (scalarPart R).val i j k l + (tracelessRicciPart R).val i j k l + (weylPart R).val i j k l) ∧
    (∀ j l, (ricci (weylPart R).toSym2Bivector).val j l = 0) ∧
    bivFrobInner (scalarPart R).toSym2Bivector (tracelessRicciPart R).toSym2Bivector = 0 ∧
    bivFrobInner (scalarPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 ∧
    bivFrobInner (tracelessRicciPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 ∧
    bivFrobNormSq R.toSym2Bivector =
      2 * (scalarCurv R.toSym2Bivector) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) +
      4 * matFrobNormSq (tracelessMat (ricci R.toSym2Bivector)) / ((n : ℝ) - 2) +
      bivFrobNormSq (weylPart R).toSym2Bivector := by
  have hn_pos : 0 < n := by omega
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  let s := scalarCurv R.toSym2Bivector; let Ric₀ := tracelessMat (ricci R.toSym2Bivector)
  have hdecomp : R.val = fun i j k l =>
      (scalarPart R).val i j k l + (tracelessRicciPart R).val i j k l + (weylPart R).val i j k l := by
    funext i j k l; dsimp [weylPart, subCurv]; ring
  have hRicW : ∀ j l, (ricci (weylPart R).toSym2Bivector).val j l = 0 := by
    intro j l; dsimp [weylPart, scalarPart, tracelessRicciPart]
    rw [ricci_sub, ricci_sub, ricci_smul, ricci_smul, ricci_kulkarni_id_right (SymMat.id n),
      ricci_kulkarni_id_right Ric₀, matTrace_id, matTrace_tracelessMat hn_pos]
    dsimp [Ric₀, tracelessMat, subSymMat, smulSymMat, scalarCurv]; field_simp; ring
  have hRicI : ∀ j l, (ricci (kulkarniNomizu (SymMat.id n) (SymMat.id n)).toSym2Bivector).val j l =
      2 * ((n : ℝ) - 1) * (SymMat.id n).val j l := fun j l => by
    rw [ricci_kulkarni_id_right, matTrace_id]; ring
  have hUZ : bivFrobInner (scalarPart R).toSym2Bivector (tracelessRicciPart R).toSym2Bivector = 0 := by
    rw [bivFrobInner_comm]; dsimp [tracelessRicciPart, scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have htr : matFrobInner (ricci (smulCurv (s / (2 * (n : ℝ) * ((n : ℝ) - 1)))
        (kulkarniNomizu (SymMat.id n) (SymMat.id n))).toSym2Bivector) Ric₀ = 0 := by
      dsimp [matFrobInner]; simp_rw [ricci_smul, hRicI, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ i, ∑ j, (SymMat.id n).val i j * Ric₀.val i j) = matFrobInner (SymMat.id n) Ric₀ from rfl,
        matFrobInner_id_left, matTrace_tracelessMat hn_pos]; ring
    rw [htr, mul_zero]
  have hUW : bivFrobInner (scalarPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 := by
    dsimp [scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]; simp [matFrobInner, hRicW]
  have hZW : bivFrobInner (tracelessRicciPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 := by
    dsimp [tracelessRicciPart]; rw [bivFrobInner_smul_kulkarni_id_left]; simp [matFrobInner, hRicW]
  have hnormU : bivFrobNormSq (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [bivFrobNormSq, scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have hric : matFrobInner (ricci (smulCurv (s / (2 * (n : ℝ) * ((n : ℝ) - 1)))
        (kulkarniNomizu (SymMat.id n) (SymMat.id n))).toSym2Bivector) (SymMat.id n) = s := by
      rw [matFrobInner_id_right]; dsimp [matTrace]; simp_rw [ricci_smul, hRicI, ← Finset.mul_sum]
      change _ * (2 * ((n : ℝ) - 1) * matTrace (SymMat.id n)) = _; rw [matTrace_id]; field_simp
    rw [hric]; field_simp; ring
  have hnormZ : bivFrobNormSq (tracelessRicciPart R).toSym2Bivector = 4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [bivFrobNormSq, tracelessRicciPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have hric : matFrobInner (ricci (smulCurv (1 / ((n : ℝ) - 2))
        (kulkarniNomizu Ric₀ (SymMat.id n))).toSym2Bivector) Ric₀ = matFrobNormSq Ric₀ := by
      dsimp [matFrobInner, matFrobNormSq]
      simp_rw [ricci_smul, ricci_kulkarni_id_right Ric₀]; rw [matTrace_tracelessMat hn_pos]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp; ring
    rw [hric]; field_simp
  have hsplit : R = addCurv (addCurv (scalarPart R) (tracelessRicciPart R)) (weylPart R) := by
    ext i j k l; dsimp [addCurv, weylPart, subCurv]; ring
  refine ⟨hdecomp, hRicW, hUZ, hUW, hZW, ?_⟩
  conv_lhs => rw [hsplit]
  rw [bivFrobNormSq_add, bivFrobInner_add_left, hUW, hZW, zero_add, bivFrobNormSq_add, hUZ, hnormU, hnormZ]; ring


end RicciWeyl

section FiveWaySplit
open Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit

/-- **Thm 8 (`S3-GR-4` upgraded)**: Genuine 5-Way Orthogonal Decomposition Inside `SymMat (r + p)` (`r, p ≥ 1`). -/
theorem blockSymMat_five_way_orthogonal_pythagoras {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (Mcc : SymMat r) (Mpp : SymMat p) (Mcp : Fin p → Fin r → ℝ) :
    let M := blockSymMat Mcc Mpp Mcp; let totTr := matTrace Mcc + matTrace Mpp
    (∀ i j, M.val i j = (blockScalar Mcc Mpp).val i j + (blockGap Mcc Mpp).val i j +
      (blockHier Mcc (p := p)).val i j + (blockMix Mcp).val i j + (blockPriv0 (r := r) Mpp).val i j) ∧
    matFrobNormSq M = totTr ^ 2 / ((r : ℝ) + p) +
      ((p : ℝ) * matTrace Mcc - (r : ℝ) * matTrace Mpp) ^ 2 / ((r : ℝ) * p * ((r : ℝ) + p)) +
      matFrobNormSq (tracelessMat Mcc) + 2 * (∑ a : Fin p, ∑ b : Fin r, Mcp a b ^ 2) +
      matFrobNormSq (tracelessMat Mpp) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hrp0 : (r : ℝ) + (p : ℝ) ≠ 0 := by positivity
  constructor
  · intro i j
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    all_goals
      dsimp [blockSymMat, blockScalar, blockGap, blockHier, blockMix, blockPriv0, blockMat,
        smulSymMat, tracelessMat, subSymMat, zeroSymMat]
      simp only [Fin.addCases_left, Fin.addCases_right]
    · field_simp; ring
    · simp
    · simp
    · field_simp; ring
  · rw [show matFrobNormSq (blockSymMat Mcc Mpp Mcp) =
        matFrobInner (blockSymMat Mcc Mpp Mcp) (blockSymMat Mcc Mpp Mcp) from rfl, matFrobInner_blockSymMat]
    have hMcp : (∑ a : Fin p, ∑ b : Fin r, Mcp a b * Mcp a b) = ∑ a : Fin p, ∑ b : Fin r, Mcp a b ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
    change matFrobNormSq Mcc + 2 * (∑ a : Fin p, ∑ b : Fin r, Mcp a b * Mcp a b) + matFrobNormSq Mpp = _
    rw [hMcp, matFrobNormSq_decomp hr Mcc, matFrobNormSq_decomp hp Mpp]; field_simp; ring


end FiveWaySplit

end
end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.BilateralConesCurvature
