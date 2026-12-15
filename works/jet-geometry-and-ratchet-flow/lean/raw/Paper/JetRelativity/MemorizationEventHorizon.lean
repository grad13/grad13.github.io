module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Paper.JetRelativity.MemorizationEventHorizon — Generalization Cones & Event Horizons

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization of GR-3 Theorems `L4`–`L6`
(`0 sorry`, `0 admit`, `0 native_decide`, `0` MVT/P10, `0 *Cert`, standard 3 axioms only):
- `L4`: `coherent_generalization_cone_vs_memorization_horizon` (`S3-GR-1` denominator-`C` horizon)
- `L5`: `softmax_residual_decay_and_tanh_bounded_plateau` (`S3-GR-4` unmemorized `1/2` floor & plateau)
- `L6`: `channel_wise_schur_vs_precision_masking_gap`
-/

namespace Paper.JetRelativity.MemorizationEventHorizon

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

def quadForm {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ u)
def gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Xᵀ * X

private lemma quadForm_bilin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.IsSymm)
    (a b : ℝ) (u v : Fin r → ℝ) : quadForm G (a • u + b • v) =
      a ^ 2 * quadForm G u + 2 * a * b * (u ⬝ᵥ (G *ᵥ v)) + b ^ 2 * quadForm G v := by
  have hsym : v ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq, dotProduct_comm]
  unfold quadForm
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hsym]
  ring

private lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun k => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h k (Finset.mem_univ k)),
   fun h => by subst h; simp⟩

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

/-- **Thm L5 (`S3-GR-4` completed)**: Softmax Residual Decay, Unmemorized `1/2` Floor,
& Universal `.tanh` Plateau. -/
theorem softmax_residual_decay_and_tanh_bounded_plateau
    {C m : ℕ} (hC : 2 ≤ C) (y : Fin C) (f : Fin C → ℝ) {M : ℝ}
    (hMargin : ∀ c : Fin C, c ≠ y → M ≤ f y - f c) (z : Fin C → Fin m → ℝ) :
    let Z : ℝ := ∑ c : Fin C, Real.exp (f c)
    let p : Fin C → ℝ := fun c => Real.exp (f c) / Z
    let H_proto : Matrix (Fin m) (Fin C) ℝ := Matrix.of fun i c => Real.tanh (z c i)
    (1 - p y ≤ ((C - 1 : ℕ) : ℝ) * Real.exp (-M)) ∧
    (∑ c : Fin C, ((if c = y then (1 : ℝ) else 0) - p c) ^ 2 ≤
      2 * (((C - 1 : ℕ) : ℝ) * Real.exp (-M)) ^ 2) ∧
    ((∃ c₀ : Fin C, c₀ ≠ y ∧ f y ≤ f c₀) → (1 / 2 : ℝ) ≤ 1 - p y) ∧
    (gram H_proto).trace ≤ (C : ℝ) * (m : ℝ) := by
  dsimp only; have _ := hC
  set Z : ℝ := ∑ c : Fin C, Real.exp (f c); set p : Fin C → ℝ := fun c => Real.exp (f c) / Z
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos (f y))
    (Finset.single_le_sum (fun c _ => (Real.exp_pos (f c)).le) (Finset.mem_univ y))
  have hp_nn : ∀ c : Fin C, 0 ≤ p c := fun c => div_nonneg (Real.exp_pos (f c)).le hZ_pos.le
  have hp_erase : ∑ c ∈ Finset.univ.erase y, p c = 1 - p y := by
    have hsp := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
    rw [show ∑ c : Fin C, p c = 1 by rw [← Finset.sum_div, div_self hZ_pos.ne']] at hsp; linarith
  have h1 : 1 - p y ≤ ((C - 1 : ℕ) : ℝ) * Real.exp (-M) := by
    rw [← hp_erase]
    calc ∑ c ∈ Finset.univ.erase y, p c
        ≤ ∑ _c ∈ Finset.univ.erase y, Real.exp (-M) := Finset.sum_le_sum fun c hc => by
          have hfy := Finset.single_le_sum (fun a _ => (Real.exp_pos (f a)).le) (Finset.mem_univ y)
          calc p c ≤ Real.exp (f c) / Real.exp (f y) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hfy
            _ = Real.exp (f c - f y) := (Real.exp_sub _ _).symm
            _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (by linarith [hMargin c (Finset.mem_erase.mp hc).1])
      _ = ((C - 1 : ℕ) : ℝ) * Real.exp (-M) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ c : Fin C, ((if c = y then (1 : ℝ) else 0) - p c) ^ 2 ≤
      2 * (((C - 1 : ℕ) : ℝ) * Real.exp (-M)) ^ 2 := by
    have hsp : ∑ c : Fin C, ((if c = y then (1 : ℝ) else 0) - p c) ^ 2 =
        (1 - p y) ^ 2 + ∑ c ∈ Finset.univ.erase y, p c ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]; simp only [ite_true]; congr 1
      exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Finset.mem_erase.mp hc).1]; ring
    have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase y) (f := p) (fun c _ => hp_nn c)
    rw [hp_erase] at hsq
    have hb := pow_le_pow_left₀ (by rw [← hp_erase]; exact Finset.sum_nonneg fun c _ => hp_nn c) h1 2
    linarith
  have h3 : (∃ c₀ : Fin C, c₀ ≠ y ∧ f y ≤ f c₀) → (1 / 2 : ℝ) ≤ 1 - p y := fun ⟨c₀, hc₀, hfc⟩ => by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, c₀} : Finset (Fin C)))
      (fun c _ _ => (Real.exp_pos (f c)).le)
    rw [Finset.sum_pair hc₀.symm] at hle
    have : p y ≤ 1 / 2 := by dsimp [p]; rw [div_le_iff₀ hZ_pos]; linarith [Real.exp_le_exp.mpr hfc]
    linarith
  have h4 : (gram (Matrix.of fun i c => Real.tanh (z c i))).trace ≤ (C : ℝ) * (m : ℝ) := by
    have htanh_sq : ∀ x : ℝ, Real.tanh x ^ 2 ≤ 1 := fun x => by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (sq_pos_of_pos (Real.cosh_pos x))]
      linarith [Real.cosh_sq_sub_sinh_sq x]
    calc (gram (Matrix.of fun i c => Real.tanh (z c i))).trace
        = ∑ c : Fin C, ∑ i : Fin m, Real.tanh (z c i) ^ 2 := by simp [gram, Matrix.trace, Matrix.mul_apply, sq]
      _ ≤ ∑ _c : Fin C, ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => htanh_sq (z c i)
      _ = (C : ℝ) * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨h1, h2, h3, h4⟩

/-- **Thm L6**: Arbitrary-Rank Channel-Wise Leave-`k`-Out Precision Masking Gap. -/
theorem channel_wise_schur_vs_precision_masking_gap {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (k : Fin n) :
    0 < (G⁻¹ k k)⁻¹ ∧
    (∀ r : Fin n → ℝ, r k ^ 2 * (G⁻¹ k k)⁻¹ ≤ quadForm G r) ∧
    (∃ r_min : Fin n → ℝ, r_min k = 1 ∧ quadForm G r_min = (G⁻¹ k k)⁻¹) := by
  have hG_sym : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  let ek : Fin n → ℝ := Pi.single k 1; let v : Fin n → ℝ := G⁻¹ *ᵥ ek
  have hGv : G *ᵥ v = ek := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun h0 => by
    have := congrFun (by rw [← hGv, h0, Matrix.mulVec_zero] : ek = 0) k; simp [ek] at this
  have hqv : quadForm G v = G⁻¹ k k := by unfold quadForm; rw [hGv, dotProduct_comm]; simp [ek, v]
  have hGinv_pos : 0 < G⁻¹ k k := by rw [← hqv]; simpa [quadForm] using hG.dotProduct_mulVec_pos hv_ne
  refine ⟨inv_pos.mpr hGinv_pos, fun r => ?_, (G⁻¹ k k)⁻¹ • v, ?_, ?_⟩
  · let c : ℝ := r k * (G⁻¹ k k)⁻¹
    have hnn : 0 ≤ quadForm G (r - c • v) := by
      simpa [quadForm, star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (r - c • v)
    have hbilin := quadForm_bilin hG_sym 1 (-c) r v
    rw [show (1 : ℝ) • r + (-c) • v = r - c • v by simp [sub_eq_add_neg],
      show r ⬝ᵥ (G *ᵥ v) = r k by simp [hGv, ek], hqv] at hbilin
    have hexp : quadForm G (r - c • v) = quadForm G r - r k ^ 2 * (G⁻¹ k k)⁻¹ := by
      rw [hbilin]; dsimp [c]
      field_simp [hGinv_pos.ne']; ring
    linarith
  · simp [show v k = G⁻¹ k k by simp [v, ek], inv_mul_cancel₀ hGinv_pos.ne']
  · have hq := quadForm_bilin hG_sym (G⁻¹ k k)⁻¹ 0 v 0
    simp only [zero_smul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_zero, zero_mul] at hq
    rw [hq, hqv, sq, mul_assoc, inv_mul_cancel₀ hGinv_pos.ne', mul_one]

end
end
end Paper.JetRelativity.MemorizationEventHorizon
