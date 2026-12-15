module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch0JetDynamics — Depth Transport vs. Residual Channels & Finite-Time Part B → Part A Transition

Formalizes the dynamical theorems of Section 2 (`Theorems 2.5–2.6`) of
*Nonlinear Harmonic Analysis of Feature Learning*:
1. `theorem_2_5_residual_channel_preservation_vs_plain_decay`:
   - **(a) Plain-MLP exponential decay**: For contractive Jacobians `‖J m‖ ≤ ρ` (`0 ≤ ρ`),
     the linear transport segment `cLinSeg J a len` satisfies `‖cLinSeg J a len‖ ≤ ρ ^ len`,
     so layer `l`'s second-order channel decays as `ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖`.
   - **(b) Residual connection uniform preservation**: For `J m = id + A m`,
     `‖cLinSeg J a len - id‖ ≤ exp (∑ m ∈ Ico a (a + len), ‖A m‖) - 1 ≤ exp ε - 1`,
     yielding two-sided norm preservation `(1 - δ) * ‖w‖ ≤ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖`
     and depth-independent channel stability
     `‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤ ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖`
     whenever `exp ε - 1 ≤ δ` (in particular `δ = 1 / 2`).
2. `theorem_2_6_finite_time_partB_to_partA_transition`:
   - **(a) Part B finite-time escape & symmetric-fiber converse**: Geometric growth
     `r (t + 1) ≥ (1 + η * μ_B) * r t` from `0 < r 0 < r_esc` escapes `r_esc` within
     `T_esc = Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1` steps,
     whereas exact symmetric initialization `r 0 = 0` remains pinned at `0` forever.
   - **(b) Mid-transition finite-time traversal**: Uniform drift `r (t + 1) ≥ r t + η * g_min`
     on `[r_esc, r_in]` traverses from `r t0 ≥ r_esc` above `r_in` within
     `T_mid = Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1` steps.
   - **(c) Part A geometric lock**: Contraction `|r (t + 1) - r_star| ≤ q * |r t - r_star|`
     with `0 ≤ q < 1` (e.g. `q = max |1 - η * μ_A| |1 - η * M_A|` for `0 < η < 2 / M_A`)
     gives `|r t - r_star| ≤ q ^ t * |r 0 - r_star|`, keeping `r t > 0` forever once
     `|r 0 - r_star| < r_star`.
-/

namespace Paper.Ch0JetDynamics

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Plain-MLP Exponential Decay vs. Residual Channel Preservation (Theorem 2.5) -/

/-- Continuous linear transport segment `cLinSeg J a len = J (a + len - 1) ∘ ⋯ ∘ J a`
(`id` when `len = 0`). -/
def cLinSeg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → V →L[ℝ] V) (a : ℕ) : ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | len + 1 => (J (a + len)).comp (cLinSeg J a len)

private lemma opNorm_id_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound (ContinuousLinearMap.id ℝ V) zero_le_one fun x => by simp

private lemma opNorm_bilin_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  calc
    ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (B u) v
    _ ≤ (‖B‖ * ‖u‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm B u) (norm_nonneg v)
    _ = ‖B‖ * ‖u‖ * ‖v‖ := rfl

lemma cLinSeg_opNorm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → V →L[ℝ] V) {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ m, ‖J m‖ ≤ ρ) (a len : ℕ) :
    ‖cLinSeg J a len‖ ≤ ρ ^ len := by
  induction len with
  | zero =>
    simpa [cLinSeg] using opNorm_id_le V
  | succ len ih =>
    calc
      ‖cLinSeg J a (len + 1)‖ = ‖(J (a + len)).comp (cLinSeg J a len)‖ := rfl
      _ ≤ ‖J (a + len)‖ * ‖cLinSeg J a len‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ρ * ρ ^ len := mul_le_mul (hJ (a + len)) ih (norm_nonneg _) hρ
      _ = ρ ^ (len + 1) := by ring

lemma plain_channel_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → V →L[ℝ] V) (Q : ℕ → V →L[ℝ] V →L[ℝ] V)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ m, ‖J m‖ ≤ ρ)
    {L l : ℕ} (hl : l < L) (u v : V) :
    ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v))‖ ≤
      ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
  have hpost : ‖cLinSeg J (l + 1) (L - 1 - l)‖ ≤ ρ ^ (L - 1 - l) :=
    cLinSeg_opNorm_le J hρ hJ (l + 1) (L - 1 - l)
  have hpre : ‖cLinSeg J 0 l‖ ≤ ρ ^ l := cLinSeg_opNorm_le J hρ hJ 0 l
  have hu : ‖cLinSeg J 0 l u‖ ≤ ρ ^ l * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hpre (norm_nonneg u))
  have hv : ‖cLinSeg J 0 l v‖ ≤ ρ ^ l * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hpre (norm_nonneg v))
  have hQ : ‖Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)‖ ≤
      ‖Q l‖ * (ρ ^ l * ‖u‖) * (ρ ^ l * ‖v‖) := by
    refine (opNorm_bilin_le (Q l) _ _).trans ?_
    refine mul_le_mul ?_ hv (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hu (ContinuousLinearMap.opNorm_nonneg (Q l))
  have hexp : L - 1 - l + l + l = L - 1 + l := by omega
  calc
    ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v))‖
        ≤ ‖cLinSeg J (l + 1) (L - 1 - l)‖ * ‖Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ρ ^ (L - 1 - l) * (‖Q l‖ * (ρ ^ l * ‖u‖) * (ρ ^ l * ‖v‖)) :=
      mul_le_mul hpost hQ (norm_nonneg _) (pow_nonneg hρ _)
    _ = (ρ ^ (L - 1 - l) * ρ ^ l * ρ ^ l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
    _ = ρ ^ (L - 1 - l + l + l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
      rw [← pow_add, ← pow_add]
    _ = ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by rw [hexp]

lemma cLinSeg_residual_sub_id_norm_le_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J A : ℕ → V →L[ℝ] V) (hJ : ∀ m, J m = ContinuousLinearMap.id ℝ V + A m) (a len : ℕ) :
    ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤
      Real.exp (∑ m ∈ Finset.Ico a (a + len), ‖A m‖) - 1 := by
  induction len with
  | zero =>
    simp [cLinSeg]
  | succ len ih =>
    set P := cLinSeg J a len
    set S := ∑ m ∈ Finset.Ico a (a + len), ‖A m‖
    have hP_norm : ‖P‖ ≤ Real.exp S := by
      have hsplit : P = (P - ContinuousLinearMap.id ℝ V) + ContinuousLinearMap.id ℝ V := by
        ext x
        simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.id_apply]
        abel
      calc
        ‖P‖ = ‖(P - ContinuousLinearMap.id ℝ V) + ContinuousLinearMap.id ℝ V‖ := by
          rw [← hsplit]
        _ ≤ ‖P - ContinuousLinearMap.id ℝ V‖ + ‖ContinuousLinearMap.id ℝ V‖ := norm_add_le _ _
        _ ≤ (Real.exp S - 1) + 1 := add_le_add ih (opNorm_id_le V)
        _ = Real.exp S := by ring
    have hstep_eq : cLinSeg J a (len + 1) - ContinuousLinearMap.id ℝ V =
        (P - ContinuousLinearMap.id ℝ V) + (A (a + len)).comp P := by
      ext x
      simp only [cLinSeg, hJ (a + len)]
      simp only [_root_.sub_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      abel
    have hsum_succ : ∑ m ∈ Finset.Ico a (a + (len + 1)), ‖A m‖ = S + ‖A (a + len)‖ := by
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a len)]
    have hexp_step : ‖A (a + len)‖ + 1 ≤ Real.exp ‖A (a + len)‖ :=
      Real.add_one_le_exp ‖A (a + len)‖
    calc
      ‖cLinSeg J a (len + 1) - ContinuousLinearMap.id ℝ V‖
          = ‖(P - ContinuousLinearMap.id ℝ V) + (A (a + len)).comp P‖ := by rw [hstep_eq]
      _ ≤ ‖P - ContinuousLinearMap.id ℝ V‖ + ‖(A (a + len)).comp P‖ := norm_add_le _ _
      _ ≤ ‖P - ContinuousLinearMap.id ℝ V‖ + ‖A (a + len)‖ * ‖P‖ := by
        linarith [ContinuousLinearMap.opNorm_comp_le (A (a + len)) P]
      _ ≤ (Real.exp S - 1) + ‖A (a + len)‖ * Real.exp S :=
        add_le_add ih (mul_le_mul_of_nonneg_left hP_norm (norm_nonneg _))
      _ = (‖A (a + len)‖ + 1) * Real.exp S - 1 := by ring
      _ ≤ Real.exp ‖A (a + len)‖ * Real.exp S - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hexp_step (Real.exp_pos S).le) 1
      _ = Real.exp (S + ‖A (a + len)‖) - 1 := by rw [← Real.exp_add, add_comm ‖A (a + len)‖ S]
      _ = Real.exp (∑ m ∈ Finset.Ico a (a + (len + 1)), ‖A m‖) - 1 := by rw [hsum_succ]

lemma cLinSeg_residual_sub_id_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J A : ℕ → V →L[ℝ] V) (hJ : ∀ m, J m = ContinuousLinearMap.id ℝ V + A m)
    {a len : ℕ} {ε : ℝ} (hsum : ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε) :
    ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤ Real.exp ε - 1 :=
  (cLinSeg_residual_sub_id_norm_le_sum J A hJ a len).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1)

lemma residual_two_sided_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] V) {δ : ℝ} (hδ : ‖P - ContinuousLinearMap.id ℝ V‖ ≤ δ) (w : V) :
    (1 - δ) * ‖w‖ ≤ ‖P w‖ ∧ ‖P w‖ ≤ (1 + δ) * ‖w‖ := by
  have hdiff : ‖P w - w‖ ≤ δ * ‖w‖ := by
    have h1 : P w - w = (P - ContinuousLinearMap.id ℝ V) w := by simp
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg w))
  have hup : ‖P w‖ ≤ (1 + δ) * ‖w‖ := by
    have h1 : P w = (P w - w) + w := by abel
    calc
      ‖P w‖ = ‖(P w - w) + w‖ := by rw [← h1]
      _ ≤ ‖P w - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ δ * ‖w‖ + ‖w‖ := by linarith [hdiff]
      _ = (1 + δ) * ‖w‖ := by ring
  have hlo : (1 - δ) * ‖w‖ ≤ ‖P w‖ := by
    have h1 : w = P w - (P w - w) := by abel
    have htri : ‖w‖ ≤ ‖P w‖ + ‖P w - w‖ := by
      calc
        ‖w‖ = ‖P w + (-(P w - w))‖ := by rw [← sub_eq_add_neg, ← h1]
        _ ≤ ‖P w‖ + ‖-(P w - w)‖ := norm_add_le _ _
        _ = ‖P w‖ + ‖P w - w‖ := by rw [norm_neg]
    linarith
  exact ⟨hlo, hup⟩

lemma residual_channel_sub_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J A : ℕ → V →L[ℝ] V) (Q : ℕ → V →L[ℝ] V →L[ℝ] V)
    (hJ : ∀ m, J m = ContinuousLinearMap.id ℝ V + A m)
    {L l : ℕ} (hl : l < L) {ε δ : ℝ}
    (hsum : ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε) (hδ : Real.exp ε - 1 ≤ δ) (u v : V) :
    ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤
      ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
  set P_post := cLinSeg J (l + 1) (L - 1 - l)
  set P_pre := cLinSeg J 0 l
  have hpost_sub : Finset.Ico (l + 1) (l + 1 + (L - 1 - l)) ⊆ Finset.range L := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    omega
  have hpre_sub : Finset.Ico 0 (0 + l) ⊆ Finset.range L := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    omega
  have hpost_ε : ∑ m ∈ Finset.Ico (l + 1) (l + 1 + (L - 1 - l)), ‖A m‖ ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg hpost_sub fun _ _ _ => norm_nonneg _).trans hsum
  have hpre_ε : ∑ m ∈ Finset.Ico 0 (0 + l), ‖A m‖ ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg hpre_sub fun _ _ _ => norm_nonneg _).trans hsum
  have hpost_δ : ‖P_post - ContinuousLinearMap.id ℝ V‖ ≤ δ :=
    (cLinSeg_residual_sub_id_norm_le J A hJ hpost_ε).trans hδ
  have hpre_δ : ‖P_pre - ContinuousLinearMap.id ℝ V‖ ≤ δ :=
    (cLinSeg_residual_sub_id_norm_le J A hJ hpre_ε).trans hδ
  have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans hpost_δ
  have hu' : ‖P_pre u‖ ≤ (1 + δ) * ‖u‖ :=
    (residual_two_sided_bounds P_pre hpre_δ u).2
  have hv' : ‖P_pre v‖ ≤ (1 + δ) * ‖v‖ :=
    (residual_two_sided_bounds P_pre hpre_δ v).2
  have hdu : ‖P_pre u - u‖ ≤ δ * ‖u‖ := by
    have h1 : P_pre u - u = (P_pre - ContinuousLinearMap.id ℝ V) u := by simp
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hpre_δ (norm_nonneg u))
  have hdv : ‖P_pre v - v‖ ≤ δ * ‖v‖ := by
    have h1 : P_pre v - v = (P_pre - ContinuousLinearMap.id ℝ V) v := by simp
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hpre_δ (norm_nonneg v))
  have ht1 : ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v))‖ ≤
      δ * (1 + δ) ^ 2 * ‖Q l‖ * ‖u‖ * ‖v‖ := by
    have hq : ‖Q l (P_pre u) (P_pre v)‖ ≤ ‖Q l‖ * ((1 + δ) * ‖u‖) * ((1 + δ) * ‖v‖) := by
      refine (opNorm_bilin_le (Q l) _ _).trans ?_
      refine mul_le_mul ?_ hv' (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hu' (ContinuousLinearMap.opNorm_nonneg (Q l))
    calc
      ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v))‖
          ≤ ‖P_post - ContinuousLinearMap.id ℝ V‖ * ‖Q l (P_pre u) (P_pre v)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ δ * (‖Q l‖ * ((1 + δ) * ‖u‖) * ((1 + δ) * ‖v‖)) :=
        mul_le_mul hpost_δ hq (norm_nonneg _) hδ_nn
      _ = δ * (1 + δ) ^ 2 * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
  have ht2 : ‖Q l (P_pre u - u) (P_pre v)‖ ≤ δ * (1 + δ) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
    calc
      ‖Q l (P_pre u - u) (P_pre v)‖ ≤ ‖Q l‖ * ‖P_pre u - u‖ * ‖P_pre v‖ :=
        opNorm_bilin_le (Q l) _ _
      _ ≤ ‖Q l‖ * (δ * ‖u‖) * ((1 + δ) * ‖v‖) := by
        refine mul_le_mul ?_ hv' (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hdu (ContinuousLinearMap.opNorm_nonneg (Q l))
      _ = δ * (1 + δ) * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
  have ht3 : ‖Q l u (P_pre v - v)‖ ≤ δ * ‖Q l‖ * ‖u‖ * ‖v‖ := by
    calc
      ‖Q l u (P_pre v - v)‖ ≤ ‖Q l‖ * ‖u‖ * ‖P_pre v - v‖ := opNorm_bilin_le (Q l) _ _
      _ ≤ ‖Q l‖ * ‖u‖ * (δ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hdv (by positivity)
      _ = δ * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
  have hdecomp : P_post (Q l (P_pre u) (P_pre v)) - Q l u v =
      (P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)) +
        (Q l (P_pre u - u) (P_pre v) + Q l u (P_pre v - v)) := by
    have hp : (P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)) =
        P_post (Q l (P_pre u) (P_pre v)) - Q l (P_pre u) (P_pre v) := by simp
    have hq1 : Q l (P_pre u - u) (P_pre v) =
        Q l (P_pre u) (P_pre v) - Q l u (P_pre v) := by
      rw [map_sub]
      simp
    have hq2 : Q l u (P_pre v - v) = Q l u (P_pre v) - Q l u v := by
      rw [map_sub]
    rw [hp, hq1, hq2]
    abel
  calc
    ‖P_post (Q l (P_pre u) (P_pre v)) - Q l u v‖
        = ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)) +
            (Q l (P_pre u - u) (P_pre v) + Q l u (P_pre v - v))‖ := by rw [hdecomp]
    _ ≤ ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v))‖ +
          (‖Q l (P_pre u - u) (P_pre v)‖ + ‖Q l u (P_pre v - v)‖) := by
      linarith [norm_add_le ((P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)))
        (Q l (P_pre u - u) (P_pre v) + Q l u (P_pre v - v)),
        norm_add_le (Q l (P_pre u - u) (P_pre v)) (Q l u (P_pre v - v))]
    _ ≤ δ * (1 + δ) ^ 2 * ‖Q l‖ * ‖u‖ * ‖v‖ +
          (δ * (1 + δ) * ‖Q l‖ * ‖u‖ * ‖v‖ + δ * ‖Q l‖ * ‖u‖ * ‖v‖) :=
      add_le_add ht1 (add_le_add ht2 ht3)
    _ = ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring

/-- **Theorem 2.5 (Plain-MLP Exponential Decay vs. Residual Channel Preservation)**:
1. **(a) Plain-MLP exponential decay**: If `‖J m‖ ≤ ρ` (`0 ≤ ρ`), then `‖cLinSeg J a len‖ ≤ ρ ^ len`,
   and every layer-`l` (`l < L`) channel decays with norm at most `ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖`.
2. **(b) Residual uniform preservation**: If `J m = id + A m` with `∑ m ∈ Ico a (a + len), ‖A m‖ ≤ ε`,
   then `‖cLinSeg J a len - id‖ ≤ exp (∑ m ∈ Ico a (a + len), ‖A m‖) - 1 ≤ exp ε - 1`;
   whenever `exp ε - 1 ≤ δ` (in particular `δ = 1 / 2`), every vector is preserved up to
   `(1 - δ) * ‖w‖ ≤ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖`, and under `∑ m ∈ range L, ‖A m‖ ≤ ε`
   every layer-`l` channel deviates from `Q l u v` by at most `((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖`,
   independently of depth `L`. -/
theorem theorem_2_5_residual_channel_preservation_vs_plain_decay
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : ℕ → V →L[ℝ] V →L[ℝ] V) :
    (∀ (J : ℕ → V →L[ℝ] V) (ρ : ℝ), 0 ≤ ρ → (∀ m, ‖J m‖ ≤ ρ) →
      (∀ a len, ‖cLinSeg J a len‖ ≤ ρ ^ len) ∧
      (∀ L l, l < L → ∀ u v : V,
        ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v))‖ ≤
          ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖)) ∧
    (∀ (J A : ℕ → V →L[ℝ] V), (∀ m, J m = ContinuousLinearMap.id ℝ V + A m) →
      (∀ a len ε, ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε →
        ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤
          Real.exp (∑ m ∈ Finset.Ico a (a + len), ‖A m‖) - 1 ∧
        ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤ Real.exp ε - 1) ∧
      (∀ a len ε δ, ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε → Real.exp ε - 1 ≤ δ →
        ∀ w : V, (1 - δ) * ‖w‖ ≤ ‖cLinSeg J a len w‖ ∧ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖) ∧
      (∀ L l ε δ, l < L → ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε → Real.exp ε - 1 ≤ δ →
        ∀ u v : V,
          ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤
            ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖) ∧
      (∀ L l ε, l < L → ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε → Real.exp ε - 1 ≤ (1 / 2 : ℝ) →
        ∀ u v : V,
          ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤
            ((3 / 2 : ℝ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖)) := by
  refine ⟨?_, ?_⟩
  · intro J ρ hρ hJ
    exact ⟨fun a len => cLinSeg_opNorm_le J hρ hJ a len,
      fun L l hl u v => plain_channel_norm_le J Q hρ hJ hl u v⟩
  · intro J A hJ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a len ε hsum
      exact ⟨cLinSeg_residual_sub_id_norm_le_sum J A hJ a len,
        cLinSeg_residual_sub_id_norm_le J A hJ hsum⟩
    · intro a len ε δ hsum hδ w
      exact residual_two_sided_bounds (cLinSeg J a len)
        ((cLinSeg_residual_sub_id_norm_le J A hJ hsum).trans hδ) w
    · intro L l ε δ hl hsum hδ u v
      exact residual_channel_sub_norm_le J A Q hJ hl hsum hδ u v
    · intro L l ε hl hsum hδ u v
      have h := residual_channel_sub_norm_le J A Q hJ hl hsum hδ u v
      norm_num at h ⊢
      exact h

/-! ## Section 2: Finite-Time Part B → Part A Transition & Geometric Lock (Theorem 2.6) -/

lemma partB_escape_of_pow_gt (r : ℕ → ℝ) {η μ_B r_esc : ℝ} {T : ℕ}
    (_hr0 : 0 < r 0) (hη : 0 < η) (hμ_B : 0 < μ_B)
    (hstep : ∀ t, r t ≤ r_esc → (1 + η * μ_B) * r t ≤ r (t + 1))
    (hpow : r_esc < (1 + η * μ_B) ^ T * r 0) :
    ∃ t ≤ T, r_esc < r t := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ t ≤ T, (1 + η * μ_B) ^ t * r 0 ≤ r t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have htT : t ≤ T := Nat.le_of_succ_le ht
      have hrt : (1 + η * μ_B) ^ t * r 0 ≤ r t := ih htT
      have hle : r t ≤ r_esc := hno t htT
      have hbase_pos : 0 ≤ 1 + η * μ_B := by nlinarith
      calc
        (1 + η * μ_B) ^ (t + 1) * r 0 = (1 + η * μ_B) * ((1 + η * μ_B) ^ t * r 0) := by ring
        _ ≤ (1 + η * μ_B) * r t := mul_le_mul_of_nonneg_left hrt hbase_pos
        _ ≤ r (t + 1) := hstep t hle
  have hT : (1 + η * μ_B) ^ T * r 0 ≤ r T := hgrow T le_rfl
  linarith [hno T le_rfl]

lemma partB_finite_time_escape (r : ℕ → ℝ) {η μ_B r_esc : ℝ}
    (hr0 : 0 < r 0) (hr0_lt : r 0 < r_esc) (hη : 0 < η) (hμ_B : 0 < μ_B)
    (hstep : ∀ t, r t ≤ r_esc → (1 + η * μ_B) * r t ≤ r (t + 1)) :
    ∃ t ≤ Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1, r_esc < r t := by
  set T := Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1
  have hbase_gt1 : 1 < 1 + η * μ_B := by nlinarith
  have hbase_pos : 0 < 1 + η * μ_B := by linarith
  have hlog_pos : 0 < Real.log (1 + η * μ_B) := Real.log_pos hbase_gt1
  have hceil : Real.log (r_esc / r 0) / Real.log (1 + η * μ_B) < (T : ℝ) := by
    have hle : Real.log (r_esc / r 0) / Real.log (1 + η * μ_B) ≤
        (Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) : ℝ) := Nat.le_ceil _
    have hTcast : (T : ℝ) =
        (Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) : ℝ) + 1 := by
      simp [T]
    linarith
  have hmul : Real.log (r_esc / r 0) < (T : ℝ) * Real.log (1 + η * μ_B) :=
    (div_lt_iff₀ hlog_pos).mp hceil
  have hexp_lt : r_esc / r 0 < (1 + η * μ_B) ^ T := by
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (div_pos (hr0.trans hr0_lt) hr0), Real.exp_nat_mul,
      Real.exp_log hbase_pos] at hexp
    exact hexp
  have hpow : r_esc < (1 + η * μ_B) ^ T * r 0 := (div_lt_iff₀ hr0).mp hexp_lt
  exact partB_escape_of_pow_gt r hr0 hη hμ_B hstep hpow

lemma symmetric_init_invariant (r : ℕ → ℝ) (hr0 : r 0 = 0)
    (hstep : ∀ t, r t = 0 → r (t + 1) = 0) : ∀ t, r t = 0 := by
  intro t
  induction t with
  | zero => exact hr0
  | succ t ih => exact hstep t ih

lemma mid_transition_finite_time_traversal (r : ℕ → ℝ) {η g_min r_esc r_in : ℝ} {t0 : ℕ}
    (hη : 0 < η) (hg : 0 < g_min) (_hlr : r_esc < r_in) (ht0 : r_esc ≤ r t0)
    (hstep : ∀ t, r t ∈ Set.Icc r_esc r_in → r t + η * g_min ≤ r (t + 1)) :
    ∃ k ≤ Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1, r_in < r (t0 + k) := by
  set T_mid := Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1
  by_contra hno
  push Not at hno
  have hηg : 0 < η * g_min := mul_pos hη hg
  have hlin : ∀ k ≤ T_mid, r_esc + (k : ℝ) * (η * g_min) ≤ r (t0 + k) := by
    intro k hk
    induction k with
    | zero => simpa using ht0
    | succ k ih =>
      have hkT : k ≤ T_mid := Nat.le_of_succ_le hk
      have hrk_lo : r_esc ≤ r (t0 + k) := by
        have hk_nn : 0 ≤ (k : ℝ) * (η * g_min) := mul_nonneg (Nat.cast_nonneg k) hηg.le
        linarith [ih hkT]
      have hmem : r (t0 + k) ∈ Set.Icc r_esc r_in := ⟨hrk_lo, hno k hkT⟩
      have hsucc : r (t0 + k) + η * g_min ≤ r (t0 + (k + 1)) := by
        simpa [add_assoc] using hstep (t0 + k) hmem
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [ih hkT]
  have hceil : (r_in - r_esc) / (η * g_min) < (T_mid : ℝ) := by
    have hle : (r_in - r_esc) / (η * g_min) ≤
        (Nat.ceil ((r_in - r_esc) / (η * g_min)) : ℝ) := Nat.le_ceil _
    have hTcast : (T_mid : ℝ) = (Nat.ceil ((r_in - r_esc) / (η * g_min)) : ℝ) + 1 := by
      simp [T_mid]
    linarith
  have hgap : r_in - r_esc < (T_mid : ℝ) * (η * g_min) := (div_lt_iff₀ hηg).mp hceil
  linarith [hlin T_mid le_rfl, hno T_mid le_rfl]

lemma partA_geometric_lock (r : ℕ → ℝ) {q r_star : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ t, |r (t + 1) - r_star| ≤ q * |r t - r_star|) :
    (∀ t, |r t - r_star| ≤ q ^ t * |r 0 - r_star|) ∧
    (|r 0 - r_star| < r_star → ∀ t, 0 < r t) := by
  have hpow : ∀ t, |r t - r_star| ≤ q ^ t * |r 0 - r_star| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        |r (t + 1) - r_star| ≤ q * |r t - r_star| := hstep t
        _ ≤ q * (q ^ t * |r 0 - r_star|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * |r 0 - r_star| := by ring
  refine ⟨hpow, fun hinit t => ?_⟩
  have hqpow_le : q ^ t ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hlt : |r t - r_star| < r_star := by
    calc
      |r t - r_star| ≤ q ^ t * |r 0 - r_star| := hpow t
      _ ≤ 1 * |r 0 - r_star| := mul_le_mul_of_nonneg_right hqpow_le (abs_nonneg _)
      _ = |r 0 - r_star| := one_mul _
      _ < r_star := hinit
  linarith [(abs_lt.mp hlt).1]

lemma partA_contraction_factor_lt_one {η μ_A M_A : ℝ}
    (hμ : 0 < μ_A) (hμM : μ_A ≤ M_A) (hη0 : 0 < η) (hη_nyq : η < 2 / M_A) :
    0 ≤ max |1 - η * μ_A| |1 - η * M_A| ∧
    max |1 - η * μ_A| |1 - η * M_A| < 1 ∧
    ∀ lam ∈ Set.Icc μ_A M_A, |1 - η * lam| ≤ max |1 - η * μ_A| |1 - η * M_A| := by
  set q := max |1 - η * μ_A| |1 - η * M_A|
  have hM : 0 < M_A := hμ.trans_le hμM
  have hηM : η * M_A < 2 := (lt_div_iff₀ hM).mp hη_nyq
  have hηM_pos : 0 < η * M_A := mul_pos hη0 hM
  have hημ : 0 < η * μ_A := mul_pos hη0 hμ
  have hημ_lt : η * μ_A < 2 := (mul_le_mul_of_nonneg_left hμM hη0.le).trans_lt hηM
  have h1 : |1 - η * μ_A| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |1 - η * M_A| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨(abs_nonneg _).trans (le_max_left _ _), max_lt_iff.mpr ⟨h1, h2⟩, ?_⟩
  intro lam hlam
  have hlo : 1 - η * M_A ≤ 1 - η * lam := by nlinarith [hlam.2]
  have hhi : 1 - η * lam ≤ 1 - η * μ_A := by nlinarith [hlam.1]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := (abs_le.mp (le_refl |1 - η * M_A|)).1
    have := le_max_right |1 - η * μ_A| |1 - η * M_A|
    linarith
  · have := le_abs_self (1 - η * μ_A)
    have := le_max_left |1 - η * μ_A| |1 - η * M_A|
    linarith

/-- **Theorem 2.6 (Finite-Time Part B → Part A Transition and Geometric Lock)**:
For a 1D discrete trajectory `r : ℕ → ℝ` with step size `η > 0`:
1. **(a) Part B escape vs. symmetric invariance**: Under `0 < r 0 < r_esc`, `μ_B > 0`, and
   `r (t + 1) ≥ (1 + η * μ_B) * r t` while `r t ≤ r_esc`, `r` exceeds `r_esc` within
   `Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1` steps (and within any `T`
   satisfying `(1 + η * μ_B) ^ T * r 0 > r_esc`); conversely, `r 0 = 0` with `r t = 0 → r (t + 1) = 0`
   keeps `r t = 0` for all `t`.
2. **(b) Mid-transition traversal**: Under `r (t + 1) ≥ r t + η * g_min` (`g_min > 0`) on
   `[r_esc, r_in]` (`r_esc < r_in`), starting from `r t0 ≥ r_esc`, `r` exceeds `r_in` within
   `Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1` steps.
3. **(c) Part A geometric lock**: Under `|r (t + 1) - r_star| ≤ q * |r t - r_star|` with
   `0 ≤ q < 1` (fulfilled by `q = max |1 - η * μ_A| |1 - η * M_A|` for `0 < μ_A ≤ M_A` and
   `0 < η < 2 / M_A`), `|r t - r_star| ≤ q ^ t * |r 0 - r_star|` for all `t`, and
   `|r 0 - r_star| < r_star` locks `r t > 0` for all `t`. -/
theorem theorem_2_6_finite_time_partB_to_partA_transition :
    (∀ (r : ℕ → ℝ) (η μ_B r_esc : ℝ), 0 < r 0 → 0 < η → 0 < μ_B →
      (∀ t, r t ≤ r_esc → (1 + η * μ_B) * r t ≤ r (t + 1)) →
      (∀ T : ℕ, r_esc < (1 + η * μ_B) ^ T * r 0 → ∃ t ≤ T, r_esc < r t) ∧
      (r 0 < r_esc →
        ∃ t ≤ Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1, r_esc < r t)) ∧
    (∀ r : ℕ → ℝ, r 0 = 0 → (∀ t, r t = 0 → r (t + 1) = 0) → ∀ t, r t = 0) ∧
    (∀ (r : ℕ → ℝ) (η g_min r_esc r_in : ℝ) (t0 : ℕ),
      0 < η → 0 < g_min → r_esc < r_in → r_esc ≤ r t0 →
      (∀ t, r t ∈ Set.Icc r_esc r_in → r t + η * g_min ≤ r (t + 1)) →
      ∃ k ≤ Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1, r_in < r (t0 + k)) ∧
    (∀ (r : ℕ → ℝ) (q r_star : ℝ), 0 ≤ q → q < 1 →
      (∀ t, |r (t + 1) - r_star| ≤ q * |r t - r_star|) →
      (∀ t, |r t - r_star| ≤ q ^ t * |r 0 - r_star|) ∧
      (|r 0 - r_star| < r_star → ∀ t, 0 < r t)) ∧
    (∀ η μ_A M_A : ℝ, 0 < μ_A → μ_A ≤ M_A → 0 < η → η < 2 / M_A →
      0 ≤ max |1 - η * μ_A| |1 - η * M_A| ∧
      max |1 - η * μ_A| |1 - η * M_A| < 1 ∧
      ∀ lam ∈ Set.Icc μ_A M_A, |1 - η * lam| ≤ max |1 - η * μ_A| |1 - η * M_A|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r η μ_B r_esc hr0 hη hμ_B hstep
    exact ⟨fun T hpow => partB_escape_of_pow_gt r hr0 hη hμ_B hstep hpow,
      fun hr0_lt => partB_finite_time_escape r hr0 hr0_lt hη hμ_B hstep⟩
  · exact fun r hr0 hstep => symmetric_init_invariant r hr0 hstep
  · exact fun r η g_min r_esc r_in t0 hη hg hlr ht0 hstep =>
      mid_transition_finite_time_traversal r hη hg hlr ht0 hstep
  · exact fun r q r_star hq0 hq1 hstep => partA_geometric_lock r hq0 hq1 hstep
  · exact fun η μ_A M_A hμ hμM hη0 hη_nyq =>
      partA_contraction_factor_lt_one hμ hμM hη0 hη_nyq

end
end
end Paper.Ch0JetDynamics
