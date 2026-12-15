module

public import Paper.Shared
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Paper.Ch3Uncertainty — Pillar 3: Tension × Transverse-Split Uncertainty Principle

Formalizes Pillar 3 of *Nonlinear Harmonic Analysis of Feature Learning*:
1. **Theorem 3.1 (`theorem_3_1_universal_lipschitz_tension_split_uncertainty`)**:
   Universal Lipschitz (`relu` and `Real.tanh`, all regimes) pointwise, weighted `L²(p)`, and
   high-frequency target separation lower bound `τ_k(a) ∑_j ‖w_j - w_bar‖² ≥ η_high² / (4 L_σ² v_out² R_sq)`,
   together with explicit `1`-Lipschitz helpers `relu_one_lipschitz` and `tanh_one_lipschitz`.
2. **Theorem 3.2 (`theorem_3_2_smooth_excess_tension_heisenberg_bound`)**:
   Smooth `C^{1,1}` (`Real.tanh`) centroid first-order cancellation (`∑_j (w_j - w_bar) = 0`) and
   genuine Heisenberg excess-tension product bound
   `(τ_k(a) - 1/k) ∑_j ‖w_j - w_bar‖² ≥ η_high² / (16 L_σ² v_out² R²)` inside the small-split tube.
3. **Theorem 3.3 (`theorem_3_3_neural_bernstein_dirichlet_gate`)**:
   Neural Bernstein–Nikolskii Dirichlet frequency gate connecting data-space Laplacian band energy
   `dirichletEnergy1D p L_U Y` and `L²(p)` coarse-shell orthogonality to strict approximation
   obstruction `∑_i p_i (f_θ(x_i) - Y_i)² > E_Y / 4` under pinched tension and split.
4. **Theorem 3.4 (`theorem_3_4_dipole_uncertainty_saturation_witness`)**:
   Explicit 2-unit antisymmetric dipole witness saturating the `Θ(η_high² / v_out²)` Heisenberg
   product scaling (exact `η_high² / (4 v_out²)` at the tangent jet `tanhSlope 0 = 1`, plus
   explicit nonlinear `Real.tanh` and `relu` boundary-fit witnesses).
-/

namespace Paper.Ch3Uncertainty

open Paper.Shared
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Expansion-Block, Centroid, and Data-Space Dirichlet Primitives -/

/-- Centroid `w_bar = (1 / k) • ∑ j, w j` of a `k`-unit incoming weight tuple `w : Fin k → X`. -/
def blockCentroid {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} (w : Fin k → X) : X :=
  (1 / (k : ℝ)) • ∑ j : Fin k, w j

/-- `k`-unit CC-allocated expansion block predictor
`f_θ(x) = ∑ j : Fin k, (a j * v_out) * σ ⟨w j, x⟩`. -/
def expansionBlock {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_out : ℝ) (a : Fin k → ℝ) (w : Fin k → X) (x : X) : ℝ :=
  ∑ j : Fin k, (a j * v_out) * σ (inner ℝ (w j) x)

/-- Coarse symmetric centroid predictor `f_coarse(x) = v_out * σ ⟨w_bar, x⟩`. -/
def coarsePredictor {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_out : ℝ) (w : Fin k → X) (x : X) : ℝ :=
  v_out * σ (inner ℝ (blockCentroid w) x)

/-- Weighted 1D data-space Dirichlet energy
`dirichletEnergy1D p L_U f = ∑ i, p i * f i * (∑ j, L_U i j * f j)`. -/
def dirichletEnergy1D {N : ℕ} (p : Fin N → ℝ) (L_U : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * f i * (∑ j : Fin N, L_U i j * f j)

/-- Transverse weight deviations from the block centroid sum identically to zero (`1 ≤ k`). -/
lemma sum_sub_blockCentroid_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {k : ℕ} (hk : 1 ≤ k) (w : Fin k → X) :
    ∑ j : Fin k, (w j - blockCentroid w) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hnsmul : ∀ (m : ℕ) (v : X), m • v = (m : ℝ) • v := by
    intro m v
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]
  unfold blockCentroid
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hnsmul, smul_smul, mul_one_div_cancel hk_ne, one_smul, sub_self]

/-! ## 2. Explicit `relu` & `Real.tanh` Lipschitz and Smooth Remainder Helpers -/

/-- `relu` is globally `1`-Lipschitz: `|relu u - relu v| ≤ 1 * |u - v|`. -/
lemma relu_one_lipschitz : ∀ u v : ℝ, |relu u - relu v| ≤ 1 * |u - v| := by
  intro u v
  rw [one_mul]
  unfold relu
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv, abs_sub_comm u v]
    exact le_trans (by linarith) (le_abs_self (v - u))
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu]
    exact le_trans (by linarith) (le_abs_self (u - v))
  · rw [max_eq_left hu, max_eq_left hv]

/-- Exact derivative of `Real.tanh` equals `tanhSlope x = 1 - (Real.tanh x) ^ 2`. -/
lemma hasDerivAt_tanh_tanhSlope (x : ℝ) : HasDerivAt Real.tanh (tanhSlope x) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hid : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      tanhSlope x := by
    unfold tanhSlope
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [hid] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Real.tanh_eq_sinh_div_cosh y)

/-- Pointwise bounds `0 ≤ tanhSlope x ≤ 1` and `|Real.tanh x| ≤ 1`. -/
lemma tanhSlope_bounds_and_abs_tanh_le_one (x : ℝ) :
    0 ≤ tanhSlope x ∧ tanhSlope x ≤ 1 ∧ |Real.tanh x| ≤ 1 := by
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hslope_inv : tanhSlope x = ((Real.cosh x) ^ 2)⁻¹ := by
    unfold tanhSlope
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hne : Real.cosh x ^ 2 ≠ 0 := (sq_pos_of_pos hcosh_pos).ne'
    field_simp
    linarith
  have h0 : 0 ≤ tanhSlope x := by
    rw [hslope_inv]
    positivity
  have h1 : tanhSlope x ≤ 1 := by
    rw [hslope_inv]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hsq : (Real.tanh x) ^ 2 ≤ 1 := by
    unfold tanhSlope at h0
    linarith
  have habs : |Real.tanh x| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨h0, h1, habs⟩

/-- `Real.tanh` is globally `1`-Lipschitz: `|Real.tanh u - Real.tanh v| ≤ 1 * |u - v|`. -/
lemma tanh_one_lipschitz : ∀ u v : ℝ, |Real.tanh u - Real.tanh v| ≤ 1 * |u - v| := by
  intro u v
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖tanhSlope x‖ ≤ (1 : ℝ) := by
    intro x _
    rcases tanhSlope_bounds_and_abs_tanh_le_one x with ⟨h0, h1, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.tanh) (f' := tanhSlope)
    (fun x _ => (hasDerivAt_tanh_tanhSlope x).hasDerivWithinAt)
    hbound convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using hmv

/-- Exact derivative of `tanhSlope` equals `tanhD2 x = -2 * Real.tanh x * tanhSlope x`. -/
lemma hasDerivAt_tanhSlope_tanhD2 (x : ℝ) : HasDerivAt tanhSlope (tanhD2 x) x := by
  have hfn : tanhSlope = fun y : ℝ => 1 - Real.tanh y * Real.tanh y := by
    ext y
    unfold tanhSlope
    ring
  rw [hfn]
  have h := (hasDerivAt_const x (1 : ℝ)).sub
    ((hasDerivAt_tanh_tanhSlope x).mul (hasDerivAt_tanh_tanhSlope x))
  convert h using 1
  unfold tanhD2
  ring

/-- Global second-derivative bound `|tanhD2 x| ≤ 2`, so `tanhSlope` is `2`-Lipschitz. -/
lemma tanhSlope_two_lipschitz : ∀ u v : ℝ, |tanhSlope u - tanhSlope v| ≤ 2 * |u - v| := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖tanhD2 x‖ ≤ (2 : ℝ) := by
    intro x _
    rcases tanhSlope_bounds_and_abs_tanh_le_one x with ⟨h0, h1, habs⟩
    rw [Real.norm_eq_abs]
    unfold tanhD2
    calc |-2 * Real.tanh x * tanhSlope x|
        = 2 * |Real.tanh x| * |tanhSlope x| := by
          rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      _ ≤ 2 * 1 * 1 := by
          rw [abs_of_nonneg h0]
          gcongr
      _ = 2 := by norm_num
  intro u v
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := tanhSlope) (f' := tanhD2)
    (fun x _ => (hasDerivAt_tanhSlope_tanhD2 x).hasDerivWithinAt)
    hbound convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using hmv

/-- Universal `C^{1,1}` quadratic Taylor bound: if `σ` has derivative `σ'` everywhere and `σ'` is
`L_σ'`-Lipschitz (`0 ≤ L_σ'`), then `|σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2`. -/
lemma quadratic_taylor_of_lipschitz_deriv {σ σ' : ℝ → ℝ} {L_σ' : ℝ} (_hL' : 0 ≤ L_σ')
    (hderiv : ∀ x : ℝ, HasDerivAt σ (σ' x) x)
    (hLip' : ∀ u v : ℝ, |σ' u - σ' v| ≤ L_σ' * |u - v|) (z h : ℝ) :
    |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2 := by
  by_cases hh : h = 0
  · subst hh
    simp
  · set s : ℝ := if 0 ≤ h then 1 else -1
    have hs_abs : |s| = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    have hs_mul : s * |h| = h := by
      dsimp [s]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · have h0' : h < 0 := lt_of_not_ge h0
        rw [neg_one_mul, abs_of_neg h0', neg_neg]
    have h_abs_pos : 0 < |h| := abs_pos.mpr hh
    have h_sign : ∀ ε : ℝ, |ε| = 1 →
        ε * (σ (z + h) - σ z - σ' z * h) ≤ (1 / 2) * L_σ' * h ^ 2 := by
      intro ε hε
      let Φ : ℝ → ℝ := fun t =>
        (1 / 2) * L_σ' * t ^ 2 - ε * (σ (z + s * t) - σ z - σ' z * (s * t))
      let Φ' : ℝ → ℝ := fun t =>
        L_σ' * t - ε * (σ' (z + s * t) * s - σ' z * s)
      have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := by
        intro t
        have hlin : HasDerivAt (fun u : ℝ => z + s * u) s t := by
          simpa using (hasDerivAt_id t).const_mul s |>.const_add z
        have hcomp : HasDerivAt (fun u : ℝ => σ (z + s * u)) (σ' (z + s * t) * s) t :=
          (hderiv (z + s * t)).comp t hlin
        have hsub1 : HasDerivAt (fun u : ℝ => σ (z + s * u) - σ z) (σ' (z + s * t) * s) t := by
          simpa using hcomp.sub_const (σ z)
        have hterm2 : HasDerivAt (fun u : ℝ => σ' z * (s * u)) (σ' z * s) t := by
          have h1 := ((hasDerivAt_id t).const_mul s).const_mul (σ' z)
          simpa [mul_assoc] using h1
        have hinner : HasDerivAt
            (fun u : ℝ => ε * (σ (z + s * u) - σ z - σ' z * (s * u)))
            (ε * (σ' (z + s * t) * s - σ' z * s)) t :=
          (hsub1.sub hterm2).const_mul ε
        have hquad : HasDerivAt (fun u : ℝ => (1 / 2) * L_σ' * u ^ 2) (L_σ' * t) t := by
          have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
          have hfn : (fun u : ℝ => (1 / 2) * L_σ' * u ^ 2) =
              (fun u : ℝ => ((1 / 2) * L_σ') * (u * u)) := funext fun u => by ring
          rw [hfn]
          have hmul := (hid.mul hid).const_mul ((1 / 2) * L_σ')
          convert hmul using 1
          ring
        exact hquad.sub hinner
      have hΦ_cont : ContinuousOn Φ (Set.Icc 0 |h|) :=
        fun t _ => (hΦ_deriv t).continuousAt.continuousWithinAt
      have hΦ_d : ∀ t ∈ Set.Ioo 0 |h|, HasDerivAt Φ (Φ' t) t :=
        fun t _ => hΦ_deriv t
      rcases exists_hasDerivAt_eq_slope Φ Φ' h_abs_pos hΦ_cont hΦ_d with ⟨c, hc_mem, hc_eq⟩
      have hc_pos : 0 < c := hc_mem.1
      have hΦ'c_nonneg : 0 ≤ Φ' c := by
        dsimp [Φ']
        have hlip_c : |ε * (σ' (z + s * c) * s - σ' z * s)| ≤ L_σ' * c := by
          rw [ show ε * (σ' (z + s * c) * s - σ' z * s) = ε * (σ' (z + s * c) - σ' z) * s by ring,
            abs_mul, abs_mul, hε, hs_abs, one_mul, mul_one ]
          calc |σ' (z + s * c) - σ' z|
              ≤ L_σ' * |(z + s * c) - z| := hLip' (z + s * c) z
            _ = L_σ' * c := by
                rw [add_sub_cancel_left, abs_mul, hs_abs, one_mul, abs_of_pos hc_pos]
        linarith [(abs_le.mp hlip_c).2]
      have hΦ0 : Φ 0 = 0 := by
        dsimp [Φ]
        simp
      have hslope_nn : 0 ≤ (Φ |h| - Φ 0) / (|h| - 0) := by
        rw [← hc_eq]
        exact hΦ'c_nonneg
      rw [hΦ0, sub_zero, sub_zero, div_nonneg_iff] at hslope_nn
      have hΦh_nn : 0 ≤ Φ |h| := by
        rcases hslope_nn with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp [Φ] at hΦh_nn
      rw [hs_mul, sq_abs] at hΦh_nn
      linarith
    have hpos := h_sign 1 (by norm_num)
    have hneg := h_sign (-1) (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `C^{1,1}` quadratic remainder bound for `Real.tanh` (`L_σ' = 2`):
`|Real.tanh (z + h) - Real.tanh z - tanhSlope z * h| ≤ (1 / 2) * 2 * h ^ 2`. -/
lemma tanh_quadratic_remainder_le (z h : ℝ) :
    |Real.tanh (z + h) - Real.tanh z - tanhSlope z * h| ≤ (1 / 2) * 2 * h ^ 2 :=
  quadratic_taylor_of_lipschitz_deriv (by norm_num)
    hasDerivAt_tanh_tanhSlope tanhSlope_two_lipschitz z h

/-! ## 3. Theorem 3.1 — Universal Lipschitz Tension × Transverse-Split Uncertainty Principle -/

/-- Expansion-block residual decomposition for any CC allocation `∑ j, a j = 1` and reference
weight `w_ref : X`: `f_θ(x) - v_out * σ ⟨w_ref, x⟩ = v_out * ∑ j, a j * (σ ⟨w j, x⟩ - σ ⟨w_ref, x⟩)`. -/
lemma expansionBlock_sub_ref {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a)
    (w : Fin k → X) (w_ref : X) (x : X) :
    expansionBlock σ v_out a w x - v_out * σ (inner ℝ w_ref x) =
      v_out * ∑ j : Fin k, a j * (σ (inner ℝ (w j) x) - σ (inner ℝ w_ref x)) := by
  unfold expansionBlock IsCCAlloc at *
  have href : v_out * σ (inner ℝ w_ref x) =
      ∑ j : Fin k, (a j * v_out) * σ (inner ℝ w_ref x) := by
    calc v_out * σ (inner ℝ w_ref x)
        = (∑ j : Fin k, a j) * (v_out * σ (inner ℝ w_ref x)) := by rw [ha, one_mul]
      _ = ∑ j : Fin k, (a j * v_out) * σ (inner ℝ w_ref x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [href, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pointwise Tension `×` Split Bound for any `L_σ`-Lipschitz activation (`0 ≤ L_σ`). -/
lemma pointwise_lipschitz_tension_split_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X) (x : X) :
    (expansionBlock σ v_out a w x - coarsePredictor σ v_out w x) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * ‖x‖ ^ 2 * ccTension a *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  unfold coarsePredictor
  rw [expansionBlock_sub_ref σ v_out ha w (blockCentroid w) x, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    a (fun j => σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))
  have hterm_sq : ∀ j : Fin k,
      (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 ≤
        L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2 := by
    intro j
    have habs : |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)| ≤
        L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by
      calc |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)|
          ≤ L_σ * |inner ℝ (w j) x - inner ℝ (blockCentroid w) x| := hLip _ _
        _ = L_σ * |inner ℝ (w j - blockCentroid w) x| := by rw [← inner_sub_left]
        _ ≤ L_σ * (‖w j - blockCentroid w‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hL
        _ = L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by ring
    have hsq : |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)| ^ 2 ≤
        (L_σ * ‖x‖ * ‖w j - blockCentroid w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    calc (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
        ≤ (L_σ * ‖x‖ * ‖w j - blockCentroid w‖) ^ 2 := hsq
      _ = L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2 := by ring
  have hsum_sq : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 ≤
      L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    calc ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
        ≤ ∑ j : Fin k, (L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm_sq j
      _ = L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
          rw [← Finset.mul_sum]
  have hτ_nn : 0 ≤ ccTension a := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  unfold ccTension at hτ_nn ⊢
  calc v_out ^ 2 * (∑ j : Fin k, a j * (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) ^ 2
      ≤ v_out ^ 2 * ((∑ j : Fin k, a j ^ 2) *
          ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg v_out)
    _ ≤ v_out ^ 2 * ((∑ j : Fin k, a j ^ 2) *
          (L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sq hτ_nn) (sq_nonneg v_out)
    _ = L_σ ^ 2 * v_out ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, a j ^ 2) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by ring

/-- Weighted `L²(p)` Tension `×` Split Bound under second-moment bound `∑ i, p i * ‖x i‖² ≤ R_sq`. -/
lemma weighted_l2_lipschitz_tension_split_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (x : Fin N → X)
    {R_sq : ℝ} (h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R_sq) :
    ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  set C : ℝ := L_σ ^ 2 * v_out ^ 2 * ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_) ?_
    · exact Finset.sum_nonneg fun j _ => sq_nonneg (a j)
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  calc ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2
      ≤ ∑ i : Fin N, (p i * ‖x i‖ ^ 2) * C := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpt := pointwise_lipschitz_tension_split_bound hL hLip v_out ha w (x i)
        have hmul := mul_le_mul_of_nonneg_left hpt (hp i)
        calc p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2
            ≤ p i * (L_σ ^ 2 * v_out ^ 2 * ‖x i‖ ^ 2 * ccTension a *
                (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := hmul
          _ = (p i * ‖x i‖ ^ 2) * C := by dsimp [C]; ring
    _ = (∑ i : Fin N, p i * ‖x i‖ ^ 2) * C := by rw [← Finset.sum_mul]
    _ ≤ R_sq * C := mul_le_mul_of_nonneg_right h_moment hC_nn
    _ = L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by dsimp [C]; ring

/-- Elementary weighted `L²(p)` separation transfer (square-root-free via `(A - B)² ≤ 2(C - A)² + 2(C - B)²`):
if `Y` is `η_high`-separated from `g` and `f` fits `Y` within `η_high / 2`, then
`η_high ^ 2 / 4 ≤ ∑ i, p i * (f i - g i) ^ 2`. -/
lemma weighted_l2_quarter_separation
    {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (Y f g : Fin N → ℝ) {η_high : ℝ}
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - g i) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (f i - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    η_high ^ 2 / 4 ≤ ∑ i : Fin N, p i * (f i - g i) ^ 2 := by
  have hsum : ∑ i : Fin N, p i * (Y i - g i) ^ 2 ≤
      2 * (∑ i : Fin N, p i * (f i - Y i) ^ 2) +
        2 * (∑ i : Fin N, p i * (f i - g i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpt : (Y i - g i) ^ 2 ≤ 2 * (f i - Y i) ^ 2 + 2 * (f i - g i) ^ 2 := by
      have hsq : 0 ≤ (2 * f i - Y i - g i) ^ 2 := sq_nonneg _
      linarith
    calc p i * (Y i - g i) ^ 2
        ≤ p i * (2 * (f i - Y i) ^ 2 + 2 * (f i - g i) ^ 2) :=
          mul_le_mul_of_nonneg_left hpt (hp i)
      _ = 2 * (p i * (f i - Y i) ^ 2) + 2 * (p i * (f i - g i) ^ 2) := by ring
  linarith

/-- **Theorem 3.1 (Universal `ReLU` & `tanh` All-Regime Tension `×` Transverse-Split Uncertainty Principle)**:
For any `k`-unit (`1 ≤ k`) CC-allocated expansion block `f_θ = expansionBlock σ v_out a w`
with `L_σ`-Lipschitz activation `σ` (`0 < L_σ`) and coarse centroid predictor
`f_coarse = coarsePredictor σ v_out w`:
1. **Centroid zero-sum & Pointwise Tension `×` Split Bound**:
   `∑ j, (w j - w_bar) = 0` and for every `x : X`,
   `(f_θ x - f_coarse x) ^ 2 ≤ L_σ ^ 2 * v_out ^ 2 * ‖x‖ ^ 2 * ccTension a * (∑ j, ‖w j - w_bar‖ ^ 2)`.
2. **Weighted `L²(p)` Tension `×` Split Bound**:
   Under `∑ i, p i * ‖x i‖ ^ 2 ≤ R_sq`,
   `∑ i, p i * (f_θ (x i) - f_coarse (x i)) ^ 2 ≤ L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a * (∑ j, ‖w j - w_bar‖ ^ 2)`.
3. **All-Regime Tension `×` Split Uncertainty Lower Bound**:
   Whenever `η_high ^ 2 ≤ ∑ i, p i * (Y i - f_coarse (x i)) ^ 2` (`0 < η_high`, `v_out ≠ 0`, `0 < R_sq`)
   and `∑ i, p i * (f_θ (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2`, one has strict symmetry breaking
   `0 < ∑ j, ‖w j - w_bar‖ ^ 2` and
   `ccTension a * (∑ j, ‖w j - w_bar‖ ^ 2) ≥ η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq)`. -/
theorem theorem_3_1_universal_lipschitz_tension_split_uncertainty
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 < L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (x : Fin N → X)
    {R_sq : ℝ} (hR_sq : 0 < R_sq)
    (h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R_sq)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∑ j : Fin k, (w j - blockCentroid w) = 0 ∧
      ∀ z : X,
        (expansionBlock σ v_out a w z - coarsePredictor σ v_out w z) ^ 2 ≤
          L_σ ^ 2 * v_out ^ 2 * ‖z‖ ^ 2 * ccTension a *
            (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∑ i : Fin N, p i *
        (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (0 < ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ∧
      η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) ≤
        ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have h1 : ∀ z : X,
      (expansionBlock σ v_out a w z - coarsePredictor σ v_out w z) ^ 2 ≤
        L_σ ^ 2 * v_out ^ 2 * ‖z‖ ^ 2 * ccTension a *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) :=
    pointwise_lipschitz_tension_split_bound hL.le hLip v_out ha w
  have h2 := weighted_l2_lipschitz_tension_split_bound hL.le hLip v_out ha w hp x h_moment
  have hq := weighted_l2_quarter_separation hp Y
    (fun i => expansionBlock σ v_out a w (x i))
    (fun i => coarsePredictor σ v_out w (x i)) h_sep h_fit
  have hcomb : η_high ^ 2 / 4 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq *
        (ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
    linarith
  have hv_sq : 0 < v_out ^ 2 := sq_pos_of_ne_zero hv
  have hden : 0 < 4 * L_σ ^ 2 * v_out ^ 2 * R_sq := by positivity
  have h3 : η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) ≤
      ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    rw [div_le_iff₀ hden]
    linarith
  have hprod_pos : 0 < ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    have hlow_pos : 0 < η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) :=
      div_pos (sq_pos_of_pos hη) hden
    exact lt_of_lt_of_le hlow_pos h3
  have hsplit_pos : 0 < ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 := by
    by_contra hnot
    have hle : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ≤ 0 := le_of_not_gt hnot
    have hsplit_nn : 0 ≤ ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hzero : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 = 0 := le_antisymm hle hsplit_nn
    rw [hzero, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  exact ⟨⟨sum_sub_blockCentroid_eq_zero hk w, h1⟩, h2, ⟨hsplit_pos, h3⟩⟩

/-! ## 4. Theorem 3.2 — Smooth Excess-Tension Heisenberg Product Lower Bound -/

/-- Exact asymmetric + symmetric decomposition of `f_θ(x) - f_coarse(x)` around the uniform
Kronecker allocation `1 / k`. -/
lemma expansionBlock_sub_coarse_excess_decomp
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) (σ : ℝ → ℝ) (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a)
    (w : Fin k → X) (x : X) :
    expansionBlock σ v_out a w x - coarsePredictor σ v_out w x =
      v_out * (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) +
        (v_out / (k : ℝ)) * ∑ j : Fin k,
          (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  unfold coarsePredictor
  rw [expansionBlock_sub_ref σ v_out ha w (blockCentroid w) x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- Symmetric centroid first-order cancellation: for any activation `σ` satisfying the quadratic
remainder bound `|σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2` (`0 ≤ L_σ'`), the linear
term `∑ j, σ' ⟨w_bar, x⟩ * ⟨w j - w_bar, x⟩ = 0` vanishes identically, leaving a purely quadratic
shift in the transverse split. -/
lemma smooth_symmetric_centroid_shift_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) {σ σ' : ℝ → ℝ} {L_σ' : ℝ} (hL' : 0 ≤ L_σ')
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    (v_out : ℝ) (w : Fin k → X) (x : X) :
    |(v_out / (k : ℝ)) * ∑ j : Fin k,
        (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))| ≤
      (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖x‖ ^ 2 *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  set w_bar : X := blockCentroid w
  have hzero_inner : ∑ j : Fin k, inner ℝ (w j - w_bar) x = 0 := by
    rw [← sum_inner, sum_sub_blockCentroid_eq_zero hk w, inner_zero_left]
  have hlin_zero : ∑ j : Fin k, σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x = 0 := by
    rw [← Finset.mul_sum, hzero_inner, mul_zero]
  have hsum_eq : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ w_bar x)) =
      ∑ j : Fin k, (σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
        σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x) := by
    symm
    rw [Finset.sum_sub_distrib, hlin_zero, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_eq : w_bar + (w j - w_bar) = w j := add_sub_cancel w_bar (w j)
    rw [← inner_add_left, hw_eq]
  have hsum_abs : |∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ w_bar x))| ≤
      (L_σ' / 2) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by
    rw [hsum_eq]
    calc |∑ j : Fin k, (σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
            σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x)|
        ≤ ∑ j : Fin k, |σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
            σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, ((L_σ' / 2) * ‖x‖ ^ 2 * ‖w j - w_bar‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hq := hQuad (inner ℝ w_bar x) (inner ℝ (w j - w_bar) x)
          have hcs_j : (inner ℝ (w j - w_bar) x) ^ 2 ≤ (‖w j - w_bar‖ * ‖x‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          calc |σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
                σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x|
              ≤ (1 / 2) * L_σ' * (inner ℝ (w j - w_bar) x) ^ 2 := hq
            _ ≤ (1 / 2) * L_σ' * (‖w j - w_bar‖ * ‖x‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hcs_j (by positivity)
            _ = (L_σ' / 2) * ‖x‖ ^ 2 * ‖w j - w_bar‖ ^ 2 := by ring
      _ = (L_σ' / 2) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by
          rw [← Finset.mul_sum]
  rw [abs_mul, abs_div, abs_of_pos hk_pos]
  calc (|v_out| / (k : ℝ)) * |∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ w_bar x))|
      ≤ (|v_out| / (k : ℝ)) * ((L_σ' / 2) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖x‖ ^ 2 *
          (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp

/-- Excess-tension Cauchy–Schwarz bound on the asymmetric deviation sum:
`(∑ j, (a j - 1/k) * (σ ⟨w j, x⟩ - σ ⟨w_bar, x⟩))² ≤ (ccTension a - 1/k) * L_σ² * ‖x‖² * ∑ j, ‖w j - w_bar‖²`. -/
lemma asymmetric_excess_tension_split_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X) (x : X) :
    (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
        (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) ^ 2 ≤
      (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖x‖ ^ 2 *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j => a j - 1 / (k : ℝ))
    (fun j => σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))
  rw [← ccTension_excess_identity hk ha] at hcs
  have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum_sq : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 ≤
      L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    calc ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
        ≤ ∑ j : Fin k, (L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have habs : |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)| ≤
              L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by
            calc |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)|
                ≤ L_σ * |inner ℝ (w j) x - inner ℝ (blockCentroid w) x| := hLip _ _
              _ = L_σ * |inner ℝ (w j - blockCentroid w) x| := by rw [← inner_sub_left]
              _ ≤ L_σ * (‖w j - blockCentroid w‖ * ‖x‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hL
              _ = L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq
          calc (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
              ≤ (L_σ * ‖x‖ * ‖w j - blockCentroid w‖) ^ 2 := hsq
            _ = L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2 := by ring
      _ = L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
          rw [← Finset.mul_sum]
  calc (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) ^ 2
      ≤ (ccTension a - 1 / (k : ℝ)) *
          ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 := hcs
    _ ≤ (ccTension a - 1 / (k : ℝ)) *
          (L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_sq hex_nn
    _ = (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖x‖ ^ 2 *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by ring

/-- **Theorem 3.2 (Excess-Tension `(τ_k(a) - 1/k)` Heisenberg Product Lower Bound for Smooth
`tanh` / `C^{1,1}` Activations)**:
For any `k`-unit (`1 ≤ k`) CC-allocated expansion block with `L_σ`-Lipschitz activation `σ`
whose derivative `σ'` satisfies the `C^{1,1}` quadratic remainder bound with constant `L_σ'`
(applicable out-of-the-box to `Real.tanh` with `L_σ = 1`, `σ' = tanhSlope`, `L_σ' = 2` via
`tanh_one_lipschitz` and `tanh_quadratic_remainder_le`):
1. **Symmetric first-order centroid cancellation**:
   `|(v_out / k) * ∑ j, (σ ⟨w j, z⟩ - σ ⟨w_bar, z⟩)| ≤ (|v_out| * L_σ' / (2 * k)) * ‖z‖² * ∑ j, ‖w j - w_bar‖²`.
2. **Asymmetric excess-tension Cauchy–Schwarz bound**:
   `(∑ j, (a j - 1/k) * (σ ⟨w j, z⟩ - σ ⟨w_bar, z⟩))² ≤ (ccTension a - 1/k) * L_σ² * ‖z‖² * ∑ j, ‖w j - w_bar‖²`.
3. **Heisenberg Excess-Tension Uncertainty Lower Bound (exact constant `1 / 16`)**:
   Under `∀ i, ‖x i‖ ≤ R` (`0 < R`), `∑ i, p i = 1`, and small-split tube
   `(∑ j, ‖w j - w_bar‖²) ≤ δ_split_sq` with
   `(|v_out| * L_σ' * R² / (2 * k)) * δ_split_sq ≤ η_high / 4`, fitting an `η_high`-separated
   target `Y` within `η_high / 2` forces
   `(ccTension a - 1 / (k : ℝ)) * (∑ j, ‖w j - w_bar‖ ^ 2) ≥ η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)`
   (which in particular implies the `1 / 32` bound as well). -/
theorem theorem_3_2_smooth_excess_tension_heisenberg_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ σ' : ℝ → ℝ} {L_σ L_σ' : ℝ} (hL : 0 < L_σ) (hL' : 0 ≤ L_σ')
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    {δ_split_sq : ℝ} (h_tube : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ≤ δ_split_sq)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_quad_small : (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq ≤ η_high / 4)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∀ z : X,
      |(v_out / (k : ℝ)) * ∑ j : Fin k,
          (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))| ≤
        (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖z‖ ^ 2 *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∀ z : X,
      (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))) ^ 2 ≤
        (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖z‖ ^ 2 *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (1 / (k : ℝ) < ccTension a ∧
      η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ∧
      η_high ^ 2 / (32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h1 := smooth_symmetric_centroid_shift_bound hk hL' hQuad v_out w
  have h2 := asymmetric_excess_tension_split_bound hk hL.le hLip ha w
  set S_split : ℝ := ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2
  have hS_nn : 0 ≤ S_split := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  -- Pointwise upper bound on `(f_θ (x i) - f_coarse (x i)) ^ 2` for each sample `i`
  have hpt_i : ∀ i : Fin N,
      (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
        2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
          ((ccTension a - 1 / (k : ℝ)) * S_split) + η_high ^ 2 / 8 := by
    intro i
    have hxi_sq : ‖x i‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
    set u_i : ℝ := v_out * ∑ j : Fin k, (a j - 1 / (k : ℝ)) *
        (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))
    set s_i : ℝ := (v_out / (k : ℝ)) * ∑ j : Fin k,
        (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))
    have hdecomp : expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i) =
        u_i + s_i := expansionBlock_sub_coarse_excess_decomp hk σ v_out ha w (x i)
    have hu_sq : u_i ^ 2 ≤ L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
        ((ccTension a - 1 / (k : ℝ)) * S_split) := by
      dsimp [u_i]
      rw [mul_pow]
      have ha_i := h2 (x i)
      calc v_out ^ 2 * (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
              (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))) ^ 2
          ≤ v_out ^ 2 * ((ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖x i‖ ^ 2 * S_split) :=
            mul_le_mul_of_nonneg_left ha_i (sq_nonneg v_out)
        _ = (v_out ^ 2 * L_σ ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split)) * ‖x i‖ ^ 2 := by
            ring
        _ ≤ (v_out ^ 2 * L_σ ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split)) * R ^ 2 :=
            mul_le_mul_of_nonneg_left hxi_sq (by positivity)
        _ = L_σ ^ 2 * v_out ^ 2 * R ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split) := by ring
    have hs_abs : |s_i| ≤ η_high / 4 := by
      have hs1 := h1 (x i)
      have hcoeff_nn : 0 ≤ |v_out| * L_σ' / (2 * (k : ℝ)) := by positivity
      have hprod_le : ‖x i‖ ^ 2 * S_split ≤ R ^ 2 * δ_split_sq :=
        mul_le_mul hxi_sq h_tube hS_nn (sq_nonneg R)
      calc |s_i|
          ≤ (|v_out| * L_σ' / (2 * (k : ℝ))) * (‖x i‖ ^ 2 * S_split) := by
            dsimp [s_i, S_split] at hs1 ⊢; linarith
        _ ≤ (|v_out| * L_σ' / (2 * (k : ℝ))) * (R ^ 2 * δ_split_sq) :=
            mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
        _ = (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq := by ring
        _ ≤ η_high / 4 := h_quad_small
    have hs_sq : s_i ^ 2 ≤ η_high ^ 2 / 16 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg s_i) hs_abs 2
      rw [sq_abs] at hsq
      linarith
    have huv : (u_i + s_i) ^ 2 ≤ 2 * u_i ^ 2 + 2 * s_i ^ 2 := by
      have hnn : 0 ≤ (u_i - s_i) ^ 2 := sq_nonneg _
      linarith
    rw [hdecomp]
    linarith
  -- Average against `p` (`∑ i, p i = 1`) and combine with `weighted_l2_quarter_separation`
  have hl2_upper :
      ∑ i : Fin N, p i *
          (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
        2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
          ((ccTension a - 1 / (k : ℝ)) * S_split) + η_high ^ 2 / 8 := by
    set B : ℝ := 2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
        ((ccTension a - 1 / (k : ℝ)) * S_split) + η_high ^ 2 / 8
    calc ∑ i : Fin N, p i *
            (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2
        ≤ ∑ i : Fin N, p i * B :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt_i i) (hp i)
      _ = (∑ i : Fin N, p i) * B := by rw [← Finset.sum_mul]
      _ = B := by rw [hp_sum, one_mul]
  have hq := weighted_l2_quarter_separation hp Y
    (fun i => expansionBlock σ v_out a w (x i))
    (fun i => coarsePredictor σ v_out w (x i)) h_sep h_fit
  have hcore : η_high ^ 2 / 8 ≤
      2 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S_split) := by
    linarith
  have hv_sq : 0 < v_out ^ 2 := sq_pos_of_ne_zero hv
  have hden16 : 0 < 16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 := by positivity
  have hden32 : 0 < 32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 := by positivity
  have h16 : η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      (ccTension a - 1 / (k : ℝ)) * S_split := by
    rw [div_le_iff₀ hden16]
    linarith
  have h32 : η_high ^ 2 / (32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      (ccTension a - 1 / (k : ℝ)) * S_split := by
    have hhalf : η_high ^ 2 / (32 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) := by
      rw [div_le_div_iff₀ hden32 hden16]
      have hη_sq : 0 ≤ η_high ^ 2 := sq_nonneg η_high
      nlinarith
    exact le_trans hhalf h16
  have hex_pos : 1 / (k : ℝ) < ccTension a := by
    have hprod_pos : 0 < (ccTension a - 1 / (k : ℝ)) * S_split :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos hη) hden16) h16
    by_contra hnot
    have hle : ccTension a ≤ 1 / (k : ℝ) := le_of_not_gt hnot
    have hzero : ccTension a - 1 / (k : ℝ) = 0 := le_antisymm (by linarith) hex_nn
    rw [hzero, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  exact ⟨h1, h2, ⟨hex_pos, h16, h32⟩⟩

/-! ## 5. Theorem 3.3 — Neural Bernstein–Nikolskii Dirichlet Frequency Gate -/

/-- **Theorem 3.3 (Neural Bernstein–Nikolskii Frequency Gate)**:
Suppose `Y : Fin N → ℝ` lies in a high-frequency data-space Laplacian band
`lam_high * (∑ i, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y` (`0 < lam_high`) with energy
`E_Y ≤ ∑ i, p i * Y i ^ 2` (`0 < E_Y`), and the coarse predictor `f_coarse` is orthogonal in
`L²(p)` to `Y` (`∑ i, p i * Y i * f_coarse (x i) = 0`):
1. **Pythagorean Coarse Separation & Dirichlet Band Lower Bound**:
   `∑ i, p i * (Y i - f_coarse (x i)) ^ 2 = (∑ i, p i * Y i ^ 2) + (∑ i, p i * f_coarse (x i) ^ 2) ≥ E_Y`,
   `lam_high * E_Y ≤ dirichletEnergy1D p L_U Y`, and for any spectral upper bound
   `dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i, p i * Y i ^ 2)` (`0 < lam_max`),
   `dirichletEnergy1D p L_U Y / lam_max ≤ ∑ i, p i * (Y i - f_coarse (x i)) ^ 2`.
2. **Smooth Heisenberg Frequency Gate**:
   Whenever finite-step SGD confines `ccTension a - 1 / (k : ℝ) ≤ Δτ_max` and
   `∑ j, ‖w j - w_bar‖ ^ 2 ≤ δ_split_sq` inside the quadratic shift tube
   `((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq) ^ 2 ≤ E_Y / 16` and strictly below the
   Heisenberg threshold `Δτ_max * δ_split_sq < E_Y / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)`,
   `f_θ` is mathematically forbidden from fitting `Y`:
   `∑ i, p i * (f_θ (x i) - Y i) ^ 2 > E_Y / 4`. -/
theorem theorem_3_3_neural_bernstein_dirichlet_gate
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ σ' : ℝ → ℝ} {L_σ L_σ' : ℝ} (hL : 0 < L_σ) (hL' : 0 ≤ L_σ')
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (Y : Fin N → ℝ) {lam_high E_Y : ℝ} (hlam : 0 < lam_high) (hEY : 0 < E_Y)
    (h_band : lam_high * (∑ i : Fin N, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y)
    (h_energy : E_Y ≤ ∑ i : Fin N, p i * Y i ^ 2)
    (h_orth : ∑ i : Fin N, p i * Y i * coarsePredictor σ v_out w (x i) = 0)
    {Δτ_max δ_split_sq : ℝ}
    (h_pinch_τ : ccTension a - 1 / (k : ℝ) ≤ Δτ_max)
    (h_pinch_w : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ≤ δ_split_sq)
    (h_quad_tube : ((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq) ^ 2 ≤ E_Y / 16)
    (h_below_heisenberg : Δτ_max * δ_split_sq < E_Y / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)) :
    (∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (∑ i : Fin N, p i * Y i ^ 2) +
          (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) ∧
      E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 ∧
      lam_high * E_Y ≤ dirichletEnergy1D p L_U Y ∧
      (∀ lam_max : ℝ, 0 < lam_max →
        dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
        dirichletEnergy1D p L_U Y / lam_max ≤
          ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)) ∧
    (E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2) := by
  -- Part 1: Pythagorean identity & coarse separation
  have hpyth : ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
      (∑ i : Fin N, p i * Y i ^ 2) +
        (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) := by
    have hpt : ∀ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (p i * Y i ^ 2 + p i * coarsePredictor σ v_out w (x i) ^ 2) -
          2 * (p i * Y i * coarsePredictor σ v_out w (x i)) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h_orth,
      mul_zero, sub_zero]
  have hcoarse_nn : 0 ≤ ∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hsep_EY : E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
    linarith
  have hdir_low : lam_high * E_Y ≤ dirichletEnergy1D p L_U Y :=
    le_trans (mul_le_mul_of_nonneg_left h_energy hlam.le) h_band
  have hdir_ratio : ∀ lam_max : ℝ, 0 < lam_max →
      dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
      dirichletEnergy1D p L_U Y / lam_max ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
    intro lam_max hlam_max h_ub
    have h1 : dirichletEnergy1D p L_U Y / lam_max ≤ ∑ i : Fin N, p i * Y i ^ 2 := by
      rw [div_le_iff₀ hlam_max]
      linarith
    linarith
  -- Part 2: Contrapositive of Theorem 3.2 at `η_high = Real.sqrt E_Y`
  have hgate : E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 := by
    by_contra hnot
    have hle_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ E_Y / 4 :=
      le_of_not_gt hnot
    set η_high : ℝ := Real.sqrt E_Y
    have hη_pos : 0 < η_high := Real.sqrt_pos.mpr hEY
    have hη_sq : η_high ^ 2 = E_Y := Real.sq_sqrt hEY.le
    have hsep_η : η_high ^ 2 ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
      rw [hη_sq]; exact hsep_EY
    have hfit_η : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤
        (η_high / 2) ^ 2 := by
      rw [div_pow, hη_sq]
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hδ_nn : 0 ≤ δ_split_sq :=
      le_trans (Finset.sum_nonneg fun j _ => sq_nonneg _) h_pinch_w
    have hlhs_nn : 0 ≤ (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq := by positivity
    have hquad_η : (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq ≤ η_high / 4 := by
      have hsq_le : (((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq)) ^ 2 ≤
          (η_high / 4) ^ 2 := by
        rw [div_pow, hη_sq]
        linarith
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hlhs_nn, Real.sqrt_sq (by positivity)] at hrt
      exact hrt
    obtain ⟨_, _, _, h32, _⟩ :=
      theorem_3_2_smooth_excess_tension_heisenberg_bound hk hL hL' hLip hQuad hv ha w
        hp hp_sum x hR hx h_pinch_w Y hη_pos hquad_η hsep_η hfit_η
    rw [hη_sq] at h32
    have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
      rw [ccTension_excess_identity hk ha]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have hΔτ_nn : 0 ≤ Δτ_max := le_trans hex_nn h_pinch_τ
    have hprod_le : (ccTension a - 1 / (k : ℝ)) *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ≤ Δτ_max * δ_split_sq :=
      mul_le_mul h_pinch_τ h_pinch_w (Finset.sum_nonneg fun j _ => sq_nonneg _) hΔτ_nn
    linarith
  exact ⟨⟨hpyth, hsep_EY, hdir_low, hdir_ratio⟩, hgate⟩

/-! ## 6. Theorem 3.4 — Explicit 2-Unit Antisymmetric Dipole Saturation Witness -/

/-- 2-unit antisymmetric dipole CC allocation `a = (1/2 + α, 1/2 - α)`. -/
def dipoleAlloc (α : ℝ) : Fin 2 → ℝ := ![1 / 2 + α, 1 / 2 - α]

/-- 2-unit antisymmetric dipole incoming weights `w = (δ, -δ)`. -/
def dipoleWeights (δ : ℝ) : Fin 2 → ℝ := ![δ, -δ]

/-- 2-point symmetric Rademacher inputs `x = (-1, 1)`. -/
def dipoleInputs : Fin 2 → ℝ := ![-1, 1]

/-- 2-point uniform Rademacher distribution `p = (1/2, 1/2)`. -/
def dipoleWeightsProb : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- **Theorem 3.4 (Antisymmetric 2-Unit Dipole Uncertainty Saturation Witness)**:
For the 2-unit (`k = 2`) antisymmetric dipole `a = (1/2 + α, 1/2 - α)` (`dipoleAlloc α`),
`w = (δ, -δ)` (`dipoleWeights δ`) on `x = (-1, 1)` with uniform measure `p = (1/2, 1/2)` and
high-frequency Rademacher target `Y(x_i) = η_high * x_i`:
1. **Exact Dipole Product Identity & Tangent-Jet (`tanhSlope 0 = 1`) Equality**:
   `IsCCAlloc (dipoleAlloc α)`, `blockCentroid (dipoleWeights δ) = 0`, and
   `(ccTension (dipoleAlloc α) - 1 / 2) * ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = 4 * α ^ 2 * δ ^ 2`.
   At the tangent-slope (`tanhSlope 0 = 1`) boundary fit amplitude `2 * α * v_out * δ = η_high / 2`
   (`v_out ≠ 0`), this equals **`η_high ^ 2 / (4 * v_out ^ 2)`** with exact equality.
2. **Nonlinear `Real.tanh` Small-Split Dipole Saturation (`0 < δ ≤ 1/2`)**:
   Setting `α = η_high / (4 * v_out * Real.tanh δ)` (`0 < η_high`, `v_out ≠ 0`), `f_coarse = 0`
   achieves `∑ i, p i * (Y i - f_coarse (x i)) ^ 2 = η_high ^ 2`, `expansionBlock Real.tanh`
   achieves exact boundary fit `∑ i, p i * (f_θ (x i) - Y i) ^ 2 = (η_high / 2) ^ 2`, and
   `η_high ^ 2 / (4 * v_out ^ 2) ≤ (ccTension a - 1 / 2) * (w₀ ^ 2 + w₁ ^ 2) ≤ η_high ^ 2 / v_out ^ 2`
   (with exact formula `(η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2`).
3. **Nonlinear `relu` Dipole Saturation**:
   For `0 < η_high` and `0 < v_out`, setting `α = 1` and `δ = 3 * η_high / (5 * v_out)` achieves
   `∑ i, p i * (Y i - f_coarse (x i)) ^ 2 = η_high ^ 2`, exact boundary fit
   `∑ i, p i * (f_θ (x i) - Y i) ^ 2 = (η_high / 2) ^ 2`, and exact `Θ(η_high ^ 2 / v_out ^ 2)`
   scaling `(ccTension a - 1 / 2) * (w₀ ^ 2 + w₁ ^ 2) = (36 / 25) * (η_high ^ 2 / v_out ^ 2)`. -/
theorem theorem_3_4_dipole_uncertainty_saturation_witness :
    -- (1) Exact dipole excess-tension × split algebraic identity & tangent-slope equality
    (∀ α δ : ℝ,
      IsCCAlloc (dipoleAlloc α) ∧
      blockCentroid (dipoleWeights δ) = 0 ∧
      (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = 4 * α ^ 2 * δ ^ 2 ∧
      (∀ v_out η_high : ℝ, v_out ≠ 0 →
        2 * α * v_out * (tanhSlope 0 * δ) = η_high / 2 →
        (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
            η_high ^ 2 / (4 * v_out ^ 2))) ∧
    -- (2) Nonlinear `Real.tanh` small-split dipole witness attaining Θ(η_high² / v_out²)
    (∀ η_high v_out δ : ℝ, 0 < η_high → v_out ≠ 0 → 0 < δ → δ ≤ 1 / 2 →
      let α : ℝ := η_high / (4 * v_out * Real.tanh δ)
      let a := dipoleAlloc α
      let w := dipoleWeights δ
      let p := dipoleWeightsProb
      let x := dipoleInputs
      let Y : Fin 2 → ℝ := fun i => η_high * x i
      ∑ i : Fin 2, p i * (Y i - coarsePredictor Real.tanh v_out w (x i)) ^ 2 = η_high ^ 2 ∧
      ∑ i : Fin 2, p i * (expansionBlock Real.tanh v_out a w (x i) - Y i) ^ 2 =
        (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 ∧
      η_high ^ 2 / (4 * v_out ^ 2) ≤ (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) ≤ η_high ^ 2 / v_out ^ 2) ∧
    -- (3) Nonlinear `relu` dipole witness attaining exact boundary fit & Θ(η_high² / v_out²)
    (∀ η_high v_out : ℝ, 0 < η_high → 0 < v_out →
      let δ : ℝ := 3 * η_high / (5 * v_out)
      let a := dipoleAlloc 1
      let w := dipoleWeights δ
      let p := dipoleWeightsProb
      let x := dipoleInputs
      let Y : Fin 2 → ℝ := fun i => η_high * x i
      ∑ i : Fin 2, p i * (Y i - coarsePredictor relu v_out w (x i)) ^ 2 = η_high ^ 2 ∧
      ∑ i : Fin 2, p i * (expansionBlock relu v_out a w (x i) - Y i) ^ 2 =
        (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) =
        (36 / 25) * (η_high ^ 2 / v_out ^ 2)) := by
  have hinner_real : ∀ u v : ℝ, inner ℝ u v = u * v := fun u v => by simp [mul_comm]
  have halloc : ∀ α : ℝ, IsCCAlloc (dipoleAlloc α) := by
    intro α
    unfold IsCCAlloc dipoleAlloc
    rw [Fin.sum_univ_two]
    simp
    ring
  have hcent : ∀ δ : ℝ, blockCentroid (dipoleWeights δ) = 0 := by
    intro δ
    unfold blockCentroid dipoleWeights
    rw [Fin.sum_univ_two]
    simp
  have hprod : ∀ α δ : ℝ,
      (ccTension (dipoleAlloc α) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = 4 * α ^ 2 * δ ^ 2 := by
    intro α δ
    unfold ccTension dipoleAlloc dipoleWeights
    rw [Fin.sum_univ_two]
    simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Exact algebraic identity & tangent-slope equality
    intro α δ
    refine ⟨halloc α, hcent δ, hprod α δ, ?_⟩
    intro v_out η_high hv hmatch
    have hslope0 : tanhSlope 0 = 1 := by
      unfold tanhSlope
      simp [Real.tanh_zero]
    rw [hslope0, one_mul] at hmatch
    rw [hprod α δ]
    have hsq : (2 * α * v_out * δ) ^ 2 = (η_high / 2) ^ 2 := by rw [hmatch]
    have hv_sq : v_out ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp
    nlinarith [hsq]
  · -- Part (2): Genuine nonlinear `Real.tanh` small-split witness
    intro η_high v_out δ hη hv hδ_pos hδ_le
    dsimp only
    -- Show `δ / 2 ≤ Real.tanh δ ≤ δ` on `(0, 1/2]` via `tanh_quadratic_remainder_le 0 δ` and `tanh_one_lipschitz`
    have htanh_quad := tanh_quadratic_remainder_le 0 δ
    have hslope0 : tanhSlope 0 = 1 := by unfold tanhSlope; simp [Real.tanh_zero]
    rw [zero_add, Real.tanh_zero, hslope0, sub_zero, one_mul] at htanh_quad
    have htanh_ge : δ / 2 ≤ Real.tanh δ := by
      have hlow := (abs_le.mp htanh_quad).1
      nlinarith
    have htanh_pos : 0 < Real.tanh δ := by linarith
    have htanh_ne : Real.tanh δ ≠ 0 := htanh_pos.ne'
    have htanh_le : Real.tanh δ ≤ δ := by
      have hlip := tanh_one_lipschitz δ 0
      rw [Real.tanh_zero, sub_zero, sub_zero, one_mul, abs_of_pos htanh_pos,
        abs_of_pos hδ_pos] at hlip
      exact hlip
    -- Coarse separation = η_high ^ 2
    have hsep : ∑ i : Fin 2, dipoleWeightsProb i *
        (η_high * dipoleInputs i -
          coarsePredictor Real.tanh v_out (dipoleWeights δ) (dipoleInputs i)) ^ 2 =
        η_high ^ 2 := by
      unfold coarsePredictor dipoleWeightsProb dipoleInputs
      rw [hcent δ, Fin.sum_univ_two]
      simp [Real.tanh_zero]
      ring
    -- Expansion-block evaluation at x = -1 and x = 1
    set α : ℝ := η_high / (4 * v_out * Real.tanh δ)
    have hfit : ∑ i : Fin 2, dipoleWeightsProb i *
        (expansionBlock Real.tanh v_out (dipoleAlloc α) (dipoleWeights δ) (dipoleInputs i) -
          η_high * dipoleInputs i) ^ 2 = (η_high / 2) ^ 2 := by
      unfold expansionBlock dipoleAlloc dipoleWeights dipoleWeightsProb dipoleInputs
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hinner_real, mul_neg, mul_one, Real.tanh_neg]
      dsimp [α]
      field_simp
      ring
    have hexact : (ccTension (dipoleAlloc α) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 := by
      rw [hprod α δ]
      dsimp [α]
      field_simp
    have hratio_ge : (1 : ℝ) ≤ (δ / Real.tanh δ) ^ 2 := by
      have h1 : 1 ≤ δ / Real.tanh δ := (one_le_div htanh_pos).mpr htanh_le
      nlinarith
    have hratio_le : (δ / Real.tanh δ) ^ 2 ≤ 4 := by
      have h2 : δ / Real.tanh δ ≤ 2 := (div_le_iff₀ htanh_pos).mpr (by linarith)
      have h0 : 0 ≤ δ / Real.tanh δ := by positivity
      nlinarith
    have hbase_nn : 0 ≤ η_high ^ 2 / (4 * v_out ^ 2) := by positivity
    have hlow : η_high ^ 2 / (4 * v_out ^ 2) ≤
        (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) := by
      rw [hexact]
      nlinarith
    have hhigh : (ccTension (dipoleAlloc α) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) ≤ η_high ^ 2 / v_out ^ 2 := by
      rw [hexact]
      have h4 : (η_high ^ 2 / (4 * v_out ^ 2)) * 4 = η_high ^ 2 / v_out ^ 2 := by ring
      nlinarith
    exact ⟨hsep, hfit, hexact, hlow, hhigh⟩
  · -- Part (3): Genuine nonlinear `relu` witness with exact rational 3-4-5 boundary fit
    intro η_high v_out hη hv
    dsimp only
    set δ : ℝ := 3 * η_high / (5 * v_out)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hv_ne : v_out ≠ 0 := hv.ne'
    have hrelu0 : relu 0 = 0 := by unfold relu; simp
    have hrelu_pos : relu δ = δ := by unfold relu; exact max_eq_left hδ_pos.le
    have hrelu_neg : relu (-δ) = 0 := by
      unfold relu
      exact max_eq_right (by linarith)
    have hsep : ∑ i : Fin 2, dipoleWeightsProb i *
        (η_high * dipoleInputs i -
          coarsePredictor relu v_out (dipoleWeights δ) (dipoleInputs i)) ^ 2 =
        η_high ^ 2 := by
      unfold coarsePredictor dipoleWeightsProb dipoleInputs
      rw [hcent δ, Fin.sum_univ_two]
      simp [hrelu0]
      ring
    have hfit : ∑ i : Fin 2, dipoleWeightsProb i *
        (expansionBlock relu v_out (dipoleAlloc 1) (dipoleWeights δ) (dipoleInputs i) -
          η_high * dipoleInputs i) ^ 2 = (η_high / 2) ^ 2 := by
      unfold expansionBlock dipoleAlloc dipoleWeights dipoleWeightsProb dipoleInputs
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hinner_real, mul_neg, mul_one, neg_neg, hrelu_pos, hrelu_neg]
      dsimp [δ]
      field_simp
      ring
    have hscale : (ccTension (dipoleAlloc 1) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        (36 / 25) * (η_high ^ 2 / v_out ^ 2) := by
      rw [hprod 1 δ]
      dsimp [δ]
      field_simp
      ring
    exact ⟨hsep, hfit, hscale⟩

/-! ## 7. Theorem 3.5 — Relative-Dimension `D₂ / D₁` Tension Degeneration & Renormalization -/

/-- Dimensionless relative Redundancy Tension `τ̃_k(a) := k * ccTension a = (D₂ / D₁) * ∑ a_j²`,
invariant under simultaneous scaling `(D₁, D₂) ↦ (m D₁, m D₂)` at fixed refinement ratio `k`. -/
def relTension {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (k : ℝ) * ccTension a

/-- 50%-dead non-negative symmetry-breaking allocation on an even refinement block `k = 2 * r`:
half the units carry `2 / (2 * r) = 1 / r` and half are completely dead (`0`). -/
def halfDeadAlloc (r : ℕ) : Fin (2 * r) → ℝ :=
  fun j => if j.val < r then 1 / (r : ℝ) else 0

/-- **Theorem 3.5 (Relative-Dimension `D₂ / D₁` Tension Degeneration & Dimensionless Renormalization)**:
1. **Universal Lower Bound & Exact Symmetry Characterization for `relTension`**:
   For any finite refinement ratio `k ≥ 1` and any valid allocation `IsCCAlloc a` (`∑ a_j = 1`),
   `1 ≤ relTension a`, with `relTension a = 1 ↔ ∀ j, a j = 1 / k`.
2. **Exact Collapse of Unnormalized Tension under `k = D₂ / D₁ → ∞` (50%-Dead Counterexample)**:
   For every `r ≥ 1` (refinement ratio `k = 2 * r`), the 50%-dead allocation `halfDeadAlloc r`
   satisfies `IsCCAlloc (halfDeadAlloc r)`, yet its unnormalized tension and excess tension both
   decay as `1 / k`:
   - `ccTension (halfDeadAlloc r) = 2 / (2 * r : ℝ)`,
   - `ccTension (halfDeadAlloc r) - 1 / (2 * r : ℝ) = 1 / (2 * r : ℝ)`,
   so sending `k = D₂ / D₁ → ∞` collapses unnormalized `τ_k` and `Δτ_k` to `0` despite 50% dead
   units — whereas the dimensionless relative tension stays identically invariant:
   - `relTension (halfDeadAlloc r) = 2` for every `r ≥ 1`. -/
theorem theorem_3_5_relative_dimension_tension_renormalization :
    -- (1) Universal lower bound & exact symmetry characterization for relTension
    (∀ {k : ℕ}, 1 ≤ k → ∀ {a : Fin k → ℝ}, IsCCAlloc a →
      1 ≤ relTension a ∧ (relTension a = 1 ↔ ∀ j : Fin k, a j = 1 / (k : ℝ))) ∧
    -- (2) Exact 50%-dead counterexample: unnormalized τ_k, Δτ_k = O(1/k) → 0, relTension = 2
    (∀ {r : ℕ}, 1 ≤ r →
      IsCCAlloc (halfDeadAlloc r) ∧
      ccTension (halfDeadAlloc r) = 2 / ((2 * r : ℕ) : ℝ) ∧
      ccTension (halfDeadAlloc r) - 1 / ((2 * r : ℕ) : ℝ) = 1 / ((2 * r : ℕ) : ℝ) ∧
      relTension (halfDeadAlloc r) = 2) := by
  refine ⟨?_, ?_⟩
  · intro k hk a ha
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hex := ccTension_excess_identity hk ha
    have hsum_nn : 0 ≤ ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hrel_eq : relTension a - 1 = (k : ℝ) * ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by
      unfold relTension
      have h1 : ccTension a = 1 / (k : ℝ) + ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by linarith
      rw [h1, mul_add]
      field_simp [hk_ne]
      ring
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h1
      have hmul0 : (k : ℝ) * ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 := by linarith
      have hsum0 : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hk_ne
      intro j
      have hj0 : (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    · intro hall
      have hsum0 : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hall j, sub_self, sq, mul_zero]
      rw [hsum0, mul_zero] at hrel_eq
      linarith
  · intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hcard : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card = r := by
      have hbij : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b _
          refine ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, ?_⟩
          exact Fin.ext rfl
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have halloc : IsCCAlloc (halfDeadAlloc r) := by
      unfold IsCCAlloc halfDeadAlloc
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hr_ne]
    have htens : ccTension (halfDeadAlloc r) = 2 / ((2 * r : ℕ) : ℝ) := by
      unfold ccTension halfDeadAlloc
      have hpt : ∀ j : Fin (2 * r),
          (if j.val < r then 1 / (r : ℝ) else 0) ^ 2 =
            if j.val < r then (1 / (r : ℝ)) ^ 2 else 0 := fun j => by
        split_ifs <;> norm_num
      simp_rw [hpt]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      field_simp [hr_ne]
    have hexcess : ccTension (halfDeadAlloc r) - 1 / ((2 * r : ℕ) : ℝ) = 1 / ((2 * r : ℕ) : ℝ) := by
      rw [htens]; ring
    have hrel : relTension (halfDeadAlloc r) = 2 := by
      unfold relTension
      rw [htens]
      have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2r_ne]
    exact ⟨halloc, htens, hexcess, hrel⟩

end
end
end Paper.Ch3Uncertainty
