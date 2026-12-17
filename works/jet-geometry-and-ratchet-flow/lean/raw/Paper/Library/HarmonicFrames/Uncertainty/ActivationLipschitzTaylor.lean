module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor

Expansion-block definitions (`blockCentroid`, `expansionBlock`, `coarsePredictor`, `dirichletEnergy1D`), `relu_one_lipschitz`, `tanh` Lipschitz/derivative bounds, and `C^{1,1}` quadratic Taylor remainder.
-/

namespace Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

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

end
end
end Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
