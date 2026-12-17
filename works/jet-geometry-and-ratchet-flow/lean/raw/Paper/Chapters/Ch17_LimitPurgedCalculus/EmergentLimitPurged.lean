module

public import Paper.Library.LimitPurged.DiscreteLevyArea
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch17_LimitPurgedCalculus.EmergentLimitPurged — Discrete Lévy Area & ReLU Kink Carry

Chapter 17 theorems establishing strictly emergent finite-step phenomena that vanish identically
in the `η → 0` continuum limit:
1. `theorem_5_3_discrete_levy_area_and_permutation_holonomy`: Permutation invariance of
   `Sym(epochCarry g)` vs. reversal sign-flipping of `discreteLevyArea g`.
2. `theorem_5_4_relu_kink_crossing_secant_and_switching_carry`: Interior secant gate in `(0, 1)`
   and exact hat switching Carry `reluSecondDiff z δ = max (δ - |z|) 0`.
3. `concrete_emergent_limit_purged_witness`: Concrete `O(1)` witness on `ℝ²` and `relu`.
-/

namespace Paper.Chapters.Ch17_LimitPurgedCalculus.EmergentLimitPurged

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.LimitPurged.DiscreteLevyArea

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.3 (Discrete Lévy Area and Epoch Permutation Holonomy)**:
1. `Sym(epochCarry g)` equals `(1/2) * (S ⊗ S - ∑ i, g_i ⊗ g_i)` and is strictly invariant
   under every permutation `π ∈ S_m`.
2. `discreteLevyArea` strictly negates under epoch reversal (`A_Levy(rev g) = -A_Levy(g)`),
   hence forward-reverse averaging cancels it identically (`(A_Levy(g) + A_Levy(rev g)) / 2 = 0`).
3. For any two steps `(g₀, g₁)`, swapping order leaves `Sym` invariant while shifting the
   Discrete Lévy Area by `-2 * Skew(g₀ ⊗ g₁)`. -/
theorem theorem_5_3_discrete_levy_area_and_permutation_holonomy {m d : ℕ}
    (g : Fin m → Fin d → ℝ) :
    (∀ π : Equiv.Perm (Fin m), ∀ a b : Fin d,
      symMat (epochCarry (fun i => g (π i))) a b = symMat (epochCarry g) a b) ∧
    (∀ a b : Fin d,
      discreteLevyArea (fun i => g i.rev) a b = -discreteLevyArea g a b ∧
      (discreteLevyArea g a b + discreteLevyArea (fun i => g i.rev) a b) / 2 = 0) ∧
    (∀ (u v : Fin d → ℝ) (a b : Fin d),
      symMat (outerMat v u) a b = symMat (outerMat u v) a b ∧
      skewMat (outerMat v u) a b - skewMat (outerMat u v) a b = -2 * skewMat (outerMat u v) a b) := by
  refine ⟨fun π a b => sym_epochCarry_perm_invariant g π a b, fun a b => ?_, fun u v a b => ?_⟩
  · have h := discreteLevyArea_rev_neg g a b
    exact ⟨h, by linarith⟩
  · unfold symMat skewMat outerMat
    constructor <;> ring

/-- **Theorem 5.4 (Finite-Step `ReLU` Kink-Crossing Secant Gate and Switching Carry)**:
1. **Interior effective secant gate**: whenever `z0 < 0 < z1`, `reluSecant z0 z1 = z1 / (z1 - z0)`
   lies strictly inside `(0, 1)` (invisible to `η → 0` derivatives in `{0, 1}`).
2. **Exact hat switching Carry**: for all `z : ℝ` and `δ > 0`,
   `reluSecondDiff z δ = max (δ - |z|) 0`.
3. **Kink-crossing equivalence**: `0 < reluSecondDiff z δ ↔ |z| < δ` (strictly positive iff
   the finite step `z ± δ` straddles the kink `0`). -/
theorem theorem_5_4_relu_kink_crossing_secant_and_switching_carry :
    (∀ z0 z1 : ℝ, z0 < 0 → 0 < z1 →
      reluSecant z0 z1 = z1 / (z1 - z0) ∧ 0 < reluSecant z0 z1 ∧ reluSecant z0 z1 < 1) ∧
    (∀ z δ : ℝ, 0 < δ → reluSecondDiff z δ = max (δ - |z|) 0) ∧
    (∀ z δ : ℝ, 0 < δ → (0 < reluSecondDiff z δ ↔ |z| < δ)) := by
  have hhat : ∀ z δ : ℝ, 0 < δ → reluSecondDiff z δ = max (δ - |z|) 0 := by
    intro z δ hδ
    unfold reluSecondDiff relu
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz, max_eq_left hz, max_eq_left (by linarith)]
      by_cases hzd : z ≤ δ
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · have hz' : z < 0 := lt_of_not_ge hz
      rw [abs_of_neg hz', max_eq_right hz'.le, max_eq_right (show z - δ ≤ 0 by linarith)]
      by_cases hzd : -z ≤ δ
      · rw [max_eq_left (show 0 ≤ z + δ by linarith),
          max_eq_left (show 0 ≤ δ - -z by linarith)]; ring
      · rw [max_eq_right (show z + δ ≤ 0 by linarith),
          max_eq_right (show δ - -z ≤ 0 by linarith)]; ring
  refine ⟨?_, hhat, ?_⟩
  · intro z0 z1 hz0 hz1
    have hden : 0 < z1 - z0 := by linarith
    have heq : reluSecant z0 z1 = z1 / (z1 - z0) := by
      unfold reluSecant relu
      rw [max_eq_left hz1.le, max_eq_right hz0.le, sub_zero]
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; exact div_pos hz1 hden
    · rw [heq, div_lt_one hden]; linarith
  · intro z δ hδ
    rw [hhat z δ hδ, lt_max_iff]
    constructor
    · intro h; rcases h with h1 | h2
      · linarith
      · linarith
    · intro h; left; linarith

/-- Concrete `O(1)` witness:
- On `ℝ²`, `u = (1, 0)` and `v = (0, 1)` give nonzero Discrete Lévy Area `1/2` flipping to `-1/2`
  upon swapping order;
- For `relu`, crossing `z0 = -1 < 0 < 1 = z1` gives exact interior secant gate `1/2 ∈ (0, 1)`
  and hat switching Carry `reluSecondDiff 0 1 = 1` vs. `reluSecondDiff 2 1 = 0`. -/
theorem concrete_emergent_limit_purged_witness :
    (let u : Fin 2 → ℝ := ![1, 0];
     let v : Fin 2 → ℝ := ![0, 1];
     skewMat (outerMat u v) 0 1 = 1 / 2 ∧
     skewMat (outerMat v u) 0 1 = -(1 / 2)) ∧
    (reluSecant (-1) 1 = 1 / 2 ∧ reluSecondDiff 0 1 = 1 ∧ reluSecondDiff 2 1 = 0) := by
  refine ⟨?_, ?_⟩
  · constructor <;> unfold skewMat outerMat <;> norm_num
  · refine ⟨?_, ?_, ?_⟩
    · unfold reluSecant relu; norm_num
    · unfold reluSecondDiff relu; norm_num
    · unfold reluSecondDiff relu; norm_num

end
end
end Paper.Chapters.Ch17_LimitPurgedCalculus.EmergentLimitPurged
