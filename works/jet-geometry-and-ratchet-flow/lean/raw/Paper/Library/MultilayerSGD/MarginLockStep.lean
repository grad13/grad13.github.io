module

public import Mathlib.Tactic
public import Paper.Library.MultilayerSGD.MultilayerJetBundle

/-!
# Paper.Library.MultilayerSGD.MarginLockStep — Product Monotonicity & Energy Lock-Step Lemmas

Reusable finite-step algebraic lemmas (0 `sorry`, 0 Taylor, 0 `η → 0`, 0 P10):
- `prod_lt_prod_of_nonneg_of_lt`, `prod_add_lt_of_lt`, `le_of_prod_add_le`: strict finite-product
  monotonicity and contrapositive root-free inversion.
- `vecSqNorm_sgdStep`, `adjacent_energy_lockstep_one_step`: exact 1-step Euclidean SGD norm-squared
  expansion and adjacent-layer energy lock-step identity.
(Assembled into Theorems 15.11, 15.14, and 15.15 in
`Paper.Chapters.Ch13_CoherentFittingDynamics.LockStepAndEuler.MarginLockStepGramParity`.)
-/

namespace Paper.Library.MultilayerSGD.MarginLockStep

open scoped BigOperators
open Paper.Library.MultilayerSGD.MultilayerJetBundle

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Strict product inequality on `Fin (L + 1)` for non-negative factors with strict pointwise bound. -/
lemma prod_lt_prod_of_nonneg_of_lt {L : ℕ} (a b : Fin (L + 1) → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < b k) (hlt : ∀ k, a k < b k) :
    ∏ k : Fin (L + 1), a k < ∏ k : Fin (L + 1), b k := by
  have hgen : ∀ (s : Finset (Fin (L + 1))), s.Nonempty → ∏ k ∈ s, a k < ∏ k ∈ s, b k := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert k s hks ih =>
      rw [Finset.prod_insert hks, Finset.prod_insert hks]
      by_cases hne : s.Nonempty
      · have hslt := ih hne
        have hs_nn : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j _ => ha j
        nlinarith [ha k, hb k, hlt k]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simpa using hlt k
  exact hgen Finset.univ Finset.univ_nonempty

/-- Strict monotonicity of the finite product `m ↦ ∏ k, (a k + m)` on nonnegative shifts when
every base `a k > 0`. -/
lemma prod_add_lt_of_lt {L : ℕ} (a : Fin (L + 1) → ℝ) (ha : ∀ k, 0 < a k)
    {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hlt : m₁ < m₂) :
    ∏ k : Fin (L + 1), (a k + m₁) < ∏ k : Fin (L + 1), (a k + m₂) :=
  prod_lt_prod_of_nonneg_of_lt _ _ (fun k => by linarith [ha k])
    (fun k => by linarith [ha k]) (fun _ => by linarith)

/-- Contrapositive inversion: if `∏ k, (a k + m₁) ≤ ∏ k, (a k + m₂)` with `a k > 0`
and `0 ≤ m₂`, then `m₁ ≤ m₂`. -/
lemma le_of_prod_add_le {L : ℕ} (a : Fin (L + 1) → ℝ) (ha : ∀ k, 0 < a k)
    {m₁ m₂ : ℝ} (hm₂ : 0 ≤ m₂)
    (hprod : ∏ k : Fin (L + 1), (a k + m₁) ≤ ∏ k : Fin (L + 1), (a k + m₂)) :
    m₁ ≤ m₂ := by
  by_contra hnot
  push Not at hnot
  have hlt := prod_add_lt_of_lt a ha hm₂ hnot
  linarith

/-- Exact 1-step Euclidean norm-squared update `‖w - η g‖² = ‖w‖² - 2 η ⟨w, g⟩ + η² ‖g‖²`. -/
lemma vecSqNorm_sgdStep {d : ℕ} (w g : Fin d → ℝ) (η : ℝ) :
    vecSqNorm (fun j => w j - η * g j) =
      vecSqNorm w - 2 * η * vecDot w g + η ^ 2 * vecSqNorm g := by
  unfold vecSqNorm vecDot
  have hpt : ∀ j : Fin d, (w j - η * g j) ^ 2 =
      (w j) ^ 2 - (2 * η) * (w j * g j) + η ^ 2 * (g j) ^ 2 := fun j => by ring
  rw [Finset.sum_congr rfl fun j _ => hpt j,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Exact finite-step adjacent-layer energy lock-step identity: whenever first-order Euler work
matches (`⟨w_k, g_k⟩ = ⟨w_{k-1}, g_{k-1}⟩`), the 1-step drift of `‖w_k‖² - ‖w_{k-1}‖²` equals
`η² (‖g_k‖² - ‖g_{k-1}‖²)` identically. -/
lemma adjacent_energy_lockstep_one_step {d₁ d₂ : ℕ}
    (w₁ g₁ : Fin d₁ → ℝ) (w₂ g₂ : Fin d₂ → ℝ) (η : ℝ)
    (heuler : vecDot w₂ g₂ = vecDot w₁ g₁) :
    (vecSqNorm (fun j => w₂ j - η * g₂ j) - vecSqNorm (fun j => w₁ j - η * g₁ j)) -
      (vecSqNorm w₂ - vecSqNorm w₁) =
      η ^ 2 * (vecSqNorm g₂ - vecSqNorm g₁) := by
  rw [vecSqNorm_sgdStep w₂ g₂ η, vecSqNorm_sgdStep w₁ g₁ η, heuler]
  ring

end
end
end Paper.Library.MultilayerSGD.MarginLockStep
