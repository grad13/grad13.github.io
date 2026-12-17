module

public import Paper.Library.LimitPurged.PolarityContagion
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch17_LimitPurgedCalculus.ContagionOfInfinity — The Three Laws of Contagion of Infinity

Chapter 17 theorem unifying:
- Law 1: Signed-polarity directed path contagion and connected-component swallowing.
- Law 2: Complete three-species polarity-cycle obstruction classification, two-path scaling
  holonomy pinning, and explicit Gradient-Flow / NTK collapse corollaries.
- Law 3: Necessary & sufficient dimensionless cut quarantine and 1-bit dyadic synthesis.
-/

namespace Paper.Chapters.Ch17_LimitPurgedCalculus.ContagionOfInfinity

open Paper.Library.LimitPurged.PolarityContagion

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.1 (The Three Laws of Contagion of Infinity, Signed-Polarity Cycle Holonomy,
and 1-Bit Dyadic Quarantine)**:
Unifies (1) Signed-Polarity & Connected-Component Swallowing, (2) the Complete Three-Species
Cycle Obstruction Classification + Two-Path Holonomy Pinning + Gradient-Flow/NTK Collapse,
and (3) Necessary & Sufficient Dimensionless Cut Quarantine + 1-Bit Dyadic Power-of-Two Synthesis. -/
theorem theorem_5_1_contagion_of_infinity_and_scaling_holonomy :
    (∀ (k : ℕ) (g β : Fin k → ℝ) (su : Fin (k + 1) → ℝ),
      (∀ s, 0 < g s) → (∀ s, 0 ≤ β s) →
      (∀ s : Fin k, PolarityEdge (g s) (β s) (su s.castSucc) (su s.succ)) →
      ∃ G C : ℝ, 0 < G ∧ 0 ≤ C ∧ PolarityEdge G C (su 0) (su (Fin.last k)) ∧
        (∀ U : ℝ, su (Fin.last k) ≤ U → (U + C) / G < su 0 → False)) ∧
    (∀ (k : ℕ) (a b B : Fin k → ℝ) (u : Fin (k + 1) → ℝ),
      (∀ s, a s ≠ 0) → (∀ s, b s ≠ 0) → (∀ s, 0 ≤ B s) →
      (∀ s : Fin k, BalancedCoupling (a s) (b s) (B s) (u s.castSucc) (u s.succ)) →
      ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ A * |u 0| - C ≤ |u (Fin.last k)| ∧
        (∀ M : ℝ, (M + C) / A < |u 0| → M < |u (Fin.last k)|)) ∧
    (((∀ β : ℝ, β < 0 → ¬ ∃ su : ℝ, PolarityEdge 1 β su su) ∧
      (∀ G β su : ℝ, 1 < G → PolarityEdge G β su su → su ≤ β / (G - 1)) ∧
      (∀ G β su : ℝ, 0 < G → PolarityEdge G β su (-su) → su ≤ β / (1 + G))) ∧
     (∀ {a1 b1 B1 a2 b2 B2 u v : ℝ}, a1 * b2 - a2 * b1 ≠ 0 →
        BalancedCoupling a1 b1 B1 u v → BalancedCoupling a2 b2 B2 u v →
        |u| ≤ (|b2| * B1 + |b1| * B2) / |a1 * b2 - a2 * b1| ∧
        |v| ≤ (|a2| * B1 + |a1| * B2) / |a1 * b2 - a2 * b1|) ∧
     ((∀ u_eta u_T B1 : ℝ, BalancedCoupling 1 1 B1 u_eta u_T →
        |u_eta| - B1 ≤ |2 * u_eta + u_T|) ∧
      (∀ u_m u_dw B1 : ℝ, BalancedCoupling 1 2 B1 u_m u_dw →
        (|u_m| - B1) / 2 ≤ |u_dw|))) ∧
    ((∀ (a b B : ℝ), 0 ≤ B →
      (a = 0 ↔ (∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, ∃ u_inf u_core : ℝ,
        M < |u_inf| ∧ |u_core| ≤ K ∧ BalancedCoupling a b B u_inf u_core))) ∧
     (∀ {lo hi : ℝ}, 0 < lo → 2 * lo < hi →
      ∃ p : ℤ, lo < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < hi)) :=
  ⟨polarity_path_contagion,
   path_contagion_swallowing,
   ⟨three_polarity_cycle_obstructions,
    fun hdet h1 h2 => cycle_two_path_holonomy_pinning hdet h1 h2,
    gradient_flow_and_ntk_cycle_collapse⟩,
   ⟨dimensionless_cut_quarantine_iff,
    fun hlo hhi => one_bit_window_contains_zpow_two hlo hhi⟩⟩

end
end
end Paper.Chapters.Ch17_LimitPurgedCalculus.ContagionOfInfinity
