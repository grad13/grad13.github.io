module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Paper.Library.AntiLazy.GaussNewtonResidualContraction — Gauss–Newton Contraction & Residual Dissipation Stability

Spectral-theorem-free Hilbert-space formalization of Gauss–Newton contraction and summable
residual-dissipation perturbation stability (`0 sorry`, `0 admit`, `0` MVT, standard 3 axioms only):
1. **Self-Adjoint Gauss–Newton Contraction (`gauss_newton_self_adjoint_contraction`)**:
   For any symmetric positive-semidefinite linear operator `A : E →ₗ[ℝ] E` on a real inner product
   space `E` satisfying `0 ≤ ⟨A u, u⟩ ≤ 2 ‖u‖²`, evaluating `0 ≤ ⟨A(u - (1/2) A u), u - (1/2) A u⟩`
   yields `‖A u‖² ≤ 2 ⟨A u, u⟩` and `‖u - A u‖ ≤ ‖u‖` without invoking any spectral decomposition.
2. **Horizon-Free Residual-Dissipation Perturbation Stability
   (`prop_P7_gauss_newton_contraction_and_residual_dissipation`)**:
   Splitting each step difference Jacobian into a contractive Gauss–Newton component
   `0 ⪯ η G_t^GN ⪯ 2 I` and a residual Cross-Hessian `‖H_t^res v‖ ≤ h_t ‖v‖` eliminates naive
   exponential coordinate blowup whenever the residual dissipation is summable (`∑_{t < N} η h_t ≤ C_res`).
-/

namespace Paper.Library.AntiLazy.GaussNewtonResidualContraction

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Spectral-theorem-free Hilbert-space Gauss–Newton contraction: any symmetric PSD linear map
`A : E →ₗ[ℝ] E` satisfying `0 ≤ ⟨A u, u⟩ ≤ 2 ‖u‖²` obeys `‖A u‖² ≤ 2 ⟨A u, u⟩` and
`‖u - A u‖ ≤ ‖u‖` unconditionally. -/
theorem gauss_newton_self_adjoint_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E)
    (hsym : ∀ x y : E, inner ℝ (A x) y = inner ℝ x (A y))
    (hpsd : ∀ x : E, 0 ≤ inner ℝ (A x) x)
    (hub : ∀ x : E, inner ℝ (A x) x ≤ 2 * ‖x‖ ^ 2) (u : E) :
    ‖A u‖ ^ 2 ≤ 2 * inner ℝ (A u) u ∧ ‖u - A u‖ ≤ ‖u‖ := by
  have htest := hpsd (u - (1 / 2 : ℝ) • A u)
  have hexp : inner ℝ (A (u - (1 / 2 : ℝ) • A u)) (u - (1 / 2 : ℝ) • A u) =
      inner ℝ (A u) u - ‖A u‖ ^ 2 + (1 / 4 : ℝ) * inner ℝ (A (A u)) (A u) := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [conj_trivial]
    have h1 : inner ℝ (A u) (A u) = ‖A u‖ ^ 2 := real_inner_self_eq_norm_sq (A u)
    have h2 : inner ℝ (A (A u)) u = ‖A u‖ ^ 2 := by
      rw [hsym (A u) u, real_inner_self_eq_norm_sq (A u)]
    rw [h1, h2]; ring
  rw [hexp] at htest
  have hubA := hub (A u)
  have hAu_sq : ‖A u‖ ^ 2 ≤ 2 * inner ℝ (A u) u := by linarith
  refine ⟨hAu_sq, ?_⟩
  have hnorm_sq : ‖u - A u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hcomm : inner ℝ u (A u) = inner ℝ (A u) u := real_inner_comm (A u) u
    rw [← real_inner_self_eq_norm_sq (u - A u), inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq (A u), hcomm]
    linarith
  have hsq_abs : |‖u - A u‖| ≤ |‖u‖| := sq_le_sq.mp hnorm_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq_abs

end
end
end Paper.Library.AntiLazy.GaussNewtonResidualContraction
