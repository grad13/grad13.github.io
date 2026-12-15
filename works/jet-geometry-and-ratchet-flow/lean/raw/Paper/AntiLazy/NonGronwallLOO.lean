module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Paper.AntiLazy.NonGronwallLOO — Gauss–Newton Contraction & Horizon-Free Leave-One-Out Stability

Spectral-theorem-free Hilbert-space formalization of the Leave-One-Out non-Gronwall mechanism
(0 `sorry`, 0 `admit`, 0 MVT, standard 3 axioms only):
1. **Self-Adjoint Gauss–Newton Contraction (`gauss_newton_self_adjoint_contraction`)**:
   For any symmetric positive-semidefinite linear operator `A : E →ₗ[ℝ] E` on a real inner product
   space `E` satisfying `0 ≤ ⟨A u, u⟩ ≤ 2 ‖u‖²`, evaluating `0 ≤ ⟨A(u - (1/2) A u), u - (1/2) A u⟩`
   yields `‖A u‖² ≤ 2 ⟨A u, u⟩` and `‖u - A u‖ ≤ ‖u‖` without invoking any spectral decomposition.
2. **Horizon-Free Non-Gronwall Leave-One-Out Perturbation Stability
   (`prop_P7_gauss_newton_contraction_and_nongronwall_loo`)**:
   Splitting each step difference Jacobian into a contractive Gauss–Newton component
   `0 ⪯ η G_t^GN ⪯ 2 I` and a residual Cross-Hessian `‖H_t^res v‖ ≤ h_t ‖v‖` eliminates naive
   `e^{c N}` coordinate Gronwall blowup whenever `∑_{t < N} η h_t ≤ C_res`.
-/

namespace Paper.AntiLazy.NonGronwallLOO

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

/-- **Horizon-Free Non-Gronwall Leave-One-Out Perturbation Stability**:
Splitting each step difference operator into a contractive Gauss–Newton component
`0 ⪯ η G_t^GN ⪯ 2 I` and a Cross-Hessian residual `‖H_t^res v‖ ≤ h_t ‖v‖` bounds the finite-step
perturbation across any horizon `N` by `exp(C_res) (‖Δ 0‖ + ∑_{t < N} ‖ξ t‖)` whenever
`∑_{t < N} η h_t ≤ C_res`. -/
theorem prop_P7_gauss_newton_contraction_and_nongronwall_loo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G_GN H_res : ℕ → (E →ₗ[ℝ] E)) (ξ Δ : ℕ → E) (η : ℝ) (h : ℕ → ℝ)
    (hη : 0 ≤ η)
    (hsym : ∀ t x y, inner ℝ (G_GN t x) y = inner ℝ x (G_GN t y))
    (hpsd : ∀ t x, 0 ≤ inner ℝ (G_GN t x) x)
    (hub : ∀ t x, η * inner ℝ (G_GN t x) x ≤ 2 * ‖x‖ ^ 2)
    (hres : ∀ t x, ‖H_res t x‖ ≤ h t * ‖x‖)
    (hh_nn : ∀ t, 0 ≤ h t)
    (hstep : ∀ t, Δ (t + 1) = (Δ t - η • G_GN t (Δ t)) - η • H_res t (Δ t) + ξ t) :
    (∀ t, ‖Δ (t + 1)‖ ≤ Real.exp (η * h t) * ‖Δ t‖ + ‖ξ t‖) ∧
    (∀ (N : ℕ) (C_res : ℝ),
      ∑ t ∈ Finset.range N, η * h t ≤ C_res →
      ‖Δ N‖ ≤ Real.exp C_res * (‖Δ 0‖ + ∑ t ∈ Finset.range N, ‖ξ t‖)) := by
  have hone : ∀ t : ℕ, ‖Δ (t + 1)‖ ≤ Real.exp (η * h t) * ‖Δ t‖ + ‖ξ t‖ := by
    intro t
    have hgn : ‖Δ t - η • G_GN t (Δ t)‖ ≤ ‖Δ t‖ := by
      have hgn' : ‖Δ t - (η • G_GN t) (Δ t)‖ ≤ ‖Δ t‖ := by
        refine (gauss_newton_self_adjoint_contraction (η • G_GN t) ?_ ?_ ?_ (Δ t)).2
        · intro x y; simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
            conj_trivial, hsym t x y]
        · intro x; simp only [LinearMap.smul_apply, inner_smul_left, conj_trivial]
          exact mul_nonneg hη (hpsd t x)
        · intro x; simp only [LinearMap.smul_apply, inner_smul_left, conj_trivial]
          exact hub t x
      simpa only [LinearMap.smul_apply] using hgn'
    have hsmul : ‖η • H_res t (Δ t)‖ ≤ η * (h t * ‖Δ t‖) := by
      rw [norm_smul, Real.norm_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left (hres t (Δ t)) hη
    have h1 : ‖(Δ t - η • G_GN t (Δ t)) - η • H_res t (Δ t)‖ ≤ (η * h t + 1) * ‖Δ t‖ := by
      have hsub := norm_sub_le (Δ t - η • G_GN t (Δ t)) (η • H_res t (Δ t))
      linarith
    have hexp : (η * h t + 1) * ‖Δ t‖ ≤ Real.exp (η * h t) * ‖Δ t‖ :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (η * h t)) (norm_nonneg _)
    rw [hstep t]
    have hadd := norm_add_le ((Δ t - η • G_GN t (Δ t)) - η • H_res t (Δ t)) (ξ t)
    linarith
  refine ⟨hone, ?_⟩
  have hind : ∀ N : ℕ,
      ‖Δ N‖ ≤ Real.exp (∑ t ∈ Finset.range N, η * h t) *
        (‖Δ 0‖ + ∑ t ∈ Finset.range N, ‖ξ t‖) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h_et_ge1 : 1 ≤ Real.exp (η * h k) :=
        Real.one_le_exp (mul_nonneg hη (hh_nn k))
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range k, η * h t :=
        Finset.sum_nonneg fun t _ => mul_nonneg hη (hh_nn t)
      have h_esum_ge1 : 1 ≤ Real.exp (∑ t ∈ Finset.range k, η * h t) :=
        Real.one_le_exp hsum_nn
      have hprod_ge1 : 1 ≤ Real.exp (∑ t ∈ Finset.range k, η * h t) * Real.exp (η * h k) :=
        one_le_mul_of_one_le_of_one_le h_esum_ge1 h_et_ge1
      have hmul_ih : Real.exp (η * h k) * ‖Δ k‖ ≤
          Real.exp (η * h k) *
            (Real.exp (∑ t ∈ Finset.range k, η * h t) *
              (‖Δ 0‖ + ∑ t ∈ Finset.range k, ‖ξ t‖)) :=
        mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
      have hmul_xi : ‖ξ k‖ ≤
          (Real.exp (∑ t ∈ Finset.range k, η * h t) * Real.exp (η * h k)) * ‖ξ k‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod_ge1 (norm_nonneg (ξ k))
      have hstep_k := hone k
      linarith
  intro N C_res hCres
  exact le_trans (hind N) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hCres)
    (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)))

end
end
end Paper.AntiLazy.NonGronwallLOO
