module

public import Paper.HingeOptimize.HingeShared
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-!
# Paper.HingeOptimize.OrbitEquivarianceNoGo — Filtering Models at a Single Scale (Section 3)

Formalizes Theorem 3.1, Proposition 3.2, and Theorem 3.3:
1. **Linear / Fixed-Kernel No-Go (`theorem_3_1_linear_fixed_kernel_nogo`)**:
   Singular-fiber annihilation of `M_GN` and misalignment lower bound `|M_lin(q_perp, v)| = |ℓ'| ‖q_perp‖² > 0`.
2. **Weighted Disjoint-Support / Local Partition Trade-Off (`proposition_3_2_disjoint_partition_tradeoff`)**:
   Exact weighted variance identity `weightedVar p g = ∑ k, p k (1 - p k) ‖g k‖² ≥ (1 - p_max) γ²`.
3. **Chain-Rule Macro-Orbit Equivariance (`theorem_3_3_macro_orbit_equivariance`)**:
   Mathlib `HasFDerivAt.comp` derivation of Jacobian equivariance, covariant-label Cross-Hessian
   invariance under `(g, π, τ)`, and quotient-tube geometric energy compression `O(ε²)`.
-/

namespace Paper.HingeOptimize.OrbitEquivarianceNoGo

open Paper.HingeOptimize.HingeShared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 3.1 (Linear / Fixed-Kernel No-Go via Frozen Mixed Derivative `D_θ(D_x D_θΦ) = 0`)**:
For the scalar-output linear / fixed-kernel model `Φ_θ(x) = ⟨θ, ψ(x)⟩` with feature vector `ψ : E`
and fixed feature derivative `J_ψ : X →ₗ[ℝ] E`, define the true Cross-Hessian
`M_lin(θ, l', l'')(u, v) := l'' * ⟨u, ψ⟩ * ⟨θ, J_ψ v⟩ + l' * ⟨u, J_ψ v⟩`.
1. **Singular-fiber projection**: For every `u` with `⟨u, ψ⟩ = 0` (`u ∈ ker D_θΦ`), the Gauss–Newton
   term vanishes identically for *all* `θ`, leaving `M_lin(θ, l', l'')(u, v) = l' * ⟨u, J_ψ v⟩`
   (completely independent of `θ` except through the scalar slope `l'`).
2. **Misalignment lower bound**: Write `J_ψ v = α • ψ + q_perp` with `⟨q_perp, ψ⟩ = 0`
   (`q_perp = P_{ψ^⊥}(J_ψ v)`). Taking `u = q_perp` gives
   `M_lin(θ, l', l'')(q_perp, v) = l' * ‖q_perp‖^2`, so whenever `l' ≠ 0` and `q_perp ≠ 0`,
   `|M_lin(θ, l', l'')(q_perp, v)| = |l'| * ‖q_perp‖^2 > 0` uniformly for every `θ`. -/
theorem theorem_3_1_linear_fixed_kernel_nogo
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup X] [Module ℝ X]
    (psi : E) (J_psi : X →ₗ[ℝ] E) :
    let M_lin : E → ℝ → ℝ → E → X → ℝ := fun θ l' l'' u v =>
      l'' * @inner ℝ E _ u psi * @inner ℝ E _ θ (J_psi v) + l' * @inner ℝ E _ u (J_psi v)
    (∀ θ l' l'' u v, @inner ℝ E _ u psi = 0 →
      M_lin θ l' l'' u v = l' * @inner ℝ E _ u (J_psi v)) ∧
    (∀ θ l' l'' (v : X) (α : ℝ) (q_perp : E),
      J_psi v = α • psi + q_perp → @inner ℝ E _ q_perp psi = 0 →
      M_lin θ l' l'' q_perp v = l' * ‖q_perp‖ ^ 2 ∧
      (l' ≠ 0 → q_perp ≠ 0 → 0 < |M_lin θ l' l'' q_perp v|)) := by
  intro M_lin
  refine ⟨?_, ?_⟩
  · intro θ l' l'' u v horth
    dsimp [M_lin]
    rw [horth, mul_zero, zero_mul, zero_add]
  · intro θ l' l'' v α q_perp hdecomp horth
    have hinner : @inner ℝ E _ q_perp (J_psi v) = ‖q_perp‖ ^ 2 := by
      rw [hdecomp, inner_add_right, real_inner_smul_right, horth, mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
    have heq : M_lin θ l' l'' q_perp v = l' * ‖q_perp‖ ^ 2 := by
      dsimp [M_lin]
      rw [horth, mul_zero, zero_mul, zero_add, hinner]
    refine ⟨heq, fun hl' hq => ?_⟩
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ‖q_perp‖)]
    exact mul_pos (abs_pos.mpr hl') (sq_pos_of_pos (norm_pos_iff.mpr hq))

/-- **Proposition 3.2 (Weighted Disjoint-Support / Local Partition Trade-Off)**:
For leaf probabilities `p : Fin m → ℝ` (`p k ≥ 0`, `∑ k, p k = 1`) and pairwise orthogonal
leaf gradients (`i ≠ j → ⟨g i, g j⟩ = 0`):
1. `weightedVar p g = ∑ k, p k * (1 - p k) * ‖g k‖²`.
2. If `p k ≤ p_max` and `γ ≤ ‖g k‖` (`γ ≥ 0`), then `(1 - p_max) * γ² ≤ weightedVar p g`. -/
theorem proposition_3_2_disjoint_partition_tradeoff
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (g : Fin m → E) (p_max γ : ℝ)
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin m, p k = 1)
    (hp_le : ∀ k, p k ≤ p_max) (hγ : 0 ≤ γ)
    (horth : ∀ i j : Fin m, i ≠ j → @inner ℝ E _ (g i) (g j) = 0)
    (hnorm : ∀ k : Fin m, γ ≤ ‖g k‖) :
    weightedVar p g = ∑ k : Fin m, p k * (1 - p k) * ‖g k‖ ^ 2 ∧
    (1 - p_max) * γ ^ 2 ≤ weightedVar p g := by
  set μ : E := weightedMean p g
  -- Step 1: ‖μ‖^2 = ∑ k, (p k)^2 * ‖g k‖^2
  have hμ_sq : ‖μ‖ ^ 2 = ∑ k : Fin m, (p k) ^ 2 * ‖g k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change @inner ℝ E _ (∑ i, p i • g i) (∑ j, p j • g j) = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, horth i j (Ne.symm hji), mul_zero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- Step 2: weightedVar p g = ∑ k, p k * ‖g k‖^2 - ‖μ‖^2
  have hvar : weightedVar p g = (∑ k : Fin m, p k * ‖g k‖ ^ 2) - ‖μ‖ ^ 2 := by
    unfold weightedVar
    change ∑ k : Fin m, p k * ‖g k - μ‖ ^ 2 = _
    have hterm : ∀ k : Fin m,
        p k * ‖g k - μ‖ ^ 2 =
          p k * ‖g k‖ ^ 2 - 2 * @inner ℝ E _ (p k • g k) μ + p k * ‖μ‖ ^ 2 := by
      intro k
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, ← Finset.sum_mul, hp_sum, one_mul]
    have hinner_μ : @inner ℝ E _ (∑ k : Fin m, p k • g k) μ = ‖μ‖ ^ 2 :=
      real_inner_self_eq_norm_sq μ
    linarith
  have hid : weightedVar p g = ∑ k : Fin m, p k * (1 - p k) * ‖g k‖ ^ 2 := by
    rw [hvar, hμ_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : (1 - p_max) * γ ^ 2 = ∑ k : Fin m, p k * ((1 - p_max) * γ ^ 2) := by
    rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [h1]
  refine Finset.sum_le_sum fun k _ => ?_
  have hpk_le1 : p k ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hp_nonneg j) (Finset.mem_univ k)
    linarith
  have h1m : 1 - p_max ≤ 1 - p k := by linarith [hp_le k]
  have h1m_nonneg : 0 ≤ 1 - p k := by linarith
  have hγ_sq : γ ^ 2 ≤ ‖g k‖ ^ 2 := by nlinarith [hnorm k]
  have hstep1 : (1 - p_max) * γ ^ 2 ≤ (1 - p k) * γ ^ 2 :=
    mul_le_mul_of_nonneg_right h1m (sq_nonneg γ)
  have hstep2 : (1 - p k) * γ ^ 2 ≤ (1 - p k) * ‖g k‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hγ_sq h1m_nonneg
  have hmul := mul_le_mul_of_nonneg_left (le_trans hstep1 hstep2) (hp_nonneg k)
  linarith [show p k * (1 - p k) * ‖g k‖ ^ 2 = p k * ((1 - p k) * ‖g k‖ ^ 2) by ring]

/-- **Theorem 3.3 (Chain-Rule Equivariance, Covariant Labels, and Quotient-Tube Compression)**:
1. **Chain-rule derivation of Jacobian equivariance (via Mathlib `HasFDerivAt.comp`)**:
   If a map `Φ : X → F` satisfies 0th-order equivariance `∀ z, Φ (g z) = π (Φ z)` for continuous
   linear equivalences `g : X ≃L[ℝ] X` and `π : F ≃L[ℝ] F`, then its Fréchet derivatives at `x`
   and `g x` automatically satisfy `D_gx (g v) = π (D_x v)` for every tangent `v`.
2. **Covariant-label Cross-Hessian invariance**: Under `Dℓ_{τy} (π z) = Dℓ_y z` and
   `D²ℓ_{τy} (π z₁) (π z₂) = D²ℓ_y z₁ z₂`, equivariant Jacobians yield
   `M(θ, gx, τy)(u, g v) = M(θ, x, y)(u, v)`.
3. **Quotient-tube geometric energy compression**: If an equivariant quotient reduces pairwise
   transverse distances on an orbit tube to `d_quot i j ≤ ε` (`ε ≥ 0`), then
   `geomEnergy W d_quot ≤ (ε^2 / 2) * ∑ i, ∑ j, W i j`. -/
theorem theorem_3_3_macro_orbit_equivariance
    {n : ℕ} {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : X → F) (x : X) (D_x D_gx : X →L[ℝ] F)
    (g : X ≃L[ℝ] X) (π : F ≃L[ℝ] F)
    (Dtheta_x Dtheta_gx : E →ₗ[ℝ] F) (D2mix_x D2mix_gx : E →ₗ[ℝ] X →ₗ[ℝ] F)
    (D2l_y D2l_τy : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Dl_y Dl_τy : F →ₗ[ℝ] ℝ)
    (hDl_inv : ∀ z : F, Dl_τy (π z) = Dl_y z)
    (hD2l_inv : ∀ z₁ z₂ : F, D2l_τy (π z₁) (π z₂) = D2l_y z₁ z₂) :
    ((∀ z, Φ (g z) = π (Φ z)) →
      HasFDerivAt Φ D_x x → HasFDerivAt Φ D_gx (g x) →
      ∀ v : X, D_gx (g v) = π (D_x v)) ∧
    ((∀ u, Dtheta_gx u = π (Dtheta_x u)) →
     (∀ v, D_gx (g v) = π (D_x v)) →
     (∀ u v, D2mix_gx u (g v) = π (D2mix_x u v)) →
      ∀ u v, crossHessian Dtheta_gx D_gx.toLinearMap D2mix_gx D2l_τy Dl_τy u (g v) =
        crossHessian Dtheta_x D_x.toLinearMap D2mix_x D2l_y Dl_y u v) ∧
    (∀ (W d_quot : Fin n → Fin n → ℝ) (ε : ℝ),
      0 ≤ ε → (∀ i j, 0 ≤ W i j) → (∀ i j, 0 ≤ d_quot i j) →
      (∀ i j, d_quot i j ≤ ε) →
      geomEnergy W d_quot ≤ (ε ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq hDx hDgx v
    have hL : HasFDerivAt (fun z => Φ (g z)) (D_gx.comp g.toContinuousLinearMap) x :=
      hDgx.comp x g.toContinuousLinearMap.hasFDerivAt
    have hR : HasFDerivAt (fun z => π (Φ z)) (π.toContinuousLinearMap.comp D_x) x :=
      π.toContinuousLinearMap.hasFDerivAt.comp x hDx
    have hfun : (fun z => Φ (g z)) = (fun z => π (Φ z)) := funext heq
    rw [hfun] at hL
    have heq_fderiv := hL.unique hR
    exact congrArg (fun L => L v) heq_fderiv
  · intro hDt hDx hMix u v
    unfold crossHessian crossHessianGN crossHessianMix
    change D2l_τy (Dtheta_gx u) (D_gx (g v)) + Dl_τy (D2mix_gx u (g v)) =
      D2l_y (Dtheta_x u) (D_x v) + Dl_y (D2mix_x u v)
    rw [hDt u, hDx v, hMix u v, hD2l_inv, hDl_inv]
  · intro W d_quot ε hε hW hd hle
    unfold geomEnergy
    have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * (d_quot i j) ^ 2 ≤
        ε ^ 2 * ∑ i : Fin n, ∑ j : Fin n, W i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsq : (d_quot i j) ^ 2 ≤ ε ^ 2 := by nlinarith [hd i j, hle i j]
      have hmul := mul_le_mul_of_nonneg_left hsq (hW i j)
      linarith [show ε ^ 2 * W i j = W i j * ε ^ 2 by ring]
    linarith

end
end
end Paper.HingeOptimize.OrbitEquivarianceNoGo
