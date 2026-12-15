module

public import Paper.HingeOptimize.HingeShared
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Paper.HingeOptimize.DepthNecessity — Multiscale Hierarchies Demand Depth `L ≥ 3` (Section 4)

Formalizes Theorems 4.1 and 4.2:
1. **Shallow `L = 2` Leakage vs. Deep `L ≥ 3` Uniform `O(u_init)` Clamp
   (`theorem_4_1_shallow_leakage_vs_deep_clamp`)**:
   Mathlib `HasDerivAt` verification of `u' = c u` (`L = 2`) and `u' = c u^{p+1}` (`L = p + 2 ≥ 3`),
   exact `L = 2` power-law leakage `Γ^ρ u_init^{1-ρ}`, and uniform `L ≥ 3` clamp
   `u₁(t) ≤ u_init (1 - ρ)^{-1/p}`.
2. **Head-Block Compact-Support Spatial Gating & Low-Rank Trunk Compression
   (`theorem_4_2_head_block_gating_compression`)**:
   Operator-norm contraction and strict joint compression factor `p_U (d_U / d) < 1`
   on expected head-block Cross-Hessian Frobenius energy.
-/

namespace Paper.HingeOptimize.DepthNecessity

open Real

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 4.1 (ODE-Verified Shallow `L=2` Leakage vs. Deep `L ≥ 3` Uniform `O(u_init)` Clamp)**:
Let `0 < c₁ < c₀`, `ρ := c₁ / c₀ ∈ (0, 1)`, `0 < u_init < Γ`, and `p := L - 2 ≥ 1`.
1. **Exact ODE verification (via Mathlib `HasDerivAt`)**:
   - `u(t) = u_init * exp(c * t)` satisfies `u'(t) = c * u(t)` (`L = 2`).
   - `u(t) = (u_init^(-p) - p * c * t)^(-1/p)` satisfies `u'(t) = c * u(t)^(p + 1)` (`L = p + 2 ≥ 3`).
2. **Shallow `L = 2` power-law leakage**: At `T₀ := (1/c₀) * log (Γ / u_init)`,
   `u_init * exp (c₀ * T₀) = Γ` and `u_init * exp (c₁ * T₀) = Γ ^ ρ * u_init ^ (1 - ρ)`.
3. **Deep `L ≥ 3` uniform `O(u_init)` clamp**: For all `t ≥ 0` with `p * c₀ * u_init ^ p * t < 1`,
   `0 < (1 - ρ) * u_init ^ (-p) < u_init ^ (-p) - p * c₁ * t` and
   `(u_init ^ (-p) - p * c₁ * t) ^ (-(1 / p)) ≤ u_init * (1 - ρ) ^ (-(1 / p))`. -/
theorem theorem_4_1_shallow_leakage_vs_deep_clamp
    (c0 c1 u_init Gamma p : ℝ)
    (hc1 : 0 < c1) (hc01 : c1 < c0) (hu : 0 < u_init) (hG : u_init < Gamma) (hp : 1 ≤ p) :
    let rho := c1 / c0
    let T0 := (1 / c0) * Real.log (Gamma / u_init)
    (∀ c t : ℝ, HasDerivAt (fun s => u_init * Real.exp (c * s))
      (c * (u_init * Real.exp (c * t))) t) ∧
    (∀ c t : ℝ, 0 < u_init ^ (-p) - p * c * t →
      HasDerivAt (fun s => (u_init ^ (-p) - p * c * s) ^ (-(1 / p)))
        (c * ((u_init ^ (-p) - p * c * t) ^ (-(1 / p))) ^ (p + 1)) t) ∧
    (0 < rho ∧ rho < 1) ∧
    (u_init * Real.exp (c0 * T0) = Gamma ∧
      u_init * Real.exp (c1 * T0) = Gamma ^ rho * u_init ^ (1 - rho)) ∧
    (∀ t : ℝ, 0 ≤ t → p * c0 * u_init ^ p * t < 1 →
      0 < (1 - rho) * u_init ^ (-p) ∧
      (1 - rho) * u_init ^ (-p) < u_init ^ (-p) - p * c1 * t ∧
      (u_init ^ (-p) - p * c1 * t) ^ (-(1 / p)) ≤ u_init * (1 - rho) ^ (-(1 / p))) := by
  intro rho T0
  have hc0 : 0 < c0 := lt_trans hc1 hc01
  have hGamma : 0 < Gamma := lt_trans hu hG
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hrho_pos : 0 < rho := div_pos hc1 hc0
  have hrho_lt : rho < 1 := (div_lt_one hc0).mpr hc01
  have h1m_pos : 0 < 1 - rho := by linarith
  refine ⟨?_, ?_, ⟨hrho_pos, hrho_lt⟩, ?_, ?_⟩
  · intro c t
    have h1 : HasDerivAt (fun s => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 := (Real.hasDerivAt_exp (c * t)).comp t h1
    have h3 : HasDerivAt (fun s => u_init * Real.exp (c * s))
        (u_init * (Real.exp (c * t) * c)) t := h2.const_mul u_init
    convert h3 using 1
    ring
  · intro c t hpos
    have h1 : HasDerivAt (fun s => p * c * s) (p * c) t := by
      simpa using (hasDerivAt_id t).const_mul (p * c)
    have hlin : HasDerivAt (fun s => u_init ^ (-p) - p * c * s) (0 - p * c) t :=
      (hasDerivAt_const t (u_init ^ (-p))).sub h1
    have hpow := (Real.hasDerivAt_rpow_const (p := -(1 / p)) (Or.inl (ne_of_gt hpos))).comp t hlin
    have hpow' : HasDerivAt (fun s => (u_init ^ (-p) - p * c * s) ^ (-(1 / p)))
        (-(1 / p) * (u_init ^ (-p) - p * c * t) ^ (-(1 / p) - 1) * (0 - p * c)) t := hpow
    convert hpow' using 1
    rw [← Real.rpow_mul (le_of_lt hpos)]
    have hexp : -(1 / p) * (p + 1) = -(1 / p) - 1 := by field_simp [hp_ne]; ring
    rw [hexp]
    field_simp [hp_ne]
    ring
  · have hT0_c0 : c0 * T0 = Real.log (Gamma / u_init) := by
      dsimp [T0]; field_simp
    have hcoarse : u_init * Real.exp (c0 * T0) = Gamma := by
      rw [hT0_c0, Real.exp_log (div_pos hGamma hu)]
      field_simp
    have hT0_c1 : c1 * T0 = rho * Real.log (Gamma / u_init) := by
      dsimp [T0, rho]; field_simp
    have hfine : u_init * Real.exp (c1 * T0) = Gamma ^ rho * u_init ^ (1 - rho) := by
      rw [hT0_c1, mul_comm rho _, ← Real.rpow_def_of_pos (div_pos hGamma hu)]
      rw [Real.div_rpow (le_of_lt hGamma) (le_of_lt hu)]
      have h1 : u_init * (Gamma ^ rho / u_init ^ rho) = Gamma ^ rho * (u_init / u_init ^ rho) := by
        ring
      rw [h1]
      congr 1
      rw [Real.rpow_sub hu, Real.rpow_one]
    exact ⟨hcoarse, hfine⟩
  · intro t ht hlt
    have hup : 0 < u_init ^ p := Real.rpow_pos_of_pos hu p
    have huneg : 0 < u_init ^ (-p) := Real.rpow_pos_of_pos hu (-p)
    have hprod : u_init ^ p * u_init ^ (-p) = 1 := by
      rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
    have hpc0t : p * c0 * t < u_init ^ (-p) := by
      have h1 : (p * c0 * u_init ^ p * t) * u_init ^ (-p) < 1 * u_init ^ (-p) :=
        mul_lt_mul_of_pos_right hlt huneg
      have h2 : (p * c0 * u_init ^ p * t) * u_init ^ (-p) =
          p * c0 * t * (u_init ^ p * u_init ^ (-p)) := by ring
      rw [h2, hprod, mul_one, one_mul] at h1
      exact h1
    have hpc1t : p * c1 * t < rho * u_init ^ (-p) := by
      have h1 : p * c1 * t = rho * (p * c0 * t) := by
        dsimp [rho]; field_simp
      rw [h1]
      exact mul_lt_mul_of_pos_left hpc0t hrho_pos
    have hpos_lhs : 0 < (1 - rho) * u_init ^ (-p) := mul_pos h1m_pos huneg
    have hgt : (1 - rho) * u_init ^ (-p) < u_init ^ (-p) - p * c1 * t := by linarith
    refine ⟨hpos_lhs, hgt, ?_⟩
    have hinv_le : (u_init ^ (-p) - p * c1 * t) ^ (-(1 / p)) ≤
        ((1 - rho) * u_init ^ (-p)) ^ (-(1 / p)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt hpos_lhs)]
      have hpow_pos : 0 < ((1 - rho) * u_init ^ (-p)) ^ (1 / p) :=
        Real.rpow_pos_of_pos hpos_lhs (1 / p)
      have hpow_le : ((1 - rho) * u_init ^ (-p)) ^ (1 / p) ≤
          (u_init ^ (-p) - p * c1 * t) ^ (1 / p) :=
        Real.rpow_le_rpow (le_of_lt hpos_lhs) (le_of_lt hgt) (by positivity)
      exact (inv_le_inv₀ (lt_of_lt_of_le hpow_pos hpow_le) hpow_pos).mpr hpow_le
    have hsimp : ((1 - rho) * u_init ^ (-p)) ^ (-(1 / p)) =
        u_init * (1 - rho) ^ (-(1 / p)) := by
      rw [Real.mul_rpow (le_of_lt h1m_pos) (le_of_lt huneg)]
      rw [← Real.rpow_mul (le_of_lt hu)]
      have hexp : (-p) * -(1 / p) = 1 := by field_simp
      rw [hexp, Real.rpow_one, mul_comm]
    linarith

/-- **Theorem 4.2 (Head-Block Compact-Support Spatial Gating & Low-Rank Trunk Compression)**:
For a composite network `Φ = g ∘ h` on ambient input space (`dim = d ≥ 2`) with rank-`d_U`
contractive spatially gated trunk (`1 ≤ d_U < d`, `‖J_h i‖ ≤ 1` on `i ∈ U`, `J_h i = 0` on `i ∉ U`,
valley mass `p_U = ∑_{i ∈ U} p_i < 1`) and head columns bounded by `M_head`:
expected head-block Frobenius energy obeys `≤ p_U (d_U / d) (d M_head²) < d M_head²`. -/
theorem theorem_4_2_head_block_gating_compression
    {n : ℕ} {E_in E_out : Type*}
    [NormedAddCommGroup E_in] [NormedSpace ℝ E_in]
    [NormedAddCommGroup E_out] [NormedSpace ℝ E_out]
    (d d_U : ℕ) (M_head : ℝ)
    (U : Finset (Fin n)) (p : Fin n → ℝ)
    (J_h : Fin n → E_in →L[ℝ] E_out)
    (v : Fin n → Fin d_U → E_in)
    (hdU_pos : 1 ≤ d_U) (hdU_lt : d_U < d) (hM : 0 < M_head)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hJ_op : ∀ i ∈ U, ‖J_h i‖ ≤ 1)
    (hJ_supp : ∀ i ∉ U, J_h i = 0)
    (hv_bd : ∀ i k, ‖v i k‖ ≤ M_head)
    (hpU_lt : ∑ i ∈ U, p i < 1) :
    let p_U := ∑ i ∈ U, p i
    let E_head_gated := ∑ i : Fin n, p i * ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2
    let E_ambient := (d : ℝ) * M_head ^ 2
    (∀ i ∉ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 = 0) ∧
    (∀ i ∈ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 ≤ (d_U : ℝ) * M_head ^ 2) ∧
    E_head_gated ≤ p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient ∧
    p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient < E_ambient := by
  intro p_U E_head_gated E_ambient
  have hdU_r : (0 : ℝ) < (d_U : ℝ) := by exact_mod_cast (by omega : 0 < d_U)
  have hd_r : (d_U : ℝ) < (d : ℝ) := by exact_mod_cast hdU_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans hdU_r hd_r
  have hM_sq : 0 < M_head ^ 2 := sq_pos_of_pos hM
  have hpU_nonneg : 0 ≤ p_U := Finset.sum_nonneg fun i _ => hp_nonneg i
  have hzero : ∀ i ∉ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hJ_supp i hi, zero_apply, norm_zero, sq, mul_zero]
  have hin : ∀ i ∈ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 ≤ (d_U : ℝ) * M_head ^ 2 := by
    intro i hi
    have hle : ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 ≤ ∑ _k : Fin d_U, M_head ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : ‖(J_h i) (v i k)‖ ≤ ‖J_h i‖ * ‖v i k‖ := (J_h i).le_opNorm (v i k)
      have h2 : ‖J_h i‖ * ‖v i k‖ ≤ 1 * M_head :=
        mul_le_mul (hJ_op i hi) (hv_bd i k) (norm_nonneg _) zero_le_one
      have h3 : ‖(J_h i) (v i k)‖ ≤ M_head := by linarith
      have h0 : 0 ≤ ‖(J_h i) (v i k)‖ := norm_nonneg _
      nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    exact hle
  have hgated_le : E_head_gated ≤ p_U * ((d_U : ℝ) * M_head ^ 2) := by
    dsimp [E_head_gated, p_U]
    rw [Finset.sum_mul]
    calc ∑ i : Fin n, p i * ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2
        = ∑ i ∈ U, p i * ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ U) fun i _ hi => ?_
          rw [hzero i hi, mul_zero]
      _ ≤ ∑ i ∈ U, p i * ((d_U : ℝ) * M_head ^ 2) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hin i hi) (hp_nonneg i)
  have heq_fac : p_U * ((d_U : ℝ) * M_head ^ 2) = p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient := by
    dsimp [E_ambient]; field_simp [ne_of_gt hd_pos]
  have hstrict : p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient < E_ambient := by
    have hAmb_pos : 0 < E_ambient := mul_pos hd_pos hM_sq
    have hrat_lt1 : (d_U : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hd_r
    have hrat_pos : 0 < (d_U : ℝ) / (d : ℝ) := div_pos hdU_r hd_pos
    have hprod_lt1 : p_U * ((d_U : ℝ) / (d : ℝ)) < 1 := by nlinarith
    nlinarith
  exact ⟨hzero, hin, by linarith, hstrict⟩

end
end
end Paper.HingeOptimize.DepthNecessity
