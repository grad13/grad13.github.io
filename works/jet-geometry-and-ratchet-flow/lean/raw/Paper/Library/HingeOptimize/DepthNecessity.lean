module

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Paper.Library.HingeOptimize.DepthNecessity — Depth ODE & Spatial Gating Primitives

Reusable library lemmas supporting Monograph Chapter 12 (`DepthThreeSpatialGating`):
1. `hasDerivAt_exp_growth`, `hasDerivAt_blowup_power`:
   Exact Mathlib `HasDerivAt` verification of the shallow `L = 2` exponential ODE `u' = c u`
   and deep `L = p + 2 ≥ 3` finite-time blowup ODE `u' = c u^{p+1}`.
2. `deep_clamp_rpow_bound`:
   Uniform `O(u_init)` clamp `(u_init^(-p) - p c₁ t)^(-1/p) ≤ u_init (1 - ρ)^(-1/p)`.
3. `gated_head_row_energy_le`:
   Per-sample contractive rank-`d_U` head-block energy bound `≤ d_U * M_head²`.
-/

namespace Paper.Library.HingeOptimize.DepthNecessity

open Real

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Exact `HasDerivAt` verification for the shallow `L = 2` exponential ODE `u' = c u`. -/
lemma hasDerivAt_exp_growth (u_init c t : ℝ) :
    HasDerivAt (fun s => u_init * Real.exp (c * s)) (c * (u_init * Real.exp (c * t))) t := by
  have h1 : HasDerivAt (fun s => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 := (Real.hasDerivAt_exp (c * t)).comp t h1
  have h3 : HasDerivAt (fun s => u_init * Real.exp (c * s))
      (u_init * (Real.exp (c * t) * c)) t := h2.const_mul u_init
  convert h3 using 1
  ring

/-- Exact `HasDerivAt` verification for the deep `L = p + 2 ≥ 3` blowup ODE `u' = c u^{p+1}`. -/
lemma hasDerivAt_blowup_power {p : ℝ} (hp : p ≠ 0) (u_init c t : ℝ)
    (hpos : 0 < u_init ^ (-p) - p * c * t) :
    HasDerivAt (fun s => (u_init ^ (-p) - p * c * s) ^ (-(1 / p)))
      (c * ((u_init ^ (-p) - p * c * t) ^ (-(1 / p))) ^ (p + 1)) t := by
  have h1 : HasDerivAt (fun s => p * c * s) (p * c) t := by
    simpa using (hasDerivAt_id t).const_mul (p * c)
  have hlin : HasDerivAt (fun s => u_init ^ (-p) - p * c * s) (0 - p * c) t :=
    (hasDerivAt_const t (u_init ^ (-p))).sub h1
  have hpow := (Real.hasDerivAt_rpow_const (p := -(1 / p)) (Or.inl (ne_of_gt hpos))).comp t hlin
  have hpow' : HasDerivAt (fun s => (u_init ^ (-p) - p * c * s) ^ (-(1 / p)))
      (-(1 / p) * (u_init ^ (-p) - p * c * t) ^ (-(1 / p) - 1) * (0 - p * c)) t := hpow
  convert hpow' using 1
  rw [← Real.rpow_mul (le_of_lt hpos)]
  have hexp : -(1 / p) * (p + 1) = -(1 / p) - 1 := by field_simp [hp]; ring
  rw [hexp]
  field_simp [hp]
  ring

/-- Uniform `O(u_init)` deep clamp bound before coarse blowup time `p c₀ u_init^p t < 1`. -/
lemma deep_clamp_rpow_bound {c0 c1 u_init p t : ℝ}
    (hc1 : 0 < c1) (hc01 : c1 < c0) (hu : 0 < u_init) (hp : 0 < p)
    (hlt : p * c0 * u_init ^ p * t < 1) :
    let rho := c1 / c0
    0 < (1 - rho) * u_init ^ (-p) ∧
    (1 - rho) * u_init ^ (-p) < u_init ^ (-p) - p * c1 * t ∧
    (u_init ^ (-p) - p * c1 * t) ^ (-(1 / p)) ≤ u_init * (1 - rho) ^ (-(1 / p)) := by
  intro rho
  have hc0 : 0 < c0 := lt_trans hc1 hc01
  have hrho_pos : 0 < rho := div_pos hc1 hc0
  have hrho_lt : rho < 1 := (div_lt_one hc0).mpr hc01
  have h1m_pos : 0 < 1 - rho := by linarith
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

/-- Per-sample contractive rank-`d_U` head-block Frobenius energy bound `≤ d_U * M_head²`. -/
lemma gated_head_row_energy_le {E_in E_out : Type*}
    [NormedAddCommGroup E_in] [NormedSpace ℝ E_in]
    [NormedAddCommGroup E_out] [NormedSpace ℝ E_out]
    {d_U : ℕ} {M_head : ℝ} (J : E_in →L[ℝ] E_out) (v : Fin d_U → E_in)
    (hJ_op : ‖J‖ ≤ 1) (hv_bd : ∀ k, ‖v k‖ ≤ M_head) :
    ∑ k : Fin d_U, ‖J (v k)‖ ^ 2 ≤ (d_U : ℝ) * M_head ^ 2 := by
  have hle : ∑ k : Fin d_U, ‖J (v k)‖ ^ 2 ≤ ∑ _k : Fin d_U, M_head ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ‖J (v k)‖ ≤ ‖J‖ * ‖v k‖ := J.le_opNorm (v k)
    have h2 : ‖J‖ * ‖v k‖ ≤ 1 * M_head :=
      mul_le_mul hJ_op (hv_bd k) (norm_nonneg _) zero_le_one
    have h3 : ‖J (v k)‖ ≤ M_head := by linarith
    have h0 : 0 ≤ ‖J (v k)‖ := norm_nonneg _
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact hle

end
end
end Paper.Library.HingeOptimize.DepthNecessity
