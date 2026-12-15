module

public import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Paper.DeepClosure.RMSNormBulkTransfer — Pre-Layer RMSNorm Algebra, `Markov-IPR` & Planted-Row No-Go

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, `0` MVT, `0` FTC-2,
`0-P10`, standard 3 axioms only):
1. `rmsnorm_step_secant_eq` (Vector 3 Proposition B0(2)): exact MVT-free Pre-Layer RMSNorm
   (`ε = 0`) finite-step secant identity.
2. `rmsnorm_euler_orthogonality` (Vector 3 Proposition B0(3)): exact single-sample Euler
   orthogonality `⟨z_ℓ(x_a), p_ℓ(x_a)⟩ = 0` at `ε = 0`.
3. `markov_ipr_bulk_unsaturation_floor` (Vector 3 Theorem B1): `Markov-IPR` bulk-unsaturation
   energy transfer bounding `∑ (d_j v_j)²` and `∑ d_j v_j²` without any `ℓ_∞` ceiling.
4. `rmsnorm_planted_row_nogo` (Vector 3 Theorem B2 / `T2.3a-RMSNorm`): constructive finite-width
   Planted-Row No-Go showing a single normal-norm planted row forces
   `|ẑ_{j*}| ≥ γ √(m / (2 - 1/m))` and `IPR(ẑ) ≥ 1/4`.
-/

namespace Paper.DeepClosure

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pre-Layer RMSNorm Step Secant & Single-Sample Euler Orthogonality (`Prop B0`) -/

/-- Proposition B0(2): Exact MVT-free Pre-Layer RMSNorm (`eps = 0`) step secant (`0-P10`). -/
theorem rmsnorm_step_secant_eq {m : ℕ} (γ : ℝ) (z zp : Fin m → ℝ)
    (hz : ∑ j, z j ^ 2 ≠ 0) (hzp : ∑ j, zp j ^ 2 ≠ 0) :
    let nz := Real.sqrt (∑ j, z j ^ 2)
    let nzp := Real.sqrt (∑ j, zp j ^ 2)
    let zhat := fun j => γ * Real.sqrt m * z j / nz
    let zhatp := fun j => γ * Real.sqrt m * zp j / nzp
    let dot := ∑ j, (z j + zp j) * (zp j - z j)
    ∀ j, zhatp j - zhat j =
      γ * Real.sqrt m / nzp * ((zp j - z j) - z j * dot / (nz * (nz + nzp))) := by
  intro nz nzp zhat zhatp dot j
  have hSz_pos : 0 < ∑ k, z k ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hz)
  have hSzp_pos : 0 < ∑ k, zp k ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hzp)
  have hnz_pos : 0 < nz := Real.sqrt_pos.mpr hSz_pos
  have hnzp_pos : 0 < nzp := Real.sqrt_pos.mpr hSzp_pos
  have hsum_pos : 0 < nz + nzp := add_pos hnz_pos hnzp_pos
  have hdot : dot = nzp ^ 2 - nz ^ 2 := by
    dsimp [dot, nz, nzp]
    rw [Real.sq_sqrt hSzp_pos.le, Real.sq_sqrt hSz_pos.le, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  dsimp [zhat, zhatp]
  rw [hdot]
  field_simp [hnz_pos.ne', hnzp_pos.ne', hsum_pos.ne']
  ring

/-- Proposition B0(3): Exact Euler orthogonality `⟨z_ℓ(x_a), p_ℓ(x_a)⟩ = 0` at `eps = 0`. -/
theorem rmsnorm_euler_orthogonality {m : ℕ} (γ : ℝ) (z q : Fin m → ℝ) (hz : ∑ j, z j ^ 2 ≠ 0) :
    let nz2 := ∑ j, z j ^ 2
    let r := Real.sqrt (nz2 / m)
    let p : Fin m → ℝ := fun j =>
      (γ / r) * (q j - z j * (∑ k, z k * q k) / nz2)
    ∑ j, z j * p j = 0 := by
  intro nz2 r p
  have hpt : ∀ j : Fin m, z j * p j =
      (γ / r) * (z j * q j - z j ^ 2 * ((∑ k, z k * q k) / nz2)) := fun j => by
    dsimp [p]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (γ / r) * ((∑ x, z x * q x) - nz2 * ((∑ k, z k * q k) / nz2)) = 0
  rw [mul_div_cancel₀ _ hz, sub_self, mul_zero]

/-! ## Section 2 — `Markov-IPR` Bulk-Unsaturation Energy Transfer (`Theorem B1`) -/

private lemma cosh_le_cosh_of_abs_le_exp {x y : ℝ} (h : |x| ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hexp1 : 1 ≤ Real.exp (y - x) := Real.one_le_exp (by linarith)
  have hexp2 : 1 ≤ Real.exp (y + x) := Real.one_le_exp (by linarith)
  have hid : 2 * (Real.cosh y - Real.cosh x) =
      Real.exp (-y) * (Real.exp (y - x) - 1) * (Real.exp (y + x) - 1) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have ha : Real.exp (-y) * Real.exp (y - x) * Real.exp (y + x) = Real.exp y := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-y) * Real.exp (y - x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc : Real.exp (-y) * Real.exp (y + x) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hnn : 0 ≤ Real.exp (-y) * (Real.exp (y - x) - 1) * (Real.exp (y + x) - 1) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by linarith)
  linarith

/-- Theorem B1: Markov–IPR Bulk-Unsaturation Energy Transfer (`0-P10`). -/
theorem markov_ipr_bulk_unsaturation_floor {m : ℕ} (hm : 0 < m)
    (zhat v : Fin m → ℝ) (γ K4 Z0 : ℝ)
    (hγ : 0 < γ) (hK4 : 1 ≤ K4) (hZ0 : γ * Real.sqrt K4 < Z0)
    (hz_norm : ∑ j, zhat j ^ 2 ≤ γ ^ 2 * m)
    (hv_nz : 0 < ∑ j, v j ^ 2)
    (hv_ipr : ∑ j, v j ^ 4 ≤ (K4 / m) * (∑ j, v j ^ 2) ^ 2) :
    let d : Fin m → ℝ := fun j => 1 - Real.tanh (zhat j) ^ 2
    (1 / Real.cosh Z0 ^ 4) * (1 - γ * Real.sqrt K4 / Z0) * (∑ j, v j ^ 2) ≤
      ∑ j, (d j * v j) ^ 2 ∧
    (1 / Real.cosh Z0 ^ 2) * (1 - γ * Real.sqrt K4 / Z0) * (∑ j, v j ^ 2) ≤
      ∑ j, d j * v j ^ 2 := by
  intro d
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK4_pos : 0 < K4 := by linarith
  have hsqrtK_pos : 0 < Real.sqrt K4 := Real.sqrt_pos.mpr hK4_pos
  have hZ0_pos : 0 < Z0 := lt_trans (mul_pos hγ hsqrtK_pos) hZ0
  set U : Finset (Fin m) := Finset.univ.filter fun j : Fin m => |zhat j| ≤ Z0
  set S : Finset (Fin m) := Finset.univ \ U
  have hS_card : (S.card : ℝ) ≤ γ ^ 2 * (m : ℝ) / Z0 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hZ0_pos)]
    have hpt : ∀ j ∈ S, Z0 ^ 2 ≤ zhat j ^ 2 := fun j hj => by
      have hgt : Z0 < |zhat j| := by
        have hnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      exact sq_le_sq.mpr (by rw [abs_of_pos hZ0_pos]; exact hgt.le)
    calc (S.card : ℝ) * Z0 ^ 2
        = ∑ _j ∈ S, Z0 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, zhat j ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ j : Fin m, zhat j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      _ ≤ γ ^ 2 * (m : ℝ) := hz_norm
  set Sv : ℝ := ∑ j : Fin m, v j ^ 2
  have hSv_nn : 0 ≤ Sv := hv_nz.le
  have hS_v2 : ∑ j ∈ S, v j ^ 2 ≤ (γ * Real.sqrt K4 / Z0) * Sv := by
    have hcs : (∑ j ∈ S, v j ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, v j ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => v j ^ 2)
      simpa [← pow_mul] using h
    have hv4_le : ∑ j ∈ S, v j ^ 4 ≤ (K4 / (m : ℝ)) * Sv ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j => by positivity).trans hv_ipr
    have hsq_le : (∑ j ∈ S, v j ^ 2) ^ 2 ≤ ((γ * Real.sqrt K4 / Z0) * Sv) ^ 2 := by
      calc (∑ j ∈ S, v j ^ 2) ^ 2
          ≤ (S.card : ℝ) * ∑ j ∈ S, v j ^ 4 := hcs
        _ ≤ (γ ^ 2 * (m : ℝ) / Z0 ^ 2) * ((K4 / (m : ℝ)) * Sv ^ 2) :=
            mul_le_mul hS_card hv4_le (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = ((γ * Real.sqrt K4 / Z0) * Sv) ^ 2 := by
            have hK : Real.sqrt K4 ^ 2 = K4 := Real.sq_sqrt hK4_pos.le
            field_simp [hm_pos.ne', hZ0_pos.ne']
            exact hK.symm
    have hrhs_nn : 0 ≤ (γ * Real.sqrt K4 / Z0) * Sv :=
      mul_nonneg (div_nonneg (mul_pos hγ hsqrtK_pos).le hZ0_pos.le) hSv_nn
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _), abs_of_nonneg hrhs_nn] at habs
  have hU_v2 : (1 - γ * Real.sqrt K4 / Z0) * Sv ≤ ∑ j ∈ U, v j ^ 2 := by
    have hsplit : ∑ j ∈ S, v j ^ 2 + ∑ j ∈ U, v j ^ 2 = Sv :=
      Finset.sum_sdiff (Finset.subset_univ U)
    linarith
  have hd_eq : ∀ j : Fin m, d j = 1 / Real.cosh (zhat j) ^ 2 := fun j => by
    dsimp [d]
    have hc : Real.cosh (zhat j) ≠ 0 := (Real.cosh_pos (zhat j)).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcs := Real.cosh_sq_sub_sinh_sq (zhat j)
    field_simp [hc]; linarith
  have hd_nn : ∀ j : Fin m, 0 ≤ d j := fun j => by rw [hd_eq j]; positivity
  have hd_bulk : ∀ j ∈ U, 1 / Real.cosh Z0 ^ 2 ≤ d j := fun j hj => by
    have hjZ : |zhat j| ≤ Z0 := (Finset.mem_filter.mp hj).2
    have hcosh_le : Real.cosh (zhat j) ≤ Real.cosh Z0 := cosh_le_cosh_of_abs_le_exp hjZ
    rw [hd_eq j]
    exact one_div_le_one_div_of_le (sq_pos_of_pos (Real.cosh_pos (zhat j)))
      (pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le 2)
  refine ⟨?_, ?_⟩
  · calc (1 / Real.cosh Z0 ^ 4) * (1 - γ * Real.sqrt K4 / Z0) * Sv
        = (1 / Real.cosh Z0 ^ 4) * ((1 - γ * Real.sqrt K4 / Z0) * Sv) := by ring
      _ ≤ (1 / Real.cosh Z0 ^ 4) * ∑ j ∈ U, v j ^ 2 :=
          mul_le_mul_of_nonneg_left hU_v2 (by positivity)
      _ = ∑ j ∈ U, (1 / Real.cosh Z0 ^ 2) ^ 2 * v j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ U, (d j * v j) ^ 2 := Finset.sum_le_sum fun j hj => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (hd_bulk j hj) 2) (sq_nonneg _)
      _ ≤ ∑ j : Fin m, (d j * v j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  · calc (1 / Real.cosh Z0 ^ 2) * (1 - γ * Real.sqrt K4 / Z0) * Sv
        = (1 / Real.cosh Z0 ^ 2) * ((1 - γ * Real.sqrt K4 / Z0) * Sv) := by ring
      _ ≤ (1 / Real.cosh Z0 ^ 2) * ∑ j ∈ U, v j ^ 2 :=
          mul_le_mul_of_nonneg_left hU_v2 (by positivity)
      _ = ∑ j ∈ U, (1 / Real.cosh Z0 ^ 2) * v j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ U, d j * v j ^ 2 := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hd_bulk j hj) (sq_nonneg _)
      _ ≤ ∑ j : Fin m, d j * v j ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hd_nn j) (sq_nonneg _)

/-! ## Section 3 — `T2.3a-RMSNorm` Planted-Row No-Go (`Theorem B2`) -/

/-- Theorem B2 (`T2.3a-RMSNorm`): Normal-row-norm planted row defeats Pre-Layer RMSNorm (`0-P10`). -/
theorem rmsnorm_planted_row_nogo {m : ℕ} (hm : 2 ≤ m) (γ σ c0 : ℝ)
    (hγ : 0 < γ) (hσ : 0 < σ) (hc0 : 0 < c0)
    (z : Fin m → ℝ) (jstar : Fin m)
    (hstar : |z jstar| = σ * c0 * Real.sqrt m)
    (hbulk : ∑ j ∈ Finset.univ.erase jstar, z j ^ 2 = (m - 1 : ℝ) * (σ * c0) ^ 2) :
    let zhat := fun j => γ * Real.sqrt m * z j / Real.sqrt (∑ k, z k ^ 2)
    γ * Real.sqrt (m / (2 - 1 / (m : ℝ))) ≤ |zhat jstar| ∧
    (1 / 4 : ℝ) * (∑ j, zhat j ^ 2) ^ 2 ≤ (∑ j, zhat j ^ 4) := by
  intro zhat
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < 2 - 1 / (m : ℝ) := by
    have h1m : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
    linarith
  have hden_le : 2 - 1 / (m : ℝ) ≤ 2 := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hsc_pos : 0 < σ * c0 := mul_pos hσ hc0
  have hjstar_sq : z jstar ^ 2 = (m : ℝ) * (σ * c0) ^ 2 := by
    calc z jstar ^ 2
        = |z jstar| ^ 2 := (sq_abs _).symm
      _ = (σ * c0 * Real.sqrt m) ^ 2 := by rw [hstar]
      _ = (m : ℝ) * (σ * c0) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
  have hSz_eq : ∑ k : Fin m, z k ^ 2 = (m : ℝ) * (2 - 1 / (m : ℝ)) * (σ * c0) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => z k ^ 2) (Finset.mem_univ jstar),
      hjstar_sq, hbulk]
    field_simp [hm_pos.ne']; ring
  have hSz_pos : 0 < ∑ k : Fin m, z k ^ 2 := by rw [hSz_eq]; positivity
  have hsqrt_Sz : Real.sqrt (∑ k : Fin m, z k ^ 2) =
      Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0) := by
    rw [hSz_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq hsc_pos.le]
  have hzhat_star : |zhat jstar| = γ * Real.sqrt ((m : ℝ) / (2 - 1 / (m : ℝ))) := by
    dsimp [zhat]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos (Real.sqrt_pos.mpr hm_pos), hstar,
      abs_of_pos (Real.sqrt_pos.mpr hSz_pos), hsqrt_Sz]
    have hratio : Real.sqrt m * (σ * c0 * Real.sqrt m) /
        (Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0)) =
        Real.sqrt ((m : ℝ) / (2 - 1 / (m : ℝ))) := by
      have hm_sq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      have h1 : Real.sqrt m * (σ * c0 * Real.sqrt m) /
          (Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0)) =
          (m : ℝ) / Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) := by
        calc Real.sqrt m * (σ * c0 * Real.sqrt m) /
              (Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0))
            = ((Real.sqrt m * Real.sqrt m) * (σ * c0)) /
                (Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0)) := by ring
          _ = (m : ℝ) / Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) := by
              rw [hm_sq, mul_div_mul_right _ _ hsc_pos.ne']
      rw [h1, Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le]
      have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      calc (m : ℝ) / (Real.sqrt m * Real.sqrt (2 - 1 / (m : ℝ)))
          = (Real.sqrt m * Real.sqrt m) / (Real.sqrt m * Real.sqrt (2 - 1 / (m : ℝ))) := by
              rw [hm_sq]
        _ = Real.sqrt m / Real.sqrt (2 - 1 / (m : ℝ)) := mul_div_mul_left _ _ hsm_ne
    calc γ * Real.sqrt m * (σ * c0 * Real.sqrt m) /
          (Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0))
        = γ * (Real.sqrt m * (σ * c0 * Real.sqrt m) /
            (Real.sqrt ((m : ℝ) * (2 - 1 / (m : ℝ))) * (σ * c0))) := by ring
      _ = γ * Real.sqrt ((m : ℝ) / (2 - 1 / (m : ℝ))) := by rw [hratio]
  have hsum_zhat2 : ∑ j : Fin m, zhat j ^ 2 = γ ^ 2 * (m : ℝ) := by
    have hpt : ∀ j : Fin m, zhat j ^ 2 =
        (γ ^ 2 * (m : ℝ) / (∑ k : Fin m, z k ^ 2)) * z j ^ 2 := fun j => by
      dsimp [zhat]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hSz_pos.le]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hSz_pos.ne'
  refine ⟨hzhat_star.ge, ?_⟩
  have hsingle : zhat jstar ^ 4 ≤ ∑ j : Fin m, zhat j ^ 4 :=
    Finset.single_le_sum (f := fun j => zhat j ^ 4) (fun j _ => by positivity)
      (Finset.mem_univ jstar)
  have hjstar4 : zhat jstar ^ 4 = γ ^ 4 * (m : ℝ) ^ 2 / (2 - 1 / (m : ℝ)) ^ 2 := by
    calc zhat jstar ^ 4
        = (|zhat jstar| ^ 2) ^ 2 := by rw [sq_abs]; ring
      _ = ((γ * Real.sqrt ((m : ℝ) / (2 - 1 / (m : ℝ)))) ^ 2) ^ 2 := by rw [hzhat_star]
      _ = (γ ^ 2 * ((m : ℝ) / (2 - 1 / (m : ℝ)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hm_pos.le hden_pos.le)]
      _ = γ ^ 4 * (m : ℝ) ^ 2 / (2 - 1 / (m : ℝ)) ^ 2 := by rw [mul_pow, div_pow]; ring
  rw [hsum_zhat2]
  refine le_trans ?_ hsingle
  rw [hjstar4]
  have hden4 : (2 - 1 / (m : ℝ)) ^ 2 ≤ 4 := by nlinarith
  have h14 : (1 / 4 : ℝ) ≤ 1 / (2 - 1 / (m : ℝ)) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hden_pos) hden4
  calc (1 / 4 : ℝ) * (γ ^ 2 * (m : ℝ)) ^ 2
      = (1 / 4 : ℝ) * (γ ^ 4 * (m : ℝ) ^ 2) := by ring
    _ ≤ (1 / (2 - 1 / (m : ℝ)) ^ 2) * (γ ^ 4 * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h14 (by positivity)
    _ = γ ^ 4 * (m : ℝ) ^ 2 / (2 - 1 / (m : ℝ)) ^ 2 := by ring

end
end
end Paper.DeepClosure
