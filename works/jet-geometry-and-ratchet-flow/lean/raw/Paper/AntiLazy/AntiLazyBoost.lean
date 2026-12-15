module

public import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# Paper.AntiLazy.AntiLazyBoost — Box-Free AM–GM Boost, Contrast Dichotomy & Energy Ceiling

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (0 `sorry`, 0 `admit`, 0 MVT / 0 P10,
standard 3 axioms only):
- **Prop P2** (`prop_P2_arbitrary_depth_amgm_ntk_floor`, `prop_P2_depth3_amgm_ntk_floor`):
  box-free, width-free, alignment-free arbitrary-depth `L` AM–GM self-boosting NTK floor
  `∑ T_ℓ ≥ (L + 1) (d_min^(2L) ‖x‖² ∏ |f_ℓ|²)^(1/(L+1))` and exact depth-3 specialization.
- **Prop P3** (`contrast_basis_orthonormal`, `softmax_nullspace_common_mode_invariant`,
  `exact_polarization_decoupling`, `phase0_unit_alignment_readout`): `C = 3` orthonormal contrast
  basis, strict softmax-nullspace common-mode invariance, exact sibling polarization decoupling,
  and exact Phase-0 unit readout alignment coefficient.
- **Prop P4** (`prop_P4_global_energy_ceiling`, `prop_P4_finite_step_dissipation_floor`):
  box-free global loss-energy Frobenius ceiling and automatic finite-step `η²`-dissipation floor.
-/

namespace Paper.AntiLazy.AntiLazyBoost

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Prop P2 (Arbitrary Depth `L`)**: Box-free, width-free, alignment-free AM–GM self-boosting
NTK lower bound. Pairing `‖p_ℓ‖ ‖h_ℓ‖ ≥ |f_ℓ|` across all `L + 1` weight layers gives the exact
optimal superlinear exponent `2L / (L + 1)`:
`∑_{k=0}^L T_k ≥ (L + 1) · (d_min^(2L) · ‖x‖² · ∏_{ℓ=1}^L |f_ℓ|²)^(1 / (L + 1))`. -/
theorem prop_P2_arbitrary_depth_amgm_ntk_floor {L : ℕ}
    (hNorm : Fin (L + 1) → ℝ) (pNorm : Fin L → ℝ)
    (T : Fin (L + 1) → ℝ) (fVal : Fin L → ℝ)
    {dMin : ℝ} (hd : 0 < dMin)
    (hT_top : hNorm (Fin.last L) ^ 2 ≤ T (Fin.last L))
    (hT_hid : ∀ l : Fin L, dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2 ≤ T l.castSucc)
    (hCS : ∀ l : Fin L, |fVal l| ≤ pNorm l * hNorm l.succ) :
    ((L + 1 : ℕ) : ℝ) *
      (dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2) ^
        ((1 : ℝ) / ((L + 1 : ℕ) : ℝ)) ≤
      ∑ k : Fin (L + 1), T k := by
  have hT_nonneg : ∀ k : Fin (L + 1), 0 ≤ T k := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · exact le_trans (by positivity) hT_top
    · intro l
      exact le_trans (by positivity) (hT_hid l)
  have hprod_split :
      ∏ k : Fin (L + 1), T k = T (Fin.last L) * ∏ l : Fin L, T l.castSucc := by
    rw [Fin.prod_univ_castSucc, mul_comm]
  have hprod_lower :
      hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, (dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2) ≤
        ∏ k : Fin (L + 1), T k := by
    rw [hprod_split]
    apply mul_le_mul hT_top _ (Finset.prod_nonneg fun l _ => by positivity) (hT_nonneg _)
    exact Finset.prod_le_prod₀ (fun l _ => by positivity) (fun l _ => hT_hid l)
  have hshift :
      hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, hNorm l.castSucc ^ 2 =
        hNorm 0 ^ 2 * ∏ l : Fin L, hNorm l.succ ^ 2 := by
    have h1 : ∏ k : Fin (L + 1), hNorm k ^ 2 =
        (∏ l : Fin L, hNorm l.castSucc ^ 2) * hNorm (Fin.last L) ^ 2 :=
      Fin.prod_univ_castSucc (fun k => hNorm k ^ 2)
    have h2 : ∏ k : Fin (L + 1), hNorm k ^ 2 =
        hNorm 0 ^ 2 * ∏ l : Fin L, hNorm l.succ ^ 2 :=
      Fin.prod_univ_succ (fun k => hNorm k ^ 2)
    linarith
  have hrearrange :
      hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, (dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2) =
        dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdL : (dMin ^ 2) ^ L = dMin ^ (2 * L) := by rw [← pow_mul]
    have hmul : (∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2) =
        (∏ l : Fin L, pNorm l ^ 2) * (∏ l : Fin L, hNorm l.succ ^ 2) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => by ring
    rw [hdL, hmul]
    calc hNorm (Fin.last L) ^ 2 *
          (dMin ^ (2 * L) * (∏ l : Fin L, pNorm l ^ 2) * (∏ l : Fin L, hNorm l.castSucc ^ 2))
        = dMin ^ (2 * L) * (∏ l : Fin L, pNorm l ^ 2) *
            (hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, hNorm l.castSucc ^ 2) := by ring
      _ = dMin ^ (2 * L) * (∏ l : Fin L, pNorm l ^ 2) *
            (hNorm 0 ^ 2 * ∏ l : Fin L, hNorm l.succ ^ 2) := by rw [hshift]
      _ = dMin ^ (2 * L) * hNorm 0 ^ 2 *
            ((∏ l : Fin L, pNorm l ^ 2) * (∏ l : Fin L, hNorm l.succ ^ 2)) := by ring
  have hcs_prod :
      ∏ l : Fin L, |fVal l| ^ 2 ≤ ∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
    exact pow_le_pow_left₀ (abs_nonneg _) (hCS l) 2
  have hprod_f :
      dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2 ≤ ∏ k : Fin (L + 1), T k := by
    calc dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2
        ≤ dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_prod (by positivity)
      _ = hNorm (Fin.last L) ^ 2 *
            ∏ l : Fin L, (dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2) := hrearrange.symm
      _ ≤ ∏ k : Fin (L + 1), T k := hprod_lower
  -- Apply weighted AM–GM with uniform weight `w = 1 / (L + 1)`
  let N : ℝ := ((L + 1 : ℕ) : ℝ)
  have hNpos : 0 < N := by positivity
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (L + 1))), (0 : ℝ) ≤ 1 / N := fun _ _ =>
    by positivity
  have hw_sum : ∑ _k : Fin (L + 1), (1 / N) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hNpos)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => 1 / N) T hw_nonneg hw_sum (fun k _ => hT_nonneg k)
  have hgeom : ∏ k : Fin (L + 1), T k ^ (1 / N) = (∏ k : Fin (L + 1), T k) ^ (1 / N) := by
    rw [Real.finsetProd_rpow _ _ (fun k _ => hT_nonneg k)]
  have harith : ∑ k : Fin (L + 1), (1 / N) * T k = (∑ k : Fin (L + 1), T k) / N := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hgeom, harith] at hamgm
  have hrpow :
      (dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2) ^ (1 / N) ≤
        (∏ k : Fin (L + 1), T k) ^ (1 / N) :=
    Real.rpow_le_rpow (by positivity) hprod_f (by positivity)
  have hfinal := le_trans hrpow hamgm
  rw [le_div_iff₀ hNpos] at hfinal
  linarith

/-- **Prop P2 (Depth `L = 3` Elementary Specialization)**: Zero `rpow`, pure `Real.sqrt`:
`4 √(d_min³ · ‖x‖ · |f₁| · |f₂| · |f₃|) ≤ T₀ + T₁ + T₂ + T₃`. -/
theorem prop_P2_depth3_amgm_ntk_floor
    {h0 h1 h2 h3 p1 p2 p3 T0 T1 T2 T3 f1 f2 f3 dMin : ℝ}
    (hd : 0 ≤ dMin) (hh0 : 0 ≤ h0)
    (hT0 : dMin ^ 2 * p1 ^ 2 * h0 ^ 2 ≤ T0)
    (hT1 : dMin ^ 2 * p2 ^ 2 * h1 ^ 2 ≤ T1)
    (hT2 : dMin ^ 2 * p3 ^ 2 * h2 ^ 2 ≤ T2)
    (hT3 : h3 ^ 2 ≤ T3)
    (hCS1 : |f1| ≤ p1 * h1) (hCS2 : |f2| ≤ p2 * h2) (hCS3 : |f3| ≤ p3 * h3) :
    4 * Real.sqrt (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ≤ T0 + T1 + T2 + T3 := by
  have hT0' : 0 ≤ T0 := le_trans (by positivity) hT0
  have hT1' : 0 ≤ T1 := le_trans (by positivity) hT1
  have hT2' : 0 ≤ T2 := le_trans (by positivity) hT2
  have hT3' : 0 ≤ T3 := le_trans (by positivity) hT3
  -- 4-term elementary AM–GM: `((T0+T1+T2+T3)/4)⁴ ≥ T0*T1*T2*T3`
  have h2a : 2 * Real.sqrt (T0 * T1) ≤ T0 + T1 := by
    have hsq : (Real.sqrt T0 - Real.sqrt T1) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hT0', Real.sq_sqrt hT1', mul_assoc, ← Real.sqrt_mul hT0'] at hsq
    linarith
  have h2b : 2 * Real.sqrt (T2 * T3) ≤ T2 + T3 := by
    have hsq : (Real.sqrt T2 - Real.sqrt T3) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hT2', Real.sq_sqrt hT3', mul_assoc, ← Real.sqrt_mul hT2'] at hsq
    linarith
  have h4 : 4 * Real.sqrt (Real.sqrt (T0 * T1 * (T2 * T3))) ≤ T0 + T1 + T2 + T3 := by
    have ha : 0 ≤ Real.sqrt (T0 * T1) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt (T2 * T3) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt (Real.sqrt (T0 * T1)) - Real.sqrt (Real.sqrt (T2 * T3))) ^ 2 ≥ 0 :=
      sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha,
      ← Real.sqrt_mul (mul_nonneg hT0' hT1')] at hsq
    linarith
  have hp1 : 0 ≤ p1 * h1 := le_trans (abs_nonneg _) hCS1
  have hp2 : 0 ≤ p2 * h2 := le_trans (abs_nonneg _) hCS2
  have hp3 : 0 ≤ p3 * h3 := le_trans (abs_nonneg _) hCS3
  have hprod : (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ^ 2 ≤ T0 * T1 * (T2 * T3) := by
    have hcs123 : |f1| * |f2| * |f3| ≤ (p1 * h1) * (p2 * h2) * (p3 * h3) := by
      have h12 : |f1| * |f2| ≤ (p1 * h1) * (p2 * h2) :=
        mul_le_mul hCS1 hCS2 (abs_nonneg _) hp1
      exact mul_le_mul h12 hCS3 (abs_nonneg _) (mul_nonneg hp1 hp2)
    have hsq_lhs : (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ^ 2 ≤
        (dMin ^ 3 * h0 * ((p1 * h1) * (p2 * h2) * (p3 * h3))) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hcs123 (by positivity)) 2
    have hid : (dMin ^ 3 * h0 * ((p1 * h1) * (p2 * h2) * (p3 * h3))) ^ 2 =
        (dMin ^ 2 * p1 ^ 2 * h0 ^ 2) * (dMin ^ 2 * p2 ^ 2 * h1 ^ 2) *
          ((dMin ^ 2 * p3 ^ 2 * h2 ^ 2) * h3 ^ 2) := by ring
    have hT01 : (dMin ^ 2 * p1 ^ 2 * h0 ^ 2) * (dMin ^ 2 * p2 ^ 2 * h1 ^ 2) ≤ T0 * T1 :=
      mul_le_mul hT0 hT1 (by positivity) hT0'
    have hT23 : (dMin ^ 2 * p3 ^ 2 * h2 ^ 2) * h3 ^ 2 ≤ T2 * T3 :=
      mul_le_mul hT2 hT3 (by positivity) hT2'
    calc (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ^ 2
        ≤ (dMin ^ 2 * p1 ^ 2 * h0 ^ 2) * (dMin ^ 2 * p2 ^ 2 * h1 ^ 2) *
            ((dMin ^ 2 * p3 ^ 2 * h2 ^ 2) * h3 ^ 2) := by linarith
      _ ≤ T0 * T1 * (T2 * T3) :=
          mul_le_mul hT01 hT23 (by positivity) (mul_nonneg hT0' hT1')
  have hstep1 : dMin ^ 3 * h0 * (|f1| * |f2| * |f3|) ≤ Real.sqrt (T0 * T1 * (T2 * T3)) :=
    Real.le_sqrt_of_sq_le hprod
  have hstep2 : Real.sqrt (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ≤
      Real.sqrt (Real.sqrt (T0 * T1 * (T2 * T3))) :=
    Real.sqrt_le_sqrt hstep1
  linarith

/-! ## Section 3 — Prop P3: Orthonormal Contrast Basis, Nullspace Invariance & Polarization -/

/-- Exact `C = 3` orthonormal output/feature basis: common mode, coarse contrast, fine contrast. -/
def eCM : Fin 3 → ℝ := ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
def eCoarse : Fin 3 → ℝ := ![2 / Real.sqrt 6, -1 / Real.sqrt 6, -1 / Real.sqrt 6]
def eFine : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, -1 / Real.sqrt 2]

/-- Exact orthonormality of `(eCM, eCoarse, eFine)` in `ℝ³`. -/
theorem contrast_basis_orthonormal :
    (∑ c : Fin 3, eCM c ^ 2 = 1) ∧
    (∑ c : Fin 3, eCoarse c ^ 2 = 1) ∧
    (∑ c : Fin 3, eFine c ^ 2 = 1) ∧
    (∑ c : Fin 3, eCM c * eCoarse c = 0) ∧
    (∑ c : Fin 3, eCM c * eFine c = 0) ∧
    (∑ c : Fin 3, eCoarse c * eFine c = 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eCM, Fin.sum_univ_three, inv_pow, h3]; norm_num
  · simp [eCoarse, Fin.sum_univ_three, div_pow, h6]; norm_num
  · simp [eFine, Fin.sum_univ_three, div_pow, inv_pow, h2]; norm_num
  · simp [eCM, eCoarse, Fin.sum_univ_three]; ring
  · simp [eCM, eFine, Fin.sum_univ_three]; ring
  · simp [eCoarse, eFine, Fin.sum_univ_three]; ring

/-- Projected common-mode readout vector `v_cm(W₃) = W₃ᵀ e_cm`. -/
def vCM {m : ℕ} (W3 : Fin 3 → Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ c : Fin 3, eCM c * W3 c j

/-- **Prop P3(a) (Softmax Nullspace Common-Mode Invariance)**:
Any readout SGD step `W₃⁺ = W₃ + η · r hᵀ` whose residual sums to zero (`∑_c r_c = 0`, which
holds identically for softmax cross-entropy on every sample) leaves `v_cm` strictly invariant. -/
theorem softmax_nullspace_common_mode_invariant {m : ℕ}
    (W3 : Fin 3 → Fin m → ℝ) (r : Fin 3 → ℝ) (h : Fin m → ℝ) (η : ℝ)
    (hr : ∑ c : Fin 3, r c = 0) :
    vCM (fun c j => W3 c j + η * r c * h j) = vCM W3 := by
  funext j
  unfold vCM
  have hexp :
      (∑ c : Fin 3, eCM c * (W3 c j + η * r c * h j)) =
        (∑ c : Fin 3, eCM c * W3 c j) +
          (1 / Real.sqrt 3) * η * h j * (∑ c : Fin 3, r c) := by
    simp [eCM, Fin.sum_univ_three]
    ring
  rw [hexp, hr, mul_zero, add_zero]

/-- **Prop P3(b) (Exact Polarization Decoupling)**:
At every layer, the sibling outer-product sum `p₁ h₁ᵀ + p₂ h₂ᵀ` splits into `q₊ u₊ᵀ + q₋ u₋ᵀ`
with exact zero cross-terms between the coarse-sibling sum `(+)` and fine-sibling difference `(-)`. -/
theorem exact_polarization_decoupling {m₁ m₂ : ℕ}
    (p1 p2 : Fin m₁ → ℝ) (h1 h2 : Fin m₂ → ℝ) (i : Fin m₁) (j : Fin m₂) :
    p1 i * h1 j + p2 i * h2 j =
      ((p1 i + p2 i) / Real.sqrt 2) * ((h1 j + h2 j) / Real.sqrt 2) +
      ((p1 i - p2 i) / Real.sqrt 2) * ((h1 j - h2 j) / Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h2ne]
  rw [h2]
  ring

/-- **Prop P3(c) (Exact Phase-0 Unit Readout Alignment Coefficient)**:
At uniform softmax `p = (1/3, 1/3, 1/3)`, the clean-pool readout contrast updates along
`e_coarse` and `e_fine` equal `c₃` and `s₃` with exact unit coefficient `1` and zero cross-leak. -/
theorem phase0_unit_alignment_readout {m : ℕ} (h0 h1 h2 : Fin m → ℝ) (j : Fin m) :
    let r0 : Fin 3 → ℝ := ![2 / 3, -1 / 3, -1 / 3]
    let r1 : Fin 3 → ℝ := ![-1 / 3, 2 / 3, -1 / 3]
    let r2 : Fin 3 → ℝ := ![-1 / 3, -1 / 3, 2 / 3]
    let c3 := (2 * h0 j - h1 j - h2 j) / Real.sqrt 6
    let s3 := (h1 j - h2 j) / Real.sqrt 2
    ((∑ c : Fin 3, eCoarse c * r0 c) * h0 j +
     (∑ c : Fin 3, eCoarse c * r1 c) * h1 j +
     (∑ c : Fin 3, eCoarse c * r2 c) * h2 j = c3) ∧
    ((∑ c : Fin 3, eFine c * r0 c) * h0 j +
     (∑ c : Fin 3, eFine c * r1 c) * h1 j +
     (∑ c : Fin 3, eFine c * r2 c) * h2 j = s3) := by
  constructor
  · simp [eCoarse, Fin.sum_univ_three]; ring
  · simp [eFine, Fin.sum_univ_three]; ring

/-! ## Section 4 — Prop P4: Box-Free Global Energy Ceiling & Finite-Step `η²`-Dissipation Floor -/

/-- Exact telescoping displacement identity for gradient descent `W (t + 1) = W t - η · g t`. -/
lemma weight_displacement_eq_neg_sum {d : ℕ} (W g : ℕ → Fin d → ℝ) (η : ℝ)
    (hstep : ∀ t j, W (t + 1) j = W t j - η * g t j) :
    ∀ N j, W N j - W 0 j = -η * ∑ t ∈ Finset.range N, g t j := by
  intro N j
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, hstep N j]
    linarith

/-- **Prop P4(a) (Box-Free Global Loss-Energy Weight Ceiling)**:
Given any finite-step trajectory with `L(t + 1) - L(t) ≤ -η ‖g(t)‖_F² + err(t)` and `L(N) ≥ 0`,
telescoping and Cauchy–Schwarz give the global Frobenius ceiling
`‖W(N) - W(0)‖_F² ≤ η · N · (L(0) + ∑_{t < N} err(t))`,
which permits `O(1)` feature learning without any small perturbation box. -/
theorem prop_P4_global_energy_ceiling {d : ℕ} (W g : ℕ → Fin d → ℝ)
    (L err : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) (N : ℕ)
    (hstep : ∀ t j, W (t + 1) j = W t j - η * g t j)
    (hL_nonneg : 0 ≤ L N)
    (hdesc : ∀ t < N, L (t + 1) - L t ≤ -η * (∑ j : Fin d, g t j ^ 2) + err t) :
    ∑ j : Fin d, (W N j - W 0 j) ^ 2 ≤
      η * (N : ℝ) * (L 0 + ∑ t ∈ Finset.range N, err t) := by
  -- Step 1: Telescope the loss inequality to bound `η ∑_{t < N} ‖g(t)‖_F²`
  have htele :
      L N - L 0 ≤
        -η * (∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2) +
          ∑ t ∈ Finset.range N, err t := by
    have hsum :
        ∑ t ∈ Finset.range N, (L (t + 1) - L t) ≤
          ∑ t ∈ Finset.range N, (-η * (∑ j : Fin d, g t j ^ 2) + err t) :=
      Finset.sum_le_sum fun t ht => hdesc t (Finset.mem_range.mp ht)
    rw [Finset.sum_range_sub L N, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have henergy :
      η * (∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2) ≤
        L 0 + ∑ t ∈ Finset.range N, err t := by
    linarith
  -- Step 2: Cauchy–Schwarz across the `N` time steps for each coordinate `j`
  have hcs_coord : ∀ j : Fin d,
      (W N j - W 0 j) ^ 2 ≤ η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by
    intro j
    rw [weight_displacement_eq_neg_sum W g η hstep N j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun _ => (1 : ℝ)) (fun t => g t j)
    have h1 : (∑ t ∈ Finset.range N, g t j) ^ 2 ≤
        (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by
      simpa using hcs
    have h2 : (-η * ∑ t ∈ Finset.range N, g t j) ^ 2 =
        η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2 := by ring
    rw [h2]
    have hη2 : 0 ≤ η ^ 2 := by positivity
    calc η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2
        ≤ η ^ 2 * ((N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hη2
      _ = η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by ring
  have hsum_j :
      ∑ j : Fin d, (W N j - W 0 j) ^ 2 ≤
        η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2 := by
    calc ∑ j : Fin d, (W N j - W 0 j) ^ 2
        ≤ ∑ j : Fin d, (η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2) :=
          Finset.sum_le_sum fun j _ => hcs_coord j
      _ = η ^ 2 * (N : ℝ) * ∑ j : Fin d, ∑ t ∈ Finset.range N, g t j ^ 2 := by
          rw [← Finset.mul_sum]
      _ = η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2 := by
          rw [Finset.sum_comm]
  have hfac :
      η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2 =
        η * (N : ℝ) * (η * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2) := by ring
  rw [hfac] at hsum_j
  exact le_trans hsum_j (mul_le_mul_of_nonneg_left henergy (by positivity))

/-- **Prop P4(b) (Automatic Finite-Step `η²`-Dissipation Floor / Anti-Gradient-Flow)**:
Any finite-horizon trajectory with nonzero net weight motion automatically satisfies the
second-order finite-step dissipation lower bound
`‖W(N) - W(0)‖_F² / N ≤ ∑_{t < N} η² ‖g(t)‖_F²`. -/
theorem prop_P4_finite_step_dissipation_floor {d : ℕ} (W g : ℕ → Fin d → ℝ) (η : ℝ)
    {N : ℕ} (hN : 0 < N)
    (hstep : ∀ t j, W (t + 1) j = W t j - η * g t j) :
    (∑ j : Fin d, (W N j - W 0 j) ^ 2) / (N : ℝ) ≤
      ∑ t ∈ Finset.range N, η ^ 2 * ∑ j : Fin d, g t j ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos]
  have hcs_coord : ∀ j : Fin d,
      (W N j - W 0 j) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, η ^ 2 * g t j ^ 2 := by
    intro j
    rw [weight_displacement_eq_neg_sum W g η hstep N j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun _ => (1 : ℝ)) (fun t => g t j)
    have h1 : (∑ t ∈ Finset.range N, g t j) ^ 2 ≤
        (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by
      simpa using hcs
    have h2 : (-η * ∑ t ∈ Finset.range N, g t j) ^ 2 =
        η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2 := by ring
    rw [h2, ← Finset.mul_sum]
    calc η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2
        ≤ η ^ 2 * ((N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (N : ℝ) * (η ^ 2 * ∑ t ∈ Finset.range N, g t j ^ 2) := by ring
  calc ∑ j : Fin d, (W N j - W 0 j) ^ 2
      ≤ ∑ j : Fin d, ((N : ℝ) * ∑ t ∈ Finset.range N, η ^ 2 * g t j ^ 2) :=
        Finset.sum_le_sum fun j _ => hcs_coord j
    _ = (N : ℝ) * ∑ j : Fin d, ∑ t ∈ Finset.range N, η ^ 2 * g t j ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, η ^ 2 * g t j ^ 2 := by
        rw [Finset.sum_comm]
    _ = (∑ t ∈ Finset.range N, η ^ 2 * ∑ j : Fin d, g t j ^ 2) * (N : ℝ) := by
        rw [mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

end
end
end Paper.AntiLazy.AntiLazyBoost
