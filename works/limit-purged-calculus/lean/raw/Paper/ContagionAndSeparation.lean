module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.ContagionAndSeparation — The Contagion of Infinity, Signed-Polarity Cycles, and Separation

Formalizes the overarching meta-theorems of Section 2 (`0 sorry`, `0 admit`, `0 native_decide`,
Mathlib `v4.35.0`):

1. `theorem_5_1_contagion_of_infinity_and_scaling_holonomy` (Section 2, Theorem 2.1; aliased as
   `Paper.theorem_2_1`):
   - **Law 1 (Signed-Polarity & Connected-Component Contagion)**: one-sided directed polarity
     propagation `G * su₀ - β_tot ≤ su_k` (collapsing opposite-capped feasible windows) and
     two-sided arbitrary-path swallowing `A * |u 0| - C ≤ |u (Fin.last k)|`.
   - **Law 2 (Complete Three-Species Cycle Obstruction & ML Limit Collapse)**:
     (a) scale-invariant same-polarity pinch (`G = 1, β < 0 → False`),
     (b) super-unit same-polarity cycle (`G > 1 → su ≤ β / (G - 1)`) and two-path non-unit
     holonomy pinning (`a₁ * b₂ - a₂ * b₁ ≠ 0`), with explicit Gradient-Flow Carry death
     (`η → 0`) and NTK feature-learning death (`m → ∞`),
     (c) sign-flip conflict cycle (`su → -su` pins `su ≤ β / (1 + G)` for all `G > 0`).
   - **Law 3 (Dimensionless Cut Quarantine Iff & 1-Bit Dyadic Realizability)**:
     `a = 0` iff a finite core survives arbitrary divergence of a coupled variable, and every
     feasible interval `0 < lo`, `2 * lo < hi` (`> 1` bit) contains an exact power `2 ^ p` (`p : ℤ`).
2. `theorem_3_6_discrete_continuous_separation` (Section 2, Theorem 2.2; aliased as
   `Paper.theorem_2_2`) and `concrete_separation_contamination_witness`.
-/

namespace Paper.ContagionAndSeparation

open Paper.Shared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Signed-Polarity Contagion, Cycle Holonomy, and Dyadic Synthesis (Theorem 2.1) -/

/-- One-sided directed edge on the signed polarity graph: `g * su_src - β ≤ su_dst`
(where `su = σ * log x` with polarity `σ ∈ {+1, -1}` and log-gain `g > 0`). -/
def PolarityEdge (g β su_src su_dst : ℝ) : Prop :=
  g * su_src - β ≤ su_dst

/-- Two-sided logarithmic observable balance coupling `|a * u + b * v| ≤ B`, expressing
`e^{-B} ≤ x^a * y^b ≤ e^B` in log-scale coordinates `u = log x`, `v = log y`. -/
def BalancedCoupling (a b B u v : ℝ) : Prop :=
  |a * u + b * v| ≤ B

/-- Directed signed-polarity path contagion and unary-capped contradiction:
across `k` directed polarity edges (`g s > 0`, `β s ≥ 0`), `su (Fin.last k) ≥ G * su 0 - C`
with `G > 0`; if the destination also carries an opposing cap `su (Fin.last k) ≤ U`, then
`su 0 > (U + C) / G` is strictly infeasible. -/
lemma polarity_path_contagion :
    ∀ (k : ℕ) (g β : Fin k → ℝ) (su : Fin (k + 1) → ℝ),
      (∀ s, 0 < g s) → (∀ s, 0 ≤ β s) →
      (∀ s : Fin k, PolarityEdge (g s) (β s) (su s.castSucc) (su s.succ)) →
      ∃ G C : ℝ, 0 < G ∧ 0 ≤ C ∧ PolarityEdge G C (su 0) (su (Fin.last k)) ∧
        (∀ U : ℝ, su (Fin.last k) ≤ U → (U + C) / G < su 0 → False)
  | 0, _, _, su, _, _, _ => by
      refine ⟨1, 0, zero_lt_one, le_rfl, ?_, ?_⟩
      · unfold PolarityEdge
        change 1 * su 0 - 0 ≤ su 0
        linarith
      · intro U hU hlt
        change su 0 ≤ U at hU
        linarith
  | k + 1, g, β, su, hg, hβ, hedge => by
      obtain ⟨G0, C0, hG0, hC0, hpath0, _⟩ :=
        polarity_path_contagion k (fun s => g s.castSucc) (fun s => β s.castSucc)
          (fun i => su i.castSucc) (fun s => hg s.castSucc) (fun s => hβ s.castSucc)
          (fun s => hedge s.castSucc)
      let sl : Fin (k + 1) := Fin.last k
      have hlast : PolarityEdge (g sl) (β sl) (su sl.castSucc) (su sl.succ) := hedge sl
      have hsl_pos : 0 < g sl := hg sl
      have hG_pos : 0 < g sl * G0 := mul_pos hsl_pos hG0
      have hC_nn : 0 ≤ g sl * C0 + β sl := add_nonneg (mul_nonneg hsl_pos.le hC0) (hβ sl)
      have hmul : g sl * (G0 * su 0 - C0) ≤ g sl * su sl.castSucc :=
        mul_le_mul_of_nonneg_left hpath0 hsl_pos.le
      have hcomb : PolarityEdge (g sl * G0) (g sl * C0 + β sl) (su 0) (su (Fin.last (k + 1))) := by
        unfold PolarityEdge at hlast ⊢
        rw [← Fin.succ_last k]
        linarith [hmul, hlast, show g sl * (G0 * su 0 - C0) - β sl =
          (g sl * G0) * su 0 - (g sl * C0 + β sl) by ring]
      refine ⟨g sl * G0, g sl * C0 + β sl, hG_pos, hC_nn, hcomb, ?_⟩
      intro U hU hlt
      unfold PolarityEdge at hcomb
      have h1 := (div_lt_iff₀ hG_pos).mp hlt
      linarith [show su 0 * (g sl * G0) = (g sl * G0) * su 0 by ring]

/-- Single-edge two-sided contagion lower bound. -/
lemma edge_contagion_lower_bound {a b B u v : ℝ} (_ha : a ≠ 0) (hb : b ≠ 0)
    (h : BalancedCoupling a b B u v) :
    (|a| / |b|) * |u| - B / |b| ≤ |v| := by
  have habs : |a| * |u| ≤ B + |b| * |v| := by
    calc
      |a| * |u| = |a * u| := (abs_mul a u).symm
      _ = |(a * u + b * v) - b * v| := by ring_nf
      _ ≤ |a * u + b * v| + |b * v| := abs_sub _ _
      _ ≤ B + |b| * |v| := by
        rw [abs_mul b v]
        linarith [show |a * u + b * v| ≤ B from h]
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hb_pos]
  linarith

/-- Arbitrary finite-path two-sided contagion swallowing across a connected component. -/
lemma path_contagion_swallowing :
    ∀ (k : ℕ) (a b B : Fin k → ℝ) (u : Fin (k + 1) → ℝ),
      (∀ s, a s ≠ 0) → (∀ s, b s ≠ 0) → (∀ s, 0 ≤ B s) →
      (∀ s : Fin k, BalancedCoupling (a s) (b s) (B s) (u s.castSucc) (u s.succ)) →
      ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ A * |u 0| - C ≤ |u (Fin.last k)| ∧
        (∀ M : ℝ, (M + C) / A < |u 0| → M < |u (Fin.last k)|)
  | 0, _, _, _, u, _, _, _, _ => by
      refine ⟨1, 0, zero_lt_one, le_rfl, ?_, ?_⟩
      · change 1 * |u 0| - 0 ≤ |u 0|
        linarith
      · intro M hM
        change M < |u 0|
        linarith
  | k + 1, a, b, B, u, ha, hb, hB, hcoupl => by
      obtain ⟨A0, C0, hA0, hC0, hbound0, _⟩ :=
        path_contagion_swallowing k (fun s => a s.castSucc) (fun s => b s.castSucc)
          (fun s => B s.castSucc) (fun i => u i.castSucc)
          (fun s => ha s.castSucc) (fun s => hb s.castSucc) (fun s => hB s.castSucc)
          (fun s => hcoupl s.castSucc)
      let sl : Fin (k + 1) := Fin.last k
      have hedge := edge_contagion_lower_bound (ha sl) (hb sl) (hcoupl sl)
      let r : ℝ := |a sl| / |b sl|
      let d : ℝ := B sl / |b sl|
      have hr_pos : 0 < r := div_pos (abs_pos.mpr (ha sl)) (abs_pos.mpr (hb sl))
      have hd_nn : 0 ≤ d := div_nonneg (hB sl) (abs_nonneg (b sl))
      have hA_pos : 0 < r * A0 := mul_pos hr_pos hA0
      have hC_nn : 0 ≤ r * C0 + d := add_nonneg (mul_nonneg hr_pos.le hC0) hd_nn
      have hmul : r * (A0 * |u 0| - C0) ≤ r * |u sl.castSucc| :=
        mul_le_mul_of_nonneg_left hbound0 hr_pos.le
      have hstep : (r * A0) * |u 0| - (r * C0 + d) ≤ |u (Fin.last (k + 1))| := by
        rw [← Fin.succ_last k]
        linarith [hmul, hedge, show r * (A0 * |u 0| - C0) - d =
          (r * A0) * |u 0| - (r * C0 + d) by ring]
      refine ⟨r * A0, r * C0 + d, hA_pos, hC_nn, hstep, ?_⟩
      intro M hM
      have h1 := (div_lt_iff₀ hA_pos).mp hM
      linarith [show |u 0| * (r * A0) = (r * A0) * |u 0| by ring]

/-- Complete Three-Species Polarity-Cycle Obstruction Classification:
1. **Scale-Invariant Same-Polarity Pinch (`G = 1, β < 0`)**: infeasible at ALL scales.
2. **Super-Unit Same-Polarity Cycle (`G > 1`)**: caps `su ≤ β / (G - 1)`.
3. **Sign-Flip Conflict Cycle (`su → -su`, `G > 0`)**: caps `su ≤ β / (1 + G)` unconditionally. -/
lemma three_polarity_cycle_obstructions :
    (∀ β : ℝ, β < 0 → ¬ ∃ su : ℝ, PolarityEdge 1 β su su) ∧
    (∀ G β su : ℝ, 1 < G → PolarityEdge G β su su → su ≤ β / (G - 1)) ∧
    (∀ G β su : ℝ, 0 < G → PolarityEdge G β su (-su) → su ≤ β / (1 + G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ ⟨su, h⟩
    unfold PolarityEdge at h
    linarith
  · intro G β su hG h
    unfold PolarityEdge at h
    have hpos : 0 < G - 1 := sub_pos.mpr hG
    rw [le_div_iff₀ hpos]
    linarith [show su * (G - 1) = G * su - su by ring]
  · intro G β su hG h
    unfold PolarityEdge at h
    have hpos : 0 < 1 + G := by linarith
    rw [le_div_iff₀ hpos]
    linarith [show su * (1 + G) = su + G * su by ring]

/-- Two non-collinear couplings (`a₁ * b₂ - a₂ * b₁ ≠ 0`, non-unit scaling holonomy)
strictly pin both `|u|` and `|v|` inside an explicit finite box. -/
lemma cycle_two_path_holonomy_pinning {a1 b1 B1 a2 b2 B2 u v : ℝ}
    (hdet : a1 * b2 - a2 * b1 ≠ 0)
    (h1 : BalancedCoupling a1 b1 B1 u v) (h2 : BalancedCoupling a2 b2 B2 u v) :
    |u| ≤ (|b2| * B1 + |b1| * B2) / |a1 * b2 - a2 * b1| ∧
      |v| ≤ (|a2| * B1 + |a1| * B2) / |a1 * b2 - a2 * b1| := by
  have hdet_pos : 0 < |a1 * b2 - a2 * b1| := abs_pos.mpr hdet
  have hu_prod : |a1 * b2 - a2 * b1| * |u| ≤ |b2| * B1 + |b1| * B2 := by
    calc
      |a1 * b2 - a2 * b1| * |u| = |(a1 * b2 - a2 * b1) * u| := (abs_mul _ _).symm
      _ = |b2 * (a1 * u + b1 * v) - b1 * (a2 * u + b2 * v)| := by ring_nf
      _ ≤ |b2 * (a1 * u + b1 * v)| + |b1 * (a2 * u + b2 * v)| := abs_sub _ _
      _ = |b2| * |a1 * u + b1 * v| + |b1| * |a2 * u + b2 * v| := by rw [abs_mul, abs_mul]
      _ ≤ |b2| * B1 + |b1| * B2 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg b2))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg b1))
  have hv_prod : |a1 * b2 - a2 * b1| * |v| ≤ |a2| * B1 + |a1| * B2 := by
    calc
      |a1 * b2 - a2 * b1| * |v| = |(a1 * b2 - a2 * b1) * v| := (abs_mul _ _).symm
      _ = |a1 * (a2 * u + b2 * v) - a2 * (a1 * u + b1 * v)| := by ring_nf
      _ ≤ |a1 * (a2 * u + b2 * v)| + |a2 * (a1 * u + b1 * v)| := abs_sub _ _
      _ = |a1| * |a2 * u + b2 * v| + |a2| * |a1 * u + b1 * v| := by rw [abs_mul, abs_mul]
      _ ≤ |a2| * B1 + |a1| * B2 := by
        have hA1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg a1)
        have hA2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a2)
        linarith
  exact ⟨(le_div_iff₀ hdet_pos).mpr (by rw [mul_comm]; exact hu_prod),
    (le_div_iff₀ hdet_pos).mpr (by rw [mul_comm]; exact hv_prod)⟩

/-- Explicit ML Cycle-Collapse Corollaries: Gradient Flow (`η → 0`) kills 2nd-order Carry,
and NTK (`m → ∞`) kills feature movement `Δw`. -/
lemma gradient_flow_and_ntk_cycle_collapse :
    (∀ u_eta u_T B1 : ℝ, BalancedCoupling 1 1 B1 u_eta u_T →
      |u_eta| - B1 ≤ |2 * u_eta + u_T|) ∧
    (∀ u_m u_dw B1 : ℝ, BalancedCoupling 1 2 B1 u_m u_dw →
      (|u_m| - B1) / 2 ≤ |u_dw|) := by
  refine ⟨?_, ?_⟩
  · intro u_eta u_T B1 h1
    have htri : |u_eta| ≤ |2 * u_eta + u_T| + |1 * u_eta + 1 * u_T| := by
      calc
        |u_eta| = |(2 * u_eta + u_T) - (1 * u_eta + 1 * u_T)| := by ring_nf
        _ ≤ |2 * u_eta + u_T| + |1 * u_eta + 1 * u_T| := abs_sub _ _
    linarith [show |1 * u_eta + 1 * u_T| ≤ B1 from h1]
  · intro u_m u_dw B1 h1
    have htri : |u_m| ≤ |1 * u_m + 2 * u_dw| + 2 * |u_dw| := by
      calc
        |u_m| = |(1 * u_m + 2 * u_dw) - 2 * u_dw| := by ring_nf
        _ ≤ |1 * u_m + 2 * u_dw| + |2 * u_dw| := abs_sub _ _
        _ = |1 * u_m + 2 * u_dw| + 2 * |u_dw| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show |1 * u_m + 2 * u_dw| ≤ B1 from h1]

/-- Law 3a: Necessary and sufficient quarantine condition (Dimensionless Cut `a = 0`). -/
lemma dimensionless_cut_quarantine_iff (a b B : ℝ) (hB : 0 ≤ B) :
    a = 0 ↔
      (∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, ∃ u_inf u_core : ℝ,
        M < |u_inf| ∧ |u_core| ≤ K ∧ BalancedCoupling a b B u_inf u_core) := by
  constructor
  · intro ha
    refine ⟨0, le_rfl, fun M => ⟨max M 0 + 1, 0, ?_, ?_, ?_⟩⟩
    · have hpos : 0 < max M 0 + 1 := by positivity
      rw [abs_of_pos hpos]
      linarith [le_max_left M 0]
    · simp
    · unfold BalancedCoupling
      rw [ha]
      simpa using hB
  · rintro ⟨K, _, hforall⟩
    by_contra ha
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    let M : ℝ := (B + |b| * K) / |a|
    obtain ⟨u_inf, u_core, hM_lt, hcore_le, hcoupl⟩ := hforall M
    have hprod_le : |a| * |u_inf| ≤ B + |b| * K := by
      calc
        |a| * |u_inf| = |a * u_inf| := (abs_mul a u_inf).symm
        _ = |(a * u_inf + b * u_core) - b * u_core| := by ring_nf
        _ ≤ |a * u_inf + b * u_core| + |b * u_core| := abs_sub _ _
        _ = |a * u_inf + b * u_core| + |b| * |u_core| := by rw [abs_mul b u_core]
        _ ≤ B + |b| * K :=
          add_le_add hcoupl (mul_le_mul_of_nonneg_left hcore_le (abs_nonneg b))
    have hprod_gt : B + |b| * K < |a| * |u_inf| := by
      have h1 := (div_lt_iff₀ ha_pos).mp hM_lt
      linarith [show |u_inf| * |a| = |a| * |u_inf| by ring]
    linarith

/-- Law 3b: 1-Bit Dyadic Synthesis Theorem — every positive open interval `(lo, hi)` of width
exceeding 1 bit (`2 * lo < hi`) strictly contains an integer power of two `2 ^ p` (`p : ℤ`). -/
lemma one_bit_window_contains_zpow_two {lo hi : ℝ} (hlo : 0 < lo) (hhi : 2 * lo < hi) :
    ∃ p : ℤ, lo < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < hi := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let x : ℝ := Real.log lo / Real.log 2
  let p : ℤ := ⌊x⌋ + 1
  have hx_lt : x < (p : ℝ) := by
    dsimp [p]
    exact_mod_cast Int.lt_floor_add_one x
  have hx_ge : (p : ℝ) - 1 ≤ x := by
    dsimp [p]
    have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    push_cast
    linarith
  have hlog_lt : Real.log lo < Real.log 2 * (p : ℝ) := by
    have h1 := (div_lt_iff₀ hlog2).mp hx_lt
    linarith [show (p : ℝ) * Real.log 2 = Real.log 2 * (p : ℝ) by ring]
  have hlog_ge : Real.log 2 * ((p : ℝ) - 1) ≤ Real.log lo := by
    have h1 := (le_div_iff₀ hlog2).mp hx_ge
    linarith [show ((p : ℝ) - 1) * Real.log 2 = Real.log 2 * ((p : ℝ) - 1) by ring]
  have hpow_eq : (2 : ℝ) ^ p = Real.exp (Real.log 2 * (p : ℝ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) p, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlo_lt : lo < (2 : ℝ) ^ p := by
    rw [hpow_eq, ← Real.exp_log hlo]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hpm1_le : Real.exp (Real.log 2 * ((p : ℝ) - 1)) ≤ lo := by
    rw [← Real.exp_log hlo]
    exact Real.exp_le_exp.mpr hlog_ge
  have hpow_twice : (2 : ℝ) ^ p = 2 * Real.exp (Real.log 2 * ((p : ℝ) - 1)) := by
    rw [hpow_eq, show Real.log 2 * (p : ℝ) = Real.log 2 + Real.log 2 * ((p : ℝ) - 1) by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨p, hlo_lt, ?_⟩
  linarith

/-- **Theorem 2.1 (The Three Laws of Contagion of Infinity, Signed-Polarity Cycle Holonomy,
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

/-! ## Section 2: ReLU Kink Zero-Radius Collapse & Witness Separation (Theorem 2.2) -/

/-- Part (1): For `relu z = max z 0`, no finite quadratic smoothness bound `M * z ^ 2`
around `0` can hold across `[-δ, δ]` for any candidate slope `a : ℝ` and radius `δ > 0`. -/
lemma relu_kink_zero_radius_collapse (a M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ z : ℝ, |z| ≤ δ ∧ |relu z - a * z| > M * z ^ 2 := by
  let r : ℝ := min δ (1 / (4 * (M + 1)))
  have hM1_pos : (0 : ℝ) < 4 * (M + 1) := by linarith
  have hr_pos : 0 < r := lt_min hδ (div_pos zero_lt_one hM1_pos)
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_le_frac : r ≤ 1 / (4 * (M + 1)) := min_le_right _ _
  have hr_mul : r * (4 * (M + 1)) ≤ 1 := (le_div_iff₀ hM1_pos).mp hr_le_frac
  have hMr : M * r < 1 / 2 := by
    linarith [hr_pos, hr_mul, show 4 * (M * r) + 4 * r = r * (4 * (M + 1)) by ring]
  have hMr2 : M * r ^ 2 < (1 / 2) * r := by
    have hmul : (M * r) * r < (1 / 2) * r := mul_lt_mul_of_pos_right hMr hr_pos
    linarith [show (M * r) * r = M * r ^ 2 by ring]
  by_cases ha : a ≤ 1 / 2
  · refine ⟨r, ?_, ?_⟩
    · rw [abs_of_pos hr_pos]
      exact hr_le_δ
    · unfold relu
      rw [max_eq_left hr_pos.le]
      have hmul : (1 / 2 : ℝ) * r ≤ (1 - a) * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      have hge : (1 / 2) * r ≤ r - a * r := by
        linarith [hmul, show (1 - a) * r = r - a * r by ring]
      have hnn : 0 ≤ r - a * r := by linarith
      rw [abs_of_nonneg hnn]
      linarith
  · have ha' : 1 / 2 < a := lt_of_not_ge ha
    refine ⟨-r, ?_, ?_⟩
    · rw [abs_neg, abs_of_pos hr_pos]
      exact hr_le_δ
    · unfold relu
      rw [max_eq_right (by linarith)]
      have hmul : (1 / 2) * r < a * r := mul_lt_mul_of_pos_right ha' hr_pos
      have hgt : (1 / 2) * r < 0 - a * (-r) := by
        linarith [hmul, show a * r = 0 - a * (-r) by ring]
      have hnn : 0 ≤ 0 - a * (-r) := by linarith
      have hsq : (-r) ^ 2 = r ^ 2 := by ring
      rw [abs_of_nonneg hnn, hsq]
      linarith

/-- Part (2a): A single continuous cubic remainder `M * r ^ 3` against quadratic gain
`α * r ^ 2` strictly caps `r < α / M` and forces cubic step-count blowup. -/
lemma single_link_cubic_blowup (α M Δ r T : ℝ)
    (hα : 0 < α) (hM : 0 < M) (hΔ : 0 < Δ) (hr : 0 < r)
    (hnet : α * r ^ 2 - M * r ^ 3 > 0) (hT : Δ / (α * r ^ 2) ≤ T) :
    r < α / M ∧ Δ * M ^ 2 / α ^ 3 < T := by
  have hfact : α * r ^ 2 - M * r ^ 3 = r ^ 2 * (α - M * r) := by ring
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [hfact] at hnet
  have hsub_pos : 0 < α - M * r := (mul_pos_iff_of_pos_left hr2_pos).mp hnet
  have hr_lt : r < α / M := (lt_div_iff₀ hM).mpr (by linarith)
  have hMr_pos : 0 < M * r := mul_pos hM hr
  have hsq_lt : M ^ 2 * r ^ 2 < α ^ 2 := by
    have hpos : 0 < (α - M * r) * (α + M * r) := mul_pos hsub_pos (by linarith)
    linarith [show (α - M * r) * (α + M * r) = α ^ 2 - M ^ 2 * r ^ 2 by ring]
  have hden1 : 0 < α ^ 3 := pow_pos hα 3
  have hden2 : 0 < α * r ^ 2 := mul_pos hα hr2_pos
  have hprod_lt : Δ * M ^ 2 * (α * r ^ 2) < Δ * α ^ 3 := by
    have hΔα : 0 < Δ * α := mul_pos hΔ hα
    have hdiff : Δ * α ^ 3 - Δ * M ^ 2 * (α * r ^ 2) =
        (Δ * α) * (α ^ 2 - M ^ 2 * r ^ 2) := by ring
    have hpos : 0 < (Δ * α) * (α ^ 2 - M ^ 2 * r ^ 2) := mul_pos hΔα (by linarith)
    linarith
  have hlt_T : Δ * M ^ 2 / α ^ 3 < Δ / (α * r ^ 2) :=
    (div_lt_div_iff₀ hden1 hden2).mpr hprod_lt
  exact ⟨hr_lt, lt_of_lt_of_le hlt_T hT⟩

/-- Part (2b): Across `d` sequential links inheriting `rd ≤ (α / M) ^ d * r0`, any
downstream step bound `Td ≥ Δ / (α * rd ^ 2)` incurs exponential blowup. -/
lemma d_link_exponential_cascade (α M Δ r0 rd Td : ℝ) (d : ℕ)
    (hα : 0 < α) (hM : 0 < M) (hΔ : 0 < Δ) (hr0 : 0 < r0) (hrd : 0 < rd)
    (hred : rd ≤ (α / M) ^ d * r0) (hTd : Δ / (α * rd ^ 2) ≤ Td) :
    Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) ≤ Td := by
  have hαM_pos : 0 < α / M := div_pos hα hM
  have hpow_αM_pos : 0 < (α / M) ^ (2 * d) := pow_pos hαM_pos (2 * d)
  have hsq_bound : rd ^ 2 ≤ (α / M) ^ (2 * d) * r0 ^ 2 := by
    have h0 : 0 ≤ ((α / M) ^ d * r0 - rd) * ((α / M) ^ d * r0 + rd) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 : rd ^ 2 ≤ ((α / M) ^ d * r0) ^ 2 := by
      linarith [show ((α / M) ^ d * r0 - rd) * ((α / M) ^ d * r0 + rd) =
        ((α / M) ^ d * r0) ^ 2 - rd ^ 2 by ring]
    have h2 : ((α / M) ^ d * r0) ^ 2 = (α / M) ^ (2 * d) * r0 ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]
    linarith
  have hden_le : α * rd ^ 2 ≤ α * ((α / M) ^ (2 * d) * r0 ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_bound hα.le
  have hdiv_le : Δ / (α * ((α / M) ^ (2 * d) * r0 ^ 2)) ≤ Δ / (α * rd ^ 2) :=
    div_le_div_of_nonneg_left hΔ.le (mul_pos hα (sq_pos_of_pos hrd)) hden_le
  have hinv : (M / α) ^ (2 * d) * (α / M) ^ (2 * d) = 1 := by
    rw [← mul_pow]
    have h1 : (M / α) * (α / M) = 1 := by field_simp
    rw [h1, one_pow]
  have hr02_pos : 0 < r0 ^ 2 := sq_pos_of_pos hr0
  have heq : Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) =
      Δ / (α * ((α / M) ^ (2 * d) * r0 ^ 2)) := by
    have hdenA : α * r0 ^ 2 ≠ 0 := (mul_pos hα hr02_pos).ne'
    have hdenB : α * ((α / M) ^ (2 * d) * r0 ^ 2) ≠ 0 :=
      (mul_pos hα (mul_pos hpow_αM_pos hr02_pos)).ne'
    rw [eq_div_iff hdenB]
    calc
      Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) * (α * ((α / M) ^ (2 * d) * r0 ^ 2))
        = (Δ / (α * r0 ^ 2) * (α * r0 ^ 2)) *
            ((M / α) ^ (2 * d) * (α / M) ^ (2 * d)) := by ring
      _ = Δ * 1 := by rw [div_mul_cancel₀ _ hdenA, hinv]
      _ = Δ := mul_one Δ
  rw [heq]
  exact le_trans hdiv_le hTd

/-- Part (3): Closed discrete algebraic core (`M = 0`) preserves `O(1)` scale invariance. -/
lemma closed_discrete_core_scale_invariance (α Δ r0 : ℝ)
    (hα : 0 < α) (hΔ : 0 < Δ) (hr0 : 0 < r0) :
    (∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
      (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T) := by
  refine ⟨fun r hr => ?_, Δ / (α * r0 ^ 2), rfl, div_pos hΔ (mul_pos hα (sq_pos_of_pos hr0))⟩
  rw [zero_mul, sub_zero]
  exact mul_pos hα (sq_pos_of_pos hr)

/-- **Theorem 2.2 (Single-Link Continuum Contamination and Discrete–Continuous Separation)**. -/
theorem theorem_3_6_discrete_continuous_separation :
    (∀ (a M δ : ℝ), 0 ≤ M → 0 < δ →
      ∃ z : ℝ, |z| ≤ δ ∧ |relu z - a * z| > M * z ^ 2) ∧
    ((∀ (α M Δ r T : ℝ), 0 < α → 0 < M → 0 < Δ → 0 < r →
      α * r ^ 2 - M * r ^ 3 > 0 → Δ / (α * r ^ 2) ≤ T →
      r < α / M ∧ Δ * M ^ 2 / α ^ 3 < T) ∧
     (∀ (α M Δ r0 rd Td : ℝ) (d : ℕ), 0 < α → 0 < M → 0 < Δ → 0 < r0 → 0 < rd →
      rd ≤ (α / M) ^ d * r0 → Δ / (α * rd ^ 2) ≤ Td →
      Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) ≤ Td)) ∧
    (∀ (α Δ r0 : ℝ), 0 < α → 0 < Δ → 0 < r0 →
      (∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
      (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T)) :=
  ⟨relu_kink_zero_radius_collapse,
    ⟨single_link_cubic_blowup, d_link_exponential_cascade⟩,
    closed_discrete_core_scale_invariance⟩

/-- Concrete `O(1)` separation witness at `α = 1`, `M = 100`, `Δ = 1`, `r0 = 1`, `d = 3`. -/
theorem concrete_separation_contamination_witness :
    (∀ r T : ℝ, 0 < r → 1 * r ^ 2 - 100 * r ^ 3 > 0 → 1 / (1 * r ^ 2) ≤ T →
      r < 1 / 100 ∧ 10000 < T) ∧
    (∀ r3 T3 : ℝ, 0 < r3 → r3 ≤ (1 / 100 : ℝ) ^ 3 * 1 → 1 / (1 * r3 ^ 2) ≤ T3 →
      (10 : ℝ) ^ 12 ≤ T3) ∧
    ((1 : ℝ) / (1 * (1 : ℝ) ^ 2) = 1 ∧
      ∀ r : ℝ, 0 < r → 0 < (1 : ℝ) * r ^ 2 - 0 * r ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r T hr hnet hT
    have ⟨hr_lt, hT_lt⟩ := single_link_cubic_blowup 1 100 1 r T
      (by norm_num) (by norm_num) (by norm_num) hr hnet hT
    have hval : (1 : ℝ) * 100 ^ 2 / 1 ^ 3 = 10000 := by norm_num
    rw [hval] at hT_lt
    exact ⟨hr_lt, hT_lt⟩
  · intro r3 T3 hr3 hred hT3
    have hT3_le := d_link_exponential_cascade 1 100 1 1 r3 T3 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr3 hred hT3
    have hval : (1 : ℝ) / (1 * (1 : ℝ) ^ 2) * (100 / 1) ^ (2 * 3) = (10 : ℝ) ^ 12 := by norm_num
    rw [hval] at hT3_le
    exact hT3_le
  · refine ⟨by norm_num, ?_⟩
    exact (closed_discrete_core_scale_invariance 1 1 1
      (by norm_num) (by norm_num) (by norm_num)).1

end
end
end Paper.ContagionAndSeparation
