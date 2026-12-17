module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.PolarityContagion — Signed-Polarity Contagion, Cycle Holonomy & Dyadic Synthesis

Reusable primitives and helper lemmas for the Three Laws of Contagion of Infinity,
signed-polarity cycle obstructions, two-path scaling holonomy pinning, dimensionless cut
quarantine, and 1-bit dyadic power-of-two realizability.
-/

namespace Paper.Library.LimitPurged.PolarityContagion

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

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
lemma edge_contagion_lower_bound {a b B u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : BalancedCoupling a b B u v) :
    (|a| / |b|) * |u| - B / |b| ≤ |v| := by
  have _ := ha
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

end
end
end Paper.Library.LimitPurged.PolarityContagion
