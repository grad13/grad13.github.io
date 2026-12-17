module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.Wavelets.ReluHaarWavelets
public import Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch09_InverseAndPackets.FaberSchauderInverse

Chapter 9 proofs of ReLU Faber–Schauder Analysis & `H¹` Parseval (`theorem_5_4_relu_faber_schauder_analysis_and_h1_parseval`) and Piecewise-Linear Faber–Schauder Synthesis (`theorem_8_1b_piecewise_linear_faber_schauder_synthesis`).
-/

namespace Paper.Chapters.Ch09_InverseAndPackets.FaberSchauderInverse

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.Wavelets.ReluHaarWavelets
open Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.4 (Exact `ReLU` Faber–Schauder Forward Analysis & 2-Level Dyadic `H^1` Parseval)**:
1. **Exact Forward Analysis Identity (Dirichlet Inner Product = 2 × Midpoint Excess)**:
   For any interval `a ≤ b` with midpoint `m = (a + b) / 2` and any `C¹` function `f` with
   continuous derivative `f'`,
   `∫ z in a..b, f' z * dyadicHaar a b z = 2 * (f m - (f a + f b) / 2)`.
2. **Exact 2-Level Dyadic `H^1` Parseval Identity on `[0, 1]`**:
   For `g(z) = c₀ + c₁ * dyadicHaar 0 1 z + c₂ * dyadicHaar 0 (1/2) z + c₃ * dyadicHaar (1/2) 1 z`,
   `∫ z in (0 : ℝ)..1, (g z) ^ 2 = c₀ ^ 2 + c₁ ^ 2 + (1 / 2) * c₂ ^ 2 + (1 / 2) * c₃ ^ 2`. -/
theorem theorem_5_4_relu_faber_schauder_analysis_and_h1_parseval :
    -- (1) Exact Faber–Schauder forward analysis identity
    (∀ {a b : ℝ}, a ≤ b → ∀ (f f' : ℝ → ℝ),
      (∀ z ∈ Set.uIcc a b, HasDerivAt f (f' z) z) →
      Continuous f' →
      ∫ z in a..b, f' z * dyadicHaar a b z = 2 * (f ((a + b) / 2) - (f a + f b) / 2)) ∧
    -- (2) Exact 2-level dyadic H^1 Parseval identity on [0, 1]
    (∀ (c₀ c₁ c₂ c₃ : ℝ),
      ∫ z in (0 : ℝ)..1,
          (c₀ + c₁ * dyadicHaar 0 1 z + c₂ * dyadicHaar 0 (1 / 2) z +
            c₃ * dyadicHaar (1 / 2) 1 z) ^ 2 =
        c₀ ^ 2 + c₁ ^ 2 + (1 / 2) * c₂ ^ 2 + (1 / 2) * c₃ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro a b hab f f' hf hcont
    set m : ℝ := (a + b) / 2
    have hm1 : a ≤ m := by dsimp [m]; linarith
    have hm2 : m ≤ b := by dsimp [m]; linarith
    have hcongr : ∀ {p q : ℝ} (hpq : p ≤ q) {g₁ g₂ : ℝ → ℝ},
        (∀ x ∈ Set.Ioo p q, g₁ x = g₂ x) →
        ∫ x in p..q, g₁ x = ∫ x in p..q, g₂ x := by
      intro p q hpq g₁ g₂ hfg
      rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg
    have hint_congr : ∀ {p q : ℝ} (hpq : p ≤ q) {g₁ g₂ : ℝ → ℝ},
        IntervalIntegrable g₂ MeasureTheory.volume p q →
        (∀ x ∈ Set.Ioo p q, g₁ x = g₂ x) →
        IntervalIntegrable g₁ MeasureTheory.volume p q := by
      intro p q hpq g₁ g₂ hg₂ hfg
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq] at hg₂ ⊢
      exact hg₂.congr_fun (fun x hx => (hfg x hx).symm) measurableSet_Ioo
    have hi1 : IntervalIntegrable (fun z => f' z * dyadicHaar a b z) MeasureTheory.volume a m :=
      hint_congr hm1 (hcont.intervalIntegrable a m) (fun z hz => by
        rw [dyadicHaar_eq_one_on_left hz, mul_one])
    have hi2 : IntervalIntegrable (fun z => f' z * dyadicHaar a b z) MeasureTheory.volume m b :=
      hint_congr hm2 (g₂ := fun z => -f' z)
        ((continuous_neg.comp hcont).intervalIntegrable m b) (fun z hz => by
          rw [dyadicHaar_eq_neg_one_on_right hz]; ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [hcongr hm1 (g₂ := f') (fun z hz => by rw [dyadicHaar_eq_one_on_left hz, mul_one]),
        hcongr hm2 (g₂ := fun z => -f' z) (fun z hz => by rw [dyadicHaar_eq_neg_one_on_right hz]; ring),
        intervalIntegral.integral_neg]
    have hftc1 : ∫ z in a..m, f' z = f m - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hf z (by
          rw [Set.uIcc_of_le hab]; rw [Set.uIcc_of_le hm1] at hz; exact ⟨hz.1, le_trans hz.2 hm2⟩))
        (hcont.intervalIntegrable a m)
    have hftc2 : ∫ z in m..b, f' z = f b - f m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => hf z (by
          rw [Set.uIcc_of_le hab]; rw [Set.uIcc_of_le hm2] at hz; exact ⟨le_trans hm1 hz.1, hz.2⟩))
        (hcont.intervalIntegrable m b)
    rw [hftc1, hftc2]
    ring
  · intro c₀ c₁ c₂ c₃
    -- Piecewise constant on the 4 dyadic quarters [0, 1/4], [1/4, 1/2], [1/2, 3/4], [3/4, 1]
    let g : ℝ → ℝ := fun z =>
      (c₀ + c₁ * dyadicHaar 0 1 z + c₂ * dyadicHaar 0 (1 / 2) z + c₃ * dyadicHaar (1 / 2) 1 z) ^ 2
    have hcongr : ∀ {p q : ℝ} (hpq : p ≤ q) (val : ℝ),
        (∀ z ∈ Set.Ioo p q, g z = val) →
        IntervalIntegrable g MeasureTheory.volume p q ∧ ∫ z in p..q, g z = (q - p) * val := by
      intro p q hpq val hval
      have hint : IntervalIntegrable g MeasureTheory.volume p q := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
        exact ((intervalIntegrable_const (c := val) (a := p) (b := q)).1.mono_set
          Set.Ioo_subset_Ioc_self).congr_fun (fun z hz => (hval z hz).symm) measurableSet_Ioo
      have heq : ∫ z in p..q, g z = ∫ _ in p..q, val := by
        rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hval
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      exact ⟨hint, rfl⟩
    have hq1 := hcongr (p := (0 : ℝ)) (q := 1 / 4) (by norm_num) ((c₀ + c₁ + c₂) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = 1 := dyadicHaar_eq_one_on_left ⟨hz.1, by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = 1 := dyadicHaar_eq_one_on_left ⟨hz.1, by linarith [hz.2]⟩
      have h3 : dyadicHaar (1 / 2) 1 z = 0 := dyadicHaar_eq_zero_of_le_left (by linarith [hz.2])
      rw [h1, h2, h3]; ring)
    have hq2 := hcongr (p := (1 / 4 : ℝ)) (q := 1 / 2) (by norm_num) ((c₀ + c₁ - c₂) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = 1 := dyadicHaar_eq_one_on_left ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h3 : dyadicHaar (1 / 2) 1 z = 0 := dyadicHaar_eq_zero_of_le_left hz.2.le
      rw [h1, h2, h3]; ring)
    have hq3 := hcongr (p := (1 / 2 : ℝ)) (q := 3 / 4) (by norm_num) ((c₀ - c₁ + c₃) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = 0 := dyadicHaar_eq_zero_of_ge_right hz.1.le
      have h3 : dyadicHaar (1 / 2) 1 z = 1 := dyadicHaar_eq_one_on_left ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [h1, h2, h3]; ring)
    have hq4 := hcongr (p := (3 / 4 : ℝ)) (q := 1) (by norm_num) ((c₀ - c₁ - c₃) ^ 2) (fun z hz => by
      dsimp [g]
      have h1 : dyadicHaar 0 1 z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h2 : dyadicHaar 0 (1 / 2) z = 0 := dyadicHaar_eq_zero_of_ge_right (by linarith [hz.1])
      have h3 : dyadicHaar (1 / 2) 1 z = -1 := dyadicHaar_eq_neg_one_on_right ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [h1, h2, h3]; ring)
    change ∫ z in (0 : ℝ)..1, g z = _
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hq1.1.trans hq2.1).trans hq3.1) hq4.1,
        ← intervalIntegral.integral_add_adjacent_intervals (hq1.1.trans hq2.1) hq3.1,
        ← intervalIntegral.integral_add_adjacent_intervals hq1.1 hq2.1,
        hq1.2, hq2.2, hq3.2, hq4.2]
    ring

/-! ## Section 5: GNN Over-Smoothing Exponential Collapse vs. `Jet-GNN` Rescue (Theorem 5.5) -/

/-- **Theorem 8.1b (Arbitrary-Level Piecewise-Linear Faber–Schauder Synthesis & `H¹` Parseval)**:
1. If `IsDyadicPiecewiseLinear J f`, then `faberRecon f J z = f z` for all `z ∈ [0, 1]`.
2. `dyadicH1Energy J f = (f 1 - f 0)^2 + ∑_{j < J} 2^{j+2} ∑_{k < 2^j} (faberCoeff f j k)^2`. -/
theorem theorem_8_1b_piecewise_linear_faber_schauder_synthesis (J : ℕ) (f : ℝ → ℝ) :
    (IsDyadicPiecewiseLinear J f →
      ∀ z ∈ Set.Icc (0 : ℝ) 1, faberRecon f J z = f z) ∧
    (dyadicH1Energy J f =
      (f 1 - f 0) ^ 2 +
        ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 2) *
          ∑ k ∈ Finset.range (2 ^ j), (faberCoeff f j k) ^ 2) := by
  constructor
  · intro hf z ⟨hz0, hz1⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rcases lt_or_eq_of_le hz1 with hz_lt | rfl
    · let u : ℝ := (2 : ℝ) ^ J * z
      have hu0 : 0 ≤ u := mul_nonneg hpow_pos.le hz0
      have hu_lt : u < (2 : ℝ) ^ J := by dsimp [u]; nlinarith
      let r_nat : ℕ := ⌊u⌋₊
      have hr_lt : r_nat < 2 ^ J := by
        by_contra hge
        have hcast : ((2 ^ J : ℕ) : ℝ) ≤ (r_nat : ℝ) := by
          exact_mod_cast Nat.le_of_not_lt hge
        have hle : (r_nat : ℝ) ≤ u := Nat.floor_le hu0
        push_cast at hcast; linarith
      let r : Fin (2 ^ J) := ⟨r_nat, hr_lt⟩
      let t : ℝ := u - (r_nat : ℝ)
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨sub_nonneg.mpr (Nat.floor_le hu0), ?_⟩
        have hlt1 : u < (r_nat : ℝ) + 1 := Nat.lt_floor_add_one u
        linarith
      have hz_eq : (((r : ℕ) : ℝ) + t) / (2 : ℝ) ^ J = z := by
        dsimp [r, t, u]; field_simp; ring
      have hr1 : (((r : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J = (((r_nat + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ J := by
        dsimp [r]; push_cast; rfl
      rw [← hz_eq, isDyadicPiecewiseLinear_faberRecon f J r t ht, hf r t ht]
      dsimp [r] at hr1 ⊢
      rw [faberRecon_dyadic_node f J (Nat.le_of_lt hr_lt), hr1,
        faberRecon_dyadic_node f J hr_lt]
    · have h1 : (1 : ℝ) = ((2 ^ J : ℕ) : ℝ) / (2 : ℝ) ^ J := by
        push_cast; exact (div_self hpow_pos.ne').symm
      rw [h1]; exact faberRecon_dyadic_node f J (le_refl _)
  · induction J with
    | zero => simp [dyadicH1Energy]
    | succ J ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        unfold dyadicH1Energy
        have h2J : 2 ^ (J + 1) = 2 * 2 ^ J := Nat.pow_succ'
        conv_lhs => rw [h2J]
        rw [sum_range_two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hleft : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (J + 1) = (k : ℝ) / (2 : ℝ) ^ J := by
          rw [pow_succ]; push_cast; field_simp
        have hmid1 : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (J + 1) =
            (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (J + 1) := by push_cast; ring
        have hmid2 : ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (J + 1) =
            (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (J + 1) := by push_cast; ring
        have hright : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (J + 1) =
            ((k : ℝ) + 1) / (2 : ℝ) ^ J := by
          rw [pow_succ]; push_cast; field_simp; ring
        rw [hleft, hmid1, hmid2, hright]
        unfold faberCoeff
        have hp1 : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by rw [pow_succ']
        have hp2 : (2 : ℝ) ^ (J + 2) = 4 * (2 : ℝ) ^ J := by rw [pow_succ', pow_succ']; ring
        rw [hp1, hp2]; ring

/-! ## Section 2: Data Augmentation as Orthogonal `r`-Axis Reynolds Projection (`prop:data-aug`) -/

end
end
end Paper.Chapters.Ch09_InverseAndPackets.FaberSchauderInverse
