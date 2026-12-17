module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs

Dyadic Faber–Schauder hats, piecewise-linear closure lemmas, nodal reconstruction, and geometric tail helpers for power-law scaling.
-/

namespace Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Unit Faber–Schauder hat function on `[0, 1]` with apex `1` at `1/2` and `0` outside `(0, 1)`. -/
def unitHat (u : ℝ) : ℝ := max (1 - |2 * u - 1|) 0

/-- Dyadic Faber–Schauder hat function at scale `j` and shift `k`, supported on
`[k / 2^j, (k + 1) / 2^j]` with value `1` at midpoint `(2 * k + 1) / 2^(j + 1)`. -/
def dyadicHat (j k : ℕ) (z : ℝ) : ℝ :=
  max (1 - |(2 : ℝ) ^ (j + 1) * z - (2 * (k : ℝ) + 1)|) 0

lemma dyadicHat_eq_unitHat (j k : ℕ) (z : ℝ) :
    dyadicHat j k z = unitHat ((2 : ℝ) ^ j * z - (k : ℝ)) := by
  unfold dyadicHat unitHat
  have h : (2 : ℝ) ^ (j + 1) * z - (2 * (k : ℝ) + 1) = 2 * ((2 : ℝ) ^ j * z - (k : ℝ)) - 1 := by
    rw [pow_succ']; ring
  rw [h]

/-- `f` is affine on every dyadic cell `[r / 2^J, (r + 1) / 2^J]` at level `J`. -/
def IsDyadicPiecewiseLinear (J : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (r : Fin (2 ^ J)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f ((((r : ℕ) : ℝ) + t) / (2 : ℝ) ^ J) =
      (1 - t) * f (((r : ℕ) : ℝ) / (2 : ℝ) ^ J) + t * f ((((r : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J)

/-- Exact second-difference Faber–Schauder midpoint detail coefficient `c_{j,k}(f)`. -/
def faberCoeff (f : ℝ → ℝ) (j k : ℕ) : ℝ :=
  f ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ (j + 1)) -
    (f ((k : ℝ) / (2 : ℝ) ^ j) + f (((k : ℝ) + 1) / (2 : ℝ) ^ j)) / 2

/-- Level-`J` Faber–Schauder synthesis with boundary harmonic chord `f(0) + (f(1) - f(0)) z`. -/
def faberRecon (f : ℝ → ℝ) (J : ℕ) (z : ℝ) : ℝ :=
  f 0 + (f 1 - f 0) * z +
    ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2 ^ j), faberCoeff f j k * dyadicHat j k z

/-- Exact level-`J` piecewise-constant dyadic slope `L²` (`H¹` Dirichlet) energy. -/
def dyadicH1Energy (J : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ J),
    (2 : ℝ) ^ J * (f (((r : ℝ) + 1) / (2 : ℝ) ^ J) - f ((r : ℝ) / (2 : ℝ) ^ J)) ^ 2

lemma dyadicHat_cell_eval (j k r : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dyadicHat j k (((r : ℝ) + s) / (2 : ℝ) ^ (j + 1)) =
      if r = 2 * k then s else if r = 2 * k + 1 then 1 - s else 0 := by
  have hpow : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  unfold dyadicHat; rw [mul_div_cancel₀ _ hpow]
  rcases (by omega : r = 2 * k ∨ r = 2 * k + 1 ∨ r + 1 ≤ 2 * k ∨ 2 * k + 2 ≤ r) with
    rfl | rfl | hlt | hgt
  · simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * (k : ℝ) + s - (2 * (k : ℝ) + 1) = s - 1 by ring,
      abs_of_nonpos (by linarith), show 1 - -(s - 1) = s by ring]
    exact max_eq_left hs0
  · have hne : 2 * k + 1 ≠ 2 * k := by omega
    simp only [hne, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 * (k : ℝ) + 1 + s - (2 * (k : ℝ) + 1) = s by ring, abs_of_nonneg hs0]
    exact max_eq_left (by linarith)
  · have h1 : r ≠ 2 * k := by omega
    have h2 : r ≠ 2 * k + 1 := by omega
    have hcast : (r : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast hlt
    simp only [h1, h2, ↓reduceIte]; rw [abs_of_nonpos (by linarith)]
    exact max_eq_right (by linarith)
  · have h1 : r ≠ 2 * k := by omega
    have h2 : r ≠ 2 * k + 1 := by omega
    have hcast : 2 * (k : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hgt
    simp only [h1, h2, ↓reduceIte]; rw [abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)

lemma isDyadicPiecewiseLinear_zero_affine (a b : ℝ) :
    IsDyadicPiecewiseLinear 0 (fun z => a + b * z) := by
  intro r t _
  have hr : (r : ℕ) = 0 := by have := r.2; omega
  rw [hr]; simp; ring

lemma IsDyadicPiecewiseLinear.add {J : ℕ} {f g : ℝ → ℝ}
    (hf : IsDyadicPiecewiseLinear J f) (hg : IsDyadicPiecewiseLinear J g) :
    IsDyadicPiecewiseLinear J (fun z => f z + g z) := fun r t ht => by
  simp only [hf r t ht, hg r t ht]; ring

lemma IsDyadicPiecewiseLinear.const_mul {J : ℕ} {f : ℝ → ℝ} (c : ℝ)
    (hf : IsDyadicPiecewiseLinear J f) :
    IsDyadicPiecewiseLinear J (fun z => c * f z) := fun r t ht => by
  simp only [hf r t ht]; ring

lemma isDyadicPiecewiseLinear_sum {J : ℕ} {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IsDyadicPiecewiseLinear J (g i)) :
    IsDyadicPiecewiseLinear J (fun z => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _; simp
  | @insert a s ha ih =>
      have h1 := hg a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      intro r t ht
      simp only [Finset.sum_insert ha]
      exact (h1.add h2) r t ht

lemma IsDyadicPiecewiseLinear.succ {J : ℕ} {f : ℝ → ℝ}
    (hf : IsDyadicPiecewiseLinear J f) : IsDyadicPiecewiseLinear (J + 1) f := by
  intro r t ⟨ht0, ht1⟩
  let r0 : ℕ := (r : ℕ)
  have hr_bound : r0 < 2 ^ (J + 1) := r.2
  let q : Fin (2 ^ J) := ⟨r0 / 2, by rw [Nat.pow_succ] at hr_bound; omega⟩
  have hpow : (2 : ℝ) ^ J ≠ 0 := by positivity
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  change f (((r0 : ℝ) + t) / (2 : ℝ) ^ (J + 1)) =
    (1 - t) * f ((r0 : ℝ) / (2 : ℝ) ^ (J + 1)) + t * f (((r0 : ℝ) + 1) / (2 : ℝ) ^ (J + 1))
  rcases (by dsimp [q]; omega : r0 = 2 * (q : ℕ) ∨ r0 = 2 * (q : ℕ) + 1) with hev | hod
  · have ha : ((r0 : ℝ) + t) / (2 : ℝ) ^ (J + 1) = (((q : ℕ) : ℝ) + t / 2) / (2 : ℝ) ^ J := by
      rw [hev, pow_succ]; push_cast; field_simp
    have hb : (r0 : ℝ) / (2 : ℝ) ^ (J + 1) = ((q : ℕ) : ℝ) / (2 : ℝ) ^ J := by
      rw [hev, pow_succ]; push_cast; field_simp
    have hc : ((r0 : ℝ) + 1) / (2 : ℝ) ^ (J + 1) =
        (((q : ℕ) : ℝ) + (1 / 2 : ℝ)) / (2 : ℝ) ^ J := by
      rw [hev, pow_succ]; push_cast; field_simp
    rw [ha, hb, hc, hf q (t / 2) ⟨by linarith, by linarith⟩, hf q (1 / 2) hhalf]; ring
  · have ha : ((r0 : ℝ) + t) / (2 : ℝ) ^ (J + 1) =
        (((q : ℕ) : ℝ) + (1 + t) / 2) / (2 : ℝ) ^ J := by
      rw [hod, pow_succ]; push_cast; field_simp; ring
    have hb : (r0 : ℝ) / (2 : ℝ) ^ (J + 1) = (((q : ℕ) : ℝ) + (1 / 2 : ℝ)) / (2 : ℝ) ^ J := by
      rw [hod, pow_succ]; push_cast; field_simp
    have hc : ((r0 : ℝ) + 1) / (2 : ℝ) ^ (J + 1) = (((q : ℕ) : ℝ) + 1) / (2 : ℝ) ^ J := by
      rw [hod, pow_succ]; push_cast; field_simp; ring
    rw [ha, hb, hc, hf q ((1 + t) / 2) ⟨by linarith, by linarith⟩, hf q (1 / 2) hhalf]; ring

lemma isDyadicPiecewiseLinear_dyadicHat (j k : ℕ) :
    IsDyadicPiecewiseLinear (j + 1) (dyadicHat j k) := by
  intro r t ⟨ht0, ht1⟩
  have h0 : ((r : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) = (((r : ℕ) : ℝ) + 0) / (2 : ℝ) ^ (j + 1) := by ring
  rw [dyadicHat_cell_eval j k r ht0 ht1, h0,
    dyadicHat_cell_eval j k r (le_refl 0) zero_le_one,
    dyadicHat_cell_eval j k r zero_le_one (le_refl 1)]
  split_ifs <;> ring

lemma isDyadicPiecewiseLinear_faberRecon (f : ℝ → ℝ) :
    ∀ J : ℕ, IsDyadicPiecewiseLinear J (faberRecon f J)
  | 0 => by
      have h0 : faberRecon f 0 = fun z => f 0 + (f 1 - f 0) * z := by ext z; simp [faberRecon]
      rw [h0]; exact isDyadicPiecewiseLinear_zero_affine (f 0) (f 1 - f 0)
  | J + 1 => by
      have hlayer : IsDyadicPiecewiseLinear (J + 1)
          (fun z => ∑ k ∈ Finset.range (2 ^ J), faberCoeff f J k * dyadicHat J k z) :=
        isDyadicPiecewiseLinear_sum _ _ fun k _ =>
          (isDyadicPiecewiseLinear_dyadicHat J k).const_mul (faberCoeff f J k)
      have heq : faberRecon f (J + 1) = fun z =>
          faberRecon f J z + ∑ k ∈ Finset.range (2 ^ J), faberCoeff f J k * dyadicHat J k z := by
        ext z; simp [faberRecon, Finset.sum_range_succ, add_assoc]
      rw [heq]; exact (isDyadicPiecewiseLinear_faberRecon f J).succ.add hlayer

lemma faberRecon_dyadic_node (f : ℝ → ℝ) :
    ∀ (J : ℕ) {m : ℕ}, m ≤ 2 ^ J →
      faberRecon f J ((m : ℝ) / (2 : ℝ) ^ J) = f ((m : ℝ) / (2 : ℝ) ^ J)
  | 0, m, hm => by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simp [faberRecon]
      · simp only [faberRecon, Nat.cast_one, pow_zero, div_one, mul_one,
          Finset.range_zero, Finset.sum_empty, add_zero]; ring
  | J + 1, m, hm => by
      have hstep (z : ℝ) : faberRecon f (J + 1) z =
          faberRecon f J z + ∑ k ∈ Finset.range (2 ^ J), faberCoeff f J k * dyadicHat J k z := by
        simp [faberRecon, Finset.sum_range_succ, add_assoc]
      rw [hstep]
      let q : ℕ := m / 2
      rcases (by dsimp [q]; omega : m = 2 * q ∨ m = 2 * q + 1) with hev | hod
      · have hq : q ≤ 2 ^ J := by rw [Nat.pow_succ] at hm; omega
        have hz : (m : ℝ) / (2 : ℝ) ^ (J + 1) = (q : ℝ) / (2 : ℝ) ^ J := by
          rw [hev, pow_succ]; push_cast; field_simp
        have hzero : ∀ k : ℕ, dyadicHat J k ((m : ℝ) / (2 : ℝ) ^ (J + 1)) = 0 := fun k => by
          rw [show (m : ℝ) / (2 : ℝ) ^ (J + 1) = ((m : ℝ) + 0) / (2 : ℝ) ^ (J + 1) by ring,
            dyadicHat_cell_eval J k m (le_refl 0) zero_le_one]
          have hodd : m ≠ 2 * k + 1 := by omega
          split_ifs <;> simp_all
        simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hz]; exact faberRecon_dyadic_node f J hq
      · have hq_lt : q < 2 ^ J := by rw [Nat.pow_succ] at hm; omega
        let r : Fin (2 ^ J) := ⟨q, hq_lt⟩
        have hz_mid : (m : ℝ) / (2 : ℝ) ^ (J + 1) =
            (((r : ℕ) : ℝ) + (1 / 2 : ℝ)) / (2 : ℝ) ^ J := by
          dsimp [r]; rw [hod, pow_succ]; push_cast; field_simp
        have hrecon_mid : faberRecon f J ((m : ℝ) / (2 : ℝ) ^ (J + 1)) =
            (f ((q : ℝ) / (2 : ℝ) ^ J) + f (((q : ℝ) + 1) / (2 : ℝ) ^ J)) / 2 := by
          rw [hz_mid, isDyadicPiecewiseLinear_faberRecon f J r (1 / 2) ⟨by norm_num, by norm_num⟩]
          dsimp [r]
          have hq1 : (((q : ℝ) + 1) / (2 : ℝ) ^ J) = (((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J) := by
            push_cast; rfl
          rw [faberRecon_dyadic_node f J (Nat.le_of_lt hq_lt), hq1,
            faberRecon_dyadic_node f J hq_lt]; ring
        have hhat : ∀ k : ℕ, dyadicHat J k ((m : ℝ) / (2 : ℝ) ^ (J + 1)) =
            if k = q then 1 else 0 := fun k => by
          rw [show (m : ℝ) / (2 : ℝ) ^ (J + 1) = ((m : ℝ) + 0) / (2 : ℝ) ^ (J + 1) by ring,
            dyadicHat_cell_eval J k m (le_refl 0) zero_le_one]
          have hne : m ≠ 2 * k := by omega
          have heq : (m = 2 * k + 1) ↔ (k = q) := by omega
          simp [hne, heq]
        have hsum : ∑ k ∈ Finset.range (2 ^ J),
            faberCoeff f J k * dyadicHat J k ((m : ℝ) / (2 : ℝ) ^ (J + 1)) = faberCoeff f J q := by
          rw [Finset.sum_eq_single q]
          · simp [hhat q]
          · intro k _ hne; simp [hhat k, hne]
          · intro hmem; exact absurd (Finset.mem_range.mpr hq_lt) hmem
        have hzm : (m : ℝ) / (2 : ℝ) ^ (J + 1) = (2 * (q : ℝ) + 1) / (2 : ℝ) ^ (J + 1) := by
          rw [hod]; push_cast; ring
        rw [hrecon_mid, hsum, hzm]; unfold faberCoeff; ring

lemma sum_range_two_mul {n : ℕ} (g : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * n), g r =
      ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, add_assoc]

lemma geom_tail_Ico_le {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) (J M : ℕ) :
    ∑ j ∈ Finset.Ico J (J + M), A * q ^ j ≤ (A / (1 - q)) * q ^ J := by
  have htele : ∀ m : ℕ, ∑ j ∈ Finset.Ico J (J + m), (1 - q) * q ^ j = q ^ J - q ^ (J + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right J m), ih, pow_succ]; ring
  have h1q : 0 < 1 - q := by linarith
  have hmul : (1 - q) * ∑ j ∈ Finset.Ico J (J + M), A * q ^ j =
      A * (q ^ J - q ^ (J + M)) := by
    rw [Finset.mul_sum, ← htele M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hqm : 0 ≤ q ^ (J + M) := pow_nonneg hq0 (J + M)
  have hle : (1 - q) * ∑ j ∈ Finset.Ico J (J + M), A * q ^ j ≤ A * q ^ J := by
    rw [hmul]; nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1q]; linarith

lemma two_rpow_pow_comm (α : ℝ) (J : ℕ) :
    ((2 : ℝ) ^ α) ^ J = ((2 : ℝ) ^ J) ^ α := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [← Real.rpow_natCast ((2 : ℝ) ^ α) J, ← Real.rpow_mul h2, mul_comm,
    Real.rpow_mul h2, Real.rpow_natCast]

lemma two_rpow_lt_one_of_neg {α : ℝ} (hα : α < 0) : (2 : ℝ) ^ α < 1 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hα

end
end
end Paper.Library.HarmonicFrames.PacketsAndDAG.FaberSchauderDefs
