module

public import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paper.AntiLazy.TanhNonlinearityFloor — P10-Free Finite-Width `tanh` Defect & Euler Bounds

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (0 `sorry`, 0 `admit`, 0 MVT / 0 P10,
standard 3 axioms only):
- `abs_sub_tanh_ge_global`: global power-series bound `|x|³ / (3 (1 + x²)) ≤ |x - tanh x|`.
- `prop_P1_tanh_nl_defect_cs_floor` & `prop_P1_tanh_nl_defect_ratio`: unconditional finite-width
  Cauchy–Schwarz floor `‖tanh z - z‖₂ / ‖z‖₂ ≥ ‖z‖₂² / (3 m (1 + Z²))`.
- `abs_tanhDefect_le` & `tanh_euler_defect_cs`: exact `tanh` Euler conservation defect bound
  `|⟨p, tanhDefect z⟩| ≤ Z² ‖p‖₂ ‖tanh z‖₂`.
-/

namespace Paper.AntiLazy.TanhNonlinearityFloor

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — P10-Free Power Series Identities for `sinh`, `cosh`, and `tanh` -/

lemma hasSum_exp_div (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [← Real.exp_eq_exp_ℝ] at h

lemma hasSum_sinh (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sinh x) := by
  have hsub : HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
    rw [Real.sinh_eq]
    have h := ((hasSum_exp_div x).sub (hasSum_exp_div (-x))).div_const 2
    exact h.congr_fun fun n => by ring
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k + 1) →
      (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ)) = 0 := by
    intro n hn
    have heven : Even n := by
      rcases Nat.even_or_odd n with he | ⟨k, hk⟩
      · exact he
      · exact False.elim (hn ⟨k, hk.symm⟩)
    rcases heven with ⟨k, rfl⟩
    have hpow : (-x) ^ (k + k) = x ^ (k + k) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    rw [hpow, sub_self, zero_div]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b hab; dsimp at hab; omega
  have hcomp := (Function.Injective.hasSum_iff hinj hzero).mpr hsub
  refine hcomp.congr_fun fun k => ?_
  dsimp [Function.comp]
  have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  rw [hodd]; ring

lemma hasSum_cosh (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh x) := by
  have hadd : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh x) := by
    rw [Real.cosh_eq]
    have h := ((hasSum_exp_div x).add (hasSum_exp_div (-x))).div_const 2
    exact h.congr_fun fun n => by ring
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)) = 0 := by
    intro n hn
    have hodd : Odd n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
      · exact False.elim (hn ⟨k, by dsimp; omega⟩)
      · exact ho
    rcases hodd with ⟨k, rfl⟩
    have hpow : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [hpow, add_neg_cancel, zero_div]
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b hab; dsimp at hab; omega
  have hcomp := (Function.Injective.hasSum_iff hinj hzero).mpr hadd
  refine hcomp.congr_fun fun k => ?_
  dsimp [Function.comp]
  have hev : (-x) ^ (2 * k) = x ^ (2 * k) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hev]; ring

/-- Elementary P10-free hyperbolic lower bound: `x ≤ sinh x` for all `x ≥ 0`. -/
lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hs := hasSum_sinh x
  simpa using le_hasSum hs 0 fun k _ => by positivity

/-- Elementary P10-free sign preservation: `0 ≤ tanh x` for all `x ≥ 0`. -/
lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (le_trans hx (le_sinh_of_nonneg hx)) (le_of_lt (Real.cosh_pos x))

/-- Elementary P10-free upper bound: `tanh x ≤ x` for all `x ≥ 0`. -/
lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  have hsinh := hasSum_sinh x
  have hxcosh : HasSum (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k).factorial : ℝ))
      (x * Real.cosh x) := by
    refine ((hasSum_cosh x).mul_left x).congr_fun fun k => ?_
    rw [pow_succ]; ring
  exact hasSum_le (fun k => by
    apply div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega)) hsinh hxcosh

/-- Exact global hyperbolic-rational bound: `x² / (1 + x²) ≤ tanh(x)²` for every `x : ℝ`. -/
lemma sq_tanh_ge_div_one_add_sq (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ Real.tanh x ^ 2 := by
  have hsq : x ^ 2 ≤ Real.sinh x ^ 2 := by
    by_cases hx : 0 ≤ x
    · have h := le_sinh_of_nonneg hx; nlinarith
    · push Not at hx
      have h := le_sinh_of_nonneg (show 0 ≤ -x by linarith)
      rw [Real.sinh_neg] at h; nlinarith
  have hcosh : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have hpos1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < 1 + Real.sinh x ^ 2 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, hcosh, div_le_div_iff₀ hpos1 hpos2]
  nlinarith

/-- Coefficient comparison for the global cubic-rational `tanh` defect series:
for every `n ≥ 1`, `1/(2n)! ≤ 3 * ((2n+2)/(2n+3)! + (2n)/(2n+1)!)`. -/
private lemma coeff_tanh_cubic_le (n : ℕ) :
    (1 : ℝ) / ((2 * n).factorial : ℝ) ≤
      3 * (((2 * n + 2 : ℕ) : ℝ) / ((2 * n + 3).factorial : ℝ) +
           ((2 * n : ℕ) : ℝ) / ((2 * n + 1).factorial : ℝ)) := by
  have hfac1 : ((2 * n + 1).factorial : ℝ) =
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * n)
  have hfac2 : ((2 * n + 2).factorial : ℝ) =
      ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * n + 1)
  have hfac3 : ((2 * n + 3).factorial : ℝ) =
      ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * n + 2)
  set F : ℝ := ((2 * n).factorial : ℝ)
  set a : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * n + 2 : ℕ) : ℝ)
  set c : ℝ := ((2 * n + 3 : ℕ) : ℝ)
  have hF : 0 < F := by positivity
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have h1 : ((2 * n + 1).factorial : ℝ) = a * F := hfac1
  have h3 : ((2 * n + 3).factorial : ℝ) = c * b * a * F := by
    rw [hfac3, hfac2, hfac1]; ring
  rw [h1, h3]
  have hdiff :
      3 * (b / (c * b * a * F) + ((2 * n : ℕ) : ℝ) / (a * F)) - 1 / F =
        (3 * (1 + (2 * n : ℝ) * c) - c * a) / (c * a * F) := by
    have hFne : F ≠ 0 := ne_of_gt hF
    have hane : a ≠ 0 := ne_of_gt ha
    have hbne : b ≠ 0 := ne_of_gt hb
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp [hFne, hane, hbne, hcne]
    push_cast; ring
  rw [← sub_nonneg, hdiff]
  apply div_nonneg _ (by positivity)
  have ha_eq : a = 2 * (n : ℝ) + 1 := by simp [a]
  have hc_eq : c = 2 * (n : ℝ) + 3 := by simp [c]
  rw [ha_eq, hc_eq]
  nlinarith

/-- Global P10-free rational-cubic defect lower bound for ALL `x : ℝ`:
`|x|³ / (3 (1 + x²)) ≤ |x - tanh x|` (proved purely by term-by-term power series comparison,
zero derivatives, zero MVT). -/
lemma abs_sub_tanh_ge_global (x : ℝ) :
    |x| ^ 3 / (3 * (1 + x ^ 2)) ≤ |x - Real.tanh x| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ^ 3 / (3 * (1 + u ^ 2)) ≤ u - Real.tanh u := by
    intro u hu
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    -- `u * cosh u - sinh u = ∑_{j ≥ 0} (2j+2) u^(2j+3) / (2j+3)!`
    have hdiff : HasSum
        (fun j : ℕ => ((2 * j + 2 : ℕ) : ℝ) * u ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ))
        (u * Real.cosh u - Real.sinh u) := by
      have hxcosh : HasSum (fun k : ℕ => u ^ (2 * k + 1) / ((2 * k).factorial : ℝ))
          (u * Real.cosh u) := by
        refine ((hasSum_cosh u).mul_left u).congr_fun fun k => ?_
        rw [pow_succ]; ring
      have hsub : HasSum
          (fun k : ℕ => ((2 * k : ℕ) : ℝ) * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
          (u * Real.cosh u - Real.sinh u) := by
        refine (hxcosh.sub (hasSum_sinh u)).congr_fun fun k => ?_
        have hfac : ((2 * k + 1).factorial : ℝ) =
            ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (2 * k)
        have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp [hne1, hne2]; push_cast; ring
      have hshift := (hasSum_nat_add_iff' 1).mpr hsub
      simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.cast_zero, zero_mul,
        zero_div, sub_zero] at hshift
      refine hshift.congr_fun fun j => ?_
      have he1 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [he1]
    -- `u² (u * cosh u - sinh u) = ∑_{j ≥ 0} (if j = 0 then 0 else (2j) u^(2j+3) / (2j+1)!)`
    let g2 : ℕ → ℝ := fun j =>
      if j = 0 then 0 else ((2 * j : ℕ) : ℝ) * u ^ (2 * j + 3) / ((2 * j + 1).factorial : ℝ)
    have hmul_u2 : HasSum g2 (u ^ 2 * (u * Real.cosh u - Real.sinh u)) := by
      have hsh : HasSum (fun j => g2 (j + 1)) (u ^ 2 * (u * Real.cosh u - Real.sinh u)) := by
        refine (hdiff.mul_left (u ^ 2)).congr_fun fun j => ?_
        simp only [g2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have he1 : 2 * (j + 1) = 2 * j + 2 := by omega
        rw [he1]
        have hp : u ^ (2 * j + 2 + 3) = u ^ 2 * u ^ (2 * j + 3) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      have h0 : ∑ i ∈ Finset.range 1, g2 i = 0 := by simp [g2]
      have hback := (hasSum_nat_add_iff' 1).mp (by rwa [h0, sub_zero] : HasSum (fun j => g2 (j + 1)) _)
      exact hback
    have hlhs : HasSum
        (fun j : ℕ =>
          3 * (((2 * j + 2 : ℕ) : ℝ) * u ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) + g2 j))
        (3 * (1 + u ^ 2) * (u * Real.cosh u - Real.sinh u)) := by
      have h := (hdiff.add hmul_u2).mul_left 3
      convert h using 1
      ring
    have hrhs : HasSum
        (fun j : ℕ => u ^ (2 * j + 3) / ((2 * j).factorial : ℝ))
        (u ^ 3 * Real.cosh u) := by
      refine ((hasSum_cosh u).mul_left (u ^ 3)).congr_fun fun j => ?_
      have hp : u ^ (2 * j + 3) = u ^ 3 * u ^ (2 * j) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; ring
    have hmain : u ^ 3 * Real.cosh u ≤ 3 * (1 + u ^ 2) * (u * Real.cosh u - Real.sinh u) := by
      refine hasSum_le (fun j => ?_) hrhs hlhs
      cases j with
      | zero =>
        simp [g2, Nat.factorial]
        linarith [pow_nonneg hu 3]
      | succ k =>
        simp only [g2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hc := coeff_tanh_cubic_le (k + 1)
        have hup : 0 ≤ u ^ (2 * (k + 1) + 3) := pow_nonneg hu _
        have hmul := mul_le_mul_of_nonneg_left hc hup
        calc u ^ (2 * (k + 1) + 3) / ((2 * (k + 1)).factorial : ℝ)
            = u ^ (2 * (k + 1) + 3) * (1 / ((2 * (k + 1)).factorial : ℝ)) := by ring
          _ ≤ u ^ (2 * (k + 1) + 3) *
                (3 * (((2 * (k + 1) + 2 : ℕ) : ℝ) / ((2 * (k + 1) + 3).factorial : ℝ) +
                  ((2 * (k + 1) : ℕ) : ℝ) / ((2 * (k + 1) + 1).factorial : ℝ))) := hmul
          _ = 3 * (((2 * (k + 1) + 2 : ℕ) : ℝ) * u ^ (2 * (k + 1) + 3) /
                ((2 * (k + 1) + 3).factorial : ℝ) +
                ((2 * (k + 1) : ℕ) : ℝ) * u ^ (2 * (k + 1) + 3) /
                ((2 * (k + 1) + 1).factorial : ℝ)) := by ring
    rw [Real.tanh_eq_sinh_div_cosh]
    have hden_pos : 0 < 3 * (1 + u ^ 2) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hrew : (u - Real.sinh u / Real.cosh u) * (3 * (1 + u ^ 2)) =
        (3 * (1 + u ^ 2) * (u * Real.cosh u - Real.sinh u)) / Real.cosh u := by
      field_simp [ne_of_gt hcosh_pos]
    rw [hrew, le_div_iff₀ hcosh_pos]
    exact hmain
  by_cases hsign : 0 ≤ x
  · rw [abs_of_nonneg hsign]
    have h1 := hnonneg x hsign
    have h2 : 0 ≤ x - Real.tanh x := by linarith [tanh_le_self_of_nonneg hsign]
    rw [abs_of_nonneg h2]
    exact h1
  · push Not at hsign
    have hneg : 0 ≤ -x := by linarith
    rw [abs_of_neg hsign]
    have h1 := hnonneg (-x) hneg
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h3 : -x - Real.tanh (-x) = -(x - Real.tanh x) := by rw [Real.tanh_neg]; ring
    have h4 : 0 ≤ -(x - Real.tanh x) := by
      linarith [tanh_le_self_of_nonneg hneg, h3]
    rw [← abs_neg, abs_of_nonneg h4]
    rw [h2, h3] at h1
    exact h1

/-- Sharp elementary cubic defect bound on `[-Z, Z]`:
`|x|³ / (3 (1 + Z²)) ≤ |x - tanh x|` (zero MVT / zero P10). -/
lemma abs_sub_tanh_ge_cube {Z x : ℝ} (hx : |x| ≤ Z) :
    |x| ^ 3 / (3 * (1 + Z ^ 2)) ≤ |x - Real.tanh x| := by
  have hx2 : x ^ 2 ≤ Z ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg x) hx
    rw [← sq, sq_abs, ← sq] at this
    exact this
  have h1 : |x| ^ 3 / (3 * (1 + Z ^ 2)) ≤ |x| ^ 3 / (3 * (1 + x ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  exact le_trans h1 (abs_sub_tanh_ge_global x)

/-! ## Section 2 — Prop P1: Finite-Width `tanh` Nonlinearity Cauchy–Schwarz Floor -/

/-- Finite-width two-step Cauchy–Schwarz moment bound:
`(∑ z_j²)³ ≤ m² ∑ z_j⁶`. -/
lemma sum_pow_six_ge {m : ℕ} (z : Fin m → ℝ) :
    (∑ j : Fin m, z j ^ 2) ^ 3 ≤ (m : ℝ) ^ 2 * ∑ j : Fin m, z j ^ 6 := by
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun j => z j ^ 2)
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => |z j|) (fun j => |z j| ^ 3)
  have h1 : (∑ j : Fin m, z j ^ 2) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, z j ^ 4 := by
    have hs1 : (∑ _j : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
    have hs2 : (∑ j : Fin m, (1 : ℝ) * z j ^ 2) = ∑ j : Fin m, z j ^ 2 := by simp
    have hs3 : (∑ j : Fin m, (z j ^ 2) ^ 2) = ∑ j : Fin m, z j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hs1, hs2, hs3] at hcs1; exact hcs1
  have h2 : (∑ j : Fin m, z j ^ 4) ^ 2 ≤
      (∑ j : Fin m, z j ^ 2) * ∑ j : Fin m, z j ^ 6 := by
    have hs1 : (∑ j : Fin m, |z j| * |z j| ^ 3) = ∑ j : Fin m, z j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by
        calc |z j| * |z j| ^ 3 = (|z j| ^ 2) ^ 2 := by ring
          _ = (z j ^ 2) ^ 2 := by rw [sq_abs]
          _ = z j ^ 4 := by ring
    have hs2 : (∑ j : Fin m, |z j| ^ 2) = ∑ j : Fin m, z j ^ 2 :=
      Finset.sum_congr rfl fun j _ => sq_abs (z j)
    have hs3 : (∑ j : Fin m, (|z j| ^ 3) ^ 2) = ∑ j : Fin m, z j ^ 6 :=
      Finset.sum_congr rfl fun j _ => by
        calc (|z j| ^ 3) ^ 2 = (|z j| ^ 2) ^ 3 := by ring
          _ = (z j ^ 2) ^ 3 := by rw [sq_abs]
          _ = z j ^ 6 := by ring
    rw [hs1, hs2, hs3] at hcs2; exact hcs2
  set S2 := ∑ j : Fin m, z j ^ 2
  set S4 := ∑ j : Fin m, z j ^ 4
  set S6 := ∑ j : Fin m, z j ^ 6
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS6 : 0 ≤ S6 := Finset.sum_nonneg fun j _ => by positivity
  rcases eq_or_lt_of_le hS2 with hzero | hpos
  · rw [← hzero]
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]
    exact mul_nonneg (sq_nonneg _) hS6
  · have h1sq : S2 ^ 4 ≤ (m : ℝ) ^ 2 * S4 ^ 2 := by
      have := mul_self_le_mul_self (sq_nonneg S2) h1
      nlinarith
    have hcomb : S2 ^ 4 ≤ (m : ℝ) ^ 2 * (S2 * S6) :=
      le_trans h1sq (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have : S2 * S2 ^ 3 ≤ S2 * ((m : ℝ) ^ 2 * S6) := by linarith
    exact le_of_mul_le_mul_left this hpos

/-- **Prop P1 (Squared Form)**: Unconditional finite-width `tanh` nonlinearity Cauchy–Schwarz
floor. For any `z ∈ ℝ^m` with `‖z‖_∞ ≤ Z`,
`‖tanh z - z‖₂² ≥ ‖z‖₂⁶ / (9 m² (1 + Z²)²)`. -/
theorem prop_P1_tanh_nl_defect_cs_floor {m : ℕ} (hm : 0 < m) {Z : ℝ}
    (z : Fin m → ℝ) (hz : ∀ j, |z j| ≤ Z) :
    (∑ j : Fin m, z j ^ 2) ^ 3 / (9 * (m : ℝ) ^ 2 * (1 + Z ^ 2) ^ 2) ≤
      ∑ j : Fin m, (Real.tanh (z j) - z j) ^ 2 := by
  have hterm : ∀ j : Fin m,
      z j ^ 6 / (9 * (1 + Z ^ 2) ^ 2) ≤ (Real.tanh (z j) - z j) ^ 2 := by
    intro j
    have h1 := abs_sub_tanh_ge_cube (hz j)
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ |z j| ^ 3 / (3 * (1 + Z ^ 2))) h1
    have hlhs : (|z j| ^ 3 / (3 * (1 + Z ^ 2))) * (|z j| ^ 3 / (3 * (1 + Z ^ 2))) =
        z j ^ 6 / (9 * (1 + Z ^ 2) ^ 2) := by
      have h6 : |z j| ^ 3 * |z j| ^ 3 = z j ^ 6 := by
        calc |z j| ^ 3 * |z j| ^ 3 = (|z j| ^ 2) ^ 3 := by ring
          _ = (z j ^ 2) ^ 3 := by rw [sq_abs]
          _ = z j ^ 6 := by ring
      calc (|z j| ^ 3 / (3 * (1 + Z ^ 2))) * (|z j| ^ 3 / (3 * (1 + Z ^ 2)))
          = (|z j| ^ 3 * |z j| ^ 3) / ((3 * (1 + Z ^ 2)) * (3 * (1 + Z ^ 2))) := div_mul_div_comm _ _ _ _
        _ = z j ^ 6 / (9 * (1 + Z ^ 2) ^ 2) := by rw [h6]; congr 1; ring
    have hrhs : |z j - Real.tanh (z j)| * |z j - Real.tanh (z j)| =
        (Real.tanh (z j) - z j) ^ 2 := by
      calc |z j - Real.tanh (z j)| * |z j - Real.tanh (z j)|
          = |z j - Real.tanh (z j)| ^ 2 := by ring
        _ = (z j - Real.tanh (z j)) ^ 2 := sq_abs _
        _ = (Real.tanh (z j) - z j) ^ 2 := by ring
    linarith
  have hsum : (∑ j : Fin m, z j ^ 6) / (9 * (1 + Z ^ 2) ^ 2) ≤
      ∑ j : Fin m, (Real.tanh (z j) - z j) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => hterm j
  have hsix := sum_pow_six_ge z
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : (0 : ℝ) < 9 * (1 + Z ^ 2) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 9 * (m : ℝ) ^ 2 * (1 + Z ^ 2) ^ 2 := by positivity
  have hdiv : (∑ j : Fin m, z j ^ 2) ^ 3 / (9 * (m : ℝ) ^ 2 * (1 + Z ^ 2) ^ 2) ≤
      (∑ j : Fin m, z j ^ 6) / (9 * (1 + Z ^ 2) ^ 2) := by
    rw [div_le_div_iff₀ hden2 hden]
    nlinarith
  exact le_trans hdiv hsum

/-- **Prop P1 (Ratio Form)**:
`‖tanh z - z‖₂ / ‖z‖₂ ≥ ‖z‖₂² / (3 m (1 + Z²))`. -/
theorem prop_P1_tanh_nl_defect_ratio {m : ℕ} (hm : 0 < m) {Z : ℝ}
    (z : Fin m → ℝ) (hz : ∀ j, |z j| ≤ Z) (hpos : 0 < ∑ j : Fin m, z j ^ 2) :
    (∑ j : Fin m, z j ^ 2) / (3 * (m : ℝ) * (1 + Z ^ 2)) ≤
      Real.sqrt (∑ j : Fin m, (Real.tanh (z j) - z j) ^ 2) /
        Real.sqrt (∑ j : Fin m, z j ^ 2) := by
  have hsq := prop_P1_tanh_nl_defect_cs_floor hm z hz
  have hsqrt_pos : 0 < Real.sqrt (∑ j : Fin m, z j ^ 2) := Real.sqrt_pos.mpr hpos
  rw [le_div_iff₀ hsqrt_pos]
  have hmul : ((∑ j : Fin m, z j ^ 2) / (3 * (m : ℝ) * (1 + Z ^ 2)) *
      Real.sqrt (∑ j : Fin m, z j ^ 2)) ^ 2 ≤
      ∑ j : Fin m, (Real.tanh (z j) - z j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpos)]
    have heq : ((∑ j : Fin m, z j ^ 2) / (3 * (m : ℝ) * (1 + Z ^ 2))) ^ 2 *
        ∑ j : Fin m, z j ^ 2 =
        (∑ j : Fin m, z j ^ 2) ^ 3 / (9 * (m : ℝ) ^ 2 * (1 + Z ^ 2) ^ 2) := by
      rw [div_pow, div_mul_eq_mul_div]
      congr 1; ring
    linarith
  exact Real.le_sqrt_of_sq_le hmul

/-! ## Section 3 — Exact `tanh` Euler Conservation Defect Bound (Used in Prop P2) -/

/-- Exact `tanh` Euler conservation defect: `tanhDefect(z) = tanh(z) - (1 - tanh²(z)) z`. -/
def tanhDefect (z : ℝ) : ℝ := Real.tanh z - (1 - Real.tanh z ^ 2) * z

lemma tanhDefect_nonneg_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ tanhDefect z := by
  unfold tanhDefect
  have h2z : 2 * z ≤ Real.sinh (2 * z) := le_sinh_of_nonneg (by linarith)
  have hdouble : Real.sinh (2 * z) = 2 * Real.sinh z * Real.cosh z := Real.sinh_two_mul z
  have hsc : z ≤ Real.sinh z * Real.cosh z := by linarith
  have hcosh_pos : 0 < Real.cosh z := Real.cosh_pos z
  have h1m : 1 - Real.tanh z ^ 2 = 1 / Real.cosh z ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcs := Real.cosh_sq_sub_sinh_sq z
    have hc2 : Real.cosh z ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hc2]
    linarith
  rw [h1m, Real.tanh_eq_sinh_div_cosh, sub_nonneg]
  have hc2pos : 0 < Real.cosh z ^ 2 := by positivity
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hc2pos hcosh_pos]
  nlinarith

/-- Exact pointwise Euler defect bound for all `z : ℝ`:
`|tanhDefect z| ≤ z² |tanh z|`. -/
lemma abs_tanhDefect_le (z : ℝ) : |tanhDefect z| ≤ z ^ 2 * |Real.tanh z| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → tanhDefect u ≤ u ^ 2 * Real.tanh u := by
    intro u hu
    have htl : Real.tanh u ≤ u := tanh_le_self_of_nonneg hu
    have ht0 : 0 ≤ Real.tanh u := tanh_nonneg_of_nonneg hu
    have hmul : u * Real.tanh u ^ 2 ≤ u ^ 2 * Real.tanh u := by
      have := mul_le_mul_of_nonneg_left htl (mul_nonneg hu ht0)
      linarith
    unfold tanhDefect
    linarith
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg (tanhDefect_nonneg_of_nonneg h),
      abs_of_nonneg (tanh_nonneg_of_nonneg h)]
    exact hnonneg z h
  · push Not at h
    have hneg : 0 ≤ -z := by linarith
    have hodd : tanhDefect (-z) = -tanhDefect z := by
      unfold tanhDefect; rw [Real.tanh_neg]; ring
    have h1 := tanhDefect_nonneg_of_nonneg hneg
    have h2 := hnonneg (-z) hneg
    rw [← abs_neg, ← hodd, abs_of_nonneg h1]
    have ht : |Real.tanh z| = Real.tanh (-z) := by
      have htn : 0 ≤ Real.tanh (-z) := tanh_nonneg_of_nonneg hneg
      rw [← abs_neg, ← Real.tanh_neg, abs_of_nonneg htn]
    rw [ht]
    nlinarith

/-- Exact Cauchy–Schwarz bound on the layerwise `tanh` Euler conservation defect:
`|∑ p_j · tanhDefect(z_j)| ≤ Z² ‖p‖₂ ‖tanh z‖₂`. -/
theorem tanh_euler_defect_cs {m : ℕ} {Z : ℝ} (p z : Fin m → ℝ)
    (hz : ∀ j, |z j| ≤ Z) :
    |∑ j : Fin m, p j * tanhDefect (z j)| ≤
      Z ^ 2 * Real.sqrt (∑ j : Fin m, p j ^ 2) * Real.sqrt (∑ j : Fin m, Real.tanh (z j) ^ 2) := by
  have h1 : |∑ j : Fin m, p j * tanhDefect (z j)| ≤
      ∑ j : Fin m, |p j| * (Z ^ 2 * |Real.tanh (z j)|) := by
    calc |∑ j : Fin m, p j * tanhDefect (z j)|
        ≤ ∑ j : Fin m, |p j * tanhDefect (z j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |p j| * |tanhDefect (z j)| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin m, |p j| * (Z ^ 2 * |Real.tanh (z j)|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hzj2 : z j ^ 2 ≤ Z ^ 2 := by
            have := mul_self_le_mul_self (abs_nonneg (z j)) (hz j)
            rw [← sq, sq_abs, ← sq] at this
            exact this
          exact le_trans (abs_tanhDefect_le (z j))
            (mul_le_mul_of_nonneg_right hzj2 (abs_nonneg _))
  have h2 : ∑ j : Fin m, |p j| * (Z ^ 2 * |Real.tanh (z j)|) =
      Z ^ 2 * ∑ j : Fin m, |p j| * |Real.tanh (z j)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => |p j|) (fun j => |Real.tanh (z j)|)
  have hcs' : (∑ j : Fin m, |p j| * |Real.tanh (z j)|) ^ 2 ≤
      (∑ j : Fin m, p j ^ 2) * (∑ j : Fin m, Real.tanh (z j) ^ 2) := by
    simpa only [sq_abs] using hcs
  have h3 : ∑ j : Fin m, |p j| * |Real.tanh (z j)| ≤
      Real.sqrt (∑ j : Fin m, p j ^ 2) * Real.sqrt (∑ j : Fin m, Real.tanh (z j) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs'
  calc |∑ j : Fin m, p j * tanhDefect (z j)|
      ≤ Z ^ 2 * ∑ j : Fin m, |p j| * |Real.tanh (z j)| := by linarith
    _ ≤ Z ^ 2 * (Real.sqrt (∑ j : Fin m, p j ^ 2) * Real.sqrt (∑ j : Fin m, Real.tanh (z j) ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = Z ^ 2 * Real.sqrt (∑ j : Fin m, p j ^ 2) * Real.sqrt (∑ j : Fin m, Real.tanh (z j) ^ 2) := by
        ring

end
end
end Paper.AntiLazy.TanhNonlinearityFloor
