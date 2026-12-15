module

public import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paper.AntiLazy.TanhTwoJetOriginBonus — P10-Free `.tanh` 2-Jet Origin Bonus & `L⁶`-Hölder Leak Tightening

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (0 `sorry`, 0 `admit`, 0 MVT /
0 derivatives / 0 P10, standard 3 axioms only):
1. **P10-Free `.tanh` Divided Second Difference Origin-Bonus Bound (Adversarial Audit P1-5)**:
   - `tanhSecant`, `tanhDivTwoJet`, `phi`, and exact hyperbolic identity `tanhSecant_eq_ite_div`.
   - Pure power-series bounds (`hasSum_sinh` / `hasSum_cosh`, zero MVT / zero derivatives):
     `one_le_phi_and_phi_le_cosh` and `abs_phi_sub_phi_le`.
   - `abs_tanhDivTwoJet_le_origin_bonus` and `abs_tanh_secant_diff_origin_bonus`.
2. **Exact Finite-Sum 3-Term `L⁶`-Hölder Secant-Leak Tightening (Pillar 2 §3)**:
   - `sum_triple_sq_le_l6` and `l6_secant_leak_kurtosis_bound`.
-/

namespace Paper.AntiLazy.TanhTwoJetOriginBonus

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — `.tanh` 1-Jet Secant, Divided 2-Jet, and Closed Hyperbolic Identity -/

/-- Exact 1-jet chord secant of `Real.tanh` with diagonal value `1 - tanh² u`. -/
def tanhSecant (u v : ℝ) : ℝ :=
  if u = v then 1 - Real.tanh u ^ 2 else (Real.tanh v - Real.tanh u) / (v - u)

/-- Divided second difference (discrete 2-jet) of `tanhSecant`. -/
def tanhDivTwoJet (x y z : ℝ) : ℝ :=
  if x = y then 0 else (tanhSecant x z - tanhSecant y z) / (x - y)

/-- Analytic sinc-hyperbolic factor `ϕ(w) = sinh(w) / w` (`1` at `w = 0`). -/
def phi (w : ℝ) : ℝ :=
  if w = 0 then 1 else Real.sinh w / w

/-- Even symmetry `phi (-w) = phi w`. -/
lemma phi_neg (w : ℝ) : phi (-w) = phi w := by
  by_cases hw : w = 0
  · subst hw; simp [phi]
  · simp [phi, hw, neg_ne_zero.mpr hw, Real.sinh_neg, neg_div_neg_eq]

/-- Symmetry `tanhSecant u v = tanhSecant v u`. -/
lemma tanhSecant_symm (u v : ℝ) : tanhSecant u v = tanhSecant v u := by
  by_cases h : u = v
  · subst h; rfl
  · simp only [tanhSecant, h, Ne.symm h, ↓reduceIte]
    rw [show Real.tanh u - Real.tanh v = -(Real.tanh v - Real.tanh u) by ring,
      show u - v = -(v - u) by ring, neg_div_neg_eq]

/-- Exact closed hyperbolic identity:
`tanhSecant u v = (if u = v then 1 else sinh (v - u) / (v - u)) / (cosh u * cosh v)`. -/
theorem tanhSecant_eq_ite_div (u v : ℝ) :
    tanhSecant u v =
      (if u = v then 1 else Real.sinh (v - u) / (v - u)) / (Real.cosh u * Real.cosh v) := by
  have hcu : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcv : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
  by_cases h : u = v
  · subst h; simp only [tanhSecant, ↓reduceIte, Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcs := Real.cosh_sq_sub_sinh_sq u; field_simp [hcu]; linarith
  · have hsub : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [tanhSecant, h, ↓reduceIte, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub v u]
    field_simp [hcu, hcv, hsub]

/-- Factored hyperbolic form `tanhSecant u v = phi (v - u) / (cosh u * cosh v)`. -/
lemma tanhSecant_eq_phi_div (u v : ℝ) :
    tanhSecant u v = phi (v - u) / (Real.cosh u * Real.cosh v) := by
  rw [tanhSecant_eq_ite_div, phi]
  by_cases h : u = v
  · subst h; simp
  · simp [h, sub_ne_zero.mpr (Ne.symm h)]

/-! ## Section 2 — P10-Free Power-Series Bounds on `phi`, `sinh`, and `cosh` -/

private lemma hasSum_exp_div (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma neg_pow_even (x : ℝ) (k : ℕ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, neg_sq, ← pow_mul]

private lemma neg_pow_odd (x : ℝ) (k : ℕ) : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [pow_succ, neg_pow_even]; ring

private lemma hasSum_sinh (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sinh x) := by
  have hsub : HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
    rw [Real.sinh_eq]
    exact (((hasSum_exp_div x).sub (hasSum_exp_div (-x))).div_const 2).congr_fun fun n => by ring
  refine ((Function.Injective.hasSum_iff (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    fun n hn => by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [← two_mul] at hk; rw [hk, neg_pow_even, sub_self, zero_div]
      · exact False.elim (hn ⟨k, hk.symm⟩)).mpr hsub).congr_fun fun k => by
    dsimp [Function.comp]; rw [neg_pow_odd]; ring

private lemma hasSum_cosh (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh x) := by
  have hadd : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh x) := by
    rw [Real.cosh_eq]
    exact (((hasSum_exp_div x).add (hasSum_exp_div (-x))).div_const 2).congr_fun fun n => by ring
  refine ((Function.Injective.hasSum_iff (fun a b (h : 2 * a = 2 * b) => by omega)
    fun n hn => by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact False.elim (hn ⟨k, by dsimp; omega⟩)
      · rw [hk, neg_pow_odd, add_neg_cancel, zero_div]).mpr hadd).congr_fun fun k => by
    dsimp [Function.comp]; rw [neg_pow_even]; ring

/-- Power series representation of `phi w` across all `w : ℝ` (including `w = 0`). -/
lemma hasSum_phi (w : ℝ) :
    HasSum (fun k : ℕ => w ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) (phi w) := by
  by_cases hw : w = 0
  · subst hw; simp only [phi, ↓reduceIte]
    have h0 : (0 : ℝ) ^ (2 * 0) / ((2 * 0 + 1).factorial : ℝ) = 1 := by simp [Nat.factorial]
    rw [← h0]; exact hasSum_single 0 fun k hk => by simp [zero_pow (by omega : 2 * k ≠ 0)]
  · simp only [phi, hw, ↓reduceIte]
    refine ((hasSum_sinh w).div_const w).congr_fun fun k => ?_
    have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [pow_succ]; field_simp [hw, hfac]

/-- Two-sided P10-free series bound `1 ≤ phi w ∧ phi w ≤ cosh w` for all `w : ℝ`. -/
theorem one_le_phi_and_phi_le_cosh (w : ℝ) : 1 ≤ phi w ∧ phi w ≤ Real.cosh w := by
  have hp := hasSum_phi w
  refine ⟨by simpa [Nat.factorial] using le_hasSum hp 0 fun k _ => by rw [pow_mul]; positivity,
    hasSum_le (fun k => div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (by omega))) hp (hasSum_cosh w)⟩

private lemma one_le_cosh_series (x : ℝ) : 1 ≤ Real.cosh x := by
  simpa [Nat.factorial] using le_hasSum (hasSum_cosh x) 0 fun k _ => by rw [pow_mul]; positivity

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : Real.cosh x ≤ Real.cosh y := by
  refine hasSum_le (fun k => div_le_div_of_nonneg_right ?_ (by positivity)) (hasSum_cosh x) (hasSum_cosh y)
  rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr h) k

private lemma abs_sinh_le_abs_mul_cosh (x : ℝ) : |Real.sinh x| ≤ |x| * Real.cosh x := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := fun u hu => by
    have huc : HasSum (fun k : ℕ => u ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) (u * Real.cosh u) :=
      ((hasSum_cosh u).mul_left u).congr_fun fun k => by rw [pow_succ]; ring
    exact hasSum_le (fun k => div_le_div_of_nonneg_left (pow_nonneg hu _) (by positivity)
      (by exact_mod_cast Nat.factorial_le (by omega))) (hasSum_sinh u) huc
  have hs0 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sinh u := fun u hu => le_trans hu (by
    simpa [Nat.factorial] using le_hasSum (hasSum_sinh u) 0 fun k _ =>
      div_nonneg (pow_nonneg hu _) (by positivity))
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (hs0 x hx), abs_of_nonneg hx]; exact hnonneg x hx
  · push Not at hx
    have hnx : 0 ≤ -x := by linarith
    have hs : -Real.sinh x = Real.sinh (-x) := (Real.sinh_neg x).symm
    rw [abs_of_neg hx, ← abs_neg, abs_of_nonneg (by rw [hs]; exact hs0 (-x) hnx), hs, ← Real.cosh_neg x]
    exact hnonneg (-x) hnx

private lemma pow_sub_pow_eq (a b : ℝ) : ∀ m : ℕ,
    a ^ (m + 1) - b ^ (m + 1) = (a - b) * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m + 1 - j) =
        b * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]; ring
    rw [hsum, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc b (a - b), ← pow_sub_pow_eq a b m]; ring

/-- P10-free Lipschitz-with-origin-factor bound on `phi`:
`|phi u - phi v| ≤ (cosh (max |u| |v|) / 6) * |u + v| * |u - v|`. -/
theorem abs_phi_sub_phi_le (u v : ℝ) :
    |phi u - phi v| ≤ (Real.cosh (max |u| |v|) / 6) * |u + v| * |u - v| := by
  set R : ℝ := max |u| |v|
  have huR : |u| ≤ R := le_max_left _ _; have hvR : |v| ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := (abs_nonneg u).trans huR
  have hu2R : u ^ 2 ≤ R ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) huR 2
  have hv2R : v ^ 2 ≤ R ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hvR 2
  have hsub0 : HasSum (fun k : ℕ => (u ^ (2 * k) - v ^ (2 * k)) / ((2 * k + 1).factorial : ℝ))
      (phi u - phi v) := ((hasSum_phi u).sub (hasSum_phi v)).congr_fun fun k => by rw [sub_div]
  have hsub : HasSum
      (fun m : ℕ => (u ^ (2 * (m + 1)) - v ^ (2 * (m + 1))) / ((2 * (m + 1) + 1).factorial : ℝ))
      (phi u - phi v) := by simpa [Finset.range_one] using (hasSum_nat_add_iff' 1).mpr hsub0
  let C : ℝ := |u + v| * |u - v| / 6
  have hmaj : HasSum (fun m : ℕ => C * (R ^ (2 * m) / ((2 * m).factorial : ℝ)))
      (C * Real.cosh R) := (hasSum_cosh R).mul_left C
  have hterm : ∀ m : ℕ,
      |(u ^ (2 * (m + 1)) - v ^ (2 * (m + 1))) / ((2 * (m + 1) + 1).factorial : ℝ)| ≤
        C * (R ^ (2 * m) / ((2 * m).factorial : ℝ)) := fun m => by
    have hpow : u ^ (2 * (m + 1)) - v ^ (2 * (m + 1)) =
        (u + v) * (u - v) * ∑ j ∈ Finset.range (m + 1), (u ^ 2) ^ j * (v ^ 2) ^ (m - j) := by
      rw [pow_mul, pow_mul, pow_sub_pow_eq (u ^ 2) (v ^ 2) m]; ring_nf
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (m + 1), (u ^ 2) ^ j * (v ^ 2) ^ (m - j) :=
      Finset.sum_nonneg fun j _ => by positivity
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (u ^ 2) ^ j * (v ^ 2) ^ (m - j) ≤
        ((m + 1 : ℕ) : ℝ) * R ^ (2 * m) := by
      calc ∑ j ∈ Finset.range (m + 1), (u ^ 2) ^ j * (v ^ 2) ^ (m - j)
          ≤ ∑ _j ∈ Finset.range (m + 1), R ^ (2 * m) := Finset.sum_le_sum fun j hj => by
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc (u ^ 2) ^ j * (v ^ 2) ^ (m - j)
                ≤ (R ^ 2) ^ j * (R ^ 2) ^ (m - j) := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hu2R j)
                  (pow_le_pow_left₀ (sq_nonneg _) hv2R (m - j)) (by positivity) (by positivity)
              _ = R ^ (2 * m) := by rw [← pow_add, Nat.add_sub_cancel' hjm, ← pow_mul]
        _ = ((m + 1 : ℕ) : ℝ) * R ^ (2 * m) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hfac_nat : 6 * (m + 1) * (2 * m).factorial ≤ (2 * (m + 1) + 1).factorial := by
      have h3 : 3 ≤ (2 * m + 3) * (2 * m + 1) := by nlinarith
      have h6 : 6 * (m + 1) ≤ (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
        calc 6 * (m + 1) = 3 * (2 * (m + 1)) := by ring
          _ ≤ (2 * m + 3) * (2 * m + 1) * (2 * (m + 1)) := Nat.mul_le_mul_right _ h3
          _ = (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by ring
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, Nat.factorial_succ (2 * m + 2),
        Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ h6
    have hfac : 6 * ((m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) ≤
        ((2 * (m + 1) + 1).factorial : ℝ) := by exact_mod_cast hfac_nat
    have hfac_div : ((m + 1 : ℕ) : ℝ) * R ^ (2 * m) / ((2 * (m + 1) + 1).factorial : ℝ) ≤
        R ^ (2 * m) / ((2 * m).factorial : ℝ) / 6 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_nonneg hR0 (2 * m)]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2 * (m + 1) + 1).factorial : ℝ)),
      hpow, abs_mul, abs_mul, abs_of_nonneg hsum_nonneg]
    calc |u + v| * |u - v| * (∑ j ∈ Finset.range (m + 1), (u ^ 2) ^ j * (v ^ 2) ^ (m - j)) /
          ((2 * (m + 1) + 1).factorial : ℝ)
        ≤ |u + v| * |u - v| * (((m + 1 : ℕ) : ℝ) * R ^ (2 * m)) /
            ((2 * (m + 1) + 1).factorial : ℝ) := by gcongr
      _ ≤ |u + v| * |u - v| * (R ^ (2 * m) / ((2 * m).factorial : ℝ) / 6) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfac_div (by positivity)
      _ = C * (R ^ (2 * m) / ((2 * m).factorial : ℝ)) := by simp only [C]; ring
  exact (abs_le.mpr ⟨hasSum_le (fun m => (abs_le.mp (hterm m)).1) hmaj.neg hsub,
    hasSum_le (fun m => (abs_le.mp (hterm m)).2) hsub hmaj⟩).trans_eq
    (by simp only [C, R]; ring)

/-! ## Section 3 — Main Origin-Bonus Theorem & Universal 2-Jet Bridge Corollary (Audit P1-5) -/

private lemma cosh_sub_cosh_eq (x y : ℝ) :
    Real.cosh y - Real.cosh x = 2 * Real.sinh ((x + y) / 2) * Real.sinh ((y - x) / 2) := by
  rw [show Real.cosh y - Real.cosh x =
      Real.cosh ((x + y) / 2 + (y - x) / 2) - Real.cosh ((x + y) / 2 - (y - x) / 2) by
    congr 2 <;> ring, Real.cosh_add, Real.cosh_sub]
  ring

private lemma cosh_le_cosh_mul_cosh_mul_cosh (x y z : ℝ) :
    Real.cosh ((x + y) / 2) ≤ Real.cosh x * Real.cosh y * Real.cosh z := by
  set p := (x + y) / 2; set q := (y - x) / 2
  have hprod : Real.cosh x * Real.cosh y = Real.cosh p ^ 2 + Real.sinh q ^ 2 := by
    rw [show x = p - q by simp only [p, q]; ring, show y = p + q by simp only [p, q]; ring,
      Real.cosh_sub, Real.cosh_add]
    nlinarith [Real.cosh_sq_sub_sinh_sq p, Real.cosh_sq_sub_sinh_sq q]
  have hp1 := one_le_cosh_series p; have hz1 := one_le_cosh_series z
  have hsq : Real.cosh p ≤ Real.cosh x * Real.cosh y := by rw [hprod]; nlinarith [sq_nonneg (Real.sinh q)]
  simpa using mul_le_mul hsq hz1 (by norm_num) (by positivity)

/-- **Main Theorem (Audit P1-5 — Origin-Bonus Bound on `tanhDivTwoJet`)**:
For all `x, y, z ∈ [-Z, Z]`,
`|tanhDivTwoJet x y z| ≤ (cosh(2Z)² / 2) * (|x| + |y|) + (cosh(2Z) / 6) * (|x| + |y| + 2|z|)`. -/
theorem abs_tanhDivTwoJet_le_origin_bonus {Z x y z : ℝ}
    (hx : |x| ≤ Z) (hy : |y| ≤ Z) (hz : |z| ≤ Z) :
    |tanhDivTwoJet x y z| ≤
      (Real.cosh (2 * Z) ^ 2 / 2) * (|x| + |y|) +
        (Real.cosh (2 * Z) / 6) * (|x| + |y| + 2 * |z|) := by
  have hZ0 : 0 ≤ Z := (abs_nonneg x).trans hx
  by_cases hxy : x = y
  · subst hxy; simp only [tanhDivTwoJet, ↓reduceIte, abs_zero]; positivity
  · have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hq_ne : (y - x) / 2 ≠ 0 := fun hq => hxy (by linarith)
    have hcx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hcy : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have hcz : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    let psi : ℝ → ℝ → ℝ := fun a b => 1 / (Real.cosh a * Real.cosh b)
    have hsplit : tanhDivTwoJet x y z =
        phi (z - x) * ((psi x z - psi y z) / (x - y)) +
          psi y z * ((phi (z - x) - phi (z - y)) / (x - y)) := by
      simp only [tanhDivTwoJet, hxy, ↓reduceIte, tanhSecant_eq_phi_div, psi, div_eq_mul_inv, one_mul]; ring
    have hpsi_diff : (psi x z - psi y z) / (x - y) =
        -(Real.sinh ((x + y) / 2) * phi ((y - x) / 2)) /
          (Real.cosh x * Real.cosh y * Real.cosh z) := by
      have hphi_q : phi ((y - x) / 2) = Real.sinh ((y - x) / 2) / ((y - x) / 2) := by simp [phi, hq_ne]
      simp only [psi]
      rw [hphi_q, one_div, one_div,
        show (Real.cosh x * Real.cosh z)⁻¹ - (Real.cosh y * Real.cosh z)⁻¹ =
          (Real.cosh y - Real.cosh x) / (Real.cosh x * Real.cosh y * Real.cosh z) by
          field_simp [hcx, hcy, hcz], cosh_sub_cosh_eq x y]
      field_simp [hcx, hcy, hcz, hxy_ne, hq_ne]; ring
    have hphi_bd : ∀ w : ℝ, |w| ≤ 2 * Z → 0 ≤ phi w ∧ phi w ≤ Real.cosh (2 * Z) := fun w hw => by
      obtain ⟨h1, h2⟩ := one_le_phi_and_phi_le_cosh w
      exact ⟨by linarith, le_trans h2 (cosh_le_cosh_of_abs_le (le_trans hw (le_abs_self _)))⟩
    have hphi_zx := hphi_bd (z - x) (by linarith [abs_sub z x])
    have hphi_q := hphi_bd ((y - x) / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_sub y x])
    have hterm1 : |phi (z - x) * ((psi x z - psi y z) / (x - y))| ≤
        (Real.cosh (2 * Z) ^ 2 / 2) * (|x| + |y|) := by
      have hden : 0 < Real.cosh x * Real.cosh y * Real.cosh z := by positivity
      have hratio : Real.cosh ((x + y) / 2) / (Real.cosh x * Real.cosh y * Real.cosh z) ≤ 1 :=
        (div_le_one hden).mpr (cosh_le_cosh_mul_cosh_mul_cosh x y z)
      have hmid : |(x + y) / 2| ≤ (|x| + |y|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_add_le x y]
      have hsinh_le : |Real.sinh ((x + y) / 2)| / (Real.cosh x * Real.cosh y * Real.cosh z) ≤
          (|x| + |y|) / 2 := calc
        |Real.sinh ((x + y) / 2)| / (Real.cosh x * Real.cosh y * Real.cosh z)
            ≤ |(x + y) / 2| * (Real.cosh ((x + y) / 2) / (Real.cosh x * Real.cosh y * Real.cosh z)) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (abs_sinh_le_abs_mul_cosh _) hden.le
        _ ≤ |(x + y) / 2| * 1 := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
        _ ≤ (|x| + |y|) / 2 := by linarith
      have hprod_phi : phi (z - x) * phi ((y - x) / 2) ≤ Real.cosh (2 * Z) ^ 2 := by
        rw [sq]; exact mul_le_mul hphi_zx.2 hphi_q.2 hphi_q.1 (by positivity)
      rw [hpsi_diff, abs_mul, abs_of_nonneg hphi_zx.1, abs_div, abs_neg, abs_mul,
        abs_of_nonneg hphi_q.1, abs_of_pos hden,
        show phi (z - x) * (|Real.sinh ((x + y) / 2)| * phi ((y - x) / 2) /
          (Real.cosh x * Real.cosh y * Real.cosh z)) = (phi (z - x) * phi ((y - x) / 2)) *
          (|Real.sinh ((x + y) / 2)| / (Real.cosh x * Real.cosh y * Real.cosh z)) by ring]
      exact (mul_le_mul hprod_phi hsinh_le (by positivity) (by positivity)).trans_eq (by ring)
    have hpsi_le : 0 ≤ psi y z ∧ psi y z ≤ 1 := by
      have hcprod : 1 ≤ Real.cosh y * Real.cosh z := by
        nlinarith [one_le_cosh_series y, one_le_cosh_series z]
      exact ⟨by simp only [psi]; positivity, by simp only [psi]; exact (div_le_one (by positivity)).mpr hcprod⟩
    have hterm2 : |psi y z * ((phi (z - x) - phi (z - y)) / (x - y))| ≤
        (Real.cosh (2 * Z) / 6) * (|x| + |y| + 2 * |z|) := by
      have hphi_diff := abs_phi_sub_phi_le (z - x) (z - y)
      rw [show (z - x) - (z - y) = -(x - y) by ring, abs_neg] at hphi_diff
      have hmax_le : |max (|z - x|) (|z - y|)| ≤ |2 * Z| := by
        have hzx : |z - x| ≤ 2 * Z := (abs_sub z x).trans (by linarith)
        have hzy : |z - y| ≤ 2 * Z := (abs_sub z y).trans (by linarith)
        rw [abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)),
          abs_of_nonneg (by linarith : 0 ≤ 2 * Z)]
        exact max_le hzx hzy
      have hadd_le : |(z - x) + (z - y)| ≤ |x| + |y| + 2 * |z| := by
        rw [show (z - x) + (z - y) = (2 * z - x) - y by ring]
        have h2 : |2 * z - x| ≤ 2 * |z| + |x| := by
          calc |2 * z - x| ≤ |2 * z| + |x| := abs_sub _ _
            _ = 2 * |z| + |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_sub (2 * z - x) y]
      have hcosh_max := cosh_le_cosh_of_abs_le hmax_le
      have hdiv_phi : |phi (z - x) - phi (z - y)| / |x - y| ≤
          (Real.cosh (2 * Z) / 6) * (|x| + |y| + 2 * |z|) := by
        rw [div_le_iff₀ (abs_pos.mpr hxy_ne)]
        calc |phi (z - x) - phi (z - y)|
            ≤ (Real.cosh (max |z - x| |z - y|) / 6) * |(z - x) + (z - y)| * |x - y| := hphi_diff
          _ ≤ (Real.cosh (2 * Z) / 6) * (|x| + |y| + 2 * |z|) * |x - y| := by gcongr
      rw [abs_mul, abs_of_nonneg hpsi_le.1, abs_div]
      exact (mul_le_mul hpsi_le.2 hdiv_phi (by positivity) (by positivity)).trans_eq (one_mul _)
    rw [hsplit]; exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)

private lemma tanhDivTwoJet_mul_sub (x y z : ℝ) :
    tanhDivTwoJet x y z * (x - y) = tanhSecant x z - tanhSecant y z := by
  by_cases h : x = y
  · subst h; simp [tanhDivTwoJet]
  · simp only [tanhDivTwoJet, h, ↓reduceIte]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

private lemma tanh_twojet_secant_diff (a b a' b' : ℝ) :
    (tanhSecant (a + b) (a' + b') - tanhSecant (a - b) (a' - b')) / 2 =
      b * ((tanhDivTwoJet (a + b) (a - b) (a' + b') +
              tanhDivTwoJet (a + b) (a - b) (a' - b')) / 2) +
        b' * ((tanhDivTwoJet (a' + b') (a' - b') (a + b) +
                tanhDivTwoJet (a' + b') (a' - b') (a - b)) / 2) := by
  have hL : b * ((tanhDivTwoJet (a + b) (a - b) (a' + b') +
              tanhDivTwoJet (a + b) (a - b) (a' - b')) / 2) +
        b' * ((tanhDivTwoJet (a' + b') (a' - b') (a + b) +
                tanhDivTwoJet (a' + b') (a' - b') (a - b)) / 2) =
      (tanhDivTwoJet (a + b) (a - b) (a' + b') * ((a + b) - (a - b)) +
        tanhDivTwoJet (a + b) (a - b) (a' - b') * ((a + b) - (a - b)) +
        tanhDivTwoJet (a' + b') (a' - b') (a + b) * ((a' + b') - (a' - b')) +
        tanhDivTwoJet (a' + b') (a' - b') (a - b) * ((a' + b') - (a' - b'))) / 4 := by ring
  rw [hL, tanhDivTwoJet_mul_sub, tanhDivTwoJet_mul_sub, tanhDivTwoJet_mul_sub,
    tanhDivTwoJet_mul_sub, tanhSecant_symm (a' + b') (a + b), tanhSecant_symm (a' - b') (a + b),
    tanhSecant_symm (a' + b') (a - b), tanhSecant_symm (a' - b') (a - b)]; ring

/-- **Origin-Bonus Corollary (Universal 2-Jet Bridge + Audit P1-5)**:
For `(a ± b), (a' ± b') ∈ [-Z, Z]`, the sibling secant asymmetry `(S(a+b, a'+b') - S(a-b, a'-b')) / 2`
gains an explicit origin-vanishing factor `|a| + |a'| + |b| + |b'|` in addition to `|b| + |b'|`. -/
theorem abs_tanh_secant_diff_origin_bonus {Z a b a' b' : ℝ}
    (hu1 : |a + b| ≤ Z) (hu2 : |a - b| ≤ Z)
    (hv1 : |a' + b'| ≤ Z) (hv2 : |a' - b'| ≤ Z) :
    |(tanhSecant (a + b) (a' + b') - tanhSecant (a - b) (a' - b')) / 2| ≤
      (Real.cosh (2 * Z) ^ 2 + Real.cosh (2 * Z) / 3) *
        (|a| + |a'| + |b| + |b'|) * (|b| + |b'|) := by
  let S : ℝ := |a| + |a'| + |b| + |b'|
  let L2 : ℝ := (Real.cosh (2 * Z) ^ 2 + Real.cosh (2 * Z) / 3) * S
  have hall : ∀ {x y z : ℝ}, |x| ≤ Z → |y| ≤ Z → |z| ≤ Z →
      |x| + |y| + 2 * |z| ≤ 2 * S → |tanhDivTwoJet x y z| ≤ L2 := fun {x y z} hx hy hz hxyz => by
    have hxy1 : |x| + |y| ≤ 2 * S := by linarith [abs_nonneg z]
    calc |tanhDivTwoJet x y z|
        ≤ (Real.cosh (2 * Z) ^ 2 / 2) * (|x| + |y|) +
            (Real.cosh (2 * Z) / 6) * (|x| + |y| + 2 * |z|) := abs_tanhDivTwoJet_le_origin_bonus hx hy hz
      _ ≤ (Real.cosh (2 * Z) ^ 2 / 2) * (2 * S) + (Real.cosh (2 * Z) / 6) * (2 * S) := by gcongr
      _ = L2 := by simp only [L2]; ring
  have hd1 := hall hu1 hu2 hv1 (by linarith [abs_add_le a b, abs_sub a b, abs_add_le a' b'])
  have hd2 := hall hu1 hu2 hv2 (by linarith [abs_add_le a b, abs_sub a b, abs_sub a' b'])
  have hd3 := hall hv1 hv2 hu1 (by linarith [abs_add_le a' b', abs_sub a' b', abs_add_le a b])
  have hd4 := hall hv1 hv2 hu2 (by linarith [abs_add_le a' b', abs_sub a' b', abs_sub a b])
  have havg : ∀ {x y : ℝ}, |x| ≤ L2 → |y| ≤ L2 → |(x + y) / 2| ≤ L2 := fun {x y} hx hy => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_add_le x y]
  rw [tanh_twojet_secant_diff]
  calc |b * ((tanhDivTwoJet (a + b) (a - b) (a' + b') + tanhDivTwoJet (a + b) (a - b) (a' - b')) / 2) +
        b' * ((tanhDivTwoJet (a' + b') (a' - b') (a + b) + tanhDivTwoJet (a' + b') (a' - b') (a - b)) / 2)|
      ≤ |b| * |(tanhDivTwoJet (a + b) (a - b) (a' + b') + tanhDivTwoJet (a + b) (a - b) (a' - b')) / 2| +
        |b'| * |(tanhDivTwoJet (a' + b') (a' - b') (a + b) + tanhDivTwoJet (a' + b') (a' - b') (a - b)) / 2| :=
        le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul])
    _ ≤ |b| * L2 + |b'| * L2 := add_le_add (mul_le_mul_of_nonneg_left (havg hd1 hd2) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (havg hd3 hd4) (abs_nonneg _))
    _ = (Real.cosh (2 * Z) ^ 2 + Real.cosh (2 * Z) / 3) * S * (|b| + |b'|) := by simp only [L2]; ring

/-! ## Section 4 — Finite-Sum 3-Term `L⁶`-Hölder Secant-Leak Tightening (Pillar 2 §3) -/

private lemma sum_triple_zero_of_eq {m : ℕ} (u v w : Fin m → ℝ)
    (hu : ∑ j : Fin m, u j ^ 6 = 0) :
    (∑ j : Fin m, (u j * v j * w j) ^ 2) ^ 3 ≤
      (∑ j : Fin m, u j ^ 6) * (∑ j : Fin m, v j ^ 6) * (∑ j : Fin m, w j ^ 6) := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp hu
  have hLHS : ∑ j : Fin m, (u j * v j * w j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have huj : u j = 0 := by by_contra h; exact pow_ne_zero 6 h (h0 j hj)
      simp [huj]
  rw [hLHS, hu]; norm_num

/-- **Finite-Sum 3-Term `L⁶`-Hölder Inequality (`Pillar 2 §3`)**:
Elementary 3-term AM–GM proof (zero `MeasureTheory`, zero P10):
`(∑ j, (u j * v j * w j)²)³ ≤ (∑ j, u j⁶) * (∑ j, v j⁶) * (∑ j, w j⁶)`. -/
theorem sum_triple_sq_le_l6 {m : ℕ} (u v w : Fin m → ℝ) :
    (∑ j : Fin m, (u j * v j * w j) ^ 2) ^ 3 ≤
      (∑ j : Fin m, u j ^ 6) * (∑ j : Fin m, v j ^ 6) * (∑ j : Fin m, w j ^ 6) := by
  set U := ∑ j : Fin m, u j ^ 6; set V := ∑ j : Fin m, v j ^ 6; set W := ∑ j : Fin m, w j ^ 6
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => by positivity
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => by positivity
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => by positivity
  rcases eq_or_lt_of_le hU0 with hUeq | hUpos; · exact sum_triple_zero_of_eq u v w hUeq.symm
  rcases eq_or_lt_of_le hV0 with hVeq | hVpos
  · have hperm : ∑ j : Fin m, (u j * v j * w j) ^ 2 = ∑ j : Fin m, (v j * u j * w j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hperm]; exact (sum_triple_zero_of_eq v u w hVeq.symm).trans_eq (by ring)
  rcases eq_or_lt_of_le hW0 with hWeq | hWpos
  · have hperm : ∑ j : Fin m, (u j * v j * w j) ^ 2 = ∑ j : Fin m, (w j * u j * v j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hperm]; exact (sum_triple_zero_of_eq w u v hWeq.symm).trans_eq (by ring)
  set U3 := U ^ ((1 : ℝ) / 3); set V3 := V ^ ((1 : ℝ) / 3); set W3 := W ^ ((1 : ℝ) / 3)
  have hU3 : U3 ^ 3 = U := by rw [← Real.rpow_natCast U3 3, ← Real.rpow_mul hU0]; norm_num
  have hV3 : V3 ^ 3 = V := by rw [← Real.rpow_natCast V3 3, ← Real.rpow_mul hV0]; norm_num
  have hW3 : W3 ^ 3 = W := by rw [← Real.rpow_natCast W3 3, ← Real.rpow_mul hW0]; norm_num
  have hpt : ∀ j : Fin m, 3 * ((u j * v j * w j) ^ 2 / (U3 * V3 * W3)) ≤
      u j ^ 6 / U + v j ^ 6 / V + w j ^ 6 / W := fun j => by
    have h3 : 3 * (u j ^ 2 / U3) * (v j ^ 2 / V3) * (w j ^ 2 / W3) ≤
        (u j ^ 2 / U3) ^ 3 + (v j ^ 2 / V3) ^ 3 + (w j ^ 2 / W3) ^ 3 := by
      linarith [show 0 ≤ (u j ^ 2 / U3 + v j ^ 2 / V3 + w j ^ 2 / W3) *
        ((u j ^ 2 / U3 - v j ^ 2 / V3) ^ 2 + (v j ^ 2 / V3 - w j ^ 2 / W3) ^ 2 +
          (w j ^ 2 / W3 - u j ^ 2 / U3) ^ 2) by positivity]
    rw [div_pow, div_pow, div_pow, hU3, hV3, hW3] at h3
    linarith [show 3 * (u j ^ 2 / U3) * (v j ^ 2 / V3) * (w j ^ 2 / W3) =
      3 * ((u j * v j * w j) ^ 2 / (U3 * V3 * W3)) by ring,
      show (u j ^ 2) ^ 3 / U + (v j ^ 2) ^ 3 / V + (w j ^ 2) ^ 3 / W =
        u j ^ 6 / U + v j ^ 6 / V + w j ^ 6 / W by ring]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hpt j
  rw [← Finset.mul_sum, ← Finset.sum_div] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  rw [div_self hUpos.ne', div_self hVpos.ne', div_self hWpos.ne'] at hsum
  have hle_prod : ∑ j : Fin m, (u j * v j * w j) ^ 2 ≤ U3 * V3 * W3 :=
    (div_le_one (by positivity)).mp (by linarith)
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => sq_nonneg _) hle_prod 3).trans_eq
    (by rw [mul_pow, mul_pow, hU3, hV3, hW3])

/-- **Kurtosis-Parameterized `L⁶` Secant-Leak Bound (`Pillar 2 §3`)**:
Replacing the `ℓ_∞²` union bound by normalized `L⁶`-kurtosis `∑ u_j⁶ ≤ κ_u⁶ (∑ u_j²)³ / m²` gives
`√(∑ (u_j v_j w_j)²) ≤ (κ_u * κ_v * κ_w / m) * ‖u‖₂ * ‖v‖₂ * ‖w‖₂`. -/
theorem l6_secant_leak_kurtosis_bound {m : ℕ} (hm : 0 < m) (u v w : Fin m → ℝ)
    {κ_u κ_v κ_w : ℝ} (hku : 0 ≤ κ_u) (hkv : 0 ≤ κ_v) (hkw : 0 ≤ κ_w)
    (hu : ∑ j : Fin m, u j ^ 6 ≤ κ_u ^ 6 * (∑ j : Fin m, u j ^ 2) ^ 3 / (m : ℝ) ^ 2)
    (hv : ∑ j : Fin m, v j ^ 6 ≤ κ_v ^ 6 * (∑ j : Fin m, v j ^ 2) ^ 3 / (m : ℝ) ^ 2)
    (hw : ∑ j : Fin m, w j ^ 6 ≤ κ_w ^ 6 * (∑ j : Fin m, w j ^ 2) ^ 3 / (m : ℝ) ^ 2) :
    Real.sqrt (∑ j : Fin m, (u j * v j * w j) ^ 2) ≤
      (κ_u * κ_v * κ_w / (m : ℝ)) *
        Real.sqrt (∑ j : Fin m, u j ^ 2) *
        Real.sqrt (∑ j : Fin m, v j ^ 2) *
        Real.sqrt (∑ j : Fin m, w j ^ 2) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set A := ∑ j : Fin m, (u j * v j * w j) ^ 2
  set SU := ∑ j : Fin m, u j ^ 2; set SV := ∑ j : Fin m, v j ^ 2; set SW := ∑ j : Fin m, w j ^ 2
  set B := (κ_u * κ_v * κ_w / (m : ℝ)) ^ 2 * SU * SV * SW
  have hSU0 : 0 ≤ SU := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSW0 : 0 ≤ SW := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have hcub : A ^ 3 ≤ B ^ 3 := calc
    A ^ 3 ≤ (∑ j : Fin m, u j ^ 6) * (∑ j : Fin m, v j ^ 6) * (∑ j : Fin m, w j ^ 6) :=
      sum_triple_sq_le_l6 u v w
    _ ≤ (κ_u ^ 6 * SU ^ 3 / (m : ℝ) ^ 2) * (κ_v ^ 6 * SV ^ 3 / (m : ℝ) ^ 2) *
          (κ_w ^ 6 * SW ^ 3 / (m : ℝ) ^ 2) :=
      mul_le_mul (mul_le_mul hu hv (Finset.sum_nonneg fun j _ => by positivity) (by positivity))
        hw (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
    _ = B ^ 3 := by simp only [B]; ring
  have hAB : A ≤ B := by
    by_contra hlt; push Not at hlt; linarith [pow_lt_pow_left₀ hlt hB0 (by norm_num : 3 ≠ 0)]
  have hsqrt := Real.sqrt_le_sqrt hAB
  have hB_sqrt : Real.sqrt B =
      (κ_u * κ_v * κ_w / (m : ℝ)) * Real.sqrt SU * Real.sqrt SV * Real.sqrt SW := by
    simp only [B]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rwa [hB_sqrt] at hsqrt

end
end
end Paper.AntiLazy.TanhTwoJetOriginBonus
