module

public import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paper.RatchetFlow.TanhKurtosisPinching — P10-Free `tanh` `L^{2p}`-Kurtosis & IPR Pinching

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (0 `sorry`, 0 `admit`, 0 MVT / 0 P10,
standard 3 axioms only):
- `tanh_damped_step_monotone`, `tanh_damped_step_monotone_abs`: elementary algebraic no-overtaking
  for `z ↦ (1 + α (1 - tanh² z)) z` (`0 ≤ α ≤ 1`).
- `tanh_damped_lp_pinching`: general even-power `L^{2p}`-kurtosis pinching (`p ≥ 1`).
- `tanh_damped_ipr_contraction`: exact discrete `tanh` IPR contraction (`L⁴ / (L²)²`) with explicit
  4-line Chebyshev finite-sum identity.
-/

namespace Paper.RatchetFlow.TanhKurtosisPinching

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — P10-Free `tanh` `L^{2p}`-Kurtosis / IPR Pinching Theorem -/

private lemma hasSum_exp_div (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x; rwa [← Real.exp_eq_exp_ℝ] at h

private lemma hasSum_sinh (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sinh x) := by
  have hsub : HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
    rw [Real.sinh_eq]
    exact (((hasSum_exp_div x).sub (hasSum_exp_div (-x))).div_const 2).congr_fun fun n => by ring
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k + 1) →
      (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ)) = 0 := fun n hn => by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, hk⟩
    · have : (-x) ^ (k + k) = x ^ (k + k) := by rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
      rw [this, sub_self, zero_div]
    · exact False.elim (hn ⟨k, hk.symm⟩)
  refine ((Function.Injective.hasSum_iff (fun a b (hab : 2 * a + 1 = 2 * b + 1) => by omega)
    hzero).mpr hsub).congr_fun fun k => ?_
  have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  change x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
    (x ^ (2 * k + 1) - (-x) ^ (2 * k + 1)) / (2 * ((2 * k + 1).factorial : ℝ))
  rw [hodd]; ring

private lemma hasSum_cosh (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh x) := by
  have hadd : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh x) := by
    rw [Real.cosh_eq]
    exact (((hasSum_exp_div x).add (hasSum_exp_div (-x))).div_const 2).congr_fun fun n => by ring
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)) = 0 := fun n hn => by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact False.elim (hn ⟨k, by ring⟩)
    · have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [hodd, add_neg_cancel, zero_div]
  refine ((Function.Injective.hasSum_iff (fun a b (hab : 2 * a = 2 * b) => by omega) hzero).mpr
    hadd).congr_fun fun k => ?_
  have heven : (-x) ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
  change x ^ (2 * k) / ((2 * k).factorial : ℝ) =
    (x ^ (2 * k) + (-x) ^ (2 * k)) / (2 * ((2 * k).factorial : ℝ))
  rw [heven]; ring

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (le_trans hx (by simpa using le_hasSum (hasSum_sinh x) 0 fun k _ => by positivity))
    (Real.cosh_pos x).le

private lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  have huc : HasSum (fun k : ℕ => x ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) (x * Real.cosh x) :=
    ((hasSum_cosh x).mul_left x).congr_fun fun k => by rw [pow_succ]; ring
  exact hasSum_le (fun k => div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega : 2 * k ≤ 2 * k + 1))) (hasSum_sinh x) huc

private lemma tanh_add_eq (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have hden : 0 < 1 + Real.tanh a * Real.tanh b := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a + Real.tanh b)]
  have hcb : Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ≠ 0 := by
    rw [← Real.cosh_add]; exact (Real.cosh_pos (a + b)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne', hden.ne', hcb]

private lemma tanh_sq_mono_abs {u v : ℝ} (huv : |u| ≤ |v|) :
    Real.tanh u ^ 2 ≤ Real.tanh v ^ 2 := by
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.tanh a ≤ Real.tanh b := fun {a b} ha hab => by
    have hh : 0 ≤ b - a := sub_nonneg.mpr hab
    have hdiff : Real.tanh b - Real.tanh a =
        Real.tanh (b - a) * (1 - Real.tanh a ^ 2) / (1 + Real.tanh a * Real.tanh (b - a)) := by
      nth_rw 1 [show b = a + (b - a) by ring, tanh_add_eq]
      have hden : 0 < 1 + Real.tanh a * Real.tanh (b - a) := by
        have := tanh_nonneg_of_nonneg ha; have := tanh_nonneg_of_nonneg hh; positivity
      field_simp [hden.ne']; ring
    have hpos : 0 ≤ Real.tanh b - Real.tanh a := by
      rw [hdiff]
      have := tanh_nonneg_of_nonneg ha; have := tanh_nonneg_of_nonneg hh
      exact div_nonneg (mul_nonneg this (by linarith [tanh_sq_lt_one a])) (by positivity)
    linarith
  have hsq : ∀ x : ℝ, Real.tanh x ^ 2 = Real.tanh |x| ^ 2 := fun x => by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, Real.tanh_neg, neg_sq]
  rw [hsq u, hsq v]
  exact pow_le_pow_left₀ (tanh_nonneg_of_nonneg (abs_nonneg u)) (hmono (abs_nonneg u) huv) 2

/-- **Elementary Algebraic No-Overtaking (Zero MVT, Zero FTC-2, Zero P10)**:
For `0 ≤ α ≤ 1` and `0 ≤ a ≤ b`, `0 ≤ (1 + α (1 - tanh² a)) a ≤ (1 + α (1 - tanh² b)) b`. -/
lemma tanh_damped_step_monotone (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ (1 + α * (1 - Real.tanh a ^ 2)) * a ∧
    (1 + α * (1 - Real.tanh a ^ 2)) * a ≤ (1 + α * (1 - Real.tanh b ^ 2)) * b := by
  refine ⟨mul_nonneg (by nlinarith [tanh_sq_lt_one a]) ha, ?_⟩
  let h := b - a; have hh0 : 0 ≤ h := sub_nonneg.mpr hab
  set t := Real.tanh a; set s := Real.tanh h
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg ha
  have hs0 : 0 ≤ s := tanh_nonneg_of_nonneg hh0
  have ht1 : t < 1 := by nlinarith [tanh_sq_lt_one a]
  have hs1 : s < 1 := by nlinarith [tanh_sq_lt_one h]
  have hs_le : s ≤ h := tanh_le_self_of_nonneg hh0
  have hat : a * (1 - t ^ 2) ≤ 1 / 2 := by
    have hc_lb : 1 + a ^ 2 / 2 ≤ Real.cosh a := by
      have hs := sum_le_hasSum (Finset.range 2) (fun k _ => by rw [pow_mul]; positivity) (hasSum_cosh a)
      simpa [Finset.sum_range_succ, Nat.factorial] using hs
    have h2a : 2 * a ≤ Real.cosh a ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hc_lb 2; nlinarith [sq_nonneg (1 - a), sq_nonneg a]
    have hsech : 1 - t ^ 2 = 1 / Real.cosh a ^ 2 := by
      dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [(Real.cosh_pos a).ne']; linarith [Real.cosh_sq_sub_sinh_sq a]
    rw [hsech, mul_one_div, div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos a))]; linarith
  have htb : 1 - Real.tanh b ^ 2 = (1 - t ^ 2) * (1 - s ^ 2) / (1 + t * s) ^ 2 := by
    have hadd : Real.tanh b = (t + s) / (1 + t * s) := by
      rw [show b = a + h by ring, tanh_add_eq]
    rw [hadd, div_pow]; field_simp [show 1 + t * s ≠ 0 by positivity]; ring
  have hpoly : 0 ≤ 4 + 4 * t * s - 2 * t ^ 2 - 2 * s ^ 2 + 4 * t ^ 2 * s ^ 2 - 2 * t - s - t ^ 2 * s := by
    have h4t : 0 ≤ 4 - 2 * t - 2 * t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (by linarith : 0 ≤ 2 + t)]
    rcases le_or_gt (t ^ 2) (1 / 2) with htsq | htsq
    · have hs2 : (2 - 4 * t ^ 2) * s ^ 2 ≤ (2 - 4 * t ^ 2) * s :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      rcases le_or_gt 0 (3 * t ^ 2 + 4 * t - 3) with hm | hm
      · have : 0 ≤ s * (3 * t ^ 2 + 4 * t - 3) := mul_nonneg hs0 hm; linarith
      · have : (3 * t ^ 2 + 4 * t - 3) ≤ s * (3 * t ^ 2 + 4 * t - 3) := by nlinarith
        nlinarith [sq_nonneg (t + 1)]
    · have h42 : 0 ≤ (4 * t ^ 2 - 2) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
      have hmid : 0 ≤ 4 * t - 1 - t ^ 2 := by
        have hsq : (1 + t ^ 2) ^ 2 < (4 * t) ^ 2 := by nlinarith
        have hdiff : 0 < (4 * t - (1 + t ^ 2)) * (4 * t + (1 + t ^ 2)) := by linarith
        nlinarith [show 0 < 4 * t + (1 + t ^ 2) by positivity]
      nlinarith [mul_nonneg hs0 hmid]
  have hunit : a * (1 - t ^ 2) - b * (1 - Real.tanh b ^ 2) ≤ h := by
    have hden : 0 < (1 + t * s) ^ 2 := by positivity
    rw [htb, sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hden]
    have hmul : (1 + t * s) ^ 2 * (h + b * ((1 - t ^ 2) * (1 - s ^ 2) / (1 + t * s) ^ 2)) =
        h * (1 + t * s) ^ 2 + (a + h) * (1 - t ^ 2) * (1 - s ^ 2) := by
      have hb_eq : b = a + h := by dsimp [h]; ring
      rw [mul_add, hb_eq, mul_left_comm ((1 + t * s) ^ 2) (a + h),
        mul_div_cancel₀ _ hden.ne']; ring
    rw [hmul, mul_comm ((1 + t * s) ^ 2) (a * (1 - t ^ 2))]
    have hlhs : a * (1 - t ^ 2) * ((1 + t * s) ^ 2 - (1 - s ^ 2)) =
        a * (1 - t ^ 2) * s * (2 * t + (1 + t ^ 2) * s) := by ring
    have h1 : a * (1 - t ^ 2) * s * (2 * t + (1 + t ^ 2) * s) ≤
        (1 / 2) * h * (2 * t + (1 + t ^ 2) * s) := by
      have hm : a * (1 - t ^ 2) * s ≤ (1 / 2) * h :=
        mul_le_mul hat hs_le hs0 (by norm_num)
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    have h2 : (1 / 2) * h * (2 * t + (1 + t ^ 2) * s) ≤
        h * ((1 + t * s) ^ 2 + (1 - t ^ 2) * (1 - s ^ 2)) := by
      have : (1 / 2) * (2 * t + (1 + t ^ 2) * s) ≤ (1 + t * s) ^ 2 + (1 - t ^ 2) * (1 - s ^ 2) := by
        linarith
      nlinarith
    have hexp : a * (1 - t ^ 2) * (1 + t * s) ^ 2 -
        (h * (1 + t * s) ^ 2 + (a + h) * (1 - t ^ 2) * (1 - s ^ 2)) =
        a * (1 - t ^ 2) * ((1 + t * s) ^ 2 - (1 - s ^ 2)) -
          h * ((1 + t * s) ^ 2 + (1 - t ^ 2) * (1 - s ^ 2)) := by ring
    linarith [hlhs, h1, h2, hexp]
  dsimp [h] at hunit
  rcases le_or_gt (a * (1 - t ^ 2) - b * (1 - Real.tanh b ^ 2)) 0 with hd | hd <;> nlinarith

lemma tanh_damped_step_monotone_abs (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {u v : ℝ} (huv : |u| ≤ |v|) :
    |(1 + α * (1 - Real.tanh u ^ 2)) * u| ≤ |(1 + α * (1 - Real.tanh v ^ 2)) * v| := by
  have hmul : ∀ x : ℝ, |(1 + α * (1 - Real.tanh x ^ 2)) * x| =
      (1 + α * (1 - Real.tanh |x| ^ 2)) * |x| := fun x => by
    have ht : Real.tanh x ^ 2 = Real.tanh |x| ^ 2 := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, Real.tanh_neg, neg_sq]
    rw [abs_mul, ht, abs_of_nonneg (by nlinarith [tanh_sq_lt_one |x|])]
  rw [hmul u, hmul v]; exact (tanh_damped_step_monotone α hα0 hα1 (abs_nonneg u) huv).2

private lemma sum_add_swap {m : ℕ} (u v : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (u i * v j + u j * v i) = 2 * (∑ i, u i) * (∑ j, v j) := by
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin m, ∑ j : Fin m, u i * v j) = (∑ i, u i) * (∑ j, v j) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h2 : (∑ i : Fin m, ∑ j : Fin m, u j * v i) = (∑ i, u i) * (∑ j, v j) := by
    rw [Finset.sum_comm]; exact (Finset.sum_mul_sum _ _ _ _).symm
  rw [h1, h2]; ring

private lemma cheb_pair_nonpos {m : ℕ} (z : Fin m → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (q : Fin m → ℝ) (hq : ∀ {a b : Fin m}, z a ^ 2 ≤ z b ^ 2 → q a ≤ q b) :
    ∑ i : Fin m, ∑ j : Fin m,
      z i ^ 2 * z j ^ 2 * ((1 + α * (1 - Real.tanh (z i) ^ 2)) ^ 2 -
        (1 + α * (1 - Real.tanh (z j) ^ 2)) ^ 2) * (q i - q j) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have hg_anti : ∀ {a b : Fin m}, z a ^ 2 ≤ z b ^ 2 →
      (1 + α * (1 - Real.tanh (z b) ^ 2)) ^ 2 ≤ (1 + α * (1 - Real.tanh (z a) ^ 2)) ^ 2 := by
    intro a b hab
    have ht := tanh_sq_mono_abs (sq_le_sq.mp hab)
    exact pow_le_pow_left₀ (by nlinarith [tanh_sq_lt_one (z b)]) (by nlinarith) 2
  rcases le_total (z i ^ 2) (z j ^ 2) with hij | hji
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (hg_anti hij)))
      (sub_nonpos.mpr (hq hij))
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sub_nonpos.mpr (hg_anti hji)))
      (sub_nonneg.mpr (hq hji))

private lemma poly_young_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℕ) (hp : 1 ≤ p) :
    (p : ℝ) * u * v ^ (p - 1) ≤ u ^ p + ((p : ℝ) - 1) * v ^ p := by
  have hdiff : u ^ p - v ^ p = (u - v) * ∑ k ∈ Finset.range p, u ^ k * v ^ (p - 1 - k) := by
    rw [← geom_sum₂_mul u v p, mul_comm]
  have hsum_v : (p : ℝ) * v ^ (p - 1) = ∑ k ∈ Finset.range p, v ^ k * v ^ (p - 1 - k) := by
    rw [Finset.sum_congr rfl fun k hk => by
      rw [← pow_add, show k + (p - 1 - k) = p - 1 by have := Finset.mem_range.mp hk; omega],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp_eq : v ^ p = v * v ^ (p - 1) := by cases p with | zero => omega | succ k => simp [pow_succ']
  have hnonneg : 0 ≤ (u ^ p - v ^ p) - (u - v) * ((p : ℝ) * v ^ (p - 1)) := by
    rw [hdiff, hsum_v, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    have hfac : 0 ≤ (u - v) * (u ^ k - v ^ k) := by
      rcases le_total u v with huv | hvu
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) (sub_nonpos.mpr (pow_le_pow_left₀ hu huv k))
      · exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu k))
    rw [show (u - v) * (u ^ k * v ^ (p - 1 - k) - v ^ k * v ^ (p - 1 - k)) =
      (u - v) * (u ^ k - v ^ k) * v ^ (p - 1 - k) by ring]
    exact mul_nonneg hfac (pow_nonneg hv _)
  calc (p : ℝ) * u * v ^ (p - 1) ≤ (p : ℝ) * u * v ^ (p - 1) +
        ((u ^ p - v ^ p) - (u - v) * ((p : ℝ) * v ^ (p - 1))) := by linarith
    _ = u ^ p + ((p : ℝ) - 1) * v ^ p := by
      calc (p : ℝ) * u * v ^ (p - 1) + ((u ^ p - v ^ p) - (u - v) * ((p : ℝ) * v ^ (p - 1)))
          = u ^ p - v ^ p + (p : ℝ) * (v * v ^ (p - 1)) := by ring
        _ = u ^ p + ((p : ℝ) - 1) * v ^ p := by rw [← hp_eq]; ring

/-- **General Even-Power `L^{2p}`-Kurtosis Pinching (`p ≥ 1`)**:
For every `p ≥ 1`, `(∑ j, z⁺ j ^ (2p)) / (∑ j, z⁺ j ^ 2)^p ≤ (∑ j, z j ^ (2p)) / (∑ j, z j ^ 2)^p`
and `‖z⁺‖_{2p} / ‖z⁺‖₂ ≤ ‖z‖_{2p} / ‖z‖₂` (zero sorting, zero MVT, zero P10). -/
theorem tanh_damped_lp_pinching {m p : ℕ} (hp : 1 ≤ p) (z : Fin m → ℝ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : 0 < ∑ j : Fin m, z j ^ 2) :
    let zPlus : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) * z j
    0 < ∑ j : Fin m, zPlus j ^ 2 ∧
    (∑ j : Fin m, zPlus j ^ (2 * p)) / (∑ j : Fin m, zPlus j ^ 2) ^ p ≤
      (∑ j : Fin m, z j ^ (2 * p)) / (∑ j : Fin m, z j ^ 2) ^ p ∧
    (∑ j : Fin m, zPlus j ^ (2 * p)) ^ ((1 : ℝ) / (2 * p)) /
        Real.sqrt (∑ j : Fin m, zPlus j ^ 2) ≤
      (∑ j : Fin m, z j ^ (2 * p)) ^ ((1 : ℝ) / (2 * p)) /
        Real.sqrt (∑ j : Fin m, z j ^ 2) := by
  dsimp only
  set zPlus : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) * z j
  set X : Fin m → ℝ := fun j => z j ^ 2
  set g : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) ^ 2
  set XPlus : Fin m → ℝ := fun j => zPlus j ^ 2
  set S₁ : ℝ := ∑ k : Fin m, X k; set T₁ : ℝ := ∑ k : Fin m, XPlus k
  have hT_pos : 0 < T₁ := by
    have hle : S₁ ≤ T₁ := Finset.sum_le_sum fun j _ => by
      have hfac : 1 ≤ 1 + α * (1 - Real.tanh (z j) ^ 2) := by nlinarith [tanh_sq_lt_one (z j)]
      nlinarith [sq_nonneg (z j), mul_nonneg (show 0 ≤ (1 + α * (1 - Real.tanh (z j) ^ 2)) - 1 by linarith)
        (sq_nonneg (z j))]
    linarith
  have hXP : ∀ j : Fin m, XPlus j = g j * X j := fun j => by dsimp [XPlus, zPlus, g, X]; ring
  have hcheb : S₁ * ∑ i : Fin m, XPlus i ^ p ≤ T₁ * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by
    have hid : 2 * (S₁ * (∑ i : Fin m, XPlus i ^ p) - T₁ * (∑ i : Fin m, X i * XPlus i ^ (p - 1))) =
        ∑ i : Fin m, ∑ j : Fin m, X i * X j * (g i - g j) * (XPlus i ^ (p - 1) - XPlus j ^ (p - 1)) := by
      have hpt : ∀ i j : Fin m,
          X i * X j * (g i - g j) * (XPlus i ^ (p - 1) - XPlus j ^ (p - 1)) =
            (XPlus i ^ p * X j + XPlus j ^ p * X i) -
              ((X i * XPlus i ^ (p - 1)) * XPlus j + (X j * XPlus j ^ (p - 1)) * XPlus i) := fun i j => by
        have hi : XPlus i ^ p = XPlus i * XPlus i ^ (p - 1) := by
          cases p with | zero => omega | succ k => simp [pow_succ']
        have hj : XPlus j ^ p = XPlus j * XPlus j ^ (p - 1) := by
          cases p with | zero => omega | succ k => simp [pow_succ']
        rw [hi, hj, hXP i, hXP j]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, sum_add_swap]; ring
    have hnonpos := cheb_pair_nonpos z α hα0 hα1 (fun j => XPlus j ^ (p - 1)) fun {a b} hab =>
      pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr (tanh_damped_step_monotone_abs α hα0 hα1
        (sq_le_sq.mp hab))) (p - 1)
    linarith
  have hyoung : (p : ℝ) * T₁ * S₁ ^ (p - 1) * (∑ i : Fin m, X i * XPlus i ^ (p - 1)) ≤
      T₁ ^ p * (∑ i : Fin m, X i ^ p) + ((p : ℝ) - 1) * S₁ ^ p * (∑ i : Fin m, XPlus i ^ p) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => poly_young_pow
      (mul_nonneg hT_pos.le (sq_nonneg (z i))) (mul_nonneg hz.le (sq_nonneg (zPlus i))) p hp
    have h1 : ∑ i : Fin m, (p : ℝ) * (T₁ * X i) * (S₁ * XPlus i) ^ (p - 1) =
        (p : ℝ) * T₁ * S₁ ^ (p - 1) * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by
      simp_rw [show ∀ i : Fin m, (p : ℝ) * (T₁ * X i) * (S₁ * XPlus i) ^ (p - 1) =
        (p : ℝ) * T₁ * S₁ ^ (p - 1) * (X i * XPlus i ^ (p - 1)) from fun i => by rw [mul_pow]; ring,
        ← Finset.mul_sum]
    have h2 : ∑ i : Fin m, ((T₁ * X i) ^ p + ((p : ℝ) - 1) * (S₁ * XPlus i) ^ p) =
        T₁ ^ p * ∑ i : Fin m, X i ^ p + ((p : ℝ) - 1) * S₁ ^ p * ∑ i : Fin m, XPlus i ^ p := by
      simp_rw [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum]; ring
    linarith
  have hcle : (∑ i : Fin m, XPlus i ^ p) * S₁ ^ p ≤ (∑ i : Fin m, X i ^ p) * T₁ ^ p := by
    have hSp : S₁ ^ p = S₁ ^ (p - 1) * S₁ := by cases p with | zero => omega | succ k => simp [pow_succ]
    have hmul : (p : ℝ) * S₁ ^ p * ∑ i : Fin m, XPlus i ^ p ≤
        (p : ℝ) * T₁ * S₁ ^ (p - 1) * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by
      calc (p : ℝ) * S₁ ^ p * ∑ i : Fin m, XPlus i ^ p
          = (p : ℝ) * S₁ ^ (p - 1) * (S₁ * ∑ i : Fin m, XPlus i ^ p) := by rw [hSp]; ring
        _ ≤ (p : ℝ) * S₁ ^ (p - 1) * (T₁ * ∑ i : Fin m, X i * XPlus i ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left hcheb (mul_nonneg (by positivity) (pow_nonneg hz.le _))
        _ = (p : ℝ) * T₁ * S₁ ^ (p - 1) * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by ring
    nlinarith
  have h2p_lhs : ∑ j : Fin m, zPlus j ^ (2 * p) = ∑ i : Fin m, XPlus i ^ p :=
    Finset.sum_congr rfl fun j _ => by dsimp [XPlus]; rw [← pow_mul, mul_comm]
  have h2p_rhs : ∑ j : Fin m, z j ^ (2 * p) = ∑ i : Fin m, X i ^ p :=
    Finset.sum_congr rfl fun j _ => by dsimp [X]; rw [← pow_mul, mul_comm]
  have hratio : (∑ j : Fin m, zPlus j ^ (2 * p)) / T₁ ^ p ≤ (∑ j : Fin m, z j ^ (2 * p)) / S₁ ^ p := by
    rw [h2p_lhs, h2p_rhs, div_le_div_iff₀ (pow_pos hT_pos p) (pow_pos hz p)]; exact hcle
  refine ⟨hT_pos, hratio, ?_⟩
  have hL_nn : 0 ≤ (∑ j : Fin m, zPlus j ^ (2 * p)) / T₁ ^ p :=
    div_nonneg (Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity) (pow_pos hT_pos p).le
  have hrpow := Real.rpow_le_rpow hL_nn hratio (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 * p))
  have hrpow_div : ∀ (A B : ℝ), 0 ≤ A → 0 < B →
      (A / B ^ p) ^ ((1 : ℝ) / (2 * p)) = A ^ ((1 : ℝ) / (2 * p)) / Real.sqrt B := fun A B hA hB => by
    rw [Real.div_rpow hA (pow_pos hB p).le, Real.sqrt_eq_rpow]; congr 1
    rw [← Real.rpow_natCast B p, ← Real.rpow_mul hB.le]; congr 1
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp_ne]
  rw [hrpow_div _ T₁ (Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity) hT_pos,
      hrpow_div _ S₁ (Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity) hz] at hrpow
  exact hrpow

/-- **Exact Discrete `tanh` IPR Contraction (`L⁴ / (L²)²`)**: `IPR(z⁺) ≤ IPR(z)` plus the explicit
4-line Chebyshev finite-sum identity. -/
theorem tanh_damped_ipr_contraction {m : ℕ} (z : Fin m → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hz : 0 < ∑ j : Fin m, z j ^ 2) :
    let zPlus : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) * z j
    let X : Fin m → ℝ := fun j => z j ^ 2
    let g : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) ^ 2
    let XPlus : Fin m → ℝ := fun j => zPlus j ^ 2
    let S₁ : ℝ := ∑ k : Fin m, X k
    let T₁ : ℝ := ∑ k : Fin m, XPlus k
    (∑ j : Fin m, zPlus j ^ 4) * S₁ ^ 2 - (∑ j : Fin m, z j ^ 4) * T₁ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) + T₁ * (X i - X j)) ∧
    0 < T₁ ∧
    (∑ j : Fin m, zPlus j ^ 4) / T₁ ^ 2 ≤ (∑ j : Fin m, z j ^ 4) / S₁ ^ 2 := by
  dsimp only
  set zPlus : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) * z j
  set X : Fin m → ℝ := fun j => z j ^ 2
  set g : Fin m → ℝ := fun j => (1 + α * (1 - Real.tanh (z j) ^ 2)) ^ 2
  set XPlus : Fin m → ℝ := fun j => zPlus j ^ 2
  set S₁ : ℝ := ∑ k : Fin m, X k; set T₁ : ℝ := ∑ k : Fin m, XPlus k
  have hXP : ∀ j : Fin m, XPlus j = g j * X j := fun j => by dsimp [XPlus, zPlus, g, X]; ring
  have hid : (∑ j : Fin m, zPlus j ^ 4) * S₁ ^ 2 - (∑ j : Fin m, z j ^ 4) * T₁ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) + T₁ * (X i - X j)) := by
    have hpt1 : ∀ i j : Fin m,
        X i * X j * (g i - g j) * (XPlus i - XPlus j) =
          (XPlus i ^ 2 * X j + XPlus j ^ 2 * X i) -
            (XPlus i * (X j * XPlus j) + XPlus j * (X i * XPlus i)) :=
      fun i j => by rw [hXP i, hXP j]; ring
    have hpt2 : ∀ i j : Fin m,
        X i * X j * (g i - g j) * (X i - X j) =
          ((XPlus i * X i) * X j + (XPlus j * X j) * X i) -
            (X i ^ 2 * XPlus j + X j ^ 2 * XPlus i) :=
      fun i j => by rw [hXP i, hXP j]; ring
    have hs1 : (∑ i : Fin m, ∑ j : Fin m, X i * X j * (g i - g j) * (XPlus i - XPlus j)) =
        2 * (∑ i, XPlus i ^ 2) * S₁ - 2 * T₁ * (∑ i, XPlus i * X i) := by
      simp_rw [hpt1, Finset.sum_sub_distrib, sum_add_swap]
      have hcomm : (∑ j, X j * XPlus j) = ∑ i, XPlus i * X i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
    have hs2 : (∑ i : Fin m, ∑ j : Fin m, X i * X j * (g i - g j) * (X i - X j)) =
        2 * (∑ i, XPlus i * X i) * S₁ - 2 * (∑ i, X i ^ 2) * T₁ := by
      simp_rw [hpt2, Finset.sum_sub_distrib, sum_add_swap]; dsimp only [S₁, T₁]
    have hsplit : (∑ i : Fin m, ∑ j : Fin m,
        X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) + T₁ * (X i - X j))) =
        S₁ * (∑ i, ∑ j, X i * X j * (g i - g j) * (XPlus i - XPlus j)) +
          T₁ * (∑ i, ∑ j, X i * X j * (g i - g j) * (X i - X j)) := by
      simp_rw [show ∀ i j : Fin m, X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) +
        T₁ * (X i - X j)) = S₁ * (X i * X j * (g i - g j) * (XPlus i - XPlus j)) +
          T₁ * (X i * X j * (g i - g j) * (X i - X j)) from fun i j => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4p : ∑ j : Fin m, zPlus j ^ 4 = ∑ j : Fin m, XPlus j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by dsimp [XPlus]; ring
    have h4 : ∑ j : Fin m, z j ^ 4 = ∑ j : Fin m, X j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by dsimp [X]; ring
    rw [hsplit, hs1, hs2, h4p, h4]; ring
  have hlp := tanh_damped_lp_pinching (by decide : 1 ≤ 2) z α hα0 hα1 hz
  refine ⟨hid, hlp.1, ?_⟩
  simpa [show 2 * 2 = 4 by norm_num] using hlp.2.1

end
end
end Paper.RatchetFlow.TanhKurtosisPinching
