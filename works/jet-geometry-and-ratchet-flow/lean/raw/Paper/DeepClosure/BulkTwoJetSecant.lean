module

public import Mathlib.Tactic
public import Paper.AntiLazy.TanhNonlinearityFloor
public import Paper.AntiLazy.TanhTwoJetOriginBonus
public import Paper.AntiLazy.UniversalTwoJetSecant

/-!
# Paper.DeepClosure.BulkTwoJetSecant — `0-P10` Global `.tanh` Secant Caps & Pure-`L⁴` Leak Bounds

Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, `0` MVT, `0` FTC-2, `0-P10`, standard 3
axioms): `abs_sub_tanh_le_cube_div_three`, `tanhSecant`, `tanhSecant_pos`, `tanhSecant_ge_sech_sq`,
`tanhSecant_le_one`, `tanh_sq_sym_diff_le`, `tanh_two_jet_origin_le`,
`symSecant_sub_avgDeriv_tanh_abs_le_one`, `tanhSecant_sibling_diff_le` (`BUG-V1-A3-1` `N`-step
telescoping), `l4_euler_defect_bound`, and `bulk_outlier_l4_secant_leak_bound` (`BUG-V1-A3-3`).
-/

namespace Paper.DeepClosure

open scoped BigOperators
open Paper.AntiLazy.TanhNonlinearityFloor (hasSum_sinh hasSum_cosh le_sinh_of_nonneg
  tanh_nonneg_of_nonneg tanh_le_self_of_nonneg)
open Paper.AntiLazy.TanhTwoJetOriginBonus (phi one_le_phi_and_phi_le_cosh)

@[expose] public section
noncomputable section
set_option autoImplicit false

private lemma one_le_cosh_series (x : ℝ) : 1 ≤ Real.cosh x := by
  simpa [Nat.factorial] using le_hasSum (hasSum_cosh x) 0 fun k _ => by rw [pow_mul]; positivity

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : Real.cosh x ≤ Real.cosh y :=
  hasSum_le (fun k => div_le_div_of_nonneg_right
    (by rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr h) k)
    (by positivity)) (hasSum_cosh x) (hasSum_cosh y)

private lemma abs_sinh_le_abs_mul_cosh (x : ℝ) : |Real.sinh x| ≤ |x| * Real.cosh x := by
  have hnn : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := fun u hu =>
    (div_le_iff₀ (Real.cosh_pos u)).mp (by rw [← Real.tanh_eq_sinh_div_cosh]; exact tanh_le_self_of_nonneg hu)
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (hx.trans (le_sinh_of_nonneg hx)), abs_of_nonneg hx]; exact hnn x hx
  · have hnx : 0 ≤ -x := by linarith
    rw [abs_of_neg hx, ← abs_neg (Real.sinh x), ← Real.sinh_neg,
      abs_of_nonneg (hnx.trans (le_sinh_of_nonneg hnx)), ← Real.cosh_neg]
    exact hnn (-x) hnx

private lemma abs_tanh_le_abs (x : ℝ) : |Real.tanh x| ≤ |x| := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x), div_le_iff₀ (Real.cosh_pos x)]
  exact abs_sinh_le_abs_mul_cosh x

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Lemma 1.1 (`0-P10` pure power-series bound): `|z - tanh z| ≤ |z|³ / 3` for all `z : ℝ`. -/
theorem abs_sub_tanh_le_cube_div_three (z : ℝ) : |z - Real.tanh z| ≤ |z| ^ 3 / 3 := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u - Real.tanh u ≤ u ^ 3 / 3 := fun u hu => by
    have hcp : 0 < Real.cosh u := Real.cosh_pos u
    have hxcosh : HasSum (fun k : ℕ => u ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) (u * Real.cosh u) :=
      ((hasSum_cosh u).mul_left u).congr_fun fun k => by rw [pow_succ]; ring
    have hsub0 : HasSum (fun k : ℕ => ((2 * k : ℕ) : ℝ) * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        (u * Real.cosh u - Real.sinh u) := (hxcosh.sub (hasSum_sinh u)).congr_fun fun k => by
      have hfac : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) :=
        by exact_mod_cast Nat.factorial_succ (2 * k)
      have h1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp [h1, h2]; push_cast; ring
    have hdiff : HasSum (fun j : ℕ => ((2 * j + 2 : ℕ) : ℝ) * u ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ))
        (u * Real.cosh u - Real.sinh u) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr hsub0
      simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.cast_zero, zero_mul,
        zero_div, sub_zero] at hshift
      exact hshift.congr_fun fun j => by rw [show 2 * (j + 1) = 2 * j + 2 by omega]
    have hrhs : HasSum (fun j : ℕ => u ^ (2 * j + 3) / (3 * ((2 * j).factorial : ℝ)))
        (u ^ 3 / 3 * Real.cosh u) := ((hasSum_cosh u).mul_left (u ^ 3 / 3)).congr_fun fun j => by
      rw [show u ^ (2 * j + 3) = u ^ 3 * u ^ (2 * j) by rw [← pow_add]; congr 1; omega]; ring
    have hle : u * Real.cosh u - Real.sinh u ≤ u ^ 3 / 3 * Real.cosh u := hasSum_le (fun j => by
      have h3 : 3 * (2 * j + 2) ≤ (2 * j + 3) * (2 * j + 2) * (2 * j + 1) := by
        calc 3 * (2 * j + 2) ≤ (2 * j + 3) * (2 * j + 1) * (2 * j + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 3 ≤ 2 * j + 3) (by omega : 1 ≤ 2 * j + 1))
          _ = (2 * j + 3) * (2 * j + 2) * (2 * j + 1) := by ring
      have hfn : 3 * (2 * j + 2) * (2 * j).factorial ≤ (2 * j + 3).factorial := by
        rw [Nat.factorial_succ (2 * j + 2), Nat.factorial_succ (2 * j + 1),
          Nat.factorial_succ (2 * j), ← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ h3
      have hf : 3 * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) ≤ ((2 * j + 3).factorial : ℝ) :=
        by exact_mod_cast hfn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hu (2 * j + 3)]) hdiff hrhs
    rwa [Real.tanh_eq_sinh_div_cosh, show u - Real.sinh u / Real.cosh u =
      (u * Real.cosh u - Real.sinh u) / Real.cosh u by field_simp [hcp.ne'], div_le_iff₀ hcp]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg (sub_nonneg.mpr (tanh_le_self_of_nonneg hz)), abs_of_nonneg hz]; exact hnonneg z hz
  · have hnz : 0 ≤ -z := by linarith
    rw [← abs_neg (z - Real.tanh z), show -(z - Real.tanh z) = -z - Real.tanh (-z) by
      rw [Real.tanh_neg]; ring, abs_of_nonneg (sub_nonneg.mpr (tanh_le_self_of_nonneg hnz)), abs_of_neg hz]
    exact hnonneg (-z) hnz

/-- Exact algebraic 1-jet chord secant of `Real.tanh` with diagonal value `1 - tanh² u` (zero FTC). -/
def tanhSecant (u v : ℝ) : ℝ :=
  if u = v then 1 - Real.tanh u ^ 2 else (Real.tanh v - Real.tanh u) / (v - u)

private lemma tanhSecant_eq_phi_div (u v : ℝ) :
    tanhSecant u v = phi (v - u) / (Real.cosh u * Real.cosh v) := by
  have h : tanhSecant u v = Paper.AntiLazy.TanhTwoJetOriginBonus.tanhSecant u v := rfl
  rw [h, Paper.AntiLazy.TanhTwoJetOriginBonus.tanhSecant_eq_ite_div, phi]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, sub_ne_zero.mpr (Ne.symm huv)]

private lemma sech_sq_eq_one_sub_tanh_sq (x : ℝ) : 1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]; have hcs := Real.cosh_sq_sub_sinh_sq x; field_simp [hc]; linarith

/-- Global strict positivity `0 < tanhSecant a b` across all `(a, b) ∈ ℝ²`. -/
theorem tanhSecant_pos (a b : ℝ) : 0 < tanhSecant a b := by
  rw [tanhSecant_eq_phi_div]
  exact div_pos (by linarith [(one_le_phi_and_phi_le_cosh (b - a)).1])
    (mul_pos (Real.cosh_pos a) (Real.cosh_pos b))

/-- Lemma 1.2 (`0-P10` chord-secant floor without MVT): on `[-Z, Z]`,
`1 / cosh² Z ≤ tanhSecant a b` and `1 - Z² ≤ tanhSecant a b`. -/
theorem tanhSecant_ge_sech_sq {Z a b : ℝ} (hZ : 0 ≤ Z) (ha : |a| ≤ Z) (hb : |b| ≤ Z) :
    1 / Real.cosh Z ^ 2 ≤ tanhSecant a b ∧ 1 - Z ^ 2 ≤ tanhSecant a b := by
  have hca : Real.cosh a ≤ Real.cosh Z := cosh_le_cosh_of_abs_le (ha.trans (by rw [abs_of_nonneg hZ]))
  have hcb : Real.cosh b ≤ Real.cosh Z := cosh_le_cosh_of_abs_le (hb.trans (by rw [abs_of_nonneg hZ]))
  have hprod : Real.cosh a * Real.cosh b ≤ Real.cosh Z ^ 2 := by
    rw [sq]; exact mul_le_mul hca hcb (Real.cosh_pos b).le (Real.cosh_pos Z).le
  have hsec : 1 / Real.cosh Z ^ 2 ≤ tanhSecant a b := by
    rw [tanhSecant_eq_phi_div]
    exact (one_div_le_one_div_of_le (mul_pos (Real.cosh_pos a) (Real.cosh_pos b)) hprod).trans
      (div_le_div_of_nonneg_right (one_le_phi_and_phi_le_cosh (b - a)).1 (by positivity))
  have htZ : Real.tanh Z ^ 2 ≤ Z ^ 2 :=
    pow_le_pow_left₀ (tanh_nonneg_of_nonneg hZ) (tanh_le_self_of_nonneg hZ) 2
  exact ⟨hsec, (by linarith [sech_sq_eq_one_sub_tanh_sq Z] : 1 - Z ^ 2 ≤ 1 / Real.cosh Z ^ 2).trans hsec⟩

/-- Global unit upper bound `tanhSecant a b ≤ 1` across all `(a, b) ∈ ℝ²` (`S3-DC-1(c)`). -/
theorem tanhSecant_le_one (a b : ℝ) : tanhSecant a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp only [tanhSecant, ↓reduceIte]; linarith [sq_nonneg (Real.tanh a)]
  · set q : ℝ := (b - a) / 2
    have hq_ne : q ≠ 0 := fun hq => h (by dsimp [q] at hq; linarith)
    have h2q : b - a = 2 * q := by dsimp [q]; ring
    have hphi : phi (b - a) = phi q * Real.cosh q := by
      rw [h2q]; simp only [phi, mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hq_ne, hq_ne, ↓reduceIte,
        Real.sinh_two_mul]; field_simp [hq_ne]
    have h1 : 2 * (Real.cosh a * Real.cosh b) = Real.cosh (a + b) + Real.cosh (2 * q) := by
      rw [← h2q, Real.cosh_add, Real.cosh_sub]; ring
    have h2 : Real.cosh (2 * q) = 2 * Real.cosh q ^ 2 - 1 := by
      rw [show 2 * q = q + q by ring, Real.cosh_add]; linarith [Real.cosh_sq_sub_sinh_sq q]
    rw [tanhSecant_eq_phi_div, hphi, div_le_one (mul_pos (Real.cosh_pos a) (Real.cosh_pos b))]
    nlinarith [(one_le_phi_and_phi_le_cosh q).2, Real.cosh_pos q, one_le_cosh_series (a + b)]

private lemma tanh_add_eq (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have ha : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'; have hb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  have hden : 0 < 1 + Real.tanh a * Real.tanh b := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a + Real.tanh b)]
  have hcosh : Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ≠ 0 := by
    rw [← Real.cosh_add]; exact (Real.cosh_pos (a + b)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]; field_simp [ha, hb, hden.ne', hcosh]

private lemma tanh_sub_eq (a b : ℝ) :
    Real.tanh (a - b) = (Real.tanh a - Real.tanh b) / (1 - Real.tanh a * Real.tanh b) := by
  rw [sub_eq_add_neg, tanh_add_eq, Real.tanh_neg]; ring

/-- Lemma 1.4 (`0-P10` derivative-difference bound without MVT):
`|(1 - tanh²(a + b)) - (1 - tanh²(a - b))| ≤ 4 |a| |b|`. -/
theorem tanh_sq_sym_diff_le (a b : ℝ) :
    |(1 - Real.tanh (a + b) ^ 2) - (1 - Real.tanh (a - b) ^ 2)| ≤ 4 * |a| * |b| := by
  set u : ℝ := a + b; set v : ℝ := a - b
  have hcu : 0 < Real.cosh u := Real.cosh_pos u
  have hcv : 0 < Real.cosh v := Real.cosh_pos v
  have hsum_t : (Real.tanh u + Real.tanh v) * (Real.cosh u * Real.cosh v) = Real.sinh (2 * a) := by
    rw [show 2 * a = u + v by dsimp [u, v]; ring, Real.sinh_add,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]; field_simp [hcu.ne', hcv.ne']
  have hsub_t : (Real.tanh u - Real.tanh v) * (Real.cosh u * Real.cosh v) = Real.sinh (2 * b) := by
    rw [show 2 * b = u - v by dsimp [u, v]; ring, Real.sinh_sub,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]; field_simp [hcu.ne', hcv.ne']
  have hdiff_id : ((1 - Real.tanh u ^ 2) - (1 - Real.tanh v ^ 2)) * (Real.cosh u * Real.cosh v) ^ 2 =
      -(Real.sinh (2 * a) * Real.sinh (2 * b)) := by
    calc ((1 - Real.tanh u ^ 2) - (1 - Real.tanh v ^ 2)) * (Real.cosh u * Real.cosh v) ^ 2
        = -(((Real.tanh u + Real.tanh v) * (Real.cosh u * Real.cosh v)) *
            ((Real.tanh u - Real.tanh v) * (Real.cosh u * Real.cosh v))) := by ring
      _ = -(Real.sinh (2 * a) * Real.sinh (2 * b)) := by rw [hsum_t, hsub_t]
  have hcosh_amgm : Real.cosh (2 * a) * Real.cosh (2 * b) ≤ (Real.cosh u * Real.cosh v) ^ 2 := by
    have hprod_sq : 4 * (Real.cosh u * Real.cosh v) ^ 2 = (Real.cosh (2 * a) + Real.cosh (2 * b)) ^ 2 := by
      have hprod : 2 * (Real.cosh u * Real.cosh v) = Real.cosh (2 * a) + Real.cosh (2 * b) := by
        rw [show 2 * a = u + v by dsimp [u, v]; ring, show 2 * b = u - v by dsimp [u, v]; ring,
          Real.cosh_add u v, Real.cosh_sub u v]; ring
      calc 4 * (Real.cosh u * Real.cosh v) ^ 2 = (2 * (Real.cosh u * Real.cosh v)) ^ 2 := by ring
        _ = (Real.cosh (2 * a) + Real.cosh (2 * b)) ^ 2 := by rw [hprod]
    linarith [hprod_sq, sq_nonneg (Real.cosh (2 * a) - Real.cosh (2 * b))]
  have hden_pos : 0 < (Real.cosh u * Real.cosh v) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hden_pos
  rw [← abs_of_pos hden_pos, ← abs_mul, hdiff_id, abs_neg, abs_mul, abs_of_pos hden_pos]
  calc |Real.sinh (2 * a)| * |Real.sinh (2 * b)|
      ≤ (|2 * a| * Real.cosh (2 * a)) * (|2 * b| * Real.cosh (2 * b)) :=
        mul_le_mul (abs_sinh_le_abs_mul_cosh _) (abs_sinh_le_abs_mul_cosh _)
          (abs_nonneg _) (by positivity)
    _ = (4 * |a| * |b|) * (Real.cosh (2 * a) * Real.cosh (2 * b)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    _ ≤ (4 * |a| * |b|) * (Real.cosh u * Real.cosh v) ^ 2 :=
        mul_le_mul_of_nonneg_left hcosh_amgm (by positivity)

/-- Lemma 1.5 (`0-P10` centered even 2-jet origin bound without MVT):
`|(tanh(a + b) + tanh(a - b)) / 2 - tanh a| ≤ |tanh a| * b²`. -/
theorem tanh_two_jet_origin_le (a b : ℝ) :
    |(Real.tanh (a + b) + Real.tanh (a - b)) / 2 - Real.tanh a| ≤ |Real.tanh a| * b ^ 2 :=
  (Paper.AntiLazy.UniversalTwoJetSecant.abs_evenTwoJet_tanh_le a b).trans
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_tanh_le_abs b)) (abs_nonneg _))

private lemma symSecant_sub_avgDeriv_tanh_le_two_sq (a b : ℝ) :
    |tanhSecant (a - b) (a + b) -
        ((1 - Real.tanh (a + b) ^ 2) + (1 - Real.tanh (a - b) ^ 2)) / 2| ≤ 2 * b ^ 2 := by
  set ta : ℝ := Real.tanh a; set tb : ℝ := Real.tanh b
  have hta : ta ^ 2 < 1 := tanh_sq_lt_one a; have htb : tb ^ 2 < 1 := tanh_sq_lt_one b
  have h1 : 0 < 1 + ta * tb := by nlinarith [sq_nonneg (ta + tb)]
  have h2 : 0 < 1 - ta * tb := by nlinarith [sq_nonneg (ta - tb)]
  have hden : 0 < 1 - ta ^ 2 * tb ^ 2 := by nlinarith
  have hsec_id : tanhSecant (a - b) (a + b) =
      ((1 - ta ^ 2) / (1 - ta ^ 2 * tb ^ 2)) * tanhSecant 0 b := by
    by_cases hb0 : b = 0
    · subst hb0; have htb0 : tb = 0 := by simp [tb]
      simp [tanhSecant, ta, htb0]
    · have hne : a - b ≠ a + b := fun h => hb0 (by linarith)
      simp only [tanhSecant, hne, Ne.symm hb0, ↓reduceIte, Real.tanh_zero, sub_zero,
        tanh_add_eq, tanh_sub_eq]
      change ((ta + tb) / (1 + ta * tb) - (ta - tb) / (1 - ta * tb)) / ((a + b) - (a - b)) =
        (1 - ta ^ 2) / (1 - ta ^ 2 * tb ^ 2) * (tb / b)
      rw [show (a + b) - (a - b) = 2 * b by ring]
      field_simp [h1.ne', h2.ne', hden.ne', hb0]; ring
  have havg_id : ((1 - Real.tanh (a + b) ^ 2) + (1 - Real.tanh (a - b) ^ 2)) / 2 =
      ((1 - ta ^ 2) / (1 - ta ^ 2 * tb ^ 2)) *
        ((1 - tb ^ 2) * (1 + ta ^ 2 * tb ^ 2) / (1 - ta ^ 2 * tb ^ 2)) := by
    rw [tanh_add_eq, tanh_sub_eq]
    change ((1 - ((ta + tb) / (1 + ta * tb)) ^ 2) + (1 - ((ta - tb) / (1 - ta * tb)) ^ 2)) / 2 = _
    field_simp [h1.ne', h2.ne', hden.ne']; ring
  have hsb_lo : 1 - tb ^ 2 ≤ tanhSecant 0 b := by
    have hsech := (tanhSecant_ge_sech_sq (abs_nonneg b) (by rw [abs_zero]; exact abs_nonneg b) (le_refl |b|)).1
    have hcb : Real.cosh (|b|) = Real.cosh b := by
      rcases le_or_gt 0 b with hb | hb <;> [rw [abs_of_nonneg hb]; rw [abs_of_neg hb, Real.cosh_neg]]
    rwa [hcb, sech_sq_eq_one_sub_tanh_sq] at hsech
  have hsb_hi : tanhSecant 0 b ≤ 1 := tanhSecant_le_one 0 b
  set c : ℝ := (1 - ta ^ 2) / (1 - ta ^ 2 * tb ^ 2)
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hden.le
  have hc1 : c ≤ 1 := (div_le_one hden).mpr (by nlinarith [sq_nonneg ta, sq_nonneg tb])
  set r : ℝ := (1 - tb ^ 2) * (2 * ta ^ 2 * tb ^ 2) / (1 - ta ^ 2 * tb ^ 2)
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) (by positivity)) hden.le
  have hr1 : r ≤ 2 * tb ^ 2 := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (1 - ta ^ 2), sq_nonneg tb, sq_nonneg ta])
  rw [show tanhSecant (a - b) (a + b) - ((1 - Real.tanh (a + b) ^ 2) + (1 - Real.tanh (a - b) ^ 2)) / 2 =
    c * ((tanhSecant 0 b - (1 - tb ^ 2)) - r) by rw [hsec_id, havg_id]; dsimp [c, r]; field_simp [hden.ne']; ring,
    abs_mul, abs_of_nonneg hc0]
  have hinner : |(tanhSecant 0 b - (1 - tb ^ 2)) - r| ≤ 2 * tb ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [sq_le_sq.mpr (abs_tanh_le_abs b), abs_nonneg ((tanhSecant 0 b - (1 - tb ^ 2)) - r)]

/-- Global unit cap on `.tanh` sibling secant minus average derivative (zero `Z_max` bound, `0-P10`). -/
theorem symSecant_sub_avgDeriv_tanh_abs_le_one (a b : ℝ) :
    |tanhSecant (a - b) (a + b) - ((1 - Real.tanh (a + b) ^ 2) + (1 - Real.tanh (a - b) ^ 2)) / 2| ≤ 1 := by
  have hs0 := tanhSecant_pos (a - b) (a + b); have hs1 := tanhSecant_le_one (a - b) (a + b)
  have hd1 := tanh_sq_lt_one (a + b); have hd2 := tanh_sq_lt_one (a - b)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Real.tanh (a + b)), sq_nonneg (Real.tanh (a - b))],
    by nlinarith [sq_nonneg (Real.tanh (a + b)), sq_nonneg (Real.tanh (a - b))]⟩

private lemma tanhSecant_telescope_avg (u v : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let x : ℕ → ℝ := fun i => u + ((i : ℝ) / (N : ℝ)) * (v - u)
    tanhSecant u v = (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, tanhSecant (x i) (x (i + 1)) := by
  intro x
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases huv : u = v
  · subst huv
    rw [show (∑ i ∈ Finset.range N, tanhSecant (x i) (x (i + 1))) = (N : ℝ) * tanhSecant u u by
      simp [x, Finset.sum_const, nsmul_eq_mul]]; field_simp [hNpos.ne']
  · have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hstep : ∀ i : ℕ, x (i + 1) - x i = (v - u) / (N : ℝ) := fun i => by
      dsimp [x]; push_cast; field_simp [hNpos.ne']; ring
    have hterm : ∀ i : ℕ, tanhSecant (x i) (x (i + 1)) =
        ((N : ℝ) / (v - u)) * (Real.tanh (x (i + 1)) - Real.tanh (x i)) := fun i => by
      have hne : x i ≠ x (i + 1) := fun h =>
        div_ne_zero hvu hNpos.ne' (by have := hstep i; rw [← h, sub_self] at this; exact this.symm)
      simp only [tanhSecant, hne, ↓reduceIte, hstep i]; field_simp [hvu, hNpos.ne']
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_range_sub (fun i => Real.tanh (x i)) N]
    rw [show x 0 = u by simp [x], show x N = v by dsimp [x]; rw [div_self hNpos.ne']; ring]
    simp only [tanhSecant, huv, ↓reduceIte]; field_simp [hvu, hNpos.ne']

private lemma abs_convex_le_max {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t) * x + t * y| ≤ max |x| |y| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
  linarith [mul_le_mul_of_nonneg_left (le_max_left |x| |y|) (sub_nonneg.mpr ht1),
    mul_le_mul_of_nonneg_left (le_max_right |x| |y|) ht0]

/-- Zero-`cosh(2Z)`, zero-FTC-2 sibling step-secant asymmetry bound (`BUG-V1-A3-1` `N`-step
telescoping + `tanh_sq_sym_diff_le`): `|(S̄₁ - S̄₂)/2| ≤ min (1/2) (2 max |a| |a'| max |b| |b'|)`. -/
theorem tanhSecant_sibling_diff_le (a b a' b' : ℝ) :
    |(tanhSecant (a + b) (a' + b') - tanhSecant (a - b) (a' - b')) / 2| ≤
      min (1 / 2) (2 * max |a| |a'| * max |b| |b'|) := by
  refine le_min ?_ ?_
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
      (abs_le.mpr ⟨by linarith [tanhSecant_pos (a + b) (a' + b'), tanhSecant_le_one (a - b) (a' - b')],
        by linarith [tanhSecant_le_one (a + b) (a' + b'), tanhSecant_pos (a - b) (a' - b')]⟩)
  · set u1 : ℝ := a + b; set v1 : ℝ := a' + b'; set u2 : ℝ := a - b; set v2 : ℝ := a' - b'
    set A : ℝ := max |a| |a'|; set B : ℝ := max |b| |b'|
    set C : ℝ := ((v1 - u1) ^ 2 + (v2 - u2) ^ 2) / 4
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hforN : ∀ N : ℕ, 1 ≤ N →
        |(tanhSecant u1 v1 - tanhSecant u2 v2) / 2| ≤ 2 * A * B + C / (N : ℝ) := fun N hN => by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      let x1 : ℕ → ℝ := fun i => u1 + ((i : ℝ) / (N : ℝ)) * (v1 - u1)
      let x2 : ℕ → ℝ := fun i => u2 + ((i : ℝ) / (N : ℝ)) * (v2 - u2)
      have hderiv : ∀ k : ℕ, k ≤ N →
          |(1 - Real.tanh (x1 k) ^ 2) - (1 - Real.tanh (x2 k) ^ 2)| ≤ 4 * A * B := fun k hk => by
        let t := (k : ℝ) / (N : ℝ)
        have ht1 : t ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
        have hA := abs_convex_le_max (x := a) (y := a') (show 0 ≤ t by positivity) ht1
        have hB := abs_convex_le_max (x := b) (y := b') (show 0 ≤ t by positivity) ht1
        rw [show x1 k = ((1 - t) * a + t * a') + ((1 - t) * b + t * b') by dsimp [x1, t, u1, v1]; ring,
          show x2 k = ((1 - t) * a + t * a') - ((1 - t) * b + t * b') by dsimp [x2, t, u2, v2]; ring]
        have hAB := mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg a).trans (le_max_left _ _))
        linarith [tanh_sq_sym_diff_le ((1 - t) * a + t * a') ((1 - t) * b + t * b')]
      have hseg_err : ∀ (u v : ℝ) (i : ℕ),
          let xi := u + ((i : ℝ) / (N : ℝ)) * (v - u)
          let xi1 := u + (((i + 1 : ℕ) : ℝ) / (N : ℝ)) * (v - u)
          |tanhSecant xi xi1 - ((1 - Real.tanh xi1 ^ 2) + (1 - Real.tanh xi ^ 2)) / 2| ≤
            2 * ((v - u) / (2 * (N : ℝ))) ^ 2 := fun u v i => by
        dsimp only
        let m := (u + ((i : ℝ) / (N : ℝ)) * (v - u) + (u + (((i + 1 : ℕ) : ℝ) / (N : ℝ)) * (v - u))) / 2
        let h := (v - u) / (2 * (N : ℝ))
        rw [show u + ((i : ℝ) / (N : ℝ)) * (v - u) = m - h by
            dsimp [m, h]; push_cast; field_simp [hNpos.ne']; ring,
          show u + (((i + 1 : ℕ) : ℝ) / (N : ℝ)) * (v - u) = m + h by
            dsimp [m, h]; push_cast; field_simp [hNpos.ne']; ring]
        exact symSecant_sub_avgDeriv_tanh_le_two_sq m h
      have hseg : ∀ i ∈ Finset.range N,
          |(tanhSecant (x1 i) (x1 (i + 1)) - tanhSecant (x2 i) (x2 (i + 1))) / 2| ≤
            2 * A * B + C / (N : ℝ) ^ 2 := fun i hi => by
        have hiN : i < N := Finset.mem_range.mp hi
        let d1 := ((1 - Real.tanh (x1 (i + 1)) ^ 2) + (1 - Real.tanh (x1 i) ^ 2)) / 2
        let d2 := ((1 - Real.tanh (x2 (i + 1)) ^ 2) + (1 - Real.tanh (x2 i) ^ 2)) / 2
        have herr1 : |tanhSecant (x1 i) (x1 (i + 1)) - d1| ≤ 2 * ((v1 - u1) / (2 * (N : ℝ))) ^ 2 :=
          hseg_err u1 v1 i
        have herr2 : |tanhSecant (x2 i) (x2 (i + 1)) - d2| ≤ 2 * ((v2 - u2) / (2 * (N : ℝ))) ^ 2 :=
          hseg_err u2 v2 i
        have hd_mid : |(d1 - d2) / 2| ≤ 2 * A * B := by
          rw [show (d1 - d2) / 2 = (((1 - Real.tanh (x1 (i + 1)) ^ 2) - (1 - Real.tanh (x2 (i + 1)) ^ 2)) +
              ((1 - Real.tanh (x1 i) ^ 2) - (1 - Real.tanh (x2 i) ^ 2))) / 4 by dsimp [d1, d2]; ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hderiv i hiN.le, hderiv (i + 1) hiN,
            abs_add_le ((1 - Real.tanh (x1 (i + 1)) ^ 2) - (1 - Real.tanh (x2 (i + 1)) ^ 2))
              ((1 - Real.tanh (x1 i) ^ 2) - (1 - Real.tanh (x2 i) ^ 2))]
        have hC_eq : ((v1 - u1) / (2 * (N : ℝ))) ^ 2 + ((v2 - u2) / (2 * (N : ℝ))) ^ 2 =
            C / (N : ℝ) ^ 2 := by dsimp [C]; field_simp [hNpos.ne']; ring
        have h1' : |(tanhSecant (x1 i) (x1 (i + 1)) - d1) / 2| ≤ ((v1 - u1) / (2 * (N : ℝ))) ^ 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have h2' : |(tanhSecant (x2 i) (x2 (i + 1)) - d2) / 2| ≤ ((v2 - u2) / (2 * (N : ℝ))) ^ 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        rw [show (tanhSecant (x1 i) (x1 (i + 1)) - tanhSecant (x2 i) (x2 (i + 1))) / 2 =
            (d1 - d2) / 2 + (tanhSecant (x1 i) (x1 (i + 1)) - d1) / 2 -
              (tanhSecant (x2 i) (x2 (i + 1)) - d2) / 2 by ring]
        linarith [abs_sub ((d1 - d2) / 2 + (tanhSecant (x1 i) (x1 (i + 1)) - d1) / 2)
          ((tanhSecant (x2 i) (x2 (i + 1)) - d2) / 2),
          abs_add_le ((d1 - d2) / 2) ((tanhSecant (x1 i) (x1 (i + 1)) - d1) / 2)]
      rw [tanhSecant_telescope_avg u1 v1 hN, tanhSecant_telescope_avg u2 v2 hN,
        show ((1 / (N : ℝ)) * ∑ i ∈ Finset.range N, tanhSecant (x1 i) (x1 (i + 1)) -
            (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, tanhSecant (x2 i) (x2 (i + 1))) / 2 =
          (1 / (N : ℝ)) * ∑ i ∈ Finset.range N,
            (tanhSecant (x1 i) (x1 (i + 1)) - tanhSecant (x2 i) (x2 (i + 1))) / 2 by
          rw [← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div],
        abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
      calc (1 / (N : ℝ)) *
            |∑ i ∈ Finset.range N, (tanhSecant (x1 i) (x1 (i + 1)) - tanhSecant (x2 i) (x2 (i + 1))) / 2|
          ≤ (1 / (N : ℝ)) * ∑ _i ∈ Finset.range N, (2 * A * B + C / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hseg))
              (by positivity)
        _ = 2 * A * B + C / (N : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hNpos.ne']
        _ ≤ 2 * A * B + C / (N : ℝ) := by
            linarith [div_le_div_of_nonneg_left hC_nn hNpos (show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith [hN1])]
    by_contra! hlt
    set ε : ℝ := |(tanhSecant u1 v1 - tanhSecant u2 v2) / 2| - 2 * A * B
    have hε : 0 < ε := sub_pos.mpr hlt
    let N : ℕ := Nat.ceil (C / ε) + 1
    have hN_gt : C / ε < (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil (C / ε)]
    have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    have hdiv : C / (N : ℝ) < ε :=
      (div_lt_iff₀ hNpos).mpr (((div_lt_iff₀ hε).mp hN_gt).trans_eq (mul_comm _ _))
    linarith [hforN N (Nat.succ_le_succ (Nat.zero_le _))]

/-! ## Section 4 — Zero-`ℓ_∞` Pure-`L⁴` Euler Defect & Two-Step Bulk–Outlier Secant Leak -/

private lemma sum_sq_mul_sq_le_pow4 {m : ℕ} (s : Finset (Fin m)) (u v : Fin m → ℝ) :
    (∑ j ∈ s, u j ^ 2 * v j ^ 2) ^ 2 ≤ (∑ j ∈ s, u j ^ 4) * (∑ j ∈ s, v j ^ 4) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => u j ^ 2) (fun j => v j ^ 2)
  have h1 : (∑ j ∈ s, (u j ^ 2) ^ 2) = ∑ j ∈ s, u j ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ j ∈ s, (v j ^ 2) ^ 2) = ∑ j ∈ s, v j ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
  rwa [h1, h2] at h

/-- Zero-`ℓ_∞` global `L⁴` Euler defect bound (`(∑ |q_j| |z_j|³)⁴ ≤ (∑ q_j⁴) (∑ z_j⁴)³`, `0-P10`). -/
theorem l4_euler_defect_bound {m : ℕ} (q z : Fin m → ℝ) :
    (∑ j : Fin m, |q j| * |z j| ^ 3) ^ 4 ≤
      (∑ j : Fin m, q j ^ 4) * (∑ j : Fin m, z j ^ 4) ^ 3 := by
  have hcs1 : (∑ j : Fin m, |q j| * |z j| ^ 3) ^ 2 ≤
      (∑ j : Fin m, q j ^ 2 * z j ^ 2) * (∑ j : Fin m, z j ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j => |q j| * |z j|) (fun j => z j ^ 2)
    have hL : (∑ j : Fin m, (|q j| * |z j|) * z j ^ 2) = ∑ j : Fin m, |q j| * |z j| ^ 3 :=
      Finset.sum_congr rfl fun j _ => by rw [← sq_abs (z j)]; ring
    have hR1 : (∑ j : Fin m, (|q j| * |z j|) ^ 2) = ∑ j : Fin m, q j ^ 2 * z j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, sq_abs, sq_abs]
    have hR2 : (∑ j : Fin m, (z j ^ 2) ^ 2) = ∑ j : Fin m, z j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rwa [hL, hR1, hR2] at h
  have hcs2 := sum_sq_mul_sq_le_pow4 Finset.univ q z
  calc (∑ j : Fin m, |q j| * |z j| ^ 3) ^ 4
      ≤ ((∑ j : Fin m, q j ^ 2 * z j ^ 2) * (∑ j : Fin m, z j ^ 4)) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∑ j : Fin m, q j ^ 2 * z j ^ 2) ^ 2 * (∑ j : Fin m, z j ^ 4) ^ 2 := by ring
    _ ≤ ((∑ j : Fin m, q j ^ 4) * (∑ j : Fin m, z j ^ 4)) * (∑ j : Fin m, z j ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _)
    _ = (∑ j : Fin m, q j ^ 4) * (∑ j : Fin m, z j ^ 4) ^ 3 := by ring

/-- Zero-`ℓ_∞`, zero-`cosh(2Z)` two-step bulk-plus-outlier (`U₂ = Ut ∩ Ut1`, `BUG-V1-A3-3`) `L⁴`
secant-leak bound (`Theorem A3(3b)` + `BUG-V1-A3-1`), plus `0 < (Ut ∩ Ut1).card`-guarded IPR form. -/
theorem bulk_outlier_l4_secant_leak_bound {m : ℕ} (Ut Ut1 : Finset (Fin m))
    (zPlus_t zF_t zPlus_t1 zF_t1 dzC : Fin m → ℝ) {Z0 : ℝ}
    (hUt : ∀ j ∈ Ut, |zPlus_t j| ≤ Z0) (hUt1 : ∀ j ∈ Ut1, |zPlus_t1 j| ≤ Z0) :
    let U2 : Finset (Fin m) := Ut ∩ Ut1
    let zF_bar : Fin m → ℝ := fun j => max |zF_t j| |zF_t1 j|
    let dSF : Fin m → ℝ := fun j =>
      (tanhSecant (zPlus_t j + zF_t j / Real.sqrt 2) (zPlus_t1 j + zF_t1 j / Real.sqrt 2) -
        tanhSecant (zPlus_t j - zF_t j / Real.sqrt 2) (zPlus_t1 j - zF_t1 j / Real.sqrt 2)) / 2
    (∑ j : Fin m, (dSF j * dzC j) ^ 2 ≤
      2 * Z0 ^ 2 * Real.sqrt ((∑ j ∈ U2, zF_bar j ^ 4) * (∑ j ∈ U2, dzC j ^ 4)) +
        (1 / 4 : ℝ) * ∑ j ∈ Finset.univ \ U2, dzC j ^ 2) ∧
    (∀ {K4_F K4_C : ℝ}, 0 < U2.card → 0 ≤ K4_F → 0 ≤ K4_C →
      ∑ j ∈ U2, zF_bar j ^ 4 ≤ (K4_F / (U2.card : ℝ)) * (∑ j ∈ U2, zF_bar j ^ 2) ^ 2 →
      ∑ j ∈ U2, dzC j ^ 4 ≤ (K4_C / (U2.card : ℝ)) * (∑ j ∈ U2, dzC j ^ 2) ^ 2 →
      ∑ j : Fin m, (dSF j * dzC j) ^ 2 ≤
        2 * Z0 ^ 2 * (Real.sqrt (K4_F * K4_C) / (U2.card : ℝ)) *
          (∑ j ∈ U2, zF_bar j ^ 2) * (∑ j ∈ U2, dzC j ^ 2) +
          (1 / 4 : ℝ) * ∑ j ∈ Finset.univ \ U2, dzC j ^ 2) := by
  intro U2 zF_bar dSF
  have hsplit : ∑ j : Fin m, (dSF j * dzC j) ^ 2 =
      (∑ j ∈ U2, (dSF j * dzC j) ^ 2) + ∑ j ∈ Finset.univ \ U2, (dSF j * dzC j) ^ 2 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ U2)]
  have hbulk_pt : ∀ j ∈ U2, (dSF j * dzC j) ^ 2 ≤ 2 * Z0 ^ 2 * (zF_bar j ^ 2 * dzC j ^ 2) := fun j hj => by
    obtain ⟨hjt, hjt1⟩ := Finset.mem_inter.mp hj
    have hmaxA : max |zPlus_t j| |zPlus_t1 j| ≤ Z0 := max_le (hUt j hjt) (hUt1 j hjt1)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmaxB : max |zF_t j / Real.sqrt 2| |zF_t1 j / Real.sqrt 2| = zF_bar j / Real.sqrt 2 := by
      simp only [abs_div, abs_of_pos hs2, zF_bar]
      rcases le_total |zF_t j| |zF_t1 j| with h | h <;>
        [rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hs2.le)];
         rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hs2.le)]]
    have hd_le : |dSF j| ≤ Real.sqrt 2 * Z0 * zF_bar j := by
      have h1 := (tanhSecant_sibling_diff_le (zPlus_t j) (zF_t j / Real.sqrt 2)
        (zPlus_t1 j) (zF_t1 j / Real.sqrt 2)).trans (min_le_right _ _)
      rw [hmaxB] at h1
      refine (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmaxA (by norm_num))
        (div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) hs2.le))).trans_eq ?_
      field_simp [hs2.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hsq : dSF j ^ 2 ≤ 2 * Z0 ^ 2 * zF_bar j ^ 2 := by
      rw [← sq_abs (dSF j)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hd_le 2).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)])
    nlinarith [sq_nonneg (dzC j), show (dSF j * dzC j) ^ 2 = dSF j ^ 2 * dzC j ^ 2 by ring]
  have hout_pt : ∀ j ∈ Finset.univ \ U2, (dSF j * dzC j) ^ 2 ≤ (1 / 4 : ℝ) * dzC j ^ 2 := fun j _ => by
    have hd_half : |dSF j| ≤ 1 / 2 := (tanhSecant_sibling_diff_le (zPlus_t j)
      (zF_t j / Real.sqrt 2) (zPlus_t1 j) (zF_t1 j / Real.sqrt 2)).trans (min_le_left _ _)
    have hsq : dSF j ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs (dSF j)]; exact pow_le_pow_left₀ (abs_nonneg _) hd_half 2
    nlinarith [sq_nonneg (dzC j), show (dSF j * dzC j) ^ 2 = dSF j ^ 2 * dzC j ^ 2 by ring]
  have hclause1 : ∑ j : Fin m, (dSF j * dzC j) ^ 2 ≤
      2 * Z0 ^ 2 * Real.sqrt ((∑ j ∈ U2, zF_bar j ^ 4) * (∑ j ∈ U2, dzC j ^ 4)) +
        (1 / 4 : ℝ) * ∑ j ∈ Finset.univ \ U2, dzC j ^ 2 := by
    rw [hsplit]
    refine add_le_add ((Finset.sum_le_sum hbulk_pt).trans ?_)
      (by simpa [← Finset.mul_sum] using Finset.sum_le_sum hout_pt)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (sum_sq_mul_sq_le_pow4 U2 zF_bar dzC)) (by positivity)
  refine ⟨hclause1, fun {K4_F K4_C} hU2 hKF hKC hiprF hiprC => hclause1.trans ?_⟩
  have hU2_pos : (0 : ℝ) < (U2.card : ℝ) := Nat.cast_pos.mpr hU2
  set SF : ℝ := ∑ j ∈ U2, zF_bar j ^ 2; set SC : ℝ := ∑ j ∈ U2, dzC j ^ 2
  have hSF_nn : 0 ≤ SF := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSC_nn : 0 ≤ SC := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hprod4 : (∑ j ∈ U2, zF_bar j ^ 4) * (∑ j ∈ U2, dzC j ^ 4) ≤
      (K4_F * K4_C) * (SF * SC / (U2.card : ℝ)) ^ 2 :=
    (mul_le_mul hiprF hiprC (Finset.sum_nonneg fun j _ => by positivity) (by positivity)).trans_eq (by ring)
  have hsqrt_le : Real.sqrt ((∑ j ∈ U2, zF_bar j ^ 4) * (∑ j ∈ U2, dzC j ^ 4)) ≤
      (Real.sqrt (K4_F * K4_C) / (U2.card : ℝ)) * SF * SC :=
    (Real.sqrt_le_sqrt hprod4).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg hKF hKC), Real.sqrt_sq (by positivity)]; ring)
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * Z0 ^ 2)]

end
end
end Paper.DeepClosure
