module
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Paper.AntiLazy.TanhNonlinearityFloor
public import Paper.AntiLazy.TanhTwoJetOriginBonus
public import Paper.DeepClosure.BulkTwoJetSecant

/-! # Paper.DeepClosure.HyperbolicBregmanRidge — `0-P10` Hyperbolic Bregman, Ridge & Prop P4 -/
namespace Paper.DeepClosure
open scoped BigOperators
open Paper.AntiLazy.TanhNonlinearityFloor (hasSum_cosh)
open Paper.AntiLazy.TanhTwoJetOriginBonus (one_le_phi_and_phi_le_cosh)
@[expose] public section
noncomputable section
set_option autoImplicit false

private lemma ridge_master_bound {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (d v : Fin m_out → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, A i j * (∑ k, A k j * v k) + lam * v i = (∑ j, A i j * h j) + d i) :
    ∑ i, ((∑ j, A i j * h j) + d i) * v i ≤ (∑ j, h j ^ 2) + (2 * (∑ i, d i * v i) - lam * (∑ i, v i ^ 2)) := by
  let u : Fin m_in → ℝ := fun j => ∑ k, A k j * v k
  have htr : ∀ w : Fin m_in → ℝ, ∑ i, (∑ j, A i j * w j) * v i = ∑ j, w j * u j := fun w => by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by dsimp [u]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum : ∑ i, (∑ j, A i j * u j + lam * v i) * v i = ∑ i, (∑ j, A i j * h j + d i) * v i := by
    dsimp [u]; simp_rw [hv]
  have hrhs : ∑ i, (∑ j, A i j * h j + d i) * v i = (∑ j, h j * u j) + ∑ i, d i * v i := by
    simp_rw [add_mul, Finset.sum_add_distrib, htr h]
  have hu2 : ∑ i, (∑ j, A i j * u j) * v i = ∑ j, u j ^ 2 := by
    rw [htr u]; exact Finset.sum_congr rfl fun j _ => (sq (u j)).symm
  have hlv : ∑ i, lam * v i * v i = lam * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [add_mul, Finset.sum_add_distrib, hu2, hlv, htr h] at hsum
  have hsq : 2 * (∑ j, h j * u j) - (∑ j, u j ^ 2) ≤ ∑ j, h j ^ 2 := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      (by nlinarith [sq_nonneg (h j - u j)] : 2 * (h j * u j) - u j ^ 2 ≤ h j ^ 2)
  linarith

/-- Theorem 4(2a): For `(A Aᵀ + lam • I) v = A h` (`0 ≤ lam`), `⟨A h, v⟩ ≤ ‖h‖₂²`. -/
theorem ridge_mahalanobis_unit_ceiling {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (v : Fin m_out → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hv : ∀ i, ∑ j, A i j * (∑ k, A k j * v k) + lam * v i = ∑ j, A i j * h j) :
    ∑ i, (∑ j, A i j * h j) * v i ≤ ∑ j, h j ^ 2 := by
  have hm := ridge_master_bound A h (fun _ => 0) v lam (fun i => by simp [hv i])
  simp only [add_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub] at hm
  linarith [mul_nonneg hlam (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i))]

/-- Theorem 4(2b) (`BUG-V4-2`, `0 < lam`): split Mahalanobis ceilings `‖h‖₂² + ‖d‖₂² / lam` and `2×`. -/
theorem ridge_mahalanobis_split_ceiling {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (d vz : Fin m_out → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hvz : ∀ i, ∑ j, A i j * (∑ k, A k j * vz k) + lam * vz i = (∑ j, A i j * h j) + d i) :
    (∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2)) ∧
    (∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ 2 * (∑ j, h j ^ 2) + (2 / lam) * (∑ i, d i ^ 2)) := by
  have hm := ridge_master_bound A h d vz lam hvz
  have hsq2 : 2 * (∑ i, d i * vz i) - lam * (∑ i, vz i ^ 2) ≤ (1 / lam) * (∑ i, d i ^ 2) := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => by
      have hid : (1 / lam) * d i ^ 2 - (2 * (d i * vz i) - lam * vz i ^ 2) =
          lam * (vz i - d i / lam) ^ 2 := by field_simp [hlam.ne']; ring
      linarith [mul_nonneg hlam.le (sq_nonneg (vz i - d i / lam))]
  have hsharp : ∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2) := by linarith
  exact ⟨hsharp, by
    rw [show (2 / lam) = 2 * (1 / lam) by ring, mul_assoc]
    linarith [(by positivity : 0 ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2))]⟩

/-- Theorem 3(1): `log(cosh(a + b)) - log(cosh a) = log(cosh b + tanh a sinh b)`. -/
theorem logcosh_increment_eq (a b : ℝ) :
    Real.log (Real.cosh (a + b)) - Real.log (Real.cosh a) = Real.log (Real.cosh b + Real.tanh a * Real.sinh b) := by
  have heq : Real.cosh b + Real.tanh a * Real.sinh b = Real.cosh (a + b) / Real.cosh a := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_add]; field_simp [(Real.cosh_pos a).ne']
  rw [heq, Real.log_div (Real.cosh_pos (a + b)).ne' (Real.cosh_pos a).ne']

/-- Theorem 3(3): Scalar binary-entropy Fenchel–Young identity `log(cosh a) + Φ*(tanh a) = (tanh a) a`. -/
theorem tanh_fenchel_young_eq (a : ℝ) : Real.log (Real.cosh a) + ((1 + Real.tanh a) / 2 *
    Real.log (1 + Real.tanh a) + (1 - Real.tanh a) / 2 * Real.log (1 - Real.tanh a)) = Real.tanh a * a := by
  have hc := Real.cosh_pos a
  have h1p : 1 + Real.tanh a = Real.exp a / Real.cosh a := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]; field_simp [hc.ne']; ring
  have h1m : 1 - Real.tanh a = Real.exp (-a) / Real.cosh a := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq]; field_simp [hc.ne']; ring
  rw [show Real.log (1 + Real.tanh a) = a - Real.log (Real.cosh a) by
        rw [h1p, Real.log_div (Real.exp_pos a).ne' hc.ne', Real.log_exp],
      show Real.log (1 - Real.tanh a) = -a - Real.log (Real.cosh a) by
        rw [h1m, Real.log_div (Real.exp_pos (-a)).ne' hc.ne', Real.log_exp]]; ring
private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : Real.cosh x ≤ Real.cosh y :=
  hasSum_le (fun k => div_le_div_of_nonneg_right
    (by rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr h) k) (by positivity))
    (hasSum_cosh x) (hasSum_cosh y)
private lemma tanh_sq_lt_one_aux (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  linarith [show 0 < 1 - Real.tanh x ^ 2 by simpa [tanhSecant] using tanhSecant_pos x x]
private lemma abs_tanh_sub_le (u v : ℝ) : |Real.tanh u - Real.tanh v| ≤ |u - v| := by
  by_cases h : v = u
  · simp [h]
  · have hsec : (Real.tanh u - Real.tanh v) / (u - v) = tanhSecant v u := by simp [tanhSecant, h]
    rw [← div_le_one (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))), ← abs_div, hsec, abs_of_pos (tanhSecant_pos v u)]
    exact tanhSecant_le_one v u

/-- Scalar `log cosh` Bregman divergence `log cosh(a + b) - log cosh a - (tanh a) b`. -/
def logcoshBregman (a b : ℝ) : ℝ := Real.log (Real.cosh (a + b)) - Real.log (Real.cosh a) - Real.tanh a * b

/-- Theorem 3(2a) (`S3-DC-1`): `0-P10` Weighted AM–GM lower bound `0 ≤ logcoshBregman a b`. -/
theorem logcosh_bregman_nonneg (a b : ℝ) : 0 ≤ logcoshBregman a b := by
  let t := Real.tanh a; let w1 := (1 + t) / 2; let w2 := (1 - t) / 2
  have hw1 : 0 ≤ w1 := by dsimp [w1, t]; nlinarith [tanh_sq_lt_one_aux a]
  have hw2 : 0 ≤ w2 := by dsimp [w2, t]; nlinarith [tanh_sq_lt_one_aux a]
  have hid : w1 * ((b - t * b) + 1) + w2 * ((-b - t * b) + 1) = 1 := by dsimp [w1, w2]; ring
  have hmul := mul_le_mul_of_nonneg_right
    (show 1 ≤ w1 * Real.exp (b - t * b) + w2 * Real.exp (-b - t * b) by
      nlinarith [Real.add_one_le_exp (b - t * b), Real.add_one_le_exp (-b - t * b)])
    (Real.exp_pos (t * b)).le
  have hexp_eq : (w1 * Real.exp (b - t * b) + w2 * Real.exp (-b - t * b)) * Real.exp (t * b) =
      Real.cosh b + t * Real.sinh b := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show b - t * b + t * b = b by ring, show -b - t * b + t * b = -b by ring]
    dsimp [w1, w2]; rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [one_mul, hexp_eq] at hmul
  have hlog := Real.log_le_log (Real.exp_pos (t * b)) hmul
  rw [Real.log_exp, ← logcosh_increment_eq a b] at hlog; unfold logcoshBregman; linarith
private lemma tanh_step_mul_le (u h : ℝ) :
    (Real.tanh (u + h) - Real.tanh u) * h ≤ Real.cosh h * h ^ 2 / (Real.cosh u * Real.cosh (u + h)) := by
  by_cases hh : h = 0
  · simp [hh]
  · have hne : u ≠ u + h := fun heq => hh (by linarith)
    have hsec := Paper.AntiLazy.TanhTwoJetOriginBonus.tanhSecant_eq_phi_div u (u + h)
    simp only [Paper.AntiLazy.TanhTwoJetOriginBonus.tanhSecant, hne, ↓reduceIte, add_sub_cancel_left] at hsec
    have hrew : (Real.tanh (u + h) - Real.tanh u) * h =
        ((Real.tanh (u + h) - Real.tanh u) / h) * h ^ 2 := by field_simp [hh]
    rw [hrew, hsec, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (one_le_phi_and_phi_le_cosh h).2 (sq_nonneg h)) (by positivity)
private lemma cosh_le_one_add_two_sq {h : ℝ} (hh : |h| ≤ 1 / 2) : Real.cosh h ≤ 1 + 2 * h ^ 2 := by
  have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hh]
  refine (hasSum_le (fun k => ?_) (hasSum_cosh h)
    (hasSum_geometric_of_lt_one (sq_nonneg h) (by linarith))).trans ?_
  · rw [pow_mul]; exact div_le_self (pow_nonneg (sq_nonneg h) k) (by exact_mod_cast Nat.factorial_pos (2 * k))
  · rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg h]
private lemma two_mul_sum_one_add_range (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, (1 + (k : ℝ))) = (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Theorem 3(2b) (`S3-DC-1`): `0-P10` `N`-step telescoping bound `logcoshBregman a b ≤ b² / (2 cosh²((R-r)_+))`. -/
theorem logcosh_bregman_upper_local {a b R r : ℝ} (ha : R ≤ |a|) (hb : |b| ≤ r) :
    logcoshBregman a b ≤ (1 / (2 * Real.cosh (max (R - r) 0) ^ 2)) * b ^ 2 := by
  set M := max (R - r) 0; set K := (1 / (2 * Real.cosh M ^ 2)) * b ^ 2
  have hcM : 0 < Real.cosh M := Real.cosh_pos M
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  by_contra hgt; push Not at hgt
  set δ := logcoshBregman a b - K; have hδ : 0 < δ := sub_pos.mpr hgt
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * |b|) (((2 + |b|) * K) / δ))
  set N_nat : ℕ := n + 1; set N : ℝ := (N_nat : ℝ)
  have hN_gt : max (2 * |b|) (((2 + |b|) * K) / δ) < N := hn.trans (by dsimp [N, N_nat]; push_cast; linarith)
  have hN_pos : 0 < N := (by positivity : 0 ≤ 2 * |b|).trans_lt ((le_max_left _ _).trans_lt hN_gt)
  set h : ℝ := b / N
  have hh_abs : |h| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]; linarith [(le_max_left _ _).trans_lt hN_gt]
  let x : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have hM_le : ∀ k ≤ N_nat, Real.cosh M ≤ Real.cosh (x k) := fun k hk => by
    have hθ0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_pos.le
    have hθ1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by dsimp [N]; exact Nat.cast_le.mpr hk)
    have hid_a : x k + -(((k : ℝ) / N) * b) = a := by
      dsimp [x, h]; rw [div_mul_eq_mul_div, mul_div_assoc']; ring
    have htri : |a| ≤ |x k| + ((k : ℝ) / N) * |b| := by
      simpa [abs_neg, abs_mul, abs_of_nonneg hθ0, hid_a] using abs_add_le (x k) (-(((k : ℝ) / N) * b))
    have hθb : ((k : ℝ) / N) * |b| ≤ r := by simpa using mul_le_mul hθ1 hb (abs_nonneg b) zero_le_one
    exact cosh_le_cosh_of_abs_le (by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) (abs_nonneg _))
  have hstep : ∀ j < N_nat, (Real.tanh (x (j + 1)) - Real.tanh (x j)) * h ≤
      Real.cosh h * h ^ 2 / Real.cosh M ^ 2 := fun j hj => by
    have h1 := tanh_step_mul_le (x j) h
    rw [show x j + h = x (j + 1) by dsimp [x]; push_cast; ring] at h1
    refine h1.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hcM) ?_)
    rw [sq]; exact mul_le_mul (hM_le j hj.le) (hM_le (j + 1) hj) hcM.le (Real.cosh_pos _).le
  have htele : logcoshBregman a b = ∑ k ∈ Finset.range N_nat,
      (logcoshBregman (x k) h + (Real.tanh (x k) - Real.tanh a) * h) := by
    have hterm : ∀ k, logcoshBregman (x k) h + (Real.tanh (x k) - Real.tanh a) * h =
        Real.log (Real.cosh (x (k + 1))) - Real.log (Real.cosh (x k)) - Real.tanh a * h := fun k => by
      unfold logcoshBregman; rw [show x (k + 1) = x k + h by dsimp [x]; push_cast; ring]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => Real.log (Real.cosh (x k))) N_nat,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hxN : x N_nat = a + b := by change a + N * (b / N) = a + b; rw [mul_div_cancel₀ _ hN_pos.ne']
    have htb : N * (Real.tanh a * h) = Real.tanh a * b := by
      dsimp [h]; rw [← mul_assoc, mul_comm N, mul_assoc, mul_div_cancel₀ _ hN_pos.ne']
    rw [hxN, htb, show x 0 = a by simp [x]]; rfl
  have hterm_ub : ∀ k ∈ Finset.range N_nat,
      logcoshBregman (x k) h + (Real.tanh (x k) - Real.tanh a) * h ≤
        (1 + (k : ℝ)) * (Real.cosh h * h ^ 2 / Real.cosh M ^ 2) := fun k hk => by
    have hk_lt : k < N_nat := Finset.mem_range.mp hk
    have hsym : logcoshBregman (x k) h + logcoshBregman (x k + h) (-h) =
        (Real.tanh (x k + h) - Real.tanh (x k)) * h := by
      unfold logcoshBregman; rw [add_neg_cancel_right]; ring
    have hb_k : logcoshBregman (x k) h ≤ Real.cosh h * h ^ 2 / Real.cosh M ^ 2 :=
      (show logcoshBregman (x k) h ≤ (Real.tanh (x (k + 1)) - Real.tanh (x k)) * h by
        rw [show x (k + 1) = x k + h by dsimp [x]; push_cast; ring]
        linarith [logcosh_bregman_nonneg (x k + h) (-h)]).trans (hstep k hk_lt)
    have ht_k : (Real.tanh (x k) - Real.tanh a) * h ≤ (k : ℝ) * (Real.cosh h * h ^ 2 / Real.cosh M ^ 2) := by
      rw [show (Real.tanh (x k) - Real.tanh a) * h =
        ∑ j ∈ Finset.range k, (Real.tanh (x (j + 1)) - Real.tanh (x j)) * h by
          rw [← Finset.sum_mul, Finset.sum_range_sub (fun j => Real.tanh (x j)) k]; simp [x]]
      exact (Finset.sum_le_sum fun j hj => hstep j ((Finset.mem_range.mp hj).trans hk_lt)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    linarith
  have hsum_le : logcoshBregman a b ≤ ((1 + 1 / N) * Real.cosh h) * K := by
    rw [htele]; refine (Finset.sum_le_sum hterm_ub).trans_eq ?_
    rw [← Finset.sum_mul, show (∑ k ∈ Finset.range N_nat, (1 + (k : ℝ))) = N * (N + 1) / 2 by
      linarith [two_mul_sum_one_add_range N_nat]]
    have hNh : (N * (N + 1) / 2) * h ^ 2 = (1 + 1 / N) * (b ^ 2 / 2) := by
      dsimp [h]; rw [div_pow, div_mul_div_comm, one_add_div hN_pos.ne', div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]; ring
    calc (N * (N + 1) / 2) * (Real.cosh h * h ^ 2 / Real.cosh M ^ 2)
        = Real.cosh h * ((N * (N + 1) / 2) * h ^ 2) / Real.cosh M ^ 2 := by ring
      _ = ((1 + 1 / N) * Real.cosh h) * K := by rw [hNh]; dsimp [K]; ring
  have h2h2_le : 2 * h ^ 2 ≤ |b| / N := by
    calc 2 * h ^ 2 = (2 * |h|) * |h| := by rw [← sq_abs]; ring
      _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
      _ = |b| / N := by rw [one_mul, abs_div, abs_of_pos hN_pos]
  have h2h2_one : 2 * h ^ 2 ≤ 1 := by nlinarith [sq_abs h, abs_nonneg h, hh_abs]
  have hfac : (1 + 1 / N) * Real.cosh h ≤ 1 + (2 + |b|) / N := by
    calc (1 + 1 / N) * Real.cosh h ≤ (1 + 1 / N) * (1 + 2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left (cosh_le_one_add_two_sq hh_abs) (by positivity)
      _ = 1 + 1 / N + 2 * h ^ 2 + (2 * h ^ 2) * (1 / N) := by ring
      _ ≤ 1 + 1 / N + |b| / N + 1 * (1 / N) := by
          linarith [mul_le_mul_of_nonneg_right h2h2_one (by positivity : 0 ≤ 1 / N)]
      _ = 1 + (2 + |b|) / N := by ring
  have herr_lt : ((2 + |b|) * K) / N < δ := (div_lt_iff₀ hN_pos).mpr
    (((div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN_gt)).trans_eq (mul_comm _ _))
  linarith [mul_le_mul_of_nonneg_right hfac hK_nn, show (1 + (2 + |b|) / N) * K = K + ((2 + |b|) * K) / N by ring]

/-- Global `0-P10` quadratic upper bound `logcoshBregman a b ≤ b² / 2` (`R = 0, r = |b|`). -/
theorem logcosh_bregman_le_half_sq (a b : ℝ) : logcoshBregman a b ≤ b ^ 2 / 2 := by
  have h := logcosh_bregman_upper_local (R := 0) (r := |b|) (abs_nonneg a) le_rfl
  rw [max_eq_right (by linarith [abs_nonneg b] : 0 - |b| ≤ 0), Real.cosh_zero] at h; linarith

/-- Theorem 3(2c): `0 ≤ log(cosh a)` and `|a| - log 2 < log(cosh a) ≤ min(a² / 2, |a|)`. -/
theorem logcosh_global_sandwich (a : ℝ) : 0 ≤ Real.log (Real.cosh a) ∧
    |a| - Real.log 2 < Real.log (Real.cosh a) ∧ Real.log (Real.cosh a) ≤ min (a ^ 2 / 2) |a| := by
  have hc := Real.cosh_pos a
  have hgt : |a| - Real.log 2 < Real.log (Real.cosh a) := by
    have hexp_lt : Real.exp |a| / 2 < Real.cosh a := by
      rw [Real.cosh_eq]; rcases le_or_gt 0 a with ha | ha
      · rw [abs_of_nonneg ha]; linarith [Real.exp_pos (-a)]
      · rw [abs_of_neg ha]; linarith [Real.exp_pos a]
    have hlog := Real.log_lt_log (by positivity : 0 < Real.exp |a| / 2) hexp_lt
    rwa [Real.log_div (Real.exp_pos |a|).ne' (by norm_num), Real.log_exp] at hlog
  have hle_abs : Real.log (Real.cosh a) ≤ |a| := (Real.log_le_log hc (by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (le_abs_self a), Real.exp_le_exp.mpr (neg_le_abs a)])).trans_eq
    (Real.log_exp |a|)
  refine ⟨Real.log_nonneg (by nlinarith [Real.cosh_sq_sub_sinh_sq a, hc, sq_nonneg (Real.sinh a)]),
    hgt, le_min (by simpa [logcoshBregman] using logcosh_bregman_le_half_sq 0 a) hle_abs⟩

/-- Theorem 2 (`BUG-V4-1`): 1-hop self-referential adjoint PSD sandwich `0 ≼ W0 diag(Sbar ⊙ d) W0ᵀ ≼ W0 W0ᵀ`. -/
theorem self_referential_direct_adjoint_psd {m_out m_in : ℕ}
    (W0 : Fin m_out → Fin m_in → ℝ) (Sbar d : Fin m_in → ℝ) (δ : Fin m_out → ℝ)
    (η h_norm_sq h_prev_norm_sq : ℝ) (hS : ∀ i, 0 ≤ Sbar i ∧ Sbar i ≤ 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (hη : 0 ≤ η) (_hh : 0 ≤ h_norm_sq) (hh_prev : 0 ≤ h_prev_norm_sq) :
    let A0 : Fin m_out → Fin m_out → ℝ := fun j k => ∑ i, W0 j i * (Sbar i * d i) * W0 k i
    (∀ j, 0 ≤ A0 j j ∧ A0 j j ≤ ∑ i, W0 j i ^ 2) ∧
    (0 ≤ ∑ j, ∑ k, δ j * A0 j k * δ k ∧ ∑ j, ∑ k, δ j * A0 j k * δ k ≤ ∑ i, (∑ j, W0 j i * δ j) ^ 2) ∧
    η * h_norm_sq * (∑ j, δ j ^ 2) ≤
      η * (h_norm_sq * (∑ j, δ j ^ 2) + h_prev_norm_sq * (∑ j, ∑ k, δ j * A0 j k * δ k)) := by
  dsimp only
  have hSd : ∀ i, 0 ≤ Sbar i * d i ∧ Sbar i * d i ≤ 1 := fun i =>
    ⟨mul_nonneg (hS i).1 (hd i).1, by simpa using mul_le_mul (hS i).2 (hd i).2 (hd i).1 zero_le_one⟩
  have hdiag_id : ∀ j i, W0 j i * (Sbar i * d i) * W0 j i = (Sbar i * d i) * W0 j i ^ 2 := fun _ _ => by ring
  have hdiag : ∀ j, 0 ≤ (∑ i, W0 j i * (Sbar i * d i) * W0 j i) ∧
      (∑ i, W0 j i * (Sbar i * d i) * W0 j i) ≤ ∑ i, W0 j i ^ 2 := fun j =>
    ⟨Finset.sum_nonneg fun i _ => by rw [hdiag_id]; exact mul_nonneg (hSd i).1 (sq_nonneg _),
     Finset.sum_le_sum fun i _ => by rw [hdiag_id]; simpa using mul_le_mul_of_nonneg_right (hSd i).2 (sq_nonneg _)⟩
  have hquad_eq : (∑ j, ∑ k, δ j * (∑ i, W0 j i * (Sbar i * d i) * W0 k i) * δ k) =
      ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 := by
    calc (∑ j, ∑ k, δ j * (∑ i, W0 j i * (Sbar i * d i) * W0 k i) * δ k)
        = ∑ j, ∑ i, (Sbar i * d i) * ((W0 j i * δ j) * ∑ k, W0 k i * δ k) :=
          Finset.sum_congr rfl fun j _ => by
            simp_rw [show ∀ k, δ j * (∑ i, W0 j i * (Sbar i * d i) * W0 k i) * δ k =
              ∑ i, (Sbar i * d i) * ((W0 j i * δ j) * (W0 k i * δ k)) from fun k => by
                rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  have hq_nn : 0 ≤ ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hSd i).1 (sq_nonneg _)
  have hq_ub : ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 ≤ ∑ i, (∑ j, W0 j i * δ j) ^ 2 :=
    Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_right (hSd i).2 (sq_nonneg _)
  rw [hquad_eq]; exact ⟨hdiag, ⟨hq_nn, hq_ub⟩, by linarith [mul_nonneg hη (mul_nonneg hh_prev hq_nn)]⟩

private lemma l2_add_sqrt_le {d : ℕ} (a b : Fin d → ℝ) :
    Real.sqrt (∑ j : Fin d, (a j + b j) ^ 2) ≤ Real.sqrt (∑ j : Fin d, a j ^ 2) + Real.sqrt (∑ j : Fin d, b j ^ 2) := by
  let ea : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm a
  let eb : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm b
  simpa [ea, eb, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using norm_add_le ea eb
private lemma frob_mulVec_le {d_out d_in : ℕ} (M : Fin d_out → Fin d_in → ℝ) (u : Fin d_in → ℝ) :
    Real.sqrt (∑ j : Fin d_out, (∑ i : Fin d_in, M j i * u i) ^ 2) ≤
      Real.sqrt (∑ j : Fin d_out, ∑ i : Fin d_in, M j i ^ 2) * Real.sqrt (∑ i : Fin d_in, u i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M j) u)
private lemma ite_fin_succ_eq {n : ℕ} (f : Fin (n + 1) → ℝ) (r : Fin n) (k : Fin (n + 1)) :
    (if k = r.succ then f k else 0) + (if k ≤ r.castSucc then f k else 0) = if k ≤ r.succ then f k else 0 := by
  split_ifs <;> simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *
  all_goals first | omega | ring
private lemma chain_layer_perturbation {ell : ℕ} (dz dh b M : Fin (ell + 1) → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hdh0 : dh 0 = 0)
    (hdh_succ : ∀ r : Fin ell, dh r.succ ≤ dz r.castSucc) (hdz : ∀ r, dz r ≤ b r + M r * dh r) :
    dz (Fin.last ell) ≤ ∑ k : Fin (ell + 1), (∏ q ∈ Finset.univ.filter (fun q => k < q), M q) * b k := by
  let P : Fin (ell + 1) → ℝ := fun r => ∏ q ∈ Finset.univ.filter (fun q => r < q), M q
  let term : Fin (ell + 1) → ℝ := fun k => P k * b k
  have hP_nn : ∀ r, 0 ≤ P r := fun r => Finset.prod_nonneg fun q _ => hM q
  have hind : ∀ r, P r * dz r ≤ ∑ k, if k ≤ r then term k else 0 := by
    refine Fin.induction ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (hdz 0) (hP_nn 0)).trans_eq ?_
      rw [hdh0, mul_zero, add_zero]; simp [term]
    · intro r ih
      have hP_rec : P r.succ * M r.succ = P r.castSucc := by
        dsimp [P]; rw [mul_comm, ← Finset.prod_insert (show r.succ ∉
          Finset.univ.filter (fun q : Fin (ell + 1) => r.succ < q) by simp)]
        congr 1; ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
      have hstep_r : P r.succ * dz r.succ ≤ term r.succ + P r.castSucc * dz r.castSucc := by
        calc P r.succ * dz r.succ
            ≤ P r.succ * (b r.succ + M r.succ * dz r.castSucc) :=
              mul_le_mul_of_nonneg_left ((hdz r.succ).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdh_succ r) (hM r.succ)))) (hP_nn r.succ)
          _ = term r.succ + P r.castSucc * dz r.castSucc := by dsimp [term]; rw [← hP_rec]; ring
      refine hstep_r.trans ((add_le_add le_rfl ih).trans_eq ?_)
      rw [show term r.succ = ∑ k, if k = r.succ then term k else 0 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => ite_fin_succ_eq term r k
  have hlast := hind (Fin.last ell)
  have hPlast : P (Fin.last ell) = 1 :=
    Finset.prod_eq_one fun q hq => False.elim (not_lt_of_ge (Fin.le_last q) (Finset.mem_filter.mp hq).2)
  rw [hPlast, one_mul] at hlast
  exact hlast.trans_eq (Finset.sum_congr rfl fun k _ => by simp only [Fin.le_last k, ↓reduceIte]; rfl)
private lemma p4_frob_disp_le {d1 d2 : ℕ} (W g : ℕ → Fin d1 → Fin d2 → ℝ)
    {η η_eff E_t : ℝ} (hstep : ∀ s j i, W (s + 1) j i = W s j i - η * g s j i) (t : ℕ)
    (hg : ∑ s ∈ Finset.range t, ∑ j, ∑ i, g s j i ^ 2 ≤ E_t / η_eff) :
    Real.sqrt (∑ j, ∑ i, (W t j i - W 0 j i) ^ 2) ≤ Real.sqrt (η ^ 2 * (t : ℝ) / η_eff * E_t) := by
  have hw : ∀ s j i, W s j i - W 0 j i = -η * ∑ u ∈ Finset.range s, g u j i := fun s j i => by
    induction s with | zero => simp | succ s ih => rw [Finset.sum_range_succ, hstep s j i]; linarith
  refine Real.sqrt_le_sqrt ?_
  have hpt : ∀ j i, (W t j i - W 0 j i) ^ 2 ≤ (η ^ 2 * (t : ℝ)) * ∑ s ∈ Finset.range t, g s j i ^ 2 := fun j i => by
    have hcs : (∑ s ∈ Finset.range t, g s j i) ^ 2 ≤ (t : ℝ) * ∑ s ∈ Finset.range t, g s j i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) (fun _ => (1 : ℝ)) (fun s => g s j i)
    rw [hw t j i, mul_pow, neg_sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg η)
  have hswap : (∑ j, ∑ i, ∑ s ∈ Finset.range t, g s j i ^ 2) = ∑ s ∈ Finset.range t, ∑ j, ∑ i, g s j i ^ 2 :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have h1 : ∑ j, ∑ i, (W t j i - W 0 j i) ^ 2 ≤ (η ^ 2 * (t : ℝ)) * ∑ s ∈ Finset.range t, ∑ j, ∑ i, g s j i ^ 2 :=
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hpt j i).trans_eq
      (by simp only [← Finset.mul_sum]; rw [hswap])
  exact h1.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring))
private lemma p4_layer_op_and_hidden_le {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (W0 Wt : (r : Fin (ell + 1)) → Fin (m r.succ) → Fin (m r.castSucc) → ℝ)
    (ht : (k : Fin (ell + 2)) → Fin (m k) → ℝ) (zt : (r : Fin (ell + 1)) → Fin (m r.succ) → ℝ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) {BW_t : ℝ} (Ht : Fin (ell + 2) → ℝ)
    (hW0_nn : ∀ r, 0 ≤ W0_op r) (hBW_nn : 0 ≤ BW_t)
    (hW0_op : ∀ r (u : Fin (m r.castSucc) → ℝ), ∑ j, (∑ i, W0 r j i * u i) ^ 2 ≤ W0_op r ^ 2 * ∑ i, u i ^ 2)
    (hBW : ∀ r, Real.sqrt (∑ j, ∑ i, (Wt r j i - W0 r j i) ^ 2) ≤ BW_t) (hh0 : ht 0 = x)
    (hz : ∀ r j, zt r j = ∑ i, Wt r j i * ht r.castSucc i) (hh_succ : ∀ r j, ht r.succ j = Real.tanh (zt r j))
    (hH0 : Ht 0 = Real.sqrt (∑ i, x i ^ 2))
    (hHs : ∀ r : Fin (ell + 1), Ht r.succ = min (Real.sqrt (m r.succ)) ((W0_op r + BW_t) * Ht r.castSucc)) :
    (∀ r (u : Fin (m r.castSucc) → ℝ), Real.sqrt (∑ j, (∑ i, Wt r j i * u i) ^ 2) ≤
      (W0_op r + BW_t) * Real.sqrt (∑ i, u i ^ 2)) ∧ (∀ p, Real.sqrt (∑ i, ht p i ^ 2) ≤ Ht p) ∧
    (∀ r, Real.sqrt (∑ j, zt r j ^ 2) ≤ (W0_op r + BW_t) * Ht r.castSucc) := by
  have hW_op : ∀ r (u : Fin (m r.castSucc) → ℝ),
      Real.sqrt (∑ j, (∑ i, Wt r j i * u i) ^ 2) ≤ (W0_op r + BW_t) * Real.sqrt (∑ i, u i ^ 2) := fun r u => by
    rw [show (fun j => ∑ i, Wt r j i * u i) =
      fun j => (∑ i, W0 r j i * u i) + (∑ i, (Wt r j i - W0 r j i) * u i) by
        funext j; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    have h0 : Real.sqrt (∑ j, (∑ i, W0 r j i * u i) ^ 2) ≤ W0_op r * Real.sqrt (∑ i, u i ^ 2) :=
      (Real.sqrt_le_sqrt (hW0_op r u)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hW0_nn r)])
    have hd := (frob_mulVec_le (fun j i => Wt r j i - W0 r j i) u).trans
      (mul_le_mul_of_nonneg_right (hBW r) (Real.sqrt_nonneg _))
    exact (l2_add_sqrt_le _ _).trans ((add_le_add h0 hd).trans_eq (by ring))
  have hH : ∀ p, Real.sqrt (∑ i, ht p i ^ 2) ≤ Ht p := by
    refine Fin.induction (by rw [hH0, hh0]) fun r ih => ?_
    have h1 : Real.sqrt (∑ j, ht r.succ j ^ 2) ≤ Real.sqrt (m r.succ) :=
      Real.sqrt_le_sqrt ((Finset.sum_le_sum fun j _ => by rw [hh_succ]; exact (tanh_sq_lt_one_aux _).le).trans (by simp))
    have htz : Real.sqrt (∑ j, ht r.succ j ^ 2) ≤ Real.sqrt (∑ j, zt r j ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => by
        rw [hh_succ, ← sq_abs, ← sq_abs (zt r j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using abs_tanh_sub_le (zt r j) 0) 2)
    have hzr : Real.sqrt (∑ j, zt r j ^ 2) ≤ (W0_op r + BW_t) * Ht r.castSucc := by
      simp_rw [hz r]; exact (hW_op r (ht r.castSucc)).trans (mul_le_mul_of_nonneg_left ih (add_nonneg (hW0_nn r) hBW_nn))
    rw [hHs r]; exact le_min h1 (htz.trans hzr)
  refine ⟨hW_op, hH, fun r => ?_⟩
  simp_rw [hz r]; exact (hW_op r _).trans (mul_le_mul_of_nonneg_left (hH r.castSucc) (add_nonneg (hW0_nn r) hBW_nn))
private lemma p4_single_step_bregman_le {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (Wt Wt1 gt : (r : Fin (ell + 1)) → Fin (m r.succ) → Fin (m r.castSucc) → ℝ)
    (ht ht1 : (k : Fin (ell + 2)) → Fin (m k) → ℝ) (zt zt1 : (r : Fin (ell + 1)) → Fin (m r.succ) → ℝ)
    (W0_op : Fin (ell + 1) → ℝ) (Ht1 : Fin (ell + 2) → ℝ) {η BW_t C_path : ℝ}
    (hη : 0 ≤ η) (hM_nn : ∀ r, 0 ≤ W0_op r + BW_t)
    (hW_op : ∀ r (u : Fin (m r.castSucc) → ℝ),
      Real.sqrt (∑ j, (∑ i, Wt r j i * u i) ^ 2) ≤ (W0_op r + BW_t) * Real.sqrt (∑ i, u i ^ 2))
    (hH1 : ∀ p, Real.sqrt (∑ i, ht1 p i ^ 2) ≤ Ht1 p) (hh0 : ht 0 = ht1 0)
    (hzt : ∀ r j, zt r j = ∑ i, Wt r j i * ht r.castSucc i) (hzt1 : ∀ r j, zt1 r j = ∑ i, Wt1 r j i * ht1 r.castSucc i)
    (hhs : ∀ r j, ht r.succ j = Real.tanh (zt r j)) (hhs1 : ∀ r j, ht1 r.succ j = Real.tanh (zt1 r j))
    (hstep : ∀ r j i, Wt1 r j i = Wt r j i - η * gt r j i)
    (hC : ∀ k : Fin (ell + 1),
      (∏ r ∈ Finset.univ.filter (fun r => k < r), (W0_op r + BW_t) ^ 2) * Ht1 k.castSucc ^ 2 ≤ C_path) :
    ∑ j : Fin (m (Fin.last ell).succ), logcoshBregman (zt (Fin.last ell) j) (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ≤
      (((ell + 1 : ℕ) : ℝ) / 2 * C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2) := by
  let gNorm : Fin (ell + 1) → ℝ := fun r => Real.sqrt (∑ j, ∑ i, gt r j i ^ 2)
  let dzNorm : Fin (ell + 1) → ℝ := fun r => Real.sqrt (∑ j, (zt1 r j - zt r j) ^ 2)
  let dhNorm : Fin (ell + 1) → ℝ := fun r => Real.sqrt (∑ i, (ht1 r.castSucc i - ht r.castSucc i) ^ 2)
  let bVec : Fin (ell + 1) → ℝ := fun r => Ht1 r.castSucc * (η * gNorm r); let M_op := fun r => W0_op r + BW_t
  let P : Fin (ell + 1) → ℝ := fun r => ∏ q ∈ Finset.univ.filter (fun q => r < q), M_op q
  have hdz_step : ∀ r, dzNorm r ≤ bVec r + M_op r * dhNorm r := fun r => by
    dsimp [dzNorm, bVec, M_op, dhNorm]; rw [show (fun j => zt1 r j - zt r j) = fun j =>
      (∑ i, (-η * gt r j i) * ht1 r.castSucc i) + (∑ i, Wt r j i * (ht1 r.castSucc i - ht r.castSucc i)) by
        funext j; rw [hzt1 r j, hzt r j, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hstep r j i]; ring]
    have hfg : Real.sqrt (∑ j, ∑ i, (-η * gt r j i) ^ 2) = η * gNorm r := by
      rw [show (∑ j, ∑ i, (-η * gt r j i) ^ 2) = η ^ 2 * (∑ j, ∑ i, gt r j i ^ 2) by
        simp_rw [mul_pow, neg_sq, ← Finset.mul_sum], Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
    have h1 : Real.sqrt (∑ j, (∑ i, (-η * gt r j i) * ht1 r.castSucc i) ^ 2) ≤ Ht1 r.castSucc * (η * gNorm r) := by
      refine (frob_mulVec_le (fun j i => -η * gt r j i) (ht1 r.castSucc)).trans ?_
      rw [hfg, mul_comm]; exact mul_le_mul_of_nonneg_right (hH1 r.castSucc) (mul_nonneg hη (Real.sqrt_nonneg _))
    exact (l2_add_sqrt_le _ _).trans (add_le_add h1 (hW_op r _))
  have hlast : dzNorm (Fin.last ell) ≤ ∑ k, P k * bVec k :=
    chain_layer_perturbation dzNorm dhNorm bVec M_op hM_nn (by dsimp [dhNorm]; simp [hh0]) (fun r => by
      dsimp [dhNorm, dzNorm]; rw [Fin.castSucc_succ]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
        rw [hhs1, hhs, ← sq_abs, ← sq_abs (zt1 r.castSucc i - zt r.castSucc i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_sub_le _ _) 2)) hdz_step
  have hcs_last : (∑ k, P k * bVec k) ^ 2 ≤ ((ell + 1 : ℕ) : ℝ) * ∑ k, (P k * bVec k) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun k => P k * bVec k)
  have hsq1 : ∑ j, (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ^ 2 ≤ ((ell + 1 : ℕ) : ℝ) * ∑ k, (P k * bVec k) ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlast 2).trans hcs_last
  have hsum_k : ∑ k, (P k * bVec k) ^ 2 ≤ (C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2) := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
    dsimp [bVec]; rw [show (P k * (Ht1 k.castSucc * (η * gNorm k))) ^ 2 =
      ((P k ^ 2 * Ht1 k.castSucc ^ 2) * η ^ 2) * gNorm k ^ 2 by ring,
      show P k ^ 2 = ∏ q ∈ Finset.univ.filter (fun q => k < q), M_op q ^ 2 by
        dsimp [P]; rw [sq, ← Finset.prod_mul_distrib]; simp_rw [← sq],
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC k) (sq_nonneg η))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ j, logcoshBregman (zt (Fin.last ell) j) (zt1 (Fin.last ell) j - zt (Fin.last ell) j)
      ≤ (∑ j, (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ^ 2) / 2 := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum fun _ _ => logcosh_bregman_le_half_sq _ _
    _ ≤ (((ell + 1 : ℕ) : ℝ) * ((C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2))) / 2 :=
        div_le_div_of_nonneg_right (hsq1.trans (mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg _))) (by norm_num)
    _ = (((ell + 1 : ℕ) : ℝ) / 2 * C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2) := by ring

/-- Theorem 5(2) (`BUG-V4-3`): Prop P4 box-free `ℓ₂` ceilings & cumulative Bregman dissipation bound. -/
theorem prop_P4_bregman_dissipation_ceiling {ell N : ℕ} (m : Fin (ell + 2) → ℕ)
    (W g : (r : Fin (ell + 1)) → ℕ → Fin (m r.succ) → Fin (m r.castSucc) → ℝ)
    (h : (k : Fin (ell + 2)) → ℕ → Fin (m k) → ℝ) (z : (r : Fin (ell + 1)) → ℕ → Fin (m r.succ) → ℝ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) (Lcal err : ℕ → ℝ)
    {η η_eff C_path : ℝ} (hη : 0 ≤ η) (hη_eff : 0 < η_eff) (_hC_path_nn : 0 ≤ C_path) (hW0_nn : ∀ r, 0 ≤ W0_op r)
    (hW0_op : ∀ (r : Fin (ell + 1)) (u : Fin (m r.castSucc) → ℝ),
      ∑ j, (∑ i, W r 0 j i * u i) ^ 2 ≤ W0_op r ^ 2 * ∑ i, u i ^ 2)
    (hh0 : ∀ t, h 0 t = x) (hz : ∀ r t j, z r t j = ∑ i, W r t j i * h r.castSucc t i)
    (hh_succ : ∀ r t j, h r.succ t j = Real.tanh (z r t j))
    (hstep : ∀ r t j i, W r (t + 1) j i = W r t j i - η * g r t j i) (hL_nonneg : ∀ t ≤ N, 0 ≤ Lcal t)
    (hdesc : ∀ t < N, Lcal (t + 1) - Lcal t ≤ -η_eff * (∑ r, ∑ j, ∑ i, g r t j i ^ 2) + err t) :
    let E : ℕ → ℝ := fun t => Lcal 0 + ∑ s ∈ Finset.range t, err s
    let B_W : ℕ → ℝ := fun t => Real.sqrt (η ^ 2 * (t : ℝ) / η_eff * E t)
    let H : (k : Fin (ell + 2)) → ℕ → ℝ :=
      Fin.induction (fun _ => Real.sqrt (∑ i, x i ^ 2))
        (fun r H_prev t => min (Real.sqrt (m r.succ)) ((W0_op r + B_W t) * H_prev t))
    (∀ t < N, ∀ k : Fin (ell + 1),
      (∏ r ∈ Finset.univ.filter (fun r => k < r), (W0_op r + B_W t) ^ 2) * H k.castSucc (t + 1) ^ 2 ≤ C_path) →
    (∀ t ≤ N, ∀ r : Fin (ell + 1),
      Real.sqrt (∑ j, ∑ i, (W r t j i - W r 0 j i) ^ 2) ≤ B_W t ∧
      Real.sqrt (∑ j, z r t j ^ 2) ≤ (W0_op r + B_W t) * H r.castSucc t) ∧
    ∑ t ∈ Finset.range N, ∑ j : Fin (m (Fin.last ell).succ),
        logcoshBregman (z (Fin.last ell) t j) (z (Fin.last ell) (t + 1) j - z (Fin.last ell) t j) ≤
      ((ell + 1 : ℕ) : ℝ) / 2 * C_path * (η ^ 2 / η_eff) * E N := by
  intro E B_W H hC_path
  let G_step : ℕ → ℝ := fun s => ∑ r, ∑ j, ∑ i, g r s j i ^ 2
  have htele : ∀ T ≤ N, ∑ s ∈ Finset.range T, G_step s ≤ E T / η_eff := fun T hT => by
    have hsum := Finset.sum_le_sum fun s (hs : s ∈ Finset.range T) => hdesc s ((Finset.mem_range.mp hs).trans_le hT)
    rw [Finset.sum_range_sub Lcal T, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [le_div_iff₀ hη_eff]; dsimp [E]; linarith [hL_nonneg T hT]
  have hBW : ∀ t ≤ N, ∀ r, Real.sqrt (∑ j, ∑ i, (W r t j i - W r 0 j i) ^ 2) ≤ B_W t := fun t ht r =>
    p4_frob_disp_le (fun s => W r s) (fun s => g r s) (fun s => hstep r s) t
      ((Finset.sum_le_sum fun s _ => Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ r)).trans (htele t ht))
  have hall := fun t (ht : t ≤ N) => p4_layer_op_and_hidden_le m (fun r => W r 0) (fun r => W r t)
    (fun p => h p t) (fun r => z r t) x W0_op (fun p => H p t) hW0_nn (Real.sqrt_nonneg _) hW0_op (hBW t ht)
    (hh0 t) (fun r => hz r t) (fun r => hh_succ r t)
    (by dsimp only [H]; rw [Fin.induction_zero]) (fun r => by dsimp only [H]; rw [Fin.induction_succ])
  refine ⟨fun t ht r => ⟨hBW t ht r, (hall t ht).2.2 r⟩, ?_⟩
  have hsum_t : ∑ t ∈ Finset.range N, ∑ j : Fin (m (Fin.last ell).succ),
      logcoshBregman (z (Fin.last ell) t j) (z (Fin.last ell) (t + 1) j - z (Fin.last ell) t j) ≤
      (((ell + 1 : ℕ) : ℝ) / 2 * C_path * η ^ 2) * ∑ t ∈ Finset.range N, G_step t :=
    (Finset.sum_le_sum fun t ht => by
      have htN : t < N := Finset.mem_range.mp ht
      exact p4_single_step_bregman_le m (fun r => W r t) (fun r => W r (t + 1)) (fun r => g r t)
        (fun p => h p t) (fun p => h p (t + 1)) (fun r => z r t) (fun r => z r (t + 1))
        W0_op (fun p => H p (t + 1)) hη (fun r => add_nonneg (hW0_nn r) (Real.sqrt_nonneg _))
        (hall t htN.le).1 (hall (t + 1) htN).2.1 ((hh0 t).trans (hh0 (t + 1)).symm)
        (fun r => hz r t) (fun r => hz r (t + 1)) (fun r => hh_succ r t) (fun r => hh_succ r (t + 1))
        (fun r => hstep r t) (hC_path t htN)).trans_eq (Finset.mul_sum _ _ _).symm
  refine hsum_t.trans ((mul_le_mul_of_nonneg_left (htele N le_rfl) (by positivity)).trans_eq (by ring))

end
end
end Paper.DeepClosure
