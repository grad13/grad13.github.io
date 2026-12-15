module

public import Paper.Shared
public import Paper.Ch2JetWavelets
import Mathlib.Tactic

/-!
# Paper.Ch7HighDimPackets — High-Dimensional Wavelet Packets & Dynamic Reachability (Theorems 7.3–7.5)

Formalizes Section 7 (`0 sorry`, `0 admit`, `0 native_decide`, Mathlib `v4.35.0`):
1. `theorem_7_3_additive_ridge_parseval_and_parity_obstruction`: Orthogonal-ridge `H¹` Parseval
   (`Pi.single` & orthonormal `w`, empirical weights `p`) and discrete `d`-D parity obstruction (`d ≥ 2`).
2. `theorem_7_4_pyramid_finite_interpolation_and_overlap_boundary`: Normalized `ℓ¹`-pyramid atom,
   exact finite-set & `d`-D XOR interpolation (`ρ = 1/2`), coordinate `HasDerivAt`, concentric
   `d / (ρ₀ * ρ₁) > 0` and 2D `intervalIntegral` overlap witnesses (`4 * ρ₁ / ρ₀` & `1`).
3. `theorem_7_5_depth2_threshold_dynamic_reachability_and_converses`: Finite-step reachability of
   `[(m - 1) * δ, m * δ - m * r)`, dead-ReLU & zero-wing converses, and Layer-1 hat-sum bounds.
-/

namespace Paper.Ch7HighDimPackets

open Paper.Shared
open Paper.Ch2JetWavelets
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Additive Orthogonal-Ridge `H¹` Parseval & Parity Obstruction (Theorem 7.3) -/

/-- Euclidean inner product, squared Euclidean norm, `Bool ↦ ±1` sign, and `d`-D parity. -/
def euclidDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ k : Fin d, u k * v k
def euclidNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ k : Fin d, (u k) ^ 2
def sgnBool (b : Bool) : ℝ := if b then 1 else -1
def boolParity {d : ℕ} (x : Fin d → Bool) : ℝ := ∏ a : Fin d, sgnBool (x a)

private lemma normSq_orthonormal_sum {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {d : ℕ} {w : Fin d → X}
    (horth : ∀ a b : Fin d, inner ℝ (w a) (w b) = if a = b then 1 else 0) (s : Fin d → ℝ) :
    ‖∑ a : Fin d, s a • w a‖ ^ 2 = ∑ a : Fin d, (s a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [inner_smul_left, inner_smul_right, horth a a]; simp; ring
  · intro b _ hba; rw [inner_smul_left, inner_smul_right]; simp [horth a b, hba.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma boolParity_sq {d : ℕ} (x : Fin d → Bool) : (boolParity x) ^ 2 = 1 := by
  rw [sq]; unfold boolParity; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ => by cases x a <;> norm_num [sgnBool]

private def flipAt {d : ℕ} (b : Fin d) : Equiv.Perm (Fin d → Bool) where
  toFun x i := if i = b then !(x i) else x i
  invFun x i := if i = b then !(x i) else x i
  left_inv x := by ext i; by_cases hi : i = b <;> simp [hi]
  right_inv x := by ext i; by_cases hi : i = b <;> simp [hi]

private lemma boolParity_flipAt {d : ℕ} (b : Fin d) (x : Fin d → Bool) :
    boolParity (flipAt b x) = -boolParity x := by
  unfold boolParity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
  have hhead : sgnBool (flipAt b x b) = -sgnBool (x b) := by
    change sgnBool (if b = b then !(x b) else x b) = -sgnBool (x b)
    simp only [↓reduceIte]; cases x b <;> norm_num [sgnBool]
  have htail : ∏ i ∈ Finset.univ.erase b, sgnBool (flipAt b x i) =
      ∏ i ∈ Finset.univ.erase b, sgnBool (x i) :=
    Finset.prod_congr rfl fun i hi => by
      change sgnBool (if i = b then !(x i) else x i) = sgnBool (x i)
      simp [(Finset.mem_erase.mp hi).1]
  rw [hhead, htail]; ring

private lemma sum_boolParity_mul_coord {d : ℕ} (hd : 2 ≤ d) (a : Fin d) (g : Bool → ℝ) :
    ∑ x : Fin d → Bool, boolParity x * g (x a) = 0 := by
  have hex : ∃ b : Fin d, b ≠ a := by
    by_cases ha : a = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (ha ▸ h); simp at this⟩
    · exact ⟨⟨0, by omega⟩, fun h => ha h.symm⟩
  obtain ⟨b, hba⟩ := hex
  have hcomp := Equiv.sum_comp (flipAt b) (fun x => boolParity x * g (x a))
  have hneg : ∑ x : Fin d → Bool, boolParity (flipAt b x) * g ((flipAt b x) a) =
      -(∑ x : Fin d → Bool, boolParity x * g (x a)) := by
    simp_rw [(show ∀ x : Fin d → Bool,
        boolParity (flipAt b x) * g ((flipAt b x) a) = -(boolParity x * g (x a)) from fun x => by
      have hxa : (flipAt b x) a = x a := by change (if a = b then !(x a) else x a) = x a; simp [hba.symm]
      rw [boolParity_flipAt, hxa, neg_mul]), Finset.sum_neg_distrib]
  linarith

private lemma sum_boolParity_mul_additive {d : ℕ} (hd : 2 ≤ d) (C0 : ℝ) (f : Fin d → Bool → ℝ) :
    ∑ x : Fin d → Bool, boolParity x * (C0 + ∑ a : Fin d, f a (x a)) = 0 := by
  have h0 := sum_boolParity_mul_coord hd ⟨0, by omega⟩ (fun _ => C0)
  simp_rw [(show ∀ x : Fin d → Bool, boolParity x * (C0 + ∑ a : Fin d, f a (x a)) =
      boolParity x * C0 + ∑ a : Fin d, boolParity x * f a (x a) from fun x => by rw [mul_add, Finset.mul_sum]),
    Finset.sum_add_distrib, h0, zero_add]
  rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun a _ => sum_boolParity_mul_coord hd a (f a)

/-- **Theorem 7.3 (Additive Orthogonal-Ridge `H¹` Parseval & Discrete `d`-D Parity Obstruction)**:
1. **(a) Pointwise & empirical orthogonal-ridge `H¹` Parseval (`ReLU` and `tanh`)**:
   `‖∑ a, s a • w a‖² = ∑ a, (s a)²` for `Pi.single a 1` and orthonormal `w`, and
   `dirichletInner p x g g = ∑ a, ∑ i, p i * (s a (x i))²` for arbitrary finite weights `p`.
2. **(b) Exact discrete `d`-D parity obstruction (`d ≥ 2`)**:
   For any `F x = C0 + ∑ a, f a (x a)` on `Fin d → Bool`, `∑ x, boolParity x * F x = 0` and
   `((2 : ℝ) ^ d)⁻¹ * ∑ x, (boolParity x - F x)² = 1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x, (F x)² ≥ 1`. -/
theorem theorem_7_3_additive_ridge_parseval_and_parity_obstruction :
    (∀ {d : ℕ} (s : Fin d → ℝ),
      euclidNormSq (∑ a : Fin d, s a • Pi.single a (1 : ℝ)) = ∑ a : Fin d, (s a) ^ 2) ∧
    (∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {d N : ℕ}
      (p : Fin N → ℝ) (x : Fin N → X) (w : Fin d → X)
      (_horth : ∀ a b : Fin d, inner ℝ (w a) (w b) = if a = b then 1 else 0)
      (s : Fin d → X → ℝ),
      (∀ y : X, ‖∑ a : Fin d, s a y • w a‖ ^ 2 = ∑ a : Fin d, (s a y) ^ 2) ∧
      dirichletInner p x (fun y => ∑ a : Fin d, s a y • w a)
        (fun y => ∑ a : Fin d, s a y • w a) = ∑ a : Fin d, ∑ i : Fin N, p i * (s a (x i)) ^ 2) ∧
    (∀ {d : ℕ}, 2 ≤ d → ∀ (C0 : ℝ) (f : Fin d → Bool → ℝ),
      let F : (Fin d → Bool) → ℝ := fun x => C0 + ∑ a : Fin d, f a (x a)
      ∑ x : Fin d → Bool, boolParity x * F x = 0 ∧
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2 =
        1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (F x) ^ 2 ∧
      1 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2) := by
  refine ⟨fun {d} s => ?_, ?_, ?_⟩
  · have hc : ∀ k : Fin d, (∑ a : Fin d, s a • Pi.single a (1 : ℝ)) k = s k := fun k => by
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    unfold euclidNormSq; exact Finset.sum_congr rfl fun k _ => by rw [hc k]
  · intro X _ _ d N p x w horth s
    refine ⟨fun y => normSq_orthonormal_sum horth (fun a => s a y), ?_⟩
    unfold dirichletInner
    have hterm : ∀ i : Fin N, p i * inner ℝ (∑ a : Fin d, s a (x i) • w a)
        (∑ a : Fin d, s a (x i) • w a) = ∑ a : Fin d, p i * (s a (x i)) ^ 2 := fun i => by
      rw [real_inner_self_eq_norm_sq, normSq_orthonormal_sum horth, Finset.mul_sum]
    simp_rw [hterm]; exact Finset.sum_comm
  · intro d hd C0 f F
    have hsum_one : ∑ _x : Fin d → Bool, (1 : ℝ) = (2 : ℝ) ^ d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hexp : ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2 =
        (2 : ℝ) ^ d - 2 * ∑ x : Fin d → Bool, boolParity x * F x + ∑ x : Fin d → Bool, (F x) ^ 2 := by
      simp_rw [(show ∀ x : Fin d → Bool, (boolParity x - F x) ^ 2 = 1 - 2 * (boolParity x * F x) + (F x) ^ 2 from
        fun x => by have := boolParity_sq x; nlinarith), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_one]
    have hid : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2 =
        1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (F x) ^ 2 := by
      rw [hexp, sum_boolParity_mul_additive hd C0 f, mul_zero, sub_zero, mul_add, inv_mul_cancel₀ (pow_ne_zero d (by norm_num))]
    exact ⟨sum_boolParity_mul_additive hd C0 f, hid,
      by
        have hsq : 0 ≤ ∑ x : Fin d → Bool, (F x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (F x)
        linarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)) hsq]⟩

/-! ## Section 2: Depth-2 `ℓ¹`-Pyramid Interpolation & `H¹` Overlap Boundary (Theorem 7.4) -/

/-- Normalized `ℓ¹`-pyramid atom, scalar weak sign, coordinate gradient, `{0, 1}^d` corner, and 2D vector. -/
def l1Pyramid {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (1 - (∑ j : Fin d, |x j - c j|) / ρ) 0
def sgnReal (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0
def l1PyramidGrad {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if ∑ k : Fin d, |x k - c k| < ρ then -(sgnReal (x j - c j)) / ρ else 0
def boolCorner {d : ℕ} (u : Fin d → Bool) : Fin d → ℝ := fun k => if u k then 1 else 0
def vec2 (x₁ x₂ : ℝ) : Fin 2 → ℝ := fun j => if j = 0 then x₁ else x₂

private lemma vec2_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := by simp [vec2]
private lemma vec2_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := by simp [vec2]
private lemma sgnReal_pos {t : ℝ} (ht : 0 < t) : sgnReal t = 1 := by simp [sgnReal, ht]
private lemma sgnReal_neg {t : ℝ} (ht : t < 0) : sgnReal t = -1 := by
  simp [sgnReal, ht, not_lt.mpr ht.le]
private lemma sgnReal_sq {t : ℝ} (ht : t ≠ 0) : sgnReal t * sgnReal t = 1 := by
  rcases lt_or_gt_of_ne ht with h | h <;> [rw [sgnReal_neg h]; rw [sgnReal_pos h]] <;> norm_num

private lemma l1Pyramid_eq_zero_of_le {d : ℕ} (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) (hx : ρ ≤ ∑ j : Fin d, |x j - c j|) : l1Pyramid c ρ x = 0 := by
  unfold l1Pyramid; have h1 := (one_le_div hρ).mpr hx; exact max_eq_right (by linarith)

private lemma l1Pyramid_fintype_interpolation {ι : Type*} [Fintype ι] {d : ℕ}
    (c : ι → (Fin d → ℝ)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j : ι, i ≠ j → 2 * ρ ≤ ∑ k : Fin d, |c i k - c j k|)
    (r : ι → ℝ) (j : ι) : (∑ i : ι, r i * l1Pyramid (c i) ρ (c j)) = r j := by
  rw [Finset.sum_eq_single j]
  · simp [l1Pyramid]
  · intro i _ hij
    have hcomm : ∑ k : Fin d, |c j k - c i k| = ∑ k : Fin d, |c i k - c j k| :=
      Finset.sum_congr rfl fun k _ => abs_sub_comm (c j k) (c i k)
    rw [l1Pyramid_eq_zero_of_le (c i) hρ (c j) (by linarith [hsep i j hij]), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma boolCorner_sep {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v) :
    1 ≤ ∑ k : Fin d, |boolCorner u k - boolCorner v k| := by
  have hex : ∃ k : Fin d, u k ≠ v k := by
    by_contra hcon; apply huv; ext k; by_contra hk; exact hcon ⟨k, hk⟩
  obtain ⟨k₀, hk₀⟩ := hex
  have hk_one : |boolCorner u k₀ - boolCorner v k₀| = 1 := by
    cases hu : u k₀ <;> cases hv : v k₀ <;> simp_all [boolCorner]
  exact hk_one ▸ Finset.single_le_sum (f := fun k => |boolCorner u k - boolCorner v k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ k₀)

private lemma hasDerivAt_l1Pyramid_coord {d : ℕ} (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) (j : Fin d) (hin : ∑ k : Fin d, |x k - c k| < ρ) (hneq : x j ≠ c j) :
    HasDerivAt (fun t : ℝ => l1Pyramid c ρ (fun k => if k = j then t else x k))
      (l1PyramidGrad c ρ x j) (x j) := by
  set ε : ℝ := min |x j - c j| (ρ - ∑ k : Fin d, |x k - c k|)
  have hε : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hneq)) (sub_pos.mpr hin)
  set rest : ℝ := ∑ k ∈ Finset.univ.erase j, |x k - c k|
  have hsplit : ∑ k : Fin d, |x k - c k| = |x j - c j| + rest :=
    (Finset.add_sum_erase Finset.univ (fun k => |x k - c k|) (Finset.mem_univ j)).symm
  set s : ℝ := sgnReal (x j - c j)
  set C : ℝ := 1 - (rest - s * c j) / ρ
  have h_eq : ∀ᶠ t in nhds (x j),
      l1Pyramid c ρ (fun k => if k = j then t else x k) = C + (-s / ρ) * t := by
    filter_upwards [Ioo_mem_nhds (by linarith : x j - ε < x j) (by linarith : x j < x j + ε)] with t ht
    have hε1 : ε ≤ |x j - c j| := min_le_left _ _
    have ht_abs : |t - c j| = s * (t - c j) := by
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hε1
        rw [abs_of_neg (by linarith [ht.2]), show s = -1 from sgnReal_neg (sub_neg.mpr hlt)]; ring
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hε1
        rw [abs_of_pos (by linarith [ht.1]), show s = 1 from sgnReal_pos (sub_pos.mpr hgt)]; ring
    have hsum_t : ∑ k : Fin d, |(if k = j then t else x k) - c k| = |t - c j| + rest := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hsum_lt : ∑ k : Fin d, |(if k = j then t else x k) - c k| < ρ := by
      have htri : |t - c j| ≤ |t - x j| + |x j - c j| := by
        simpa [sub_add_sub_cancel] using abs_add_le (t - x j) (x j - c j)
      have ht_dist : |t - x j| < ε := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hε2 : ε ≤ ρ - ∑ k : Fin d, |x k - c k| := min_le_right _ _; linarith
    have hdiv := (div_le_one hρ).mpr hsum_lt.le
    unfold l1Pyramid; rw [max_eq_left (by linarith), hsum_t, ht_abs]
    dsimp [C]; have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring
  have hd : HasDerivAt (fun t : ℝ => C + (-s / ρ) * t) (l1PyramidGrad c ρ x j) (x j) := by
    refine (((hasDerivAt_id (x j)).const_mul (-s / ρ)).const_add C).congr_deriv ?_
    simp only [l1PyramidGrad, hin, ↓reduceIte, s]; ring
  exact hd.congr_of_eventuallyEq h_eq

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) : IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
  exact hg.congr_fun (fun x hx => (hfg x hx).symm) measurableSet_Ioo

private lemma integral_even_cutoff {L a C : ℝ} (ha : 0 < a) (haL : a ≤ L) {h : ℝ → ℝ}
    (hin : ∀ y : ℝ, y ≠ 0 → |y| < a → h y = C) (hout : ∀ y : ℝ, a ≤ |y| → h y = 0) :
    ∫ y in (-L)..L, h y = 2 * a * C := by
  have h1 : ∀ y ∈ Set.Ioo (-L) (-a), h y = 0 := fun y hy => hout y (by rw [abs_of_neg (by linarith [hy.2, ha])]; linarith [hy.2])
  have h2 : ∀ y ∈ Set.Ioo (-a) 0, h y = C := fun y hy => hin y hy.2.ne (by rw [abs_of_neg hy.2]; linarith [hy.1])
  have h3 : ∀ y ∈ Set.Ioo 0 a, h y = C := fun y hy => hin y hy.1.ne' (by rw [abs_of_pos hy.1]; linarith [hy.2])
  have h4 : ∀ y ∈ Set.Ioo a L, h y = 0 := fun y hy => hout y (by rw [abs_of_pos (by linarith [hy.1, ha])]; linarith [hy.1])
  have hi1 := intervalIntegrable_congr_Ioo (by linarith : -L ≤ -a) intervalIntegrable_const h1
  have hi2 := intervalIntegrable_congr_Ioo (by linarith : -a ≤ 0) intervalIntegrable_const h2
  have hi3 := intervalIntegrable_congr_Ioo ha.le intervalIntegrable_const h3
  have hi4 := intervalIntegrable_congr_Ioo haL intervalIntegrable_const h4
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_congr_Ioo (by linarith) h1, intervalIntegral_congr_Ioo (by linarith) h2,
      intervalIntegral_congr_Ioo ha.le h3, intervalIntegral_congr_Ioo haL h4]
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_affine_add (a b C k : ℝ) :
    ∫ x in a..b, C * (k + x) = C * ((k + b) ^ 2 - (k + a) ^ 2) / 2 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun t => (C / 2) * (k + t) ^ 2) (C * (k + x)) x := fun x => by
    have hadd : HasDerivAt (fun t : ℝ => k + t) 1 x := (hasDerivAt_id x).const_add k
    refine ((hadd.mul hadd).const_mul (C / 2) |>.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; simp only [Pi.mul_apply]; ring
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable a b)]; ring

private lemma integral_affine_sub (a b C k : ℝ) :
    ∫ x in a..b, C * (k - x) = C * ((k - a) ^ 2 - (k - b) ^ 2) / 2 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun t => -(C / 2) * (k - t) ^ 2) (C * (k - x)) x := fun x => by
    have hsub : HasDerivAt (fun t : ℝ => k - t) (-1) x := (hasDerivAt_id x).const_sub k
    refine ((hsub.mul hsub).const_mul (-(C / 2)) |>.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; simp only [Pi.mul_apply]; ring
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b)]; ring

private lemma concentric_grad_dot_pos {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) {ρ₀ ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁₀ : ρ₁ < ρ₀) (x : Fin d → ℝ)
    (hin : ∑ k : Fin d, |x k - c k| < ρ₁) (hneq : ∀ j : Fin d, x j ≠ c j) :
    euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) = (d : ℝ) / (ρ₀ * ρ₁) ∧
      0 < euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) := by
  have hin₀ := hin.trans hρ₁₀
  have hdot : euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) = (d : ℝ) / (ρ₀ * ρ₁) := by
    unfold euclidDot l1PyramidGrad
    have hterm : ∀ j : Fin d, (if ∑ k, |x k - c k| < ρ₀ then -(sgnReal (x j - c j)) / ρ₀ else 0) *
        (if ∑ k, |x k - c k| < ρ₁ then -(sgnReal (x j - c j)) / ρ₁ else 0) = 1 / (ρ₀ * ρ₁) := fun j => by
      simp only [hin₀, hin, ↓reduceIte]
      rw [show (-(sgnReal (x j - c j)) / ρ₀) * (-(sgnReal (x j - c j)) / ρ₁) =
        (sgnReal (x j - c j) * sgnReal (x j - c j)) / (ρ₀ * ρ₁) by ring,
        sgnReal_sq (sub_ne_zero.mpr (hneq j))]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hdot, hdot ▸ div_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd))
    (mul_pos (hρ₁.trans hρ₁₀) hρ₁)⟩

private lemma vec2_concentric_integral {ρ₀ ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₀ : ρ₁ < ρ₀) :
    ∫ x₁ in (-ρ₁)..ρ₁, ∫ x₂ in (-ρ₁)..ρ₁, euclidDot (l1PyramidGrad (vec2 0 0) ρ₀ (vec2 x₁ x₂))
      (l1PyramidGrad (vec2 0 0) ρ₁ (vec2 x₁ x₂)) = 4 * ρ₁ / ρ₀ := by
  let g : ℝ → ℝ → ℝ := fun x₁ x₂ =>
    euclidDot (l1PyramidGrad (vec2 0 0) ρ₀ (vec2 x₁ x₂)) (l1PyramidGrad (vec2 0 0) ρ₁ (vec2 x₁ x₂))
  have hnorm : ∀ x₁ x₂, ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| = |x₁| + |x₂| := fun x₁ x₂ => by
    simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero]
  have hval : ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 →
      (|x₁| + |x₂| < ρ₁ → g x₁ x₂ = 2 / (ρ₀ * ρ₁)) ∧ (ρ₁ ≤ |x₁| + |x₂| → g x₁ x₂ = 0) := by
    intro x₁ x₂ hx₁ hx₂; constructor
    · intro hin
      have hdot := (concentric_grad_dot_pos (by omega) (vec2 0 0) hρ₁ hρ₁₀ (vec2 x₁ x₂)
        (by rw [hnorm]; exact hin) (fun j => by fin_cases j <;> simp [vec2_zero, vec2_one, hx₁, hx₂])).1
      simpa [g] using hdot
    · intro hout
      have hn : ¬ ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| < ρ₁ := by rw [hnorm]; exact not_lt.mpr hout
      unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hneg : ∀ x₁ ∈ Set.Ioo (-ρ₁) 0, ∫ x₂ in (-ρ₁)..ρ₁, g x₁ x₂ = (4 / (ρ₀ * ρ₁)) * (ρ₁ + x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ₁) (a := ρ₁ + x₁) (C := 2 / (ρ₀ * ρ₁)) (by linarith [hx₁.1]) (by linarith [hx₁.2])
      (fun y hy _ => (hval x₁ y hx₁.2.ne hy).1 (by rw [abs_of_neg hx₁.2]; linarith))
      (fun y hy => (hval x₁ y hx₁.2.ne (fun h0 => by rw [h0, abs_zero] at hy; linarith [hx₁.1])).2 (by rw [abs_of_neg hx₁.2]; linarith))]; ring
  have hpos : ∀ x₁ ∈ Set.Ioo 0 ρ₁, ∫ x₂ in (-ρ₁)..ρ₁, g x₁ x₂ = (4 / (ρ₀ * ρ₁)) * (ρ₁ - x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ₁) (a := ρ₁ - x₁) (C := 2 / (ρ₀ * ρ₁)) (by linarith [hx₁.2]) (by linarith [hx₁.1])
      (fun y hy _ => (hval x₁ y hx₁.1.ne' hy).1 (by rw [abs_of_pos hx₁.1]; linarith))
      (fun y hy => (hval x₁ y hx₁.1.ne' (fun h0 => by rw [h0, abs_zero] at hy; linarith [hx₁.2])).2 (by rw [abs_of_pos hx₁.1]; linarith))]; ring
  have hi_neg := intervalIntegrable_congr_Ioo (by linarith : -ρ₁ ≤ 0)
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable (-ρ₁) 0) hneg
  have hi_pos := intervalIntegrable_congr_Ioo hρ₁.le
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 ρ₁) hpos
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos,
      intervalIntegral_congr_Ioo (by linarith) hneg, intervalIntegral_congr_Ioo hρ₁.le hpos,
      integral_affine_add (-ρ₁) 0 (4 / (ρ₀ * ρ₁)) ρ₁, integral_affine_sub 0 ρ₁ (4 / (ρ₀ * ρ₁)) ρ₁]
  have hρ₁_ne : ρ₁ ≠ 0 := hρ₁.ne'; field_simp; ring

private lemma vec2_halfshift_integral {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x₁ in (-ρ)..(3 * ρ / 2), ∫ x₂ in (-ρ)..ρ, euclidDot (l1PyramidGrad (vec2 0 0) ρ (vec2 x₁ x₂))
      (l1PyramidGrad (vec2 (ρ / 2) 0) ρ (vec2 x₁ x₂)) = 1 := by
  let g : ℝ → ℝ → ℝ := fun x₁ x₂ =>
    euclidDot (l1PyramidGrad (vec2 0 0) ρ (vec2 x₁ x₂)) (l1PyramidGrad (vec2 (ρ / 2) 0) ρ (vec2 x₁ x₂))
  have hnorm0 : ∀ x₁ x₂, ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| = |x₁| + |x₂| := fun x₁ x₂ => by
    simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero]
  have hnorm1 : ∀ x₁ x₂, ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 (ρ / 2) 0 k| = |x₁ - ρ / 2| + |x₂| :=
    fun x₁ x₂ => by simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero]
  have hg_in_eq : ∀ x₁ y : ℝ, y ≠ 0 → sgnReal x₁ * sgnReal (x₁ - ρ / 2) = 1 →
      |x₁| + |y| < ρ → |x₁ - ρ / 2| + |y| < ρ → g x₁ y = 2 / ρ ^ 2 := fun x₁ y hy hp h0 h1 => by
    have h0' : ∑ k : Fin 2, |vec2 x₁ y k - vec2 0 0 k| < ρ := by rw [hnorm0]; exact h0
    have h1' : ∑ k : Fin 2, |vec2 x₁ y k - vec2 (ρ / 2) 0 k| < ρ := by rw [hnorm1]; exact h1
    unfold g euclidDot l1PyramidGrad
    simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero, h0, h1, ↓reduceIte]
    rw [show (-(sgnReal x₁) / ρ) * (-(sgnReal (x₁ - ρ / 2)) / ρ) + (-(sgnReal y) / ρ) * (-(sgnReal y) / ρ) =
      (sgnReal x₁ * sgnReal (x₁ - ρ / 2) + sgnReal y * sgnReal y) / ρ ^ 2 by ring, hp, sgnReal_sq hy]; norm_num
  have hg_zero1 : ∀ x₁ ∈ Set.Ioo (-ρ) (-ρ / 2), ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = 0 := fun x₁ hx₁ => by
    have hpt : ∀ x₂, g x₁ x₂ = 0 := fun x₂ => by
      have hn : ¬ ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 (ρ / 2) 0 k| < ρ := by rw [hnorm1, abs_of_neg (by linarith [hx₁.2])]; linarith [hx₁.2, abs_nonneg x₂]
      unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hpt, intervalIntegral.integral_zero]
  have hg_neg : ∀ x₁ ∈ Set.Ioo (-ρ / 2) 0, ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = (4 / ρ ^ 2) * (ρ / 2 + x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ) (a := ρ / 2 + x₁) (C := 2 / ρ ^ 2) (by linarith [hx₁.1]) (by linarith [hx₁.2])
      (fun y hy _ => hg_in_eq x₁ y hy (by rw [sgnReal_neg hx₁.2, sgnReal_neg (by linarith [hx₁.2])]; norm_num)
        (by rw [abs_of_neg hx₁.2]; linarith) (by rw [abs_of_neg (by linarith [hx₁.2])]; linarith))
      (fun y hy => by
        have hn : ¬ ∑ k : Fin 2, |vec2 x₁ y k - vec2 (ρ / 2) 0 k| < ρ := by rw [hnorm1, abs_of_neg (by linarith [hx₁.2])]; linarith
        unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero])]; ring
  have hg_mid : ∀ x₁ ∈ Set.Ioo 0 (ρ / 2), ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = 0 := fun x₁ hx₁ => by
    have hzero : ∀ y : ℝ, y ≠ 0 → g x₁ y = 0 := fun y hy => by
      unfold g euclidDot l1PyramidGrad
      by_cases h0 : ∑ k : Fin 2, |vec2 x₁ y k - vec2 0 0 k| < ρ
      · by_cases h1 : ∑ k : Fin 2, |vec2 x₁ y k - vec2 (ρ / 2) 0 k| < ρ
        · have h0a : |x₁| + |y| < ρ := by rwa [← hnorm0]
          have h1a : |x₁ - ρ / 2| + |y| < ρ := by rwa [← hnorm1]
          simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero, h0a, h1a, ↓reduceIte, sgnReal_pos hx₁.1, sgnReal_neg (by linarith [hx₁.2] : x₁ - ρ / 2 < 0)]
          rw [show (-1 / ρ) * (-(-1) / ρ) + (-sgnReal y / ρ) * (-sgnReal y / ρ) = (-1 + sgnReal y * sgnReal y) / ρ ^ 2 by ring, sgnReal_sq hy]; norm_num
        · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · simp only [h0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_congr_Ioo (by linarith : -ρ ≤ 0) intervalIntegrable_const (fun y hy => hzero y hy.2.ne))
          (intervalIntegrable_congr_Ioo hρ.le intervalIntegrable_const (fun y hy => hzero y hy.1.ne')),
        intervalIntegral_congr_Ioo (by linarith) (fun y hy => hzero y hy.2.ne), intervalIntegral_congr_Ioo hρ.le (fun y hy => hzero y hy.1.ne')]; simp
  have hg_pos : ∀ x₁ ∈ Set.Ioo (ρ / 2) ρ, ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = (4 / ρ ^ 2) * (ρ - x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ) (a := ρ - x₁) (C := 2 / ρ ^ 2) (by linarith [hx₁.2]) (by linarith [hx₁.1])
      (fun y hy _ => hg_in_eq x₁ y hy (by rw [sgnReal_pos (by linarith [hx₁.1]), sgnReal_pos (by linarith [hx₁.1])]; norm_num)
        (by rw [abs_of_pos (by linarith [hx₁.1])]; linarith) (by rw [abs_of_pos (by linarith [hx₁.1])]; linarith))
      (fun y hy => by
        have hn : ¬ ∑ k : Fin 2, |vec2 x₁ y k - vec2 0 0 k| < ρ := by rw [hnorm0, abs_of_pos (by linarith [hx₁.1])]; linarith
        unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, zero_mul, Finset.sum_const_zero])]; ring
  have hg_zero2 : ∀ x₁ ∈ Set.Ioo ρ (3 * ρ / 2), ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = 0 := fun x₁ hx₁ => by
    have hpt : ∀ x₂, g x₁ x₂ = 0 := fun x₂ => by
      have hn : ¬ ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| < ρ := by rw [hnorm0, abs_of_pos (by linarith [hx₁.1])]; linarith [hx₁.1, abs_nonneg x₂]
      unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hpt, intervalIntegral.integral_zero]
  have hi1 := intervalIntegrable_congr_Ioo (by linarith : -ρ ≤ -ρ / 2) intervalIntegrable_const hg_zero1
  have hi2 := intervalIntegrable_congr_Ioo (by linarith : -ρ / 2 ≤ 0)
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable (-ρ / 2) 0) hg_neg
  have hi3 := intervalIntegrable_congr_Ioo (by linarith : 0 ≤ ρ / 2) intervalIntegrable_const hg_mid
  have hi4 := intervalIntegrable_congr_Ioo (by linarith : ρ / 2 ≤ ρ)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (ρ / 2) ρ) hg_pos
  have hi5 := intervalIntegrable_congr_Ioo (by linarith : ρ ≤ 3 * ρ / 2) intervalIntegrable_const hg_zero2
  rw [← intervalIntegral.integral_add_adjacent_intervals (((hi1.trans hi2).trans hi3).trans hi4) hi5,
      ← intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_congr_Ioo (by linarith) hg_zero1, intervalIntegral_congr_Ioo (by linarith) hg_neg,
      intervalIntegral_congr_Ioo (by linarith) hg_mid, intervalIntegral_congr_Ioo (by linarith) hg_pos,
      intervalIntegral_congr_Ioo (by linarith) hg_zero2, intervalIntegral.integral_zero, intervalIntegral.integral_zero,
      intervalIntegral.integral_zero, integral_affine_add (-ρ / 2) 0 (4 / ρ ^ 2) (ρ / 2), integral_affine_sub (ρ / 2) ρ (4 / ρ ^ 2) ρ]
  have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring

/-- **Theorem 7.4 (Depth-2 `ℓ¹`-Pyramid Finite-Set Interpolation & `H¹` Overlap Boundary)**:
1. **(a) Peak & support isolation**: `l1Pyramid c ρ c = 1`, `ρ ≤ ∑ j, |x j - c j| → l1Pyramid c ρ x = 0`,
   and `ρ⁻¹ * depth2ReluPyramid δ₁ (δ₁ - ρ) (fun j => x j - c j) = l1Pyramid c ρ x`.
2. **(b) Exact finite-set interpolation & `d`-D XOR witness**: Under `2 * ρ ≤ ∑ k, |c i k - c j k|`
   (`i ≠ j`), `∑ i, r i * l1Pyramid (c i) ρ (c j) = r j`; on `{0, 1}^d` at `ρ = 1/2`,
   `∑ u : Fin d → Bool, r u * l1Pyramid (boolCorner u) (1 / 2) (boolCorner v) = r v`.
3. **(c) `H¹` orthogonality breakdown witness**: Coordinate `HasDerivAt` formula `l1PyramidGrad`,
   concentric dot product `d / (ρ₀ * ρ₁) > 0` (2D integral `4 * ρ₁ / ρ₀`), and 2D half-shift `1 > 0`. -/
theorem theorem_7_4_pyramid_finite_interpolation_and_overlap_boundary :
    (∀ {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ), 0 < ρ →
      l1Pyramid c ρ c = 1 ∧ (∀ x : Fin d → ℝ, ρ ≤ ∑ j : Fin d, |x j - c j| → l1Pyramid c ρ x = 0) ∧
      (1 ≤ d → ∀ δ₁ : ℝ, ρ < δ₁ → ∀ x : Fin d → ℝ,
        ρ⁻¹ * depth2ReluPyramid δ₁ (δ₁ - ρ) (fun j => x j - c j) = l1Pyramid c ρ x)) ∧
    (∀ {d N : ℕ} (c : Fin N → (Fin d → ℝ)) (ρ : ℝ), 0 < ρ →
      (∀ i j : Fin N, i ≠ j → 2 * ρ ≤ ∑ k : Fin d, |c i k - c j k|) →
      ∀ (r : Fin N → ℝ) (j : Fin N), (∑ i : Fin N, r i * l1Pyramid (c i) ρ (c j)) = r j) ∧
    (∀ {d : ℕ} (r : (Fin d → Bool) → ℝ) (v : Fin d → Bool),
      (∑ u : Fin d → Bool, r u * l1Pyramid (boolCorner u) (1 / 2) (boolCorner v)) = r v) ∧
    ((∀ {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ), 0 < ρ →
      ∀ (x : Fin d → ℝ) (j : Fin d), ∑ k : Fin d, |x k - c k| < ρ → x j ≠ c j →
      HasDerivAt (fun t : ℝ => l1Pyramid c ρ (fun k => if k = j then t else x k)) (l1PyramidGrad c ρ x j) (x j)) ∧
     (∀ {d : ℕ}, 1 ≤ d → ∀ (c : Fin d → ℝ) (ρ₀ ρ₁ : ℝ), 0 < ρ₁ → ρ₁ < ρ₀ →
      ∀ x : Fin d → ℝ, ∑ k : Fin d, |x k - c k| < ρ₁ → (∀ j : Fin d, x j ≠ c j) →
      euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) = (d : ℝ) / (ρ₀ * ρ₁) ∧
      0 < euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x)) ∧
     (∀ ρ₀ ρ₁ : ℝ, 0 < ρ₁ → ρ₁ < ρ₀ →
      ∫ x₁ in (-ρ₁)..ρ₁, ∫ x₂ in (-ρ₁)..ρ₁, euclidDot (l1PyramidGrad (vec2 0 0) ρ₀ (vec2 x₁ x₂))
        (l1PyramidGrad (vec2 0 0) ρ₁ (vec2 x₁ x₂)) = 4 * ρ₁ / ρ₀) ∧
     (∀ ρ : ℝ, 0 < ρ →
      ∫ x₁ in (-ρ)..(3 * ρ / 2), ∫ x₂ in (-ρ)..ρ, euclidDot (l1PyramidGrad (vec2 0 0) ρ (vec2 x₁ x₂))
        (l1PyramidGrad (vec2 (ρ / 2) 0) ρ (vec2 x₁ x₂)) = 1)) := by
  refine ⟨fun {d} c ρ hρ => ⟨by simp [l1Pyramid], fun x hx => l1Pyramid_eq_zero_of_le c hρ x hx,
      fun hd δ₁ hρδ x => ?_⟩,
    fun c ρ hρ hsep r j => l1Pyramid_fintype_interpolation c hρ hsep r j,
    fun r v => l1Pyramid_fintype_interpolation boolCorner (by norm_num) (fun u w huw => by linarith [boolCorner_sep huw]) r v,
    ⟨fun c ρ hρ x j hin hneq => hasDerivAt_l1Pyramid_coord c hρ x j hin hneq,
     fun hd c ρ₀ ρ₁ hρ₁ hρ₁₀ x hin hneq => concentric_grad_dot_pos hd c hρ₁ hρ₁₀ x hin hneq,
     fun ρ₀ ρ₁ hρ₁ hρ₁₀ => vec2_concentric_integral hρ₁ hρ₁₀, fun ρ hρ => vec2_halfshift_integral hρ⟩⟩
  have hid := (theorem_2_8_depth2_relu_l1_pyramid_wavelet_packet hd (hρ.trans hρδ)
    (sub_pos.mpr hρδ) (sub_lt_self δ₁ hρ)).1 (fun j => x j - c j)
  rw [hid]; unfold l1Pyramid; rw [show δ₁ - (δ₁ - ρ) = ρ by ring]
  by_cases hle : ∑ j : Fin d, |x j - c j| ≤ ρ
  · have hdiv := (div_le_one hρ).mpr hle
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; have hρne : ρ ≠ 0 := hρ.ne'; field_simp
  · have hdiv := (one_lt_div hρ).mpr (lt_of_not_ge hle)
    rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero]

/-! ## Section 3: Dynamic Reachability of Depth-2 Thresholds & Converses (Theorem 7.5) -/

/-- Layer-1 aggregate of `m` compactly supported hat wavelets `∑ j, reluHatWavelet δ (u j)`. -/
def layer1HatSum {m : ℕ} (δ : ℝ) (u : Fin m → ℝ) : ℝ := ∑ j : Fin m, reluHatWavelet δ (u j)

private lemma exists_first_crossing {P : ℕ → Prop} {T : ℕ}
    (h0 : ¬ P 0) (hex : ∃ t ≤ T, P t) : ∃ t < T, ¬ P t ∧ P (t + 1) := by
  induction T with
  | zero => obtain ⟨t, ht0, hpt⟩ := hex; exact absurd ((Nat.le_zero.mp ht0) ▸ hpt) h0
  | succ T ih =>
    obtain ⟨t, ht, hpt⟩ := hex
    by_cases hexT : ∃ s ≤ T, P s
    · obtain ⟨s, hs, hns, hps⟩ := ih hexT; exact ⟨s, Nat.lt_succ_of_lt hs, hns, hps⟩
    · exact ⟨T, Nat.lt_succ_self T, fun h => hexT ⟨T, le_rfl, h⟩,
        (by by_contra hne; exact hexT ⟨t, Nat.lt_succ_iff.mp (lt_of_le_of_ne ht hne), hpt⟩ : t = T + 1) ▸ hpt⟩

private lemma finite_step_window_entry (b : ℕ → ℝ) {m : ℕ} {δ r η Δ v2 : ℝ}
    (hb0 : b 0 < ((m : ℝ) - 1) * δ) (hη : 0 < η) (hΔ : 0 < Δ) (hv2 : η * v2 < δ - (m : ℝ) * r)
    (hstep : ∀ t, b t < ((m : ℝ) - 1) * δ → b t + η * Δ ≤ b (t + 1) ∧ b (t + 1) ≤ b t + η * v2) :
    ∃ t ≤ Nat.ceil ((((m : ℝ) - 1) * δ - b 0) / (η * Δ)) + 1,
      ((m : ℝ) - 1) * δ ≤ b t ∧ b t < (m : ℝ) * δ - (m : ℝ) * r := by
  set lo : ℝ := ((m : ℝ) - 1) * δ
  set T : ℕ := Nat.ceil ((lo - b 0) / (η * Δ)) + 1
  have hreach : ∃ t ≤ T, lo ≤ b t := by
    by_contra hno; push Not at hno
    have hlin : ∀ t ≤ T, b 0 + (t : ℝ) * (η * Δ) ≤ b t := fun t ht => by
      induction t with
      | zero => simp
      | succ t ih =>
        have htT := Nat.le_of_succ_le ht
        rw [show b 0 + ((t + 1 : ℕ) : ℝ) * (η * Δ) = (b 0 + (t : ℝ) * (η * Δ)) + η * Δ by push_cast; ring]
        linarith [(hstep t (hno t htT)).1, ih htT]
    have hceil : (lo - b 0) / (η * Δ) < (T : ℝ) := by
      have hle := Nat.le_ceil ((lo - b 0) / (η * Δ))
      have hTcast : (T : ℝ) = (Nat.ceil ((lo - b 0) / (η * Δ)) : ℝ) + 1 := by simp [T]
      linarith
    have hgap : lo - b 0 < (T : ℝ) * (η * Δ) := (div_lt_iff₀ (mul_pos hη hΔ)).mp hceil
    linarith [hlin T le_rfl, hno T le_rfl]
  obtain ⟨t, htT, hbt_lt, hbt1_ge⟩ := exists_first_crossing (P := fun s => lo ≤ b s) (not_le.mpr hb0) hreach
  exact ⟨t + 1, htT, hbt1_ge, by
    have := (hstep t (not_le.mp hbt_lt)).2
    have hhi : lo + (δ - (m : ℝ) * r) = (m : ℝ) * δ - (m : ℝ) * r := by dsimp [lo]; ring
    linarith⟩

/-- **Theorem 7.5 (Dynamic Reachability of Depth-2 Thresholds & Converses)**:
1. **(a) Monotone finite-step reachability**: `b` enters `[(m - 1) * δ, m * δ - m * r)` within
   `Nat.ceil (((m - 1) * δ - b 0) / (η * Δ)) + 1` steps under positive drift `Δ` and `η * v2 < δ - m * r`.
2. **(b) Dead-ReLU ceiling converse**: `b 0 > m * δ` with `b t > m * δ → b (t + 1) = b t` stays stuck.
3. **(c) Zero-wing / wrong-sign drift converse**: `b 0 < (m - 1) * δ` with `b (t + 1) ≤ b t` never enters.
4. **(d) Layer-1 hat-sum bounds**: `layer1HatSum δ u ≤ m * δ` globally, `≥ m * δ - m * r` on corners,
   and `≤ (m - 1) * δ` on single-slab wings. -/
theorem theorem_7_5_depth2_threshold_dynamic_reachability_and_converses :
    (∀ (b : ℕ → ℝ) (m : ℕ) (δ r η Δ v2 : ℝ),
      b 0 < ((m : ℝ) - 1) * δ → 0 < η → 0 < Δ → η * v2 < δ - (m : ℝ) * r →
      (∀ t : ℕ, b t < ((m : ℝ) - 1) * δ → b t + η * Δ ≤ b (t + 1) ∧ b (t + 1) ≤ b t + η * v2) →
      ∃ t ≤ Nat.ceil ((((m : ℝ) - 1) * δ - b 0) / (η * Δ)) + 1,
        ((m : ℝ) - 1) * δ ≤ b t ∧ b t < (m : ℝ) * δ - (m : ℝ) * r) ∧
    (∀ (b : ℕ → ℝ) (m : ℕ) (δ : ℝ),
      (m : ℝ) * δ < b 0 → (∀ t : ℕ, (m : ℝ) * δ < b t → b (t + 1) = b t) → ∀ t : ℕ, b t = b 0) ∧
    (∀ (b : ℕ → ℝ) (m : ℕ) (δ : ℝ),
      b 0 < ((m : ℝ) - 1) * δ → (∀ t : ℕ, b (t + 1) ≤ b t) → ∀ t : ℕ, b t < ((m : ℝ) - 1) * δ) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {δ r : ℝ}, 0 < δ → 0 ≤ r → r ≤ δ →
      (∀ u : Fin m → ℝ, layer1HatSum δ u ≤ (m : ℝ) * δ) ∧
      (∀ u : Fin m → ℝ, (∀ j : Fin m, |u j| ≤ r) → (m : ℝ) * δ - (m : ℝ) * r ≤ layer1HatSum δ u) ∧
      (∀ u : Fin m → ℝ, (∃ j₀ : Fin m, δ ≤ |u j₀|) → layer1HatSum δ u ≤ ((m : ℝ) - 1) * δ)) := by
  refine ⟨fun b m δ r η Δ v2 hb0 hη hΔ hv2 hstep => finite_step_window_entry b hb0 hη hΔ hv2 hstep,
    fun b m δ hb0 hstuck t => by induction t with | zero => rfl | succ t ih => exact (hstuck t (ih ▸ hb0)).trans ih,
    fun b m δ hb0 hdec t => (by induction t with | zero => exact le_rfl | succ t ih => exact (hdec t).trans ih : b t ≤ b 0).trans_lt hb0,
    fun {m} hm {δ r} hδ _ _ => ?_⟩
  have hhat := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.1
  have hhat_le : ∀ z : ℝ, reluHatWavelet δ z ≤ δ := fun z => by rw [hhat z]; exact max_le (by linarith [abs_nonneg z]) hδ.le
  refine ⟨fun u => (Finset.sum_le_sum fun j _ => hhat_le (u j)).trans_eq (by simp [Finset.card_univ, Fintype.card_fin]),
    fun u hu => ?_, fun u ⟨j₀, hj₀⟩ => ?_⟩
  · calc (m : ℝ) * δ - (m : ℝ) * r = ∑ _j : Fin m, (δ - r) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ layer1HatSum δ u := Finset.sum_le_sum fun j _ => by rw [hhat (u j)]; exact le_trans (by linarith [hu j]) (le_max_left _ _)
  · have hj₀_zero := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.2.1 (u j₀) hj₀
    unfold layer1HatSum
    rw [← Finset.add_sum_erase Finset.univ (fun j => reluHatWavelet δ (u j)) (Finset.mem_univ j₀), hj₀_zero, zero_add]
    calc ∑ j ∈ Finset.univ.erase j₀, reluHatWavelet δ (u j)
        ≤ ∑ _j ∈ Finset.univ.erase j₀, δ := Finset.sum_le_sum fun j _ => hhat_le (u j)
      _ = ((m : ℝ) - 1) * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j₀),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]

end
end
end Paper.Ch7HighDimPackets
