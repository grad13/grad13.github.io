module

public import Mathlib.Tactic
public import Paper.AntiLazy.RatchetMetric

/-!
# Paper.AntiLazy.UniversalTwoJetSecant — Universal 2-Jet Secant-Leak & Primal–Dual Area Pairing

Activation-universal discrete 1-jet / 2-jet decomposition and primal–dual bivector area algebra
(0 `sorry`, 0 `admit`, 0 MVT / 0 differentiability / 0 P10, standard 3 axioms only):
1. **Universal Activation 1-Jet Secant & Centered Even 2-Jet (`Prop 2.0`)**:
   `chordSecant`, `symSecant` (`symSecant_even_b` for arbitrary `σ`), `evenTwoJet`, sibling
   decomposition identities, and the parity-jet Gram wall contrast between `relu`
   (`evenTwoJet_relu`, `evenTwoJet_relu_zero`) and `Real.tanh`
   (`evenTwoJet_tanh_zero`, `evenTwoJet_tanh_closed_form`, `abs_evenTwoJet_tanh_le`).
2. **Universal Discrete 2-Jet Secant-Leak Decomposition (`Theorem 2.1`)**:
   `divTwoJet`, exact universal 2-jet bridge identity `universal_twojet_secant_diff`, smooth
   2-jet Lipschitz bound `abs_secant_diff_le_twojet_lip`, and `ReLU` discrete kink-crossing
   slab vanishing (`relu_secant_diff_zero_off_slab`) and global cap (`abs_relu_secant_diff_le_half`).
3. **Primal–Dual Bivector Area Pairing & Exact Shear-Invariance**:
   `areaPairing`, Binet–Cauchy / bivector inner product `areaPairing_eq_bivector_inner`,
   simultaneous primal + dual coarse-shear invariance `areaPairing_primal_dual_shear`, and
   primal–dual area Cauchy–Schwarz `areaPairing_sq_le_det_mul_det`.
4. **One-Step Contrast Pushforward & Ratchet Cocycle Assembly**:
   `sibling_step_pushforward_split` (`Δ((σ(z₁)-σ(z₂))/2) = s̄⁺ Δb + s̄⁻ Δa`) and
   `contrast_gram_cocycle_assembly` (`G' = A G Aᵀ + E` connecting upper-triangular column
   action `[c', s'] = [c, s] M + [rC, rF]` to lower-triangular `A = Mᵀ` congruence).
-/

namespace Paper.AntiLazy.UniversalTwoJetSecant

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Universal Activation 1-Jet Secant, Centered Even 2-Jet & Parity Contrast -/

/-- Exact 1-jet chord slope of `σ : ℝ → ℝ` with chosen diagonal slope `σ' : ℝ → ℝ`. -/
def chordSecant (σ σ' : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if u = v then σ' u else (σ v - σ u) / (v - u)

/-- Symmetric sibling 1-jet secant across `(a - b, a + b)`. -/
def symSecant (σ σ' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  chordSecant σ σ' (a - b) (a + b)

/-- Centered even 2-jet defect measuring deviation from the midpoint value `σ a`. -/
def evenTwoJet (σ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (σ (a + b) + σ (a - b)) / 2 - σ a

/-- Symmetry of the 1-jet chord secant in its endpoints. -/
lemma chordSecant_symm (σ σ' : ℝ → ℝ) (u v : ℝ) :
    chordSecant σ σ' u v = chordSecant σ σ' v u := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp [chordSecant, h, h']
    rw [show σ u - σ v = -(σ v - σ u) by ring, show u - v = -(v - u) by ring, neg_div_neg_eq]

/-- Fundamental finite-difference secant identity `chordSecant σ σ' u v * (v - u) = σ v - σ u`. -/
lemma chordSecant_mul_sub (σ σ' : ℝ → ℝ) (u v : ℝ) :
    chordSecant σ σ' u v * (v - u) = σ v - σ u := by
  by_cases h : u = v
  · subst h; simp
  · simp [chordSecant, h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

/-- `symSecant` is even in the sibling half-gap `b` for EVERY activation `σ` (zero oddness). -/
lemma symSecant_even_b (σ σ' : ℝ → ℝ) (a b : ℝ) :
    symSecant σ σ' a (-b) = symSecant σ σ' a b := by
  simp only [symSecant, sub_neg_eq_add, ← sub_eq_add_neg]
  exact chordSecant_symm σ σ' (a + b) (a - b)

/-- Exact 1-jet representation of the sibling difference `σ (a + b) - σ (a - b)`. -/
lemma sibling_diff_eq_symSecant (σ σ' : ℝ → ℝ) (a b : ℝ) :
    σ (a + b) - σ (a - b) = 2 * symSecant σ σ' a b * b := by
  calc σ (a + b) - σ (a - b)
      = chordSecant σ σ' (a - b) (a + b) * ((a + b) - (a - b)) :=
        (chordSecant_mul_sub σ σ' (a - b) (a + b)).symm
    _ = 2 * symSecant σ σ' a b * b := by unfold symSecant; ring

/-- Exact representation of the sibling average in terms of `evenTwoJet`. -/
lemma sibling_avg_eq_evenTwoJet (σ : ℝ → ℝ) (a b : ℝ) :
    (σ (a + b) + σ (a - b)) / 2 = σ a + evenTwoJet σ a b := by
  unfold evenTwoJet; ring

/-- Standard scalar `ReLU` activation `max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

private lemma relu_eq_add_abs_div_two (x : ℝ) : relu x = (x + |x|) / 2 := by
  unfold relu
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · rw [max_eq_right hx.le, abs_of_neg hx]; ring

private lemma abs_add_add_abs_sub (a b : ℝ) : |a + b| + |a - b| = 2 * max |a| |b| := by
  have h1 : 0 ≤ |a + b| + |a - b| := by positivity
  have h2 : 0 ≤ 2 * max |a| |b| := mul_nonneg (by norm_num) (le_trans (abs_nonneg a) (le_max_left _ _))
  refine (sq_eq_sq₀ h1 h2).mp ?_
  have hmul : |a + b| * |a - b| = |a ^ 2 - b ^ 2| := by
    rw [← abs_mul]; congr 1; ring
  have hsq : (|a + b| + |a - b|) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 + 2 * |a ^ 2 - b ^ 2| := by
    calc (|a + b| + |a - b|) ^ 2
        = |a + b| ^ 2 + 2 * (|a + b| * |a - b|) + |a - b| ^ 2 := by ring
      _ = (a + b) ^ 2 + 2 * |a ^ 2 - b ^ 2| + (a - b) ^ 2 := by rw [sq_abs, sq_abs, hmul]
      _ = 2 * a ^ 2 + 2 * b ^ 2 + 2 * |a ^ 2 - b ^ 2| := by ring
  rw [hsq]
  rcases le_or_gt |a| |b| with h | h
  · have hsq_le : a ^ 2 ≤ b ^ 2 := sq_le_sq.mpr h
    rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr hsq_le), mul_pow, sq_abs]; ring
  · have hsq_le : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr h.le
    rw [max_eq_left h.le, abs_of_nonneg (sub_nonneg.mpr hsq_le), mul_pow, sq_abs]; ring

/-- Exact closed form of the centered even 2-jet for `relu` across all `(a, b) ∈ ℝ²`. -/
theorem evenTwoJet_relu (a b : ℝ) :
    evenTwoJet relu a b = max (|b| - |a|) 0 / 2 := by
  have h : evenTwoJet relu a b = (max |a| |b| - |a|) / 2 := by
    unfold evenTwoJet
    rw [relu_eq_add_abs_div_two (a + b), relu_eq_add_abs_div_two (a - b), relu_eq_add_abs_div_two a]
    linarith [abs_add_add_abs_sub a b]
  rw [h]
  rcases le_or_gt |a| |b| with hab | hab
  · rw [max_eq_right hab, max_eq_left (sub_nonneg.mpr hab)]
  · rw [max_eq_left hab.le, max_eq_right (sub_nonpos.mpr hab.le), sub_self]

/-- At `a = 0`, `evenTwoJet relu 0 b = |b| / 2` injects linear common-mode rectification. -/
lemma evenTwoJet_relu_zero (b : ℝ) : evenTwoJet relu 0 b = |b| / 2 := by
  rw [evenTwoJet_relu, abs_zero, sub_zero, max_eq_left (abs_nonneg b)]

/-- At `a = 0`, `evenTwoJet Real.tanh 0 b = 0` vanishes identically. -/
lemma evenTwoJet_tanh_zero (b : ℝ) : evenTwoJet Real.tanh 0 b = 0 := by
  unfold evenTwoJet
  simp [Real.tanh_neg]

private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma tanh_add_eq (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have ha : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  have hden : 0 < 1 + Real.tanh a * Real.tanh b := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a + Real.tanh b)]
  have hcosh : Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ≠ 0 := by
    have h : Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b = Real.cosh (a + b) :=
      (Real.cosh_add a b).symm
    rw [h]; exact (Real.cosh_pos (a + b)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [ha, hb, hden.ne', hcosh]

private lemma tanh_sub_eq (a b : ℝ) :
    Real.tanh (a - b) = (Real.tanh a - Real.tanh b) / (1 - Real.tanh a * Real.tanh b) := by
  rw [sub_eq_add_neg, tanh_add_eq, Real.tanh_neg]; ring

/-- Pure hyperbolic closed form for `evenTwoJet Real.tanh` (zero MVT, zero derivatives). -/
theorem evenTwoJet_tanh_closed_form (a b : ℝ) :
    evenTwoJet Real.tanh a b =
      -(Real.tanh a * (1 - Real.tanh a ^ 2) * Real.tanh b ^ 2) /
        (1 - Real.tanh a ^ 2 * Real.tanh b ^ 2) := by
  unfold evenTwoJet
  rw [tanh_add_eq, tanh_sub_eq]
  have h1 : 0 < 1 + Real.tanh a * Real.tanh b := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a + Real.tanh b)]
  have h2 : 0 < 1 - Real.tanh a * Real.tanh b := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a - Real.tanh b)]
  have h3 : 0 < 1 - Real.tanh a ^ 2 * Real.tanh b ^ 2 := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a)]
  field_simp [h1.ne', h2.ne', h3.ne']
  ring

/-- Global algebraic bound: `|evenTwoJet Real.tanh a b| ≤ |Real.tanh a| * Real.tanh b ^ 2`. -/
theorem abs_evenTwoJet_tanh_le (a b : ℝ) :
    |evenTwoJet Real.tanh a b| ≤ |Real.tanh a| * Real.tanh b ^ 2 := by
  rw [evenTwoJet_tanh_closed_form]
  have ha : 0 < 1 - Real.tanh a ^ 2 := by linarith [tanh_sq_lt_one a]
  have hden : 0 < 1 - Real.tanh a ^ 2 * Real.tanh b ^ 2 := by
    nlinarith [tanh_sq_lt_one a, tanh_sq_lt_one b, sq_nonneg (Real.tanh a)]
  have hle : 1 - Real.tanh a ^ 2 ≤ 1 - Real.tanh a ^ 2 * Real.tanh b ^ 2 := by
    nlinarith [tanh_sq_lt_one b, sq_nonneg (Real.tanh a)]
  have hratio : (1 - Real.tanh a ^ 2) / (1 - Real.tanh a ^ 2 * Real.tanh b ^ 2) ≤ 1 :=
    (div_le_one hden).mpr hle
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos ha,
    abs_of_nonneg (sq_nonneg (Real.tanh b)), abs_of_pos hden]
  calc |Real.tanh a| * (1 - Real.tanh a ^ 2) * Real.tanh b ^ 2 /
        (1 - Real.tanh a ^ 2 * Real.tanh b ^ 2)
      = |Real.tanh a| * ((1 - Real.tanh a ^ 2) / (1 - Real.tanh a ^ 2 * Real.tanh b ^ 2)) *
          Real.tanh b ^ 2 := by ring
    _ ≤ |Real.tanh a| * 1 * Real.tanh b ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)) (sq_nonneg _)
    _ = |Real.tanh a| * Real.tanh b ^ 2 := by ring

/-! ## Section 2 — Universal Discrete 2-Jet Secant-Leak Decomposition (`Theorem 2.1`) -/

/-- Divided second difference (discrete 2-jet) on the chord secant `chordSecant σ σ'`. -/
def divTwoJet (σ σ' : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  if x = y then 0 else (chordSecant σ σ' x z - chordSecant σ σ' y z) / (x - y)

private lemma divTwoJet_mul_sub (σ σ' : ℝ → ℝ) (x y z : ℝ) :
    divTwoJet σ σ' x y z * (x - y) = chordSecant σ σ' x z - chordSecant σ σ' y z := by
  by_cases h : x = y
  · subst h; simp [divTwoJet]
  · simp [divTwoJet, h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

/-- **Exact Universal 2-Jet Bridge Identity (`Theorem 2.1(1)`)**:
for every `σ, σ'` and every `(a, b, a', b')`, the sibling secant asymmetry `sMinus` decomposes
linearly in `(b, b')` with exact discrete 2-jet coefficients (zero MVT). -/
theorem universal_twojet_secant_diff (σ σ' : ℝ → ℝ) (a b a' b' : ℝ) :
    let u1 := a + b
    let u2 := a - b
    let v1 := a' + b'
    let v2 := a' - b'
    (chordSecant σ σ' u1 v1 - chordSecant σ σ' u2 v2) / 2 =
      b * ((divTwoJet σ σ' u1 u2 v1 + divTwoJet σ σ' u1 u2 v2) / 2) +
        b' * ((divTwoJet σ σ' v1 v2 u1 + divTwoJet σ σ' v1 v2 u2) / 2) := by
  dsimp only
  symm
  calc b * ((divTwoJet σ σ' (a + b) (a - b) (a' + b') +
              divTwoJet σ σ' (a + b) (a - b) (a' - b')) / 2) +
        b' * ((divTwoJet σ σ' (a' + b') (a' - b') (a + b) +
              divTwoJet σ σ' (a' + b') (a' - b') (a - b)) / 2)
      = (divTwoJet σ σ' (a + b) (a - b) (a' + b') * (2 * b) +
          divTwoJet σ σ' (a + b) (a - b) (a' - b') * (2 * b) +
          divTwoJet σ σ' (a' + b') (a' - b') (a + b) * (2 * b') +
          divTwoJet σ σ' (a' + b') (a' - b') (a - b) * (2 * b')) / 4 := by ring
    _ = (divTwoJet σ σ' (a + b) (a - b) (a' + b') * ((a + b) - (a - b)) +
          divTwoJet σ σ' (a + b) (a - b) (a' - b') * ((a + b) - (a - b)) +
          divTwoJet σ σ' (a' + b') (a' - b') (a + b) * ((a' + b') - (a' - b')) +
          divTwoJet σ σ' (a' + b') (a' - b') (a - b) * ((a' + b') - (a' - b'))) / 4 := by
        rw [show (2 : ℝ) * b = (a + b) - (a - b) by ring,
            show (2 : ℝ) * b' = (a' + b') - (a' - b') by ring]
    _ = ((chordSecant σ σ' (a + b) (a' + b') - chordSecant σ σ' (a - b) (a' + b')) +
          (chordSecant σ σ' (a + b) (a' - b') - chordSecant σ σ' (a - b) (a' - b')) +
          (chordSecant σ σ' (a' + b') (a + b) - chordSecant σ σ' (a' - b') (a + b)) +
          (chordSecant σ σ' (a' + b') (a - b) - chordSecant σ σ' (a' - b') (a - b))) / 4 := by
        rw [divTwoJet_mul_sub, divTwoJet_mul_sub, divTwoJet_mul_sub, divTwoJet_mul_sub]
    _ = (chordSecant σ σ' (a + b) (a' + b') - chordSecant σ σ' (a - b) (a' - b')) / 2 := by
        rw [chordSecant_symm σ σ' (a' + b') (a + b), chordSecant_symm σ σ' (a' - b') (a + b),
            chordSecant_symm σ σ' (a' + b') (a - b), chordSecant_symm σ σ' (a' - b') (a - b)]
        ring

/-- **Smooth 2-Jet Lipschitz Corollary (`Theorem 2.1(2)`)**: if all four divided second
differences are bounded by `L2`, then `|sMinus| ≤ L2 * (|b| + |b'|)`. -/
theorem abs_secant_diff_le_twojet_lip (σ σ' : ℝ → ℝ) (a b a' b' L2 : ℝ)
    (_hL2 : 0 ≤ L2)
    (h1 : |divTwoJet σ σ' (a + b) (a - b) (a' + b')| ≤ L2)
    (h2 : |divTwoJet σ σ' (a + b) (a - b) (a' - b')| ≤ L2)
    (h3 : |divTwoJet σ σ' (a' + b') (a' - b') (a + b)| ≤ L2)
    (h4 : |divTwoJet σ σ' (a' + b') (a' - b') (a - b)| ≤ L2) :
    |(chordSecant σ σ' (a + b) (a' + b') - chordSecant σ σ' (a - b) (a' - b')) / 2| ≤
      L2 * (|b| + |b'|) := by
  rw [universal_twojet_secant_diff]
  have havg1 : |(divTwoJet σ σ' (a + b) (a - b) (a' + b') +
      divTwoJet σ σ' (a + b) (a - b) (a' - b')) / 2| ≤ L2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (divTwoJet σ σ' (a + b) (a - b) (a' + b'))
      (divTwoJet σ σ' (a + b) (a - b) (a' - b'))]
  have havg2 : |(divTwoJet σ σ' (a' + b') (a' - b') (a + b) +
      divTwoJet σ σ' (a' + b') (a' - b') (a - b)) / 2| ≤ L2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (divTwoJet σ σ' (a' + b') (a' - b') (a + b))
      (divTwoJet σ σ' (a' + b') (a' - b') (a - b))]
  calc |b * ((divTwoJet σ σ' (a + b) (a - b) (a' + b') +
              divTwoJet σ σ' (a + b) (a - b) (a' - b')) / 2) +
        b' * ((divTwoJet σ σ' (a' + b') (a' - b') (a + b) +
              divTwoJet σ σ' (a' + b') (a' - b') (a - b)) / 2)|
      ≤ |b * ((divTwoJet σ σ' (a + b) (a - b) (a' + b') +
               divTwoJet σ σ' (a + b) (a - b) (a' - b')) / 2)| +
        |b' * ((divTwoJet σ σ' (a' + b') (a' - b') (a + b) +
                divTwoJet σ σ' (a' + b') (a' - b') (a - b)) / 2)| := abs_add_le _ _
    _ = |b| * |(divTwoJet σ σ' (a + b) (a - b) (a' + b') +
               divTwoJet σ σ' (a + b) (a - b) (a' - b')) / 2| +
        |b'| * |(divTwoJet σ σ' (a' + b') (a' - b') (a + b) +
                divTwoJet σ σ' (a' + b') (a' - b') (a - b)) / 2| := by
        rw [abs_mul, abs_mul]
    _ ≤ |b| * L2 + |b'| * L2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left havg1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left havg2 (abs_nonneg _))
    _ = L2 * (|b| + |b'|) := by ring

/-- Subgradient slope `1_{x > 0}` for `relu`. -/
def reluDeriv (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

private lemma chordSecant_relu_eq_one_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    chordSecant relu reluDeriv u v = 1 := by
  by_cases h : u = v
  · subst h; simp [chordSecant, reluDeriv, hu]
  · simp [chordSecant, h, relu, max_eq_left hu.le, max_eq_left hv.le, sub_ne_zero.mpr (Ne.symm h)]

private lemma chordSecant_relu_eq_zero_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    chordSecant relu reluDeriv u v = 0 := by
  by_cases h : u = v
  · subst h; simp [chordSecant, reluDeriv, not_lt.mpr hu]
  · simp [chordSecant, h, relu, max_eq_right hu, max_eq_right hv]

/-- **`ReLU` Discrete Kink-Crossing Slab Vanishing**: outside the slab
`{|a| ≤ |b|} ∪ {|a'| ≤ |b'|} ∪ {a * a' ≤ 0}`, both sibling secants coincide identically. -/
theorem relu_secant_diff_zero_off_slab (a b a' b' : ℝ)
    (hb : |b| < |a|) (hb' : |b'| < |a'|) (haa' : 0 < a * a') :
    chordSecant relu reluDeriv (a + b) (a' + b') =
      chordSecant relu reluDeriv (a - b) (a' - b') := by
  rcases mul_pos_iff.mp haa' with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
  · rw [abs_of_pos ha] at hb
    rw [abs_of_pos ha'] at hb'
    have h1 := abs_lt.mp hb
    have h2 := abs_lt.mp hb'
    rw [chordSecant_relu_eq_one_of_pos (by linarith) (by linarith),
      chordSecant_relu_eq_one_of_pos (by linarith) (by linarith)]
  · rw [abs_of_neg ha] at hb
    rw [abs_of_neg ha'] at hb'
    have h1 := abs_lt.mp hb
    have h2 := abs_lt.mp hb'
    rw [chordSecant_relu_eq_zero_of_nonpos (by linarith) (by linarith),
      chordSecant_relu_eq_zero_of_nonpos (by linarith) (by linarith)]

private lemma relu_sub_bounds {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ relu y - relu x ∧ relu y - relu x ≤ y - x := by
  unfold relu
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 ≤ y := le_trans hx hxy
    rw [max_eq_left hx, max_eq_left hy]; constructor <;> linarith
  · rcases le_or_gt 0 y with hy | hy
    · rw [max_eq_right hx.le, max_eq_left hy]; constructor <;> linarith
    · rw [max_eq_right hx.le, max_eq_right hy.le]; constructor <;> linarith

/-- Everywhere on `ℝ²`, the `ReLU` chord secant lies in `[0, 1]`. -/
theorem chordSecant_relu_bounds (u v : ℝ) :
    0 ≤ chordSecant relu reluDeriv u v ∧ chordSecant relu reluDeriv u v ≤ 1 := by
  have hordered : ∀ x y : ℝ, x ≤ y →
      0 ≤ chordSecant relu reluDeriv x y ∧ chordSecant relu reluDeriv x y ≤ 1 := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq
      unfold chordSecant reluDeriv
      simp only [ite_true]
      split_ifs <;> norm_num
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      have hpos : 0 < y - x := sub_pos.mpr hlt
      obtain ⟨h0, h1⟩ := relu_sub_bounds hxy
      simp [chordSecant, heq]
      exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr h1⟩
  rcases le_total u v with h | h
  · exact hordered u v h
  · rw [chordSecant_symm]
    exact hordered v u h

/-- Global half-cap on the `ReLU` sibling secant difference across all `(u1, v1, u2, v2) ∈ ℝ⁴`. -/
theorem abs_relu_secant_diff_le_half (u1 v1 u2 v2 : ℝ) :
    |(chordSecant relu reluDeriv u1 v1 - chordSecant relu reluDeriv u2 v2) / 2| ≤ 1 / 2 := by
  have h1 := chordSecant_relu_bounds u1 v1
  have h2 := chordSecant_relu_bounds u2 v2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 3 — Primal–Dual Bivector Area Pairing & Exact Shear-Invariance -/

/-- Primal–dual bivector area pairing `𝒜_3 = ⟨v_C ∧ v_F, c ∧ s⟩ = det F_contrast`. -/
def areaPairing {m : ℕ} (vC vF c s : Fin m → ℝ) : ℝ :=
  (∑ j, vC j * c j) * (∑ j, vF j * s j) - (∑ j, vC j * s j) * (∑ j, vF j * c j)

/-- **Binet–Cauchy / Bivector Inner Product Identity**:
`areaPairing vC vF c s = (∑ i, ∑ j, (vC i * vF j - vC j * vF i) * (c i * s j - c j * s i)) / 2`. -/
theorem areaPairing_eq_bivector_inner {m : ℕ} (vC vF c s : Fin m → ℝ) :
    areaPairing vC vF c s =
      (∑ i, ∑ j, (vC i * vF j - vC j * vF i) * (c i * s j - c j * s i)) / 2 := by
  have hpt : ∀ i j : Fin m,
      (vC i * vF j - vC j * vF i) * (c i * s j - c j * s i) =
        ((vC i * c i) * (vF j * s j) + (vC j * c j) * (vF i * s i)) -
          ((vC i * s i) * (vF j * c j) + (vC j * s j) * (vF i * c i)) :=
    fun i j => by ring
  have h1 : (∑ i : Fin m, ∑ j : Fin m, (vC i * c i) * (vF j * s j)) =
      (∑ j, vC j * c j) * (∑ j, vF j * s j) := by
    rw [← Finset.sum_mul_sum]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, (vC j * c j) * (vF i * s i)) =
      (∑ j, vC j * c j) * (∑ j, vF j * s j) := by
    rw [Finset.sum_comm, ← Finset.sum_mul_sum]
  have h3 : (∑ i : Fin m, ∑ j : Fin m, (vC i * s i) * (vF j * c j)) =
      (∑ j, vC j * s j) * (∑ j, vF j * c j) := by
    rw [← Finset.sum_mul_sum]
  have h4 : (∑ i : Fin m, ∑ j : Fin m, (vC j * s j) * (vF i * c i)) =
      (∑ j, vC j * s j) * (∑ j, vF j * c j) := by
    rw [Finset.sum_comm, ← Finset.sum_mul_sum]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
  unfold areaPairing; ring

/-- **Simultaneous Primal + Dual Coarse-Shear Invariance**:
simultaneous primal coarse stretch/shear `(c, s) ↦ ((1 + α) c, β c + (1 + γ) s)` and dual
coarse stretch/shear `(vC, vF) ↦ ((1 + α') vC, β' vC + (1 + γ') vF)` scale `areaPairing` by
`(1 + α) * (1 + γ) * (1 + α') * (1 + γ')`, identically independent of BOTH `β` and `β'`. -/
theorem areaPairing_primal_dual_shear {m : ℕ} (vC vF c s : Fin m → ℝ)
    (α β γ α' β' γ' : ℝ) :
    areaPairing
      (fun i => (1 + α') * vC i)
      (fun i => β' * vC i + (1 + γ') * vF i)
      (fun i => (1 + α) * c i)
      (fun i => β * c i + (1 + γ) * s i) =
      (1 + α) * (1 + γ) * (1 + α') * (1 + γ') * areaPairing vC vF c s := by
  rw [areaPairing_eq_bivector_inner, areaPairing_eq_bivector_inner]
  have hpt : ∀ i j : Fin m,
      (((1 + α') * vC i) * (β' * vC j + (1 + γ') * vF j) -
          ((1 + α') * vC j) * (β' * vC i + (1 + γ') * vF i)) *
        (((1 + α) * c i) * (β * c j + (1 + γ) * s j) -
          ((1 + α) * c j) * (β * c i + (1 + γ) * s i)) =
        ((1 + α) * (1 + γ) * (1 + α') * (1 + γ')) *
          ((vC i * vF j - vC j * vF i) * (c i * s j - c j * s i)) :=
    fun i j => by ring
  simp_rw [hpt, ← Finset.mul_sum]
  ring

private lemma gram_det_eq_bivector_sq {m : ℕ} (u v : Fin m → ℝ) :
    (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 =
      (∑ i, ∑ j, (u i * v j - u j * v i) ^ 2) / 2 := by
  have h := areaPairing_eq_bivector_inner u v u v
  have hL : areaPairing u v u v = (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 := by
    unfold areaPairing
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (v i) (u i))]
    simp_rw [← sq]
  have hR : (∑ i : Fin m, ∑ j : Fin m, (u i * v j - u j * v i) * (u i * v j - u j * v i)) =
      ∑ i : Fin m, ∑ j : Fin m, (u i * v j - u j * v i) ^ 2 := by
    simp_rw [← sq]
  rw [hL, hR] at h
  exact h

/-- **Primal–Dual Area Cauchy–Schwarz**:
`𝒜_3² ≤ ‖v_C ∧ v_F‖² ‖c ∧ s‖² = det(Gram(v_C, v_F)) * det(Gram(c, s))`. -/
theorem areaPairing_sq_le_det_mul_det {m : ℕ} (vC vF c s : Fin m → ℝ) :
    areaPairing vC vF c s ^ 2 ≤
      ((∑ i, vC i ^ 2) * (∑ i, vF i ^ 2) - (∑ i, vC i * vF i) ^ 2) *
        ((∑ i, c i ^ 2) * (∑ i, s i ^ 2) - (∑ i, c i * s i) ^ 2) := by
  let A : Fin m × Fin m → ℝ := fun p => vC p.1 * vF p.2 - vC p.2 * vF p.1
  let B : Fin m × Fin m → ℝ := fun p => c p.1 * s p.2 - c p.2 * s p.1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m)) A B
  have hAB : areaPairing vC vF c s = (∑ p : Fin m × Fin m, A p * B p) / 2 := by
    rw [areaPairing_eq_bivector_inner, Fintype.sum_prod_type]
  have hAA : (∑ i, vC i ^ 2) * (∑ i, vF i ^ 2) - (∑ i, vC i * vF i) ^ 2 =
      (∑ p : Fin m × Fin m, A p ^ 2) / 2 := by
    rw [gram_det_eq_bivector_sq, Fintype.sum_prod_type]
  have hBB : (∑ i, c i ^ 2) * (∑ i, s i ^ 2) - (∑ i, c i * s i) ^ 2 =
      (∑ p : Fin m × Fin m, B p ^ 2) / 2 := by
    rw [gram_det_eq_bivector_sq, Fintype.sum_prod_type]
  rw [hAB, hAA, hBB, div_pow, div_mul_div_comm]
  norm_num
  exact div_le_div_of_nonneg_right hcs (by norm_num)

/-! ## Section 4 — One-Step Contrast Pushforward & Ratchet Cocycle Assembly -/

/-- **Exact Sibling One-Step Pushforward Split**:
Across one finite step `(u₁, u₂) = (a + b, a - b) ↦ (v₁, v₂) = (a⁺ + b⁺, a⁺ - b⁺)` with mean
1-jet secant `s̄⁺ = (S̄₁ + S̄₂)/2`, secant difference `s̄⁻ = (S̄₁ - S̄₂)/2`, `Δa = a⁺ - a`, and
`Δb = b⁺ - b`, the fine sibling half-difference increments by `s̄⁺ * Δb + s̄⁻ * Δa` and the
sibling average increments by `s̄⁺ * Δa + s̄⁻ * Δb`. -/
theorem sibling_step_pushforward_split (σ σ' : ℝ → ℝ) (a b a_next b_next : ℝ) :
    let u₁ := a + b
    let u₂ := a - b
    let v₁ := a_next + b_next
    let v₂ := a_next - b_next
    let s_plus := (chordSecant σ σ' u₁ v₁ + chordSecant σ σ' u₂ v₂) / 2
    let s_minus := (chordSecant σ σ' u₁ v₁ - chordSecant σ σ' u₂ v₂) / 2
    ((σ v₁ - σ v₂) / 2 - (σ u₁ - σ u₂) / 2 =
        s_plus * (b_next - b) + s_minus * (a_next - a)) ∧
      ((σ v₁ + σ v₂) / 2 - (σ u₁ + σ u₂) / 2 =
        s_plus * (a_next - a) + s_minus * (b_next - b)) := by
  dsimp only
  have h1 := chordSecant_mul_sub σ σ' (a + b) (a_next + b_next)
  have h2 := chordSecant_mul_sub σ σ' (a - b) (a_next - b_next)
  have hv1 : a_next + b_next - (a + b) = (a_next - a) + (b_next - b) := by ring
  have hv2 : a_next - b_next - (a - b) = (a_next - a) - (b_next - b) := by ring
  rw [hv1] at h1
  rw [hv2] at h2
  constructor <;> linarith

/-- Symmetric `2 × 2` additive defect tensor `E` assembled from 1-jet pushed-forward contrast
columns `(c_lin, s_lin)` and 2-jet / mini-batch residual vectors `(rC, rF)`. -/
def ratchetDefectVectors {m : ℕ} (c_lin s_lin rC rF : Fin m → ℝ) :
    Paper.AntiLazy.RatchetMetric.Sym2Metric where
  gCC := ∑ i : Fin m, (2 * c_lin i * rC i + rC i ^ 2)
  gCF := ∑ i : Fin m, (c_lin i * rF i + rC i * s_lin i + rC i * rF i)
  gFF := ∑ i : Fin m, (2 * s_lin i * rF i + rF i ^ 2)

/-- **Exact One-Step Discrete Ratchet Metric Cocycle Assembly (`G' = A G Aᵀ + E`)**:
When one finite step updates the contrast feature columns `[c', s'] = [c, s] M + [rC, rF]` with
upper-triangular column action `M = [[1 + α, β], [0, 1 + γ]]`, the contrast Gram metric transforms
by lower-triangular congruence `A = Mᵀ = [[1 + α, 0], [β, 1 + γ]]` plus `ratchetDefectVectors`. -/
theorem contrast_gram_cocycle_assembly {m : ℕ} (c s rC rF : Fin m → ℝ) (α β γ : ℝ) :
    let c_lin : Fin m → ℝ := fun i => (1 + α) * c i
    let s_lin : Fin m → ℝ := fun i => β * c i + (1 + γ) * s i
    let c' : Fin m → ℝ := fun i => c_lin i + rC i
    let s' : Fin m → ℝ := fun i => s_lin i + rF i
    Paper.AntiLazy.RatchetMetric.Sym2Metric.ofVectors c' s' =
      (Paper.AntiLazy.RatchetMetric.Sym2Metric.ofVectors c s).congruence (1 + α) 0 β (1 + γ) +
        ratchetDefectVectors c_lin s_lin rC rF := by
  dsimp only
  rw [Paper.AntiLazy.RatchetMetric.Sym2Metric.ofVectors_congruence]
  simp only [zero_mul, add_zero]
  ext
  · simp only [Paper.AntiLazy.RatchetMetric.Sym2Metric.ofVectors,
      Paper.AntiLazy.RatchetMetric.Sym2Metric.add_gCC, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Paper.AntiLazy.RatchetMetric.Sym2Metric.ofVectors,
      Paper.AntiLazy.RatchetMetric.Sym2Metric.add_gCF, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Paper.AntiLazy.RatchetMetric.Sym2Metric.ofVectors,
      Paper.AntiLazy.RatchetMetric.Sym2Metric.add_gFF, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end
end
end Paper.AntiLazy.UniversalTwoJetSecant
