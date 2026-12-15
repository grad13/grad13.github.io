module

public import Paper.Shared
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Paper.Ch2JetWavelets — Pillar 2: First-Order Symmetric Vanishing & 2nd-Jet Differential Mother Wavelets

Formalizes Pillar 2 of *Nonlinear Harmonic Analysis of Feature Learning*:
1. `theorem_2_1_first_order_symmetric_vanishing`:
   First-order directional derivatives of per-sample functions / losses at the coarse projection
   `θ_prev = P_{U_{s-1}} θ` along the next detail band `Π_s θ = bandProj U s.succ θ` vanish
   identically whenever `g_x ∈ U_{s-1}`, and `g_x ∈ U_{s-1}` holds automatically from symmetry
   invariance of `f_x` under any finite adjointable symmetry family fixing `θ_prev` whose Reynolds
   average projects into `U_{s-1}`.
2. `theorem_2_2_quartic_squared_truncation_and_converse` (with `nonsymmetric_quadratic_truncation_converse`):
   Symmetric vanishing upgrades function-space detail bounds to `|f_x θ_curr - f_x θ_prev| ≤ (1/2) L_H ‖Π_s θ‖²`
   and **quartic squared truncation accuracy** `(f_x θ_curr - f_x θ_prev)² ≤ (1/4) L_H² ‖Π_s θ‖⁴`,
   whereas breaking symmetry (`g_x θ₀ ∉ U_{s-1}`, `⟨g_x θ₀, Π_s θ⟩ = c ‖Π_s θ‖` with `c > 0`)
   incurs an unavoidable quadratic `Ω(‖Π_s θ‖²)` lower bound `(f_x(θ₀ + Π_s θ) - f_x θ₀)² ≥ (c²/4) ‖Π_s θ‖²`
   (witnessed concretely by a smooth `Real.tanh` unit).
3. `theorem_2_3_tanh_second_jet_mother_wavelet`:
   Exact 2nd-jet differential mother-wavelet expansion of a `k`-unit split block vs. coarse parent
   unit under zero-sum antisymmetric perturbations (`∑ δv_j = 0`, `∑ δw_j = 0`), elementary 1D
   cubic Taylor remainder `≤ (1/6) M₃ |h|³`, and concrete `Real.tanh` derivatives up to 3rd order
   with sharp uniform bounds `0 < tanhSlope z ≤ 1`, `|tanhD2 z| ≤ 1`, and `|tanhD3 z| ≤ 2`
   (attained at `z = 0`).
4. `theorem_2_4_relu_kink_haar_and_hat_wavelets`:
   Piecewise-linear `ReLU` kink wavelets at scale `δ > 0`: 2-branch antisymmetric Haar-ramp
   difference `reluRampWavelet` and 3-branch second-difference compactly supported hat/tent
   mother wavelet `reluHatWavelet δ z = max (δ - |z|) 0`.
5. `theorem_2_5_dirichlet_h1_orthogonality`:
   Exact Dirichlet `H^1` orthogonality of ridge wavelets (`ReLU` and `tanh`) along orthogonal
   parent directions for arbitrary finite probability weights `p`, exact piecewise Haar
   derivative of `reluHatWavelet`, and exact multi-scale dyadic Faber–Schauder / Haar
   Dirichlet `H^1` orthogonality (`intervalIntegral`).
6. `theorem_2_6_oblique_mixed_hessian_curvature_leak`:
   Exact 1D parity moments of `haarMotherWavelet δ` on `[-δ, δ]`, exact 2D parity cancellation
   through cubic order (all 9 monomials `1, u, v, u², v², u³, u²v, uv², v³` vanish identically),
   exact oblique mixed-Hessian curvature-leak identity `cosθ * δ⁴ * c₁₂`, and explicit
   `4 * M₄ * δ⁶` bound on 4th-order smooth remainders.
7. `theorem_2_7_tanh_oblique_leak_and_activation_dichotomy`:
   General cubic moment-characterization identity for arbitrary integrable derivative profiles
   `g` on `[-L, L]`, proving the two inverse failure modes of underperforming activations
   (`M₀ ≠ 0` DC-crosstalk obstruction, concretely witnessed by un-differenced `tanhSlope`, and
   even `M₀ = 0 ⇒ M₁ = 0` mixed-Hessian blindness), together with the exact smooth `tanh`
   2nd-jet oblique mixed-Hessian curvature-leak identity
   `cosθ * 4 * (Real.tanh L - L * tanhSlope L)² * c₁₂` (`> 0` for all `L > 0`) and `O(L⁶)`
   remainder bound.
-/

namespace Paper.Ch2JetWavelets

open Paper.Shared
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Elementary 1D Monotone-Calculus & `Real.tanh` Jet Primitives -/

private lemma abs_le_of_hasDerivAt_le {g g' B B' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ B' t)
    (hg0 : g 0 = 0) (hB0 : B 0 = 0) :
    |g 1| ≤ B 1 := by
  have hupper : g 1 ≤ B 1 := by
    let φ : ℝ → ℝ := fun t => B t - g t
    have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (B' t - g' t) t :=
      fun t ht => (hB t ht).sub (hg t ht)
    have hdiff : DifferentiableOn ℝ φ (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hφ t ht).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hdiff.continuousOn
      (hdiff.mono interior_subset) fun t ht => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hφ t ht').deriv]
        linarith [(abs_le.mp (hbound t ht')).2]
    have h01 : φ 0 ≤ φ 1 := hmono (by norm_num) (by norm_num) (by norm_num)
    dsimp [φ] at h01
    linarith
  have hlower : -B 1 ≤ g 1 := by
    let ψ : ℝ → ℝ := fun t => B t + g t
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (B' t + g' t) t :=
      fun t ht => (hB t ht).add (hg t ht)
    have hdiff : DifferentiableOn ℝ ψ (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hψ t ht).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hdiff.continuousOn
      (hdiff.mono interior_subset) fun t ht => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hψ t ht').deriv]
        linarith [(abs_le.mp (hbound t ht')).1]
    have h01 : ψ 0 ≤ ψ 1 := hmono (by norm_num) (by norm_num) (by norm_num)
    dsimp [ψ] at h01
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma hasDerivAt_linear (C t : ℝ) :
    HasDerivAt (fun τ : ℝ => C * τ) C t := by
  simpa using (hasDerivAt_id t).const_mul C

private lemma hasDerivAt_sq (t : ℝ) :
    HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
  have h1 : HasDerivAt (fun τ : ℝ => τ * τ) (1 * t + t * 1) t :=
    (hasDerivAt_id t).mul (hasDerivAt_id t)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with τ
  ring

private lemma hasDerivAt_cube (t : ℝ) :
    HasDerivAt (fun τ : ℝ => τ ^ 3) (3 * t ^ 2) t := by
  have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2 * τ) ((2 * t) * t + t ^ 2 * 1) t :=
    (hasDerivAt_sq t).mul (hasDerivAt_id t)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with τ
  ring

private lemma hasDerivAt_half_sq (C t : ℝ) :
    HasDerivAt (fun τ : ℝ => (1 / 2) * C * τ ^ 2) (C * t) t := by
  refine ((hasDerivAt_sq t).const_mul ((1 / 2) * C)).congr_deriv ?_
  ring

private lemma hasDerivAt_sixth_cube (C t : ℝ) :
    HasDerivAt (fun τ : ℝ => (1 / 6) * C * τ ^ 3) ((1 / 2) * C * t ^ 2) t := by
  refine ((hasDerivAt_cube t).const_mul ((1 / 6) * C)).congr_deriv ?_
  ring

private lemma lipschitz_of_abs_deriv_le {φ φ' : ℝ → ℝ} {M : ℝ}
    (hφ : ∀ z : ℝ, HasDerivAt φ (φ' z) z)
    (hM : ∀ z : ℝ, |φ' z| ≤ M) (a b : ℝ) :
    |φ b - φ a| ≤ M * |b - a| := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (φ' 0)) (hM 0)
  let g : ℝ → ℝ := fun t => φ (a + t * (b - a)) - φ a
  let g' : ℝ → ℝ := fun t => φ' (a + t * (b - a)) * (b - a)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have haff : HasDerivAt (fun τ : ℝ => a + τ * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    exact ((hφ (a + t * (b - a))).comp t haff).sub_const (φ a)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ M * |b - a| := by
    intro t _
    dsimp [g']
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have h1 := abs_le_of_hasDerivAt_le hg (fun t _ => hasDerivAt_linear (M * |b - a|) t)
    hbound (by simp [g]) (by simp)
  simpa [g] using h1

/-- Third derivative of `Real.tanh`:
`tanh'''(z) = -2 (1 - tanh² z)² + 4 tanh² z (1 - tanh² z)`. -/
def tanhD3 (z : ℝ) : ℝ :=
  -2 * (tanhSlope z) ^ 2 + 4 * (Real.tanh z) ^ 2 * tanhSlope z

/-- First derivative of `Real.tanh`: `(tanh)'(z) = tanhSlope z = 1 - tanh(z)²`. -/
lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh (tanhSlope z) z := by
  have hdef : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    ext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [hdef]
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc
  refine h.congr_deriv ?_
  have hsq : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  rw [tanhSlope, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]

/-- Uniform positivity and unit upper bound on `tanhSlope z = 1 - tanh(z)²`:
`0 < tanhSlope z ≤ 1`. -/
lemma tanhSlope_bounds (z : ℝ) : 0 < tanhSlope z ∧ tanhSlope z ≤ 1 := by
  constructor
  · rw [tanhSlope, Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh z := Real.cosh_pos z
    have hsq : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
    rw [div_pow, sub_pos, div_lt_one (sq_pos_of_pos hc)]
    linarith
  · unfold tanhSlope
    nlinarith [sq_nonneg (Real.tanh z)]

/-- Second derivative of `Real.tanh`: `(tanhSlope)'(z) = tanhD2 z = -2 tanh(z) tanhSlope(z)`. -/
lemma hasDerivAt_tanhSlope (z : ℝ) : HasDerivAt tanhSlope (tanhD2 z) z := by
  unfold tanhSlope
  have hsq : HasDerivAt (fun t : ℝ => (Real.tanh t) ^ 2)
      (2 * Real.tanh z * tanhSlope z) z := by
    have hmul := (hasDerivAt_tanh z).mul (hasDerivAt_tanh z)
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards with t
    simp only [Pi.mul_apply]
    ring
  refine ((hasDerivAt_const z (1 : ℝ)).sub hsq).congr_deriv ?_
  unfold tanhD2 tanhSlope
  ring

/-- Sharp uniform bound `|tanhD2 z| ≤ 1` on `ℝ`
(via the exact SOS identities `1 ± 2 t (1 - t²) = (t ± (1 - t²))² + t² (1 - t²)`). -/
lemma abs_tanhD2_le_one (z : ℝ) : |tanhD2 z| ≤ 1 := by
  have hslope_nn : 0 ≤ tanhSlope z := (tanhSlope_bounds z).1.le
  set t : ℝ := Real.tanh z
  have hs : tanhSlope z = 1 - t ^ 2 := rfl
  have hd2 : tanhD2 z = -2 * t * (1 - t ^ 2) := rfl
  have hprod_nn : 0 ≤ t ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg t) (hs ▸ hslope_nn)
  rw [hd2, abs_le]
  constructor
  · nlinarith [sq_nonneg (t - (1 - t ^ 2)), hprod_nn]
  · nlinarith [sq_nonneg (t + (1 - t ^ 2)), hprod_nn]

/-- Third derivative of `Real.tanh`: `(tanhD2)'(z) = tanhD3 z`. -/
lemma hasDerivAt_tanhD2 (z : ℝ) : HasDerivAt tanhD2 (tanhD3 z) z := by
  have hdef : tanhD2 = fun t : ℝ => (-2 * Real.tanh t) * tanhSlope t := rfl
  rw [hdef]
  have h1 : HasDerivAt (fun t : ℝ => -2 * Real.tanh t) (-2 * tanhSlope z) z :=
    (hasDerivAt_tanh z).const_mul (-2)
  refine (h1.mul (hasDerivAt_tanhSlope z)).congr_deriv ?_
  unfold tanhD3 tanhD2
  ring

/-- Sharp uniform bound `|tanhD3 z| ≤ 2` on `ℝ`, attained with equality `|tanhD3 0| = 2`. -/
lemma abs_tanhD3_le_two (z : ℝ) : |tanhD3 z| ≤ 2 := by
  have hslope := tanhSlope_bounds z
  set u : ℝ := (Real.tanh z) ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg (Real.tanh z)
  have hu_le : u ≤ 1 := by
    have : 0 < 1 - u := hslope.1
    linarith
  have hd3 : tanhD3 z = -2 * (1 - u) ^ 2 + 4 * u * (1 - u) := rfl
  rw [hd3, abs_le]
  constructor
  · have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu_nn (by linarith)
    nlinarith
  · nlinarith [sq_nonneg (u - 2 / 3)]

/-- Exact attainment of the third-derivative bound `|tanhD3 0| = 2` at the origin. -/
lemma abs_tanhD3_zero : |tanhD3 0| = 2 := by
  simp [tanhD3, tanhSlope]

/-! ## Section 1: First-Order Symmetric Vanishing Theorem (Theorem 2.1) -/

/-- Exact decomposition `bandProj U s.succ θ = P_{U_{s+1}} θ - P_{U_s} θ` and
`P_{U_s} θ + bandProj U s.succ θ = P_{U_{s+1}} θ`. -/
lemma bandProj_succ_eq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin K) (θ : E) :
    bandProj U s.succ θ =
      ((U s.succ).starProjection θ : E) - ((U s.castSucc).starProjection θ : E) :=
  rfl

/-- Adding the next detail band `bandProj U s.succ θ` to the coarse projection `θ_prev`
recovers `θ_curr`. -/
lemma starProjection_castSucc_add_bandProj_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin K) (θ : E) :
    ((U s.castSucc).starProjection θ : E) + bandProj U s.succ θ =
      ((U s.succ).starProjection θ : E) := by
  rw [bandProj_succ_eq_sub]
  abel

/-- Chain-rule cotangent fixation: if `f_x (S θ') = f_x θ'`, `S θ₀ = θ₀`, and `S_adj` is the
Hilbert adjoint of `S`, then `HasFDerivAt f_x (innerSL ℝ g_x) θ₀` forces `S_adj g_x = g_x`. -/
lemma gradient_cotangent_fix_of_symmetry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f_x : E → ℝ} {θ₀ g_x : E}
    (S S_adj : E →L[ℝ] E)
    (hadj : ∀ u v : E, inner ℝ (S u) v = inner ℝ u (S_adj v))
    (hsym : ∀ θ' : E, f_x (S θ') = f_x θ')
    (hfix : S θ₀ = θ₀)
    (hfderiv : HasFDerivAt f_x (innerSL ℝ g_x) θ₀) :
    S_adj g_x = g_x := by
  have hf_at_S : HasFDerivAt f_x (innerSL ℝ g_x) (S θ₀) := by
    rwa [hfix]
  have hcomp : HasFDerivAt (fun θ' : E => f_x (S θ')) ((innerSL ℝ g_x).comp S) θ₀ :=
    hf_at_S.comp θ₀ S.hasFDerivAt
  have hfn : (fun θ' : E => f_x (S θ')) = f_x := funext hsym
  rw [hfn] at hcomp
  have huniq : (innerSL ℝ g_x).comp S = innerSL ℝ g_x := hcomp.unique hfderiv
  have horth : ∀ u : E, inner ℝ (S_adj g_x - g_x) u = 0 := by
    intro u
    have hu := congrArg (fun L : E →L[ℝ] ℝ => L u) huniq
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hu
    have h1 : inner ℝ (S_adj g_x) u = inner ℝ g_x (S u) := by
      rw [real_inner_comm, ← hadj u g_x, real_inner_comm]
    rw [inner_sub_left, h1, hu, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (S_adj g_x - g_x)))

/-- **Theorem 2.1 (First-Order Symmetric Vanishing Theorem)**:
Let `U : Fin (K + 1) → Submodule ℝ E` be a monotone subspace filtration (`hmono : Monotone U`),
`s : Fin K`, `θ_prev := P_{U_{s}} θ`, `θ_curr := P_{U_{s+1}} θ`, and
`band_next := bandProj U s.succ θ = θ_curr - θ_prev`.
1. **Direct Subspace Equivariance Form**: Whenever `g_x ∈ U s.castSucc`,
   `inner ℝ g_x (bandProj U s.succ θ) = 0` and `(innerSL ℝ g_x) (bandProj U s.succ θ) = 0`
   identically.
2. **First-Principles Symmetry-Invariance Form**: If `f_x : E → ℝ` is invariant under a finite
   family `S : Fin M → (E →L[ℝ] E)` (`0 < M`) with Hilbert adjoints `S_adj : Fin M → (E →L[ℝ] E)`
   fixing `θ_prev` and whose Reynolds average `(1 / M) • ∑ m, S_adj m g_x` lies in `U s.castSucc`,
   then `HasFDerivAt f_x (innerSL ℝ g_x) θ_prev` **automatically** forces cotangent fixation
   `∀ m, S_adj m g_x = g_x`, subspace membership `g_x ∈ U s.castSucc`, and exact first-order
   detail vanishing `(innerSL ℝ g_x) (bandProj U s.succ θ) = 0` (`inner ℝ g_x band_next = 0`). -/
theorem theorem_2_1_first_order_symmetric_vanishing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin K) (θ : E) :
    let θ_prev : E := ((U s.castSucc).starProjection θ : E)
    let θ_curr : E := ((U s.succ).starProjection θ : E)
    let band_next : E := bandProj U s.succ θ
    (band_next = θ_curr - θ_prev) ∧
    (∀ g_x : E, g_x ∈ U s.castSucc →
      inner ℝ g_x band_next = 0 ∧ (innerSL ℝ g_x) band_next = 0) ∧
    (∀ {M : ℕ} (_hM : 0 < M) (f_x : E → ℝ) (g_x : E)
       (S S_adj : Fin M → (E →L[ℝ] E)),
       (∀ m u v, inner ℝ (S m u) v = inner ℝ u (S_adj m v)) →
       (∀ m θ', f_x (S m θ') = f_x θ') →
       (∀ m, S m θ_prev = θ_prev) →
       ((1 / (M : ℝ)) • ∑ m : Fin M, S_adj m g_x) ∈ U s.castSucc →
       HasFDerivAt f_x (innerSL ℝ g_x) θ_prev →
       (∀ m : Fin M, S_adj m g_x = g_x) ∧
       g_x ∈ U s.castSucc ∧
       inner ℝ g_x band_next = 0 ∧
       (innerSL ℝ g_x) band_next = 0) := by
  intro θ_prev θ_curr band_next
  refine ⟨rfl, ?_, ?_⟩
  · intro g_x hg
    have horth : inner ℝ g_x band_next = 0 :=
      bandProj_succ_orth_of_mem U hmono s g_x θ hg
    exact ⟨horth, by simpa only [innerSL_apply_apply] using horth⟩
  · intro M hM f_x g_x S S_adj hadj hsym hfix hreynolds hfderiv
    have hcot : ∀ m : Fin M, S_adj m g_x = g_x := fun m =>
      gradient_cotangent_fix_of_symmetry (S m) (S_adj m) (hadj m) (hsym m) (hfix m) hfderiv
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    have havg_eq : ((1 / (M : ℝ)) • ∑ m : Fin M, S_adj m g_x) = g_x := by
      have hconst : (∑ m : Fin M, S_adj m g_x) = ∑ _m : Fin M, g_x :=
        Finset.sum_congr rfl fun m _ => hcot m
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hM_ne, one_smul]
    have hg_mem : g_x ∈ U s.castSucc := havg_eq ▸ hreynolds
    have horth : inner ℝ g_x band_next = 0 :=
      bandProj_succ_orth_of_mem U hmono s g_x θ hg_mem
    exact ⟨hcot, hg_mem, horth, by simpa only [innerSL_apply_apply] using horth⟩

/-! ## Section 2: Quartic `O(‖Π_s θ‖⁴)` Squared Truncation & Non-Symmetric Converse (Theorem 2.2) -/

/-- General 1D segment first-order Taylor remainder bound in any real inner product space `E`
(proved purely via `monotoneOn_of_deriv_nonneg`, zero Bochner integration):
`|f_x (θ₀ + δ) - f_x θ₀ - ⟨g_x θ₀, δ⟩| ≤ (1 / 2) L_H ‖δ‖²`. -/
lemma first_order_taylor_segment_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f_x : E → ℝ) (g_x : E → E) (θ₀ δ : E) (L_H : ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => f_x (θ₀ + τ • δ)) (inner ℝ (g_x (θ₀ + t • δ)) δ) t)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ₀ + t • δ) - g_x θ₀‖ ≤ L_H * (t * ‖δ‖)) :
    |f_x (θ₀ + δ) - f_x θ₀ - inner ℝ (g_x θ₀) δ| ≤ (1 / 2) * L_H * ‖δ‖ ^ 2 := by
  let g : ℝ → ℝ := fun τ => f_x (θ₀ + τ • δ) - f_x θ₀ - τ * inner ℝ (g_x θ₀) δ
  let g' : ℝ → ℝ := fun t => inner ℝ (g_x (θ₀ + t • δ) - g_x θ₀) δ
  let B : ℝ → ℝ := fun τ => (1 / 2) * (L_H * ‖δ‖ ^ 2) * τ ^ 2
  let B' : ℝ → ℝ := fun t => (L_H * ‖δ‖ ^ 2) * t
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := (hderiv t ht).sub_const (f_x θ₀)
    have h2 : HasDerivAt (fun τ : ℝ => τ * inner ℝ (g_x θ₀) δ) (inner ℝ (g_x θ₀) δ) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (g_x θ₀) δ)
    refine (h1.sub h2).congr_deriv ?_
    dsimp [g']
    rw [inner_sub_left]
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t :=
    fun t _ => hasDerivAt_half_sq (L_H * ‖δ‖ ^ 2) t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ B' t := by
    intro t ht
    dsimp [g', B']
    calc
      |inner ℝ (g_x (θ₀ + t • δ) - g_x θ₀) δ|
        ≤ ‖g_x (θ₀ + t • δ) - g_x θ₀‖ * ‖δ‖ := abs_real_inner_le_norm _ _
      _ ≤ (L_H * (t * ‖δ‖)) * ‖δ‖ := mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg δ)
      _ = (L_H * ‖δ‖ ^ 2) * t := by ring
  have hres := abs_le_of_hasDerivAt_le hg hB hbound (by simp [g]) (by simp [B])
  have h1 : g 1 = f_x (θ₀ + δ) - f_x θ₀ - inner ℝ (g_x θ₀) δ := by
    simp [g]
  have hB1 : B 1 = (1 / 2) * L_H * ‖δ‖ ^ 2 := by
    dsimp [B]; ring
  rwa [h1, hB1] at hres

/-- **Sharp Non-Symmetric Quadratic Truncation Converse** (`nonsymmetric_quadratic_truncation_converse`):
1. **General Non-Symmetric Lower Bound**: Whenever `g_x θ₀` fails symmetric vanishing along `band_next`
   with `inner ℝ (g_x θ₀) band_next = c * ‖band_next‖` (`c > 0`) and `L_H * ‖band_next‖ ≤ c`, any function
   `f_x` with `L_H`-Lipschitz gradient along `[θ₀, θ₀ + band_next]` incurs at least quadratic squared
   error `(f_x (θ₀ + band_next) - f_x θ₀) ^ 2 ≥ (c ^ 2 / 4) * ‖band_next‖ ^ 2`.
2. **Concrete Smooth `Real.tanh` Witness**: For every non-zero detail band
   `band_next = bandProj U s.succ θ ≠ 0` and every `c > 0`, there exist an explicit smooth `Real.tanh`
   function `f_x : E → ℝ`, gradient field `g_x : E → E`, and base point `θ₀ : E` such that:
   - `∀ θ', HasFDerivAt f_x (innerSL ℝ (g_x θ')) θ'`,
   - `∀ θ₁ θ₂, ‖g_x θ₁ - g_x θ₂‖ ≤ c * ‖θ₁ - θ₂‖`,
   - `g_x θ₀ ∉ U s.castSucc` and `inner ℝ (g_x θ₀) band_next = c * ‖band_next‖`, and
   - whenever `‖band_next‖ ≤ 1`, `(f_x (θ₀ + band_next) - f_x θ₀) ^ 2 ≥ (c ^ 2 / 4) * ‖band_next‖ ^ 2`
     (strictly ruling out `O(‖Π_s θ‖⁴)` squared truncation without symmetry vanishing). -/
theorem nonsymmetric_quadratic_truncation_converse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin K) (θ : E) :
    let band_next : E := bandProj U s.succ θ
    (∀ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E) (c L_H : ℝ),
      0 < c → 0 ≤ L_H → L_H * ‖band_next‖ ≤ c →
      inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => f_x (θ₀ + τ • band_next))
          (inner ℝ (g_x (θ₀ + t • band_next)) band_next) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ₀ + t • band_next) - g_x θ₀‖ ≤ L_H * (t * ‖band_next‖)) →
      (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2) ∧
    (∀ {c : ℝ}, 0 < c → band_next ≠ 0 →
      ∃ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E),
        (∀ θ' : E, HasFDerivAt f_x (innerSL ℝ (g_x θ')) θ') ∧
        (∀ θ₁ θ₂ : E, ‖g_x θ₁ - g_x θ₂‖ ≤ c * ‖θ₁ - θ₂‖) ∧
        g_x θ₀ ∉ U s.castSucc ∧
        inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ ∧
        (‖band_next‖ ≤ 1 →
          (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2)) := by
  intro band_next
  have hgen : ∀ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E) (c L_H : ℝ),
      0 < c → 0 ≤ L_H → L_H * ‖band_next‖ ≤ c →
      inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => f_x (θ₀ + τ • band_next))
          (inner ℝ (g_x (θ₀ + t • band_next)) band_next) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ₀ + t • band_next) - g_x θ₀‖ ≤ L_H * (t * ‖band_next‖)) →
      (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2 := by
    intro f_x g_x θ₀ c L_H hc _hLH hsmall hlin hderiv hlip
    have hrem := first_order_taylor_segment_bound f_x g_x θ₀ band_next L_H hderiv hlip
    rw [hlin] at hrem
    have hquad_le : (1 / 2) * L_H * ‖band_next‖ ^ 2 ≤ (c / 2) * ‖band_next‖ := by
      have h1 : (L_H * ‖band_next‖) * ‖band_next‖ ≤ c * ‖band_next‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg band_next)
      linarith
    have hlow : (c / 2) * ‖band_next‖ ≤ f_x (θ₀ + band_next) - f_x θ₀ := by
      have h1 := (abs_le.mp hrem).1
      linarith
    have hnn : 0 ≤ (c / 2) * ‖band_next‖ := by
      positivity
    nlinarith
  refine ⟨hgen, ?_⟩
  intro c hc hband_ne
  have hband_pos : 0 < ‖band_next‖ := norm_pos_iff.mpr hband_ne
  have hband_norm_ne : ‖band_next‖ ≠ 0 := hband_pos.ne'
  let u : E := (‖band_next‖⁻¹) • band_next
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hband_norm_ne]
  have hu_inner : inner ℝ u band_next = ‖band_next‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hband_norm_ne]
  let f_x : E → ℝ := fun θ' => c * Real.tanh (inner ℝ u θ')
  let g_x : E → E := fun θ' => (c * tanhSlope (inner ℝ u θ')) • u
  refine ⟨f_x, g_x, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ'
    have hlin_u : HasFDerivAt (fun w : E => inner ℝ u w) (innerSL ℝ u) θ' := by
      have hfn_u : (fun w : E => inner ℝ u w) = ⇑(innerSL ℝ u) := by
        ext w; simp only [innerSL_apply_apply]
      rw [hfn_u]
      exact (innerSL ℝ u).hasFDerivAt
    have h1d : HasDerivAt (fun z : ℝ => c * Real.tanh z) (c * tanhSlope (inner ℝ u θ'))
        (inner ℝ u θ') :=
      (hasDerivAt_tanh (inner ℝ u θ')).const_mul c
    have hcomp := h1d.comp_hasFDerivAt θ' hlin_u
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, innerSL_apply_apply, g_x,
      real_inner_smul_left, smul_eq_mul]
  · intro θ₁ θ₂
    have hsub : g_x θ₁ - g_x θ₂ =
        (c * (tanhSlope (inner ℝ u θ₁) - tanhSlope (inner ℝ u θ₂))) • u := by
      dsimp [g_x]
      rw [mul_sub, sub_smul]
    rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    have hlip_slope : |tanhSlope (inner ℝ u θ₁) - tanhSlope (inner ℝ u θ₂)| ≤
        1 * |inner ℝ u θ₁ - inner ℝ u θ₂| :=
      lipschitz_of_abs_deriv_le hasDerivAt_tanhSlope abs_tanhD2_le_one _ _
    have hinner_diff : |inner ℝ u θ₁ - inner ℝ u θ₂| ≤ ‖θ₁ - θ₂‖ := by
      rw [← inner_sub_right]
      calc
        |inner ℝ u (θ₁ - θ₂)| ≤ ‖u‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm _ _
        _ = ‖θ₁ - θ₂‖ := by rw [hu_norm, one_mul]
    nlinarith
  · intro hmem
    have horth : inner ℝ (g_x 0) band_next = 0 :=
      bandProj_succ_orth_of_mem U hmono s (g_x 0) θ hmem
    have hval : inner ℝ (g_x 0) band_next = c * ‖band_next‖ := by
      simp only [g_x, inner_zero_right, Real.tanh_zero, tanhSlope, sq, mul_zero, sub_zero,
        mul_one, real_inner_smul_left, hu_inner]
    have hpos : 0 < c * ‖band_next‖ := mul_pos hc hband_pos
    linarith
  · simp only [g_x, inner_zero_right, Real.tanh_zero, tanhSlope, sq, mul_zero, sub_zero,
      mul_one, real_inner_smul_left, hu_inner]
  · intro hband_le
    refine hgen f_x g_x 0 c c hc hc.le (by nlinarith) ?_ ?_ ?_
    · simp only [g_x, inner_zero_right, Real.tanh_zero, tanhSlope, sq, mul_zero, sub_zero,
        mul_one, real_inner_smul_left, hu_inner]
    · intro t _
      have hseg : (fun τ : ℝ => f_x ((0 : E) + τ • band_next)) =
          fun τ : ℝ => c * Real.tanh (τ * ‖band_next‖) := by
        ext τ
        simp only [f_x, zero_add, inner_smul_right, hu_inner]
      rw [hseg]
      have haff : HasDerivAt (fun τ : ℝ => τ * ‖band_next‖) ‖band_next‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖band_next‖
      refine (((hasDerivAt_tanh (t * ‖band_next‖)).const_mul c).comp t haff).congr_deriv ?_
      simp only [g_x, zero_add, inner_smul_right, real_inner_smul_left, hu_inner]
    · intro t ht
      have hsub : g_x ((0 : E) + t • band_next) - g_x 0 =
          (c * (tanhSlope (inner ℝ u (t • band_next)) - tanhSlope (inner ℝ u 0))) • u := by
        dsimp [g_x]
        rw [zero_add, mul_sub, sub_smul]
      rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      have hlip_slope :=
        lipschitz_of_abs_deriv_le hasDerivAt_tanhSlope abs_tanhD2_le_one
          (inner ℝ u 0) (inner ℝ u (t • band_next))
      have hdiff : |inner ℝ u (t • band_next) - inner ℝ u 0| = t * ‖band_next‖ := by
        rw [inner_zero_right, sub_zero, inner_smul_right, hu_inner, abs_mul,
          abs_of_nonneg ht.1, abs_of_pos hband_pos]
      nlinarith

/-- **Theorem 2.2 (Quartic `O(‖Π_s θ‖⁴)` Squared Truncation Accuracy & Non-Symmetric Quadratic Converse)**:
Along the segment `[θ_prev, θ_curr]` (`θ_curr = θ_prev + band_next`, `band_next = bandProj U s.succ θ`):
1. **Quadratic Function-Detail Bound**: Under `g_x θ_prev ∈ U s.castSucc` and `L_H`-Lipschitz
   gradient (`0 ≤ L_H`),
   `|f_x θ_curr - f_x θ_prev| ≤ (1 / 2) * L_H * ‖bandProj U s.succ θ‖ ^ 2`.
2. **Quartic Squared Truncation Bound**:
   `(f_x θ_curr - f_x θ_prev) ^ 2 ≤ (1 / 4) * L_H ^ 2 * ‖bandProj U s.succ θ‖ ^ 4`.
3. **Sharp Non-Symmetric Quadratic Converse**: Without symmetric vanishing (`g_x θ₀ ∉ U s.castSucc`,
   `inner ℝ (g_x θ₀) band_next = c * ‖band_next‖` with `c > 0`), the squared truncation error is bounded
   below by `(c ^ 2 / 4) * ‖band_next‖ ^ 2` for small `‖band_next‖` (and realized by an explicit smooth
   `Real.tanh` witness whenever `band_next ≠ 0`). -/
theorem theorem_2_2_quartic_squared_truncation_and_converse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin K) (θ : E) :
    let θ_prev : E := ((U s.castSucc).starProjection θ : E)
    let θ_curr : E := ((U s.succ).starProjection θ : E)
    let band_next : E := bandProj U s.succ θ
    (∀ (f_x : E → ℝ) (g_x : E → E) (L_H : ℝ),
      0 ≤ L_H →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => f_x (θ_prev + τ • band_next))
          (inner ℝ (g_x (θ_prev + t • band_next)) band_next) t) →
      g_x θ_prev ∈ U s.castSucc →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ_prev + t • band_next) - g_x θ_prev‖ ≤ L_H * (t * ‖band_next‖)) →
      |f_x θ_curr - f_x θ_prev| ≤ (1 / 2) * L_H * ‖band_next‖ ^ 2 ∧
      (f_x θ_curr - f_x θ_prev) ^ 2 ≤ (1 / 4) * L_H ^ 2 * ‖band_next‖ ^ 4) ∧
    (∀ {c : ℝ}, 0 < c → band_next ≠ 0 →
      ∃ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E),
        (∀ θ' : E, HasFDerivAt f_x (innerSL ℝ (g_x θ')) θ') ∧
        (∀ θ₁ θ₂ : E, ‖g_x θ₁ - g_x θ₂‖ ≤ c * ‖θ₁ - θ₂‖) ∧
        g_x θ₀ ∉ U s.castSucc ∧
        inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ ∧
        (‖band_next‖ ≤ 1 →
          (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2)) := by
  intro θ_prev θ_curr band_next
  refine ⟨?_, (nonsymmetric_quadratic_truncation_converse U hmono s θ).2⟩
  intro f_x g_x L_H hLH hderiv hsym hlip
  have hvanish : inner ℝ (g_x θ_prev) band_next = 0 :=
    bandProj_succ_orth_of_mem U hmono s (g_x θ_prev) θ hsym
  have hadd : θ_prev + band_next = θ_curr :=
    starProjection_castSucc_add_bandProj_succ U s θ
  have habs : |f_x θ_curr - f_x θ_prev| ≤ (1 / 2) * L_H * ‖band_next‖ ^ 2 := by
    have h1 := first_order_taylor_segment_bound f_x g_x θ_prev band_next L_H hderiv hlip
    rwa [hadd, hvanish, sub_zero] at h1
  refine ⟨habs, ?_⟩
  have hB_nn : 0 ≤ (1 / 2) * L_H * ‖band_next‖ ^ 2 := by positivity
  have hbounds := abs_le.mp habs
  nlinarith

/-! ## Section 3: Explicit 2nd-Jet Differential Mother-Wavelet Expansion (Theorem 2.3) -/

/-- Coarse parent unit `F_coarse(x) = v_bar * σ(⟨w_bar, x⟩)`. -/
def coarseUnit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (σ : ℝ → ℝ) (v_bar : ℝ) (w_bar x : X) : ℝ :=
  v_bar * σ (inner ℝ w_bar x)

/-- Split `k`-unit smooth block `F_split(x) = ∑ j : Fin k, (v_bar / k + δv_j) * σ(⟨w_bar + δw_j, x⟩)`. -/
def splitBlock {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_bar : ℝ) (w_bar : X)
    (δv : Fin k → ℝ) (δw : Fin k → X) (x : X) : ℝ :=
  ∑ j : Fin k, (v_bar / (k : ℝ) + δv j) * σ (inner ℝ (w_bar + δw j) x)

/-- Explicit 2nd-jet differential mother wavelet:
`σ'(⟨w_bar, x⟩) ∑_j δv_j ⟨δw_j, x⟩ + (v_bar / (2 k)) σ''(⟨w_bar, x⟩) ∑_j ⟨δw_j, x⟩²`. -/
def secondJetWavelet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ' σ'' : ℝ → ℝ) (v_bar : ℝ) (w_bar : X)
    (δv : Fin k → ℝ) (δw : Fin k → X) (x : X) : ℝ :=
  σ' (inner ℝ w_bar x) * (∑ j : Fin k, δv j * inner ℝ (δw j) x) +
    (v_bar / (2 * (k : ℝ))) * σ'' (inner ℝ w_bar x) *
      (∑ j : Fin k, (inner ℝ (δw j) x) ^ 2)

/-- Elementary 1D 1st-order Taylor remainder bound under bounded second derivative `|σ'' z| ≤ M₂`:
`|σ (z₀ + h) - (σ z₀ + σ' z₀ * h)| ≤ (1 / 2) * M₂ * |h| ^ 2`. -/
lemma taylor_first_order_remainder_bound
    {σ σ' σ'' : ℝ → ℝ} {M₂ : ℝ}
    (hσ : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z : ℝ, HasDerivAt σ' (σ'' z) z)
    (hM₂ : ∀ z : ℝ, |σ'' z| ≤ M₂) (z₀ h : ℝ) :
    |σ (z₀ + h) - (σ z₀ + σ' z₀ * h)| ≤ (1 / 2) * M₂ * |h| ^ 2 := by
  let e₁ : ℝ → ℝ := fun t => σ (z₀ + t * h) - (σ z₀ + σ' z₀ * (t * h))
  let e₁' : ℝ → ℝ := fun t => (σ' (z₀ + t * h) - σ' z₀) * h
  let B : ℝ → ℝ := fun t => (1 / 2) * (M₂ * |h| ^ 2) * t ^ 2
  let B' : ℝ → ℝ := fun t => (M₂ * |h| ^ 2) * t
  have he₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e₁ (e₁' t) t := by
    intro t _
    have haff : HasDerivAt (fun τ : ℝ => z₀ + τ * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add z₀
    have h1 := (hσ (z₀ + t * h)).comp t haff
    have h2 : HasDerivAt (fun τ : ℝ => σ z₀ + σ' z₀ * (τ * h)) (σ' z₀ * h) t := by
      have hlin : HasDerivAt (fun τ : ℝ => τ * (σ' z₀ * h)) (σ' z₀ * h) t := by
        simpa using (hasDerivAt_id t).mul_const (σ' z₀ * h)
      refine (hlin.const_add (σ z₀)).congr_of_eventuallyEq ?_
      filter_upwards with τ
      ring
    refine (h1.sub h2).congr_deriv ?_
    dsimp [e₁']
    ring
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t :=
    fun t _ => hasDerivAt_half_sq (M₂ * |h| ^ 2) t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |e₁' t| ≤ B' t := by
    intro t ht
    dsimp [e₁', B']
    rw [abs_mul]
    have hlip := lipschitz_of_abs_deriv_le hσ' hM₂ z₀ (z₀ + t * h)
    have hdiff : |(z₀ + t * h) - z₀| = t * |h| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    rw [hdiff] at hlip
    calc
      |σ' (z₀ + t * h) - σ' z₀| * |h| ≤ (M₂ * (t * |h|)) * |h| :=
        mul_le_mul_of_nonneg_right hlip (abs_nonneg h)
      _ = (M₂ * |h| ^ 2) * t := by ring
  have hres := abs_le_of_hasDerivAt_le he₁ hB hbound (by simp [e₁]) (by simp [B])
  have h1 : e₁ 1 = σ (z₀ + h) - (σ z₀ + σ' z₀ * h) := by simp [e₁]
  have hB1 : B 1 = (1 / 2) * M₂ * |h| ^ 2 := by dsimp [B]; ring
  rwa [h1, hB1] at hres

/-- Elementary 1D 2nd-order Taylor remainder bound under `M₃`-Lipschitz second derivative
`∀ a b, |σ'' b - σ'' a| ≤ M₃ * |b - a|` (zero Bochner integration):
`|σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤ (1 / 6) * M₃ * |h| ^ 3`. -/
lemma taylor_second_order_remainder_bound
    {σ σ' σ'' : ℝ → ℝ} {M₃ : ℝ}
    (hσ : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z : ℝ, HasDerivAt σ' (σ'' z) z)
    (hM₃ : ∀ a b : ℝ, |σ'' b - σ'' a| ≤ M₃ * |b - a|) (z₀ h : ℝ) :
    |σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤
      (1 / 6) * M₃ * |h| ^ 3 := by
  -- Step 1: 1st-order remainder on σ' gives |σ'(z₀ + u) - σ' z₀ - σ'' z₀ * u| ≤ (1/2) M₃ |u|²
  have hσ'_rem : ∀ u : ℝ,
      |σ' (z₀ + u) - σ' z₀ - σ'' z₀ * u| ≤ (1 / 2) * M₃ * |u| ^ 2 := by
    intro u
    let d₁ : ℝ → ℝ := fun s => σ' (z₀ + s * u) - σ' z₀ - σ'' z₀ * (s * u)
    let d₁' : ℝ → ℝ := fun s => (σ'' (z₀ + s * u) - σ'' z₀) * u
    let Q : ℝ → ℝ := fun s => (1 / 2) * (M₃ * |u| ^ 2) * s ^ 2
    let Q' : ℝ → ℝ := fun s => (M₃ * |u| ^ 2) * s
    have hd₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt d₁ (d₁' s) s := by
      intro s _
      have haff : HasDerivAt (fun τ : ℝ => z₀ + τ * u) u s := by
        simpa using ((hasDerivAt_id s).mul_const u).const_add z₀
      have h1 := ((hσ' (z₀ + s * u)).comp s haff).sub_const (σ' z₀)
      have h2 : HasDerivAt (fun τ : ℝ => σ'' z₀ * (τ * u)) (σ'' z₀ * u) s := by
        have hlin : HasDerivAt (fun τ : ℝ => τ * (σ'' z₀ * u)) (σ'' z₀ * u) s := by
          simpa using (hasDerivAt_id s).mul_const (σ'' z₀ * u)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards with τ
        ring
      refine (h1.sub h2).congr_deriv ?_
      dsimp [d₁']
      ring
    have hQ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q' s) s :=
      fun s _ => hasDerivAt_half_sq (M₃ * |u| ^ 2) s
    have hQbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |d₁' s| ≤ Q' s := by
      intro s hs
      dsimp [d₁', Q']
      rw [abs_mul]
      have hlip := hM₃ z₀ (z₀ + s * u)
      have hdiff : |(z₀ + s * u) - z₀| = s * |u| := by
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      rw [hdiff] at hlip
      calc
        |σ'' (z₀ + s * u) - σ'' z₀| * |u| ≤ (M₃ * (s * |u|)) * |u| :=
          mul_le_mul_of_nonneg_right hlip (abs_nonneg u)
        _ = (M₃ * |u| ^ 2) * s := by ring
    have hres := abs_le_of_hasDerivAt_le hd₁ hQ hQbound (by simp [d₁]) (by simp [Q])
    have hd1_val : d₁ 1 = σ' (z₀ + u) - σ' z₀ - σ'' z₀ * u := by simp [d₁]
    have hQ1_val : Q 1 = (1 / 2) * M₃ * |u| ^ 2 := by dsimp [Q]; ring
    rwa [hd1_val, hQ1_val] at hres
  -- Step 2: Integrate along t ↦ z₀ + t * h against (1/6) M₃ |h|³ t³
  let e₂ : ℝ → ℝ :=
    fun t => σ (z₀ + t * h) - (σ z₀ + σ' z₀ * (t * h) + (1 / 2) * σ'' z₀ * (t * h) ^ 2)
  let e₂' : ℝ → ℝ :=
    fun t => (σ' (z₀ + t * h) - σ' z₀ - σ'' z₀ * (t * h)) * h
  let B : ℝ → ℝ := fun t => (1 / 6) * (M₃ * |h| ^ 3) * t ^ 3
  let B' : ℝ → ℝ := fun t => (1 / 2) * (M₃ * |h| ^ 3) * t ^ 2
  have he₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e₂ (e₂' t) t := by
    intro t _
    have haff : HasDerivAt (fun τ : ℝ => z₀ + τ * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add z₀
    have h1 := (hσ (z₀ + t * h)).comp t haff
    have hlin : HasDerivAt (fun τ : ℝ => σ z₀ + τ * (σ' z₀ * h)) (σ' z₀ * h) t := by
      simpa using ((hasDerivAt_id t).mul_const (σ' z₀ * h)).const_add (σ z₀)
    have hquad : HasDerivAt (fun τ : ℝ => (1 / 2) * (σ'' z₀ * h ^ 2) * τ ^ 2)
        ((σ'' z₀ * h ^ 2) * t) t :=
      hasDerivAt_half_sq (σ'' z₀ * h ^ 2) t
    have hpoly : HasDerivAt
        (fun τ : ℝ => σ z₀ + σ' z₀ * (τ * h) + (1 / 2) * σ'' z₀ * (τ * h) ^ 2)
        (σ' z₀ * h + (σ'' z₀ * h ^ 2) * t) t := by
      refine (hlin.add hquad).congr_of_eventuallyEq ?_
      filter_upwards with τ
      simp only [Pi.add_apply]
      ring
    refine (h1.sub hpoly).congr_deriv ?_
    dsimp [e₂']
    ring
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t :=
    fun t _ => hasDerivAt_sixth_cube (M₃ * |h| ^ 3) t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |e₂' t| ≤ B' t := by
    intro t ht
    dsimp [e₂', B']
    rw [abs_mul]
    have hrem_th := hσ'_rem (t * h)
    have habs_th : |t * h| = t * |h| := by
      rw [abs_mul, abs_of_nonneg ht.1]
    rw [habs_th] at hrem_th
    calc
      |σ' (z₀ + t * h) - σ' z₀ - σ'' z₀ * (t * h)| * |h|
        ≤ ((1 / 2) * M₃ * (t * |h|) ^ 2) * |h| :=
          mul_le_mul_of_nonneg_right hrem_th (abs_nonneg h)
      _ = (1 / 2) * (M₃ * |h| ^ 3) * t ^ 2 := by ring
  have hres := abs_le_of_hasDerivAt_le he₂ hB hbound (by simp [e₂]) (by simp [B])
  have he2_val : e₂ 1 = σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2) := by
    simp [e₂]
  have hB1_val : B 1 = (1 / 6) * M₃ * |h| ^ 3 := by dsimp [B]; ring
  rwa [he2_val, hB1_val] at hres

/-- **Theorem 2.3 (Explicit 2nd-Jet Differential Mother-Wavelet Expansion for Smooth `tanh` / `C³` Blocks)**:
For a `k`-unit (`1 ≤ k`) smooth block `F_split(x)` vs. parent coarse unit `F_coarse(x)` under
zero-sum antisymmetric perturbations `∑ j, δv j = 0` and `∑ j, δw j = 0`:
1. **Identical First-Order Cancellation**: Pure `δv`-linear and pure `δw`-linear terms cancel
   identically (`∑ j, δv j * σ(⟨w_bar, x⟩) = 0`, `∑ j, (v_bar / k) * σ'(⟨w_bar, x⟩) * ⟨δw j, x⟩ = 0`,
   and `splitBlock σ v_bar w_bar δv 0 x = coarseUnit σ v_bar w_bar x`).
2. **Cubic 1D Taylor Remainder & Exact 2nd-Jet Mother-Wavelet Expansion**: For any `σ : ℝ → ℝ`
   with `HasDerivAt σ (σ' z) z`, `HasDerivAt σ' (σ'' z) z`, `|σ'' z| ≤ M₂`, and
   `|σ'' b - σ'' a| ≤ M₃ * |b - a|`, both the 1D cubic remainder
   `|σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤ (1 / 6) * M₃ * |h| ^ 3`
   and the exact `k`-unit 2nd-jet mother-wavelet bound hold:
   `|F_split(x) - F_coarse(x) - secondJetWavelet σ' σ'' v_bar w_bar δv δw x| ≤ ∑ j, ((1 / 2) * M₂ * |δv j| * |⟨δw j, x⟩| ^ 2 + (|v_bar| / (6 * k)) * M₃ * |⟨δw j, x⟩| ^ 3)`.
3. **Concrete `Real.tanh` Jet & Sharp Bounds**: `Real.tanh` satisfies `HasDerivAt Real.tanh (tanhSlope z) z`
   with `0 < tanhSlope z ≤ 1`, `HasDerivAt tanhSlope (tanhD2 z) z` with sharp `|tanhD2 z| ≤ 1`,
   `HasDerivAt tanhD2 (tanhD3 z) z` with sharp `|tanhD3 z| ≤ 2` (`|tanhD3 0| = 2`), and therefore
   satisfies the explicit 2nd-jet mother-wavelet bound unconditionally with `M₂ = 1` and `M₃ = 2`. -/
theorem theorem_2_3_tanh_second_jet_mother_wavelet
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k)
    (v_bar : ℝ) (w_bar : X)
    (δv : Fin k → ℝ) (δw : Fin k → X)
    (hδv : ∑ j : Fin k, δv j = 0)
    (hδw : ∑ j : Fin k, δw j = 0) :
    -- (1) Identical cancellation of first-order terms in δv alone and δw alone
    (∀ (σ σ' : ℝ → ℝ) (x : X),
      (∑ j : Fin k, δv j * σ (inner ℝ w_bar x) = 0) ∧
      (∑ j : Fin k, (v_bar / (k : ℝ)) * (σ' (inner ℝ w_bar x) * inner ℝ (δw j) x) = 0) ∧
      splitBlock σ v_bar w_bar δv 0 x - coarseUnit σ v_bar w_bar x = 0) ∧
    -- (2) General C³ 1D cubic Taylor remainder & exact 2nd-jet mother-wavelet expansion
    (∀ (σ σ' σ'' : ℝ → ℝ) (M₂ M₃ : ℝ),
      (∀ z : ℝ, HasDerivAt σ (σ' z) z) →
      (∀ z : ℝ, HasDerivAt σ' (σ'' z) z) →
      (∀ z : ℝ, |σ'' z| ≤ M₂) →
      (∀ a b : ℝ, |σ'' b - σ'' a| ≤ M₃ * |b - a|) →
      (∀ z₀ h : ℝ,
        |σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤
          (1 / 6) * M₃ * |h| ^ 3) ∧
      (∀ x : X,
        |splitBlock σ v_bar w_bar δv δw x - coarseUnit σ v_bar w_bar x -
          (σ' (inner ℝ w_bar x) * ∑ j : Fin k, δv j * inner ℝ (δw j) x +
            (v_bar / (2 * (k : ℝ))) * σ'' (inner ℝ w_bar x) *
              ∑ j : Fin k, (inner ℝ (δw j) x) ^ 2)| ≤
          ∑ j : Fin k,
            ((1 / 2) * M₂ * |δv j| * |inner ℝ (δw j) x| ^ 2 +
              (|v_bar| / (6 * (k : ℝ))) * M₃ * |inner ℝ (δw j) x| ^ 3))) ∧
    -- (3) Concrete Real.tanh derivatives, sharp uniform bounds, and specialized 2nd-jet bound
    ((∀ z : ℝ, HasDerivAt Real.tanh (tanhSlope z) z ∧ 0 < tanhSlope z ∧ tanhSlope z ≤ 1) ∧
     (∀ z : ℝ, HasDerivAt tanhSlope (tanhD2 z) z ∧ |tanhD2 z| ≤ 1) ∧
     (∀ z : ℝ, HasDerivAt tanhD2 (tanhD3 z) z ∧ |tanhD3 z| ≤ 2) ∧
     |tanhD3 0| = 2 ∧
     (∀ x : X,
      |splitBlock Real.tanh v_bar w_bar δv δw x - coarseUnit Real.tanh v_bar w_bar x -
        secondJetWavelet tanhSlope tanhD2 v_bar w_bar δv δw x| ≤
        ∑ j : Fin k,
          ((1 / 2) * |δv j| * |inner ℝ (δw j) x| ^ 2 +
            (|v_bar| / (3 * (k : ℝ))) * |inner ℝ (δw j) x| ^ 3))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum_inner_δw : ∀ x : X, ∑ j : Fin k, inner ℝ (δw j) x = 0 := by
    intro x
    rw [← sum_inner, hδw, inner_zero_left]
  have hpart2 : ∀ (σ σ' σ'' : ℝ → ℝ) (M₂ M₃ : ℝ),
      (∀ z : ℝ, HasDerivAt σ (σ' z) z) →
      (∀ z : ℝ, HasDerivAt σ' (σ'' z) z) →
      (∀ z : ℝ, |σ'' z| ≤ M₂) →
      (∀ a b : ℝ, |σ'' b - σ'' a| ≤ M₃ * |b - a|) →
      (∀ z₀ h : ℝ,
        |σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤
          (1 / 6) * M₃ * |h| ^ 3) ∧
      (∀ x : X,
        |splitBlock σ v_bar w_bar δv δw x - coarseUnit σ v_bar w_bar x -
          (σ' (inner ℝ w_bar x) * ∑ j : Fin k, δv j * inner ℝ (δw j) x +
            (v_bar / (2 * (k : ℝ))) * σ'' (inner ℝ w_bar x) *
              ∑ j : Fin k, (inner ℝ (δw j) x) ^ 2)| ≤
          ∑ j : Fin k,
            ((1 / 2) * M₂ * |δv j| * |inner ℝ (δw j) x| ^ 2 +
              (|v_bar| / (6 * (k : ℝ))) * M₃ * |inner ℝ (δw j) x| ^ 3)) := by
    intro σ σ' σ'' M₂ M₃ hσ hσ' hM₂ hM₃
    refine ⟨taylor_second_order_remainder_bound hσ hσ' hM₃, ?_⟩
    intro x
    set z₀ : ℝ := inner ℝ w_bar x
    let h : Fin k → ℝ := fun j => inner ℝ (δw j) x
    let R₁ : Fin k → ℝ := fun j => σ (z₀ + h j) - (σ z₀ + σ' z₀ * h j)
    let R₂ : Fin k → ℝ := fun j =>
      σ (z₀ + h j) - (σ z₀ + σ' z₀ * h j + (1 / 2) * σ'' z₀ * (h j) ^ 2)
    have hsplit_eq :
        splitBlock σ v_bar w_bar δv δw x - coarseUnit σ v_bar w_bar x -
          (σ' z₀ * ∑ j : Fin k, δv j * h j +
            (v_bar / (2 * (k : ℝ))) * σ'' z₀ * ∑ j : Fin k, (h j) ^ 2) =
        ∑ j : Fin k, (δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j) := by
      have hterm : ∀ j : Fin k,
          (v_bar / (k : ℝ) + δv j) * σ (inner ℝ (w_bar + δw j) x) =
            (v_bar / (k : ℝ)) * σ z₀ +
              (v_bar / (k : ℝ) * σ' z₀) * h j +
              (δv j * σ z₀) +
              σ' z₀ * (δv j * h j) +
              ((v_bar / (2 * (k : ℝ))) * σ'' z₀) * (h j) ^ 2 +
              (δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j) := by
        intro j
        have hz : inner ℝ (w_bar + δw j) x = z₀ + h j := by
          dsimp [z₀, h]; exact inner_add_left w_bar (δw j) x
        rw [hz]
        dsimp [R₁, R₂]
        ring
      unfold splitBlock coarseUnit
      simp_rw [hterm, Finset.sum_add_distrib]
      have hc0 : ∑ _j : Fin k, (v_bar / (k : ℝ)) * σ z₀ = v_bar * σ z₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_ne]
      have hc1 : ∑ j : Fin k, (v_bar / (k : ℝ) * σ' z₀) * h j = 0 := by
        rw [← Finset.mul_sum]
        have hh0 : ∑ j : Fin k, h j = 0 := hsum_inner_δw x
        rw [hh0, mul_zero]
      have hc2 : ∑ j : Fin k, δv j * σ z₀ = 0 := by
        rw [← Finset.sum_mul, hδv, zero_mul]
      have hc3 : ∑ j : Fin k, σ' z₀ * (δv j * h j) = σ' z₀ * ∑ j : Fin k, δv j * h j := by
        rw [← Finset.mul_sum]
      have hc4 : ∑ j : Fin k, ((v_bar / (2 * (k : ℝ))) * σ'' z₀) * (h j) ^ 2 =
          (v_bar / (2 * (k : ℝ))) * σ'' z₀ * ∑ j : Fin k, (h j) ^ 2 := by
        rw [← Finset.mul_sum]
      rw [hc0, hc1, hc2, hc3, hc4]
      dsimp [z₀]
      ring
    rw [hsplit_eq]
    calc
      |∑ j : Fin k, (δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j)|
        ≤ ∑ j : Fin k, |δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k,
          ((1 / 2) * M₂ * |δv j| * |h j| ^ 2 +
            (|v_bar| / (6 * (k : ℝ))) * M₃ * |h j| ^ 3) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hR1 : |R₁ j| ≤ (1 / 2) * M₂ * |h j| ^ 2 :=
            taylor_first_order_remainder_bound hσ hσ' hM₂ z₀ (h j)
          have hR2 : |R₂ j| ≤ (1 / 6) * M₃ * |h j| ^ 3 :=
            taylor_second_order_remainder_bound hσ hσ' hM₃ z₀ (h j)
          have htri : |δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j| ≤
              |δv j| * |R₁ j| + (|v_bar| / (k : ℝ)) * |R₂ j| := by
            calc
              |δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j|
                ≤ |δv j * R₁ j| + |(v_bar / (k : ℝ)) * R₂ j| := abs_add_le _ _
              _ = |δv j| * |R₁ j| + (|v_bar| / (k : ℝ)) * |R₂ j| := by
                  rw [abs_mul, abs_mul, abs_div, abs_of_pos hk_pos]
          have hb1 : |δv j| * |R₁ j| ≤ (1 / 2) * M₂ * |δv j| * |h j| ^ 2 := by
            calc
              |δv j| * |R₁ j| ≤ |δv j| * ((1 / 2) * M₂ * |h j| ^ 2) :=
                mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)
              _ = (1 / 2) * M₂ * |δv j| * |h j| ^ 2 := by ring
          have hb2 : (|v_bar| / (k : ℝ)) * |R₂ j| ≤
              (|v_bar| / (6 * (k : ℝ))) * M₃ * |h j| ^ 3 := by
            have hvk_nn : 0 ≤ |v_bar| / (k : ℝ) := div_nonneg (abs_nonneg _) hk_pos.le
            calc
              (|v_bar| / (k : ℝ)) * |R₂ j|
                ≤ (|v_bar| / (k : ℝ)) * ((1 / 6) * M₃ * |h j| ^ 3) :=
                  mul_le_mul_of_nonneg_left hR2 hvk_nn
              _ = (|v_bar| / (6 * (k : ℝ))) * M₃ * |h j| ^ 3 := by ring
          linarith
  refine ⟨?_, hpart2, ?_⟩
  · intro σ σ' x
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_mul, hδv, zero_mul]
    · have hpull : ∑ j : Fin k, (v_bar / (k : ℝ)) * (σ' (inner ℝ w_bar x) * inner ℝ (δw j) x) =
          ((v_bar / (k : ℝ)) * σ' (inner ℝ w_bar x)) * ∑ j : Fin k, inner ℝ (δw j) x := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
      rw [hpull, hsum_inner_δw x, mul_zero]
    · unfold splitBlock coarseUnit
      simp only [Pi.zero_apply, add_zero, add_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hδv, zero_mul]
      field_simp [hk_ne]
      ring
  · refine ⟨fun z => ⟨hasDerivAt_tanh z, (tanhSlope_bounds z).1, (tanhSlope_bounds z).2⟩,
      fun z => ⟨hasDerivAt_tanhSlope z, abs_tanhD2_le_one z⟩,
      fun z => ⟨hasDerivAt_tanhD2 z, abs_tanhD3_le_two z⟩,
      abs_tanhD3_zero, ?_⟩
    intro x
    have hlip_d2 : ∀ a b : ℝ, |tanhD2 b - tanhD2 a| ≤ 2 * |b - a| :=
      lipschitz_of_abs_deriv_le hasDerivAt_tanhD2 abs_tanhD3_le_two
    have hexp := (hpart2 Real.tanh tanhSlope tanhD2 1 2
      hasDerivAt_tanh hasDerivAt_tanhSlope abs_tanhD2_le_one hlip_d2).2 x
    unfold secondJetWavelet
    refine le_trans hexp (Finset.sum_le_sum fun j _ => ?_)
    exact le_of_eq (by ring)

/-! ## Section 4: Piecewise-Linear `ReLU` Kink Haar-Ramp & Hat Mother Wavelets (Theorem 2.4) -/

/-- 2-branch antisymmetric `ReLU` kink difference (continuous Haar-ramp / approximate Heaviside step):
`(relu (z + δ) - relu (z - δ)) / (2 * δ)`. -/
def reluRampWavelet (δ z : ℝ) : ℝ :=
  (relu (z + δ) - relu (z - δ)) / (2 * δ)

/-- 3-branch second-difference compactly supported `ReLU` hat / tent mother wavelet:
`relu (z + δ) - 2 * relu z + relu (z - δ)`. -/
def reluHatWavelet (δ z : ℝ) : ℝ :=
  relu (z + δ) - 2 * relu z + relu (z - δ)

/-- **Theorem 2.4 (Piecewise-Linear `ReLU` Kink Haar-Ramp & Compactly Supported Hat Mother Wavelets)**:
For `Paper.Shared.relu` and any scale `δ > 0`:
1. **2-Branch Antisymmetric Kink Difference (`reluRampWavelet`)**:
   - `z ≤ -δ → reluRampWavelet δ z = 0`,
   - `-δ ≤ z ∧ z ≤ δ → reluRampWavelet δ z = (z + δ) / (2 * δ)`,
   - `δ ≤ z → reluRampWavelet δ z = 1`, and
   - `0 ≤ reluRampWavelet δ z ∧ reluRampWavelet δ z ≤ 1` for every `z : ℝ`.
2. **3-Branch Second-Difference Hat / Tent Mother Wavelet (`reluHatWavelet`)**:
   - Exact closed-form identity `reluHatWavelet δ z = max (δ - |z|) 0` for every `z : ℝ`,
   - Strict compact localization: `(|z| ≥ δ → reluHatWavelet δ z = 0)`,
     `reluHatWavelet δ 0 = δ`, and `(|z| < δ → 0 < reluHatWavelet δ z)`. -/
theorem theorem_2_4_relu_kink_haar_and_hat_wavelets
    {δ : ℝ} (hδ : 0 < δ) :
    -- (1) 2-branch antisymmetric kink Haar-ramp wavelet
    ((∀ z : ℝ, z ≤ -δ → reluRampWavelet δ z = 0) ∧
     (∀ z : ℝ, -δ ≤ z ∧ z ≤ δ → reluRampWavelet δ z = (z + δ) / (2 * δ)) ∧
     (∀ z : ℝ, δ ≤ z → reluRampWavelet δ z = 1) ∧
     (∀ z : ℝ, 0 ≤ reluRampWavelet δ z ∧ reluRampWavelet δ z ≤ 1)) ∧
    -- (2) 3-branch second-difference compactly supported hat mother wavelet
    ((∀ z : ℝ, reluHatWavelet δ z = max (δ - |z|) 0) ∧
     (∀ z : ℝ, |z| ≥ δ → reluHatWavelet δ z = 0) ∧
     reluHatWavelet δ 0 = δ ∧
     (∀ z : ℝ, |z| < δ → 0 < reluHatWavelet δ z)) := by
  have h2δ_pos : 0 < 2 * δ := by linarith
  have h2δ_ne : 2 * δ ≠ 0 := h2δ_pos.ne'
  have hramp_left : ∀ z : ℝ, z ≤ -δ → reluRampWavelet δ z = 0 := by
    intro z hz
    unfold reluRampWavelet relu
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hramp_mid : ∀ z : ℝ, -δ ≤ z ∧ z ≤ δ → reluRampWavelet δ z = (z + δ) / (2 * δ) := by
    rintro z ⟨hz1, hz2⟩
    unfold reluRampWavelet relu
    rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  have hramp_right : ∀ z : ℝ, δ ≤ z → reluRampWavelet δ z = 1 := by
    intro z hz
    unfold reluRampWavelet relu
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp [h2δ_ne]
    ring
  have hramp_bounds : ∀ z : ℝ, 0 ≤ reluRampWavelet δ z ∧ reluRampWavelet δ z ≤ 1 := by
    intro z
    rcases le_total z (-δ) with h1 | h1
    · rw [hramp_left z h1]; norm_num
    · rcases le_total z δ with h2 | h2
      · rw [hramp_mid z ⟨h1, h2⟩]
        exact ⟨div_nonneg (by linarith) h2δ_pos.le,
          (div_le_one h2δ_pos).mpr (by linarith)⟩
      · rw [hramp_right z h2]; norm_num
  have hhat_eq : ∀ z : ℝ, reluHatWavelet δ z = max (δ - |z|) 0 := by
    intro z
    unfold reluHatWavelet relu
    rcases le_total z 0 with hz0 | hz0
    · rw [abs_of_nonpos hz0, max_eq_right hz0, max_eq_right (by linarith : z - δ ≤ 0)]
      rcases le_total z (-δ) with h1 | h1
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hz0, max_eq_left hz0, max_eq_left (by linarith : 0 ≤ z + δ)]
      rcases le_total z δ with h2 | h2
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  refine ⟨⟨hramp_left, hramp_mid, hramp_right, hramp_bounds⟩,
    ⟨hhat_eq, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [hhat_eq z, max_eq_right (by linarith)]
  · rw [hhat_eq 0, abs_zero, sub_zero, max_eq_left hδ.le]
  · intro z hz
    rw [hhat_eq z, max_eq_left (by linarith)]
    linarith

/-! ## Section 5: Dirichlet `H^1` Wavelet Orthogonality (`ReLU` & `tanh`, Theorem 2.5) -/

/-- Ridge gradient `∇_x ψ(⟨w, x⟩ - b) = ψ'(⟨w, x⟩ - b) • w` in a real inner-product space `X`. -/
def ridgeGrad {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ψ' : ℝ → ℝ) (w : X) (b : ℝ) (x : X) : X :=
  ψ' (inner ℝ w x - b) • w

/-- Empirical Dirichlet `H^1` inner product `⟨∇f, ∇g⟩_{Dir,p} = ∑_i p_i ⟨g₁(x_i), g₂(x_i)⟩`
for arbitrary finite weights `p : Fin N → ℝ` and samples `x : Fin N → X`. -/
def dirichletInner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (p : Fin N → ℝ) (x : Fin N → X) (g₁ g₂ : X → X) : ℝ :=
  ∑ i : Fin N, p i * inner ℝ (g₁ (x i)) (g₂ (x i))

/-- Exact pointwise inner product of two ridge gradients factors through `⟨w₁, w₂⟩`. -/
lemma inner_ridgeGrad {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ψ₁' ψ₂' : ℝ → ℝ) (w₁ w₂ : X) (b₁ b₂ : ℝ) (x : X) :
    inner ℝ (ridgeGrad ψ₁' w₁ b₁ x) (ridgeGrad ψ₂' w₂ b₂ x) =
      ψ₁' (inner ℝ w₁ x - b₁) * ψ₂' (inner ℝ w₂ x - b₂) * inner ℝ w₁ w₂ := by
  unfold ridgeGrad
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- Orthogonal parent directions `⟨w₁, w₂⟩ = 0` induce exact empirical Dirichlet `H^1`
orthogonality for **any** finite weights `p` (zero Gaussianity or independence assumption)
and **any** scalar slopes `ψ₁', ψ₂'` (`ReLU` or `tanh`). -/
lemma dirichletInner_ridgeGrad_eq_zero_of_orth
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (p : Fin N → ℝ) (x : Fin N → X)
    (ψ₁' ψ₂' : ℝ → ℝ) {w₁ w₂ : X} (horth : inner ℝ w₁ w₂ = 0) (b₁ b₂ : ℝ) :
    dirichletInner p x (ridgeGrad ψ₁' w₁ b₁) (ridgeGrad ψ₂' w₂ b₂) = 0 := by
  unfold dirichletInner
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_ridgeGrad, horth]
  ring

/-- Piecewise-constant Haar mother wavelet at half-width `δ > 0`:
`+1` on `(-δ, 0)`, `-1` on `(0, δ)`, and `0` elsewhere. -/
def haarMotherWavelet (δ z : ℝ) : ℝ :=
  if -δ < z ∧ z < 0 then 1
  else if 0 < z ∧ z < δ then -1
  else 0

/-- Dyadic / interval Haar wavelet supported on `(a, b)` with midpoint `(a + b) / 2`:
`+1` on `(a, (a + b) / 2)`, `-1` on `((a + b) / 2, b)`, and `0` elsewhere. -/
def dyadicHaar (a b z : ℝ) : ℝ :=
  if a < z ∧ z < (a + b) / 2 then 1
  else if (a + b) / 2 < z ∧ z < b then -1
  else 0

lemma haarMotherWavelet_eq_dyadicHaar (δ z : ℝ) :
    haarMotherWavelet δ z = dyadicHaar (-δ) δ z := by
  unfold haarMotherWavelet dyadicHaar
  have hmid : (-δ + δ) / 2 = 0 := by ring
  rw [hmid]

lemma hasDerivAt_reluHatWavelet_left {δ z : ℝ} (hδ : 0 < δ) (hz1 : -δ < z) (hz2 : z < 0) :
    HasDerivAt (reluHatWavelet δ) 1 z := by
  have h_eq : ∀ᶠ y in nhds z, reluHatWavelet δ y = y + δ := by
    have hmem : Set.Ioo (-δ) 0 ∈ nhds z := Ioo_mem_nhds hz1 hz2
    filter_upwards [hmem] with y hy
    have hhat := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.1 y
    rw [hhat, abs_of_neg hy.2, max_eq_left (by linarith [hy.1])]
    ring
  have hd : HasDerivAt (fun y : ℝ => y + δ) 1 z := (hasDerivAt_id z).add_const δ
  exact hd.congr_of_eventuallyEq h_eq

lemma hasDerivAt_reluHatWavelet_right {δ z : ℝ} (hδ : 0 < δ) (hz1 : 0 < z) (hz2 : z < δ) :
    HasDerivAt (reluHatWavelet δ) (-1) z := by
  have h_eq : ∀ᶠ y in nhds z, reluHatWavelet δ y = δ - y := by
    have hmem : Set.Ioo 0 δ ∈ nhds z := Ioo_mem_nhds hz1 hz2
    filter_upwards [hmem] with y hy
    have hhat := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.1 y
    rw [hhat, abs_of_pos hy.1, max_eq_left (by linarith [hy.2])]
  have hd : HasDerivAt (fun y : ℝ => δ - y) (-1) z := (hasDerivAt_id z).const_sub δ
  exact hd.congr_of_eventuallyEq h_eq

lemma hasDerivAt_reluHatWavelet_out {δ z : ℝ} (hδ : 0 < δ) (hz : δ < |z|) :
    HasDerivAt (reluHatWavelet δ) 0 z := by
  have h_eq : ∀ᶠ y in nhds z, reluHatWavelet δ y = 0 := by
    rcases lt_or_gt_of_ne (show z ≠ 0 by
      intro h0; rw [h0, abs_zero] at hz; linarith) with hneg | hpos
    · have hz' : z < -δ := by
        rw [abs_of_neg hneg] at hz; linarith
      have hmem : Set.Iio (-δ) ∈ nhds z := Iio_mem_nhds hz'
      filter_upwards [hmem] with y hy
      have hy' : y < -δ := hy
      have hhat := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.2.1 y
      apply hhat
      rw [abs_of_neg (by linarith)]
      linarith
    · have hz' : δ < z := by
        rw [abs_of_pos hpos] at hz; exact hz
      have hmem : Set.Ioi δ ∈ nhds z := Ioi_mem_nhds hz'
      filter_upwards [hmem] with y hy
      have hy' : δ < y := hy
      have hhat := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.2.1 y
      apply hhat
      rw [abs_of_pos (by linarith)]
      linarith
  exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h_eq

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
  exact hg.congr_fun (fun x hx => (hfg x hx).symm) measurableSet_Ioo

lemma dyadicHaar_eq_one_on_left {a b z : ℝ} (hz : z ∈ Set.Ioo a ((a + b) / 2)) :
    dyadicHaar a b z = 1 := by
  simp only [dyadicHaar, hz.1, hz.2, and_self, ↓reduceIte]

lemma dyadicHaar_eq_neg_one_on_right {a b z : ℝ} (hz : z ∈ Set.Ioo ((a + b) / 2) b) :
    dyadicHaar a b z = -1 := by
  have hnot : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [hz.1, h.2]
  simp only [dyadicHaar, hnot, hz.1, hz.2, and_self, ↓reduceIte]

lemma dyadicHaar_eq_zero_of_le_left {a b z : ℝ} (hz : z ≤ a) : dyadicHaar a b z = 0 := by
  rcases le_or_gt a b with hab | hab
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.1]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.1]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.1]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.1, h.2]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]

lemma dyadicHaar_eq_zero_of_ge_right {a b z : ℝ} (hz : b ≤ z) : dyadicHaar a b z = 0 := by
  rcases le_or_gt a b with hab | hab
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.2]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.2]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.1, h.2]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.2]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]

lemma intervalIntegrable_dyadicHaar {a b L R : ℝ} (hLa : L ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume L R := by
  have hm1 : a ≤ (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 ≤ b := by linarith
  have h1 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume L a :=
    intervalIntegrable_congr_Ioo hLa (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_zero_of_le_left hz.2.le)
  have h2 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume a ((a + b) / 2) :=
    intervalIntegrable_congr_Ioo hm1 (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_one_on_left hz)
  have h3 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume ((a + b) / 2) b :=
    intervalIntegrable_congr_Ioo hm2 (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_neg_one_on_right hz)
  have h4 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume b R :=
    intervalIntegrable_congr_Ioo hbR (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_zero_of_ge_right hz.1.le)
  exact ((h1.trans h2).trans h3).trans h4

lemma integral_dyadicHaar_eq_zero {a b : ℝ} (hab : a ≤ b) :
    ∫ z in a..b, dyadicHaar a b z = 0 := by
  have hm1 : a ≤ (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 ≤ b := by linarith
  have h1 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume a ((a + b) / 2) :=
    intervalIntegrable_congr_Ioo hm1 intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_one_on_left hz)
  have h2 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume ((a + b) / 2) b :=
    intervalIntegrable_congr_Ioo hm2 intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_neg_one_on_right hz)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo hm1 (fun z hz => dyadicHaar_eq_one_on_left hz),
      intervalIntegral_congr_Ioo hm2 (fun z hz => dyadicHaar_eq_neg_one_on_right hz)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma integral_dyadicHaar_enclosing_eq_zero {a b L R : ℝ}
    (hLa : L ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    ∫ z in L..R, dyadicHaar a b z = 0 := by
  have h1 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume L a :=
    intervalIntegrable_congr_Ioo hLa intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_zero_of_le_left hz.2.le)
  have h2 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume a b :=
    intervalIntegrable_dyadicHaar le_rfl hab le_rfl
  have h3 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume b R :=
    intervalIntegrable_congr_Ioo hbR intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_zero_of_ge_right hz.1.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo hLa (fun z hz => dyadicHaar_eq_zero_of_le_left hz.2.le),
      integral_dyadicHaar_eq_zero hab,
      intervalIntegral_congr_Ioo hbR (fun z hz => dyadicHaar_eq_zero_of_ge_right hz.1.le)]
  simp

lemma integral_dyadicHaar_sq {a b : ℝ} (hab : a ≤ b) :
    ∫ z in a..b, (dyadicHaar a b z) ^ 2 = b - a := by
  have hm1 : a ≤ (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 ≤ b := by linarith
  have h1 : IntervalIntegrable (fun z => (dyadicHaar a b z) ^ 2) MeasureTheory.volume a ((a + b) / 2) :=
    intervalIntegrable_congr_Ioo hm1 (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun z hz => by
      rw [dyadicHaar_eq_one_on_left hz]; norm_num)
  have h2 : IntervalIntegrable (fun z => (dyadicHaar a b z) ^ 2) MeasureTheory.volume ((a + b) / 2) b :=
    intervalIntegrable_congr_Ioo hm2 (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun z hz => by
      rw [dyadicHaar_eq_neg_one_on_right hz]; norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo hm1 (g := fun _ => (1 : ℝ)) (fun z hz => by
        rw [dyadicHaar_eq_one_on_left hz]; norm_num),
      intervalIntegral_congr_Ioo hm2 (g := fun _ => (1 : ℝ)) (fun z hz => by
        rw [dyadicHaar_eq_neg_one_on_right hz]; norm_num)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Theorem 2.5 (Exact Dirichlet `H^1` Wavelet Orthogonality for `ReLU` and `tanh`)**:
1. **Orthogonal-Ridge Dirichlet Orthogonality (`ReLU` & `tanh`, arbitrary distribution)**:
   For any orthogonal parent directions `⟨w₁, w₂⟩ = 0`, any finite sample weights `p : Fin N → ℝ`
   (without Gaussianity or independence), and any scalar slopes `ψ₁', ψ₂'` (e.g., `tanhSlope`,
   `tanhD2`, `reluSlope`, `haarMotherWavelet`), the empirical Dirichlet inner product vanishes:
   `dirichletInner p x (ridgeGrad ψ₁' w₁ b₁) (ridgeGrad ψ₂' w₂ b₂) = 0`.
2. **Exact Haar Derivative of the 3-Branch `ReLU` Hat Mother Wavelet**:
   For `δ > 0`, `reluHatWavelet δ` has exact derivative `+1` on `(-δ, 0)`, `-1` on `(0, δ)`,
   and `0` on `|z| > δ`, matching `haarMotherWavelet δ` at every `z ∉ {-δ, 0, δ}`.
3. **Multi-Scale Dyadic Faber–Schauder / Haar Dirichlet `H^1` Orthogonality**:
   Every dyadic Haar derivative `dyadicHaar a b` (`a ≤ b`) has zero mean `∫ a..b = 0` and exact
   `H^1` energy `∫ a..b (dyadicHaar a b)^2 = b - a`; moreover, any two dyadic Haar wavelets that
   are either disjoint (`b₁ ≤ a₂`) or nested inside one half of the parent
   (`a₁ ≤ a₂ ≤ b₂ ≤ (a₁ + b₁)/2` or `(a₁ + b₁)/2 ≤ a₂ ≤ b₂ ≤ b₁`) satisfy exact `H^1`
   orthogonality `∫ z in L..R, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0`. -/
theorem theorem_2_5_dirichlet_h1_orthogonality
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (p : Fin N → ℝ) (x : Fin N → X)
    (ψ₁' ψ₂' : ℝ → ℝ) {w₁ w₂ : X} (horth : inner ℝ w₁ w₂ = 0) (b₁ b₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    -- (1) Exact orthogonal-ridge Dirichlet orthogonality for arbitrary weights `p`
    dirichletInner p x (ridgeGrad ψ₁' w₁ b₁) (ridgeGrad ψ₂' w₂ b₂) = 0 ∧
    -- (2) Exact Haar derivative of `reluHatWavelet δ` away from `{-δ, 0, δ}`
    ((∀ z : ℝ, -δ < z → z < 0 → HasDerivAt (reluHatWavelet δ) 1 z) ∧
     (∀ z : ℝ, 0 < z → z < δ → HasDerivAt (reluHatWavelet δ) (-1) z) ∧
     (∀ z : ℝ, δ < |z| → HasDerivAt (reluHatWavelet δ) 0 z)) ∧
    -- (3) Multi-scale dyadic Faber–Schauder / Haar Dirichlet `H^1` orthogonality
    ((∀ a b : ℝ, a ≤ b → ∫ z in a..b, dyadicHaar a b z = 0) ∧
     (∀ a b : ℝ, a ≤ b → ∫ z in a..b, (dyadicHaar a b z) ^ 2 = b - a) ∧
     (∀ a₁ b₁ a₂ b₂ L R : ℝ, b₁ ≤ a₂ →
       ∫ z in L..R, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0) ∧
     (∀ a₁ b₁ a₂ b₂ L R : ℝ, L ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ R →
       ((a₁ ≤ a₂ ∧ b₂ ≤ (a₁ + b₁) / 2) ∨ ((a₁ + b₁) / 2 ≤ a₂ ∧ b₂ ≤ b₁)) →
       ∫ z in L..R, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0)) := by
  refine ⟨dirichletInner_ridgeGrad_eq_zero_of_orth p x ψ₁' ψ₂' horth b₁ b₂,
    ⟨fun z h1 h2 => hasDerivAt_reluHatWavelet_left hδ h1 h2,
     fun z h1 h2 => hasDerivAt_reluHatWavelet_right hδ h1 h2,
     fun z hz => hasDerivAt_reluHatWavelet_out hδ hz⟩,
    ⟨fun a b hab => integral_dyadicHaar_eq_zero hab,
     fun a b hab => integral_dyadicHaar_sq hab, ?_, ?_⟩⟩
  · intro a₁ b₁ a₂ b₂ L R hdisj
    have hzero : ∀ z : ℝ, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0 := by
      intro z
      rcases le_total z b₁ with hz | hz
      · rw [dyadicHaar_eq_zero_of_le_left (le_trans hz hdisj), mul_zero]
      · rw [dyadicHaar_eq_zero_of_ge_right hz, zero_mul]
    simp_rw [hzero, intervalIntegral.integral_zero]
  · intro a₁ b₁ a₂ b₂ L R hLa₂ ha₂b₂ hb₂R hnest
    rcases hnest with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpt : ∀ z : ℝ, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = dyadicHaar a₂ b₂ z := by
        intro z
        by_cases hz : a₂ < z ∧ z < b₂
        · rw [dyadicHaar_eq_one_on_left ⟨lt_of_le_of_lt h1 hz.1, lt_of_lt_of_le hz.2 h2⟩, one_mul]
        · push Not at hz
          rcases le_or_gt z a₂ with hle | hgt
          · rw [dyadicHaar_eq_zero_of_le_left hle, mul_zero]
          · rw [dyadicHaar_eq_zero_of_ge_right (hz hgt), mul_zero]
      simp_rw [hpt]
      exact integral_dyadicHaar_enclosing_eq_zero hLa₂ ha₂b₂ hb₂R
    · have hpt : ∀ z : ℝ, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = -(dyadicHaar a₂ b₂ z) := by
        intro z
        by_cases hz : a₂ < z ∧ z < b₂
        · rw [dyadicHaar_eq_neg_one_on_right ⟨lt_of_le_of_lt h1 hz.1, lt_of_lt_of_le hz.2 h2⟩]
          ring
        · push Not at hz
          rcases le_or_gt z a₂ with hle | hgt
          · rw [dyadicHaar_eq_zero_of_le_left hle]; ring
          · rw [dyadicHaar_eq_zero_of_ge_right (hz hgt)]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_neg, integral_dyadicHaar_enclosing_eq_zero hLa₂ ha₂b₂ hb₂R, neg_zero]

/-! ## Section 6: Oblique Mixed-Hessian Curvature-Leak Theorem (Theorem 2.6) -/

private lemma haar_eq_one_left {δ u : ℝ} (hu : u ∈ Set.Ioo (-δ) 0) :
    haarMotherWavelet δ u = 1 := by
  simp only [haarMotherWavelet, hu.1, hu.2, and_self, ↓reduceIte]

private lemma haar_eq_neg_one_right {δ u : ℝ} (hu : u ∈ Set.Ioo 0 δ) :
    haarMotherWavelet δ u = -1 := by
  have hnot : ¬ (-δ < u ∧ u < 0) := fun h => by linarith [hu.1, h.2]
  simp only [haarMotherWavelet, hnot, hu.1, hu.2, and_self, ↓reduceIte]

/-- Helper: `haarMotherWavelet δ u * f u` is interval-integrable on `(-δ)..δ` for any
continuous `f : ℝ → ℝ`. -/
private lemma intervalIntegrable_mul_haar {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume (-δ) δ := by
  have h1 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume (-δ) 0 :=
    intervalIntegrable_congr_Ioo (by linarith) (hf.intervalIntegrable (-δ) 0) (fun u hu => by
      rw [haar_eq_one_left hu, one_mul])
  have h2 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume 0 δ :=
    intervalIntegrable_congr_Ioo hδ.le (g := fun u => -f u)
      ((continuous_neg.comp hf).intervalIntegrable 0 δ) (fun u hu => by
        rw [haar_eq_neg_one_right hu]; ring)
  exact h1.trans h2

/-- Helper: splitting `∫ u in (-δ)..δ, haarMotherWavelet δ u * f u` into left and right halves. -/
private lemma integral_mul_haar_split {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in (-δ)..δ, haarMotherWavelet δ u * f u =
      (∫ u in (-δ)..0, f u) - (∫ u in 0..δ, f u) := by
  have h1 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume (-δ) 0 :=
    intervalIntegrable_congr_Ioo (by linarith) (hf.intervalIntegrable (-δ) 0) (fun u hu => by
      rw [haar_eq_one_left hu, one_mul])
  have h2 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume 0 δ :=
    intervalIntegrable_congr_Ioo hδ.le (g := fun u => -f u)
      ((continuous_neg.comp hf).intervalIntegrable 0 δ) (fun u hu => by
        rw [haar_eq_neg_one_right hu]; ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo (by linarith) (g := f) (fun u hu => by
        rw [haar_eq_one_left hu, one_mul]),
      intervalIntegral_congr_Ioo hδ.le (g := fun u => -f u) (fun u hu => by
        rw [haar_eq_neg_one_right hu]; ring)]
  rw [intervalIntegral.integral_neg, sub_eq_add_neg]

private lemma hasDerivAt_pow_nat (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hmul : HasDerivAt (fun t : ℝ => t ^ k * t) (((k : ℝ) * x ^ (k - 1)) * x + x ^ k * 1) x :=
      ih.mul (hasDerivAt_id x)
    have hfun : (fun t : ℝ => t ^ (k + 1)) = (fun t : ℝ => t ^ k * t) := by
      ext t; rw [pow_succ]
    rw [hfun]
    refine hmul.congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      push_cast
      have hpow : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
      rw [mul_assoc, hpow]
      ring

private lemma integral_pow_ftc (n : ℕ) (a b : ℝ) :
    ∫ u in a..b, u ^ n = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
    intro x _
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd := (hasDerivAt_pow_nat (n + 1) x).div_const ((n : ℝ) + 1)
    convert hd using 1
    push_cast
    field_simp [hne]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ n) MeasureTheory.volume a b :=
    (continuous_pow n).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact 1D Haar moments on `[-δ, δ]` for `0 < δ`:
- 0th moment: `∫ h = 0`
- 1st moment: `∫ h(u) u = -δ²`
- 2nd moment: `∫ h(u) u² = 0`
- 3rd moment: `∫ h(u) u³ = -δ⁴ / 2` -/
lemma haarMotherWavelet_moments {δ : ℝ} (hδ : 0 < δ) :
    (∫ u in (-δ)..δ, haarMotherWavelet δ u = 0) ∧
    (∫ u in (-δ)..δ, haarMotherWavelet δ u * u = -(δ ^ 2)) ∧
    (∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 2 = 0) ∧
    (∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 3 = -(δ ^ 4) / 2) := by
  have h0 : ∫ u in (-δ)..δ, haarMotherWavelet δ u = 0 := by
    have hs := integral_mul_haar_split hδ (continuous_const (y := (1 : ℝ)))
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at hs
    linarith
  have h1 : ∫ u in (-δ)..δ, haarMotherWavelet δ u * u = -(δ ^ 2) := by
    rw [integral_mul_haar_split hδ (f := fun u : ℝ => u) continuous_id]
    have hpow : ∀ a b : ℝ, ∫ u in a..b, u = (b ^ 2 - a ^ 2) / 2 := by
      intro a b
      simpa [pow_one, one_add_one_eq_two] using integral_pow_ftc 1 a b
    rw [hpow (-δ) 0, hpow 0 δ]
    ring
  have h2 : ∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 2 = 0 := by
    rw [integral_mul_haar_split hδ (f := fun u : ℝ => u ^ 2) (continuous_pow 2)]
    rw [integral_pow_ftc 2 (-δ) 0, integral_pow_ftc 2 0 δ]
    norm_num
    ring
  have h3 : ∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 3 = -(δ ^ 4) / 2 := by
    rw [integral_mul_haar_split hδ (f := fun u : ℝ => u ^ 3) (continuous_pow 3)]
    rw [integral_pow_ftc 3 (-δ) 0, integral_pow_ftc 3 0 δ]
    norm_num
    ring
  exact ⟨h0, h1, h2, h3⟩

/-- General cubic 2D Taylor polynomial in oblique ridge coordinates `(u, v)`. -/
def obliqueCubicPoly (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) (u v : ℝ) : ℝ :=
  c₀ + c₁ * u + c₂ * v + c₁₁ * u ^ 2 + c₂₂ * v ^ 2 + c₁₂ * u * v +
    c₃₀ * u ^ 3 + c₂₁ * u ^ 2 * v + c₁₂' * u * v ^ 2 + c₀₃ * v ^ 3

/-- **Theorem 2.6 (Oblique Mixed-Hessian Curvature-Leak Theorem)**:
Consider two compactly supported `ReLU` hat wavelets along oblique parent directions
`w_a, w_b` with inner product `cosθ = ⟨w_a, w_b⟩` and half-width `δ > 0`.
1. **Exact Cubic-Order Parity Cancellation & Mixed-Hessian Isolation**:
   Integrating `haarMotherWavelet δ u * haarMotherWavelet δ v` against any 2D cubic Taylor
   polynomial `obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v` over `[-δ, δ]²`
   cancels all 9 non-mixed monomials (`1, u, v, u², v², u³, u²v, uv², v³`) identically,
   yielding the exact closed-form Dirichlet cross-term
   `cosθ * ∫∫ h_δ(u) h_δ(v) P_3(u, v) = cosθ * δ⁴ * c₁₂`.
2. **Factorized / Locally Independent Vanishing**:
   Whenever `c₁₂ = 0` (e.g. a locally factorized 2D marginal density), the leading `δ⁴`
   oblique cross-term vanishes identically (`= 0`) regardless of `cosθ`.
3. **Explicit `O(δ⁶)` Bound on 4th-Order Remainders**:
   For any interval-integrable 4th-order remainder `R : ℝ → ℝ → ℝ` satisfying
   `|R u v| ≤ M₄ * δ⁴` on `[-δ, δ]²`, the residual oblique leak is bounded by
   `|cosθ * ∫∫ h_δ(u) h_δ(v) R(u, v)| ≤ 4 * |cosθ| * M₄ * δ⁶`. -/
theorem theorem_2_6_oblique_mixed_hessian_curvature_leak
    {δ : ℝ} (hδ : 0 < δ) (cosθ : ℝ)
    (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) :
    -- (1) Exact cubic-order parity cancellation & mixed-Hessian isolation
    (cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
        haarMotherWavelet δ u * haarMotherWavelet δ v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
      cosθ * δ ^ 4 * c₁₂) ∧
    -- (2) Exact vanishing when mixed Hessian c₁₂ = 0
    (c₁₂ = 0 → cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
        haarMotherWavelet δ u * haarMotherWavelet δ v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) = 0) ∧
    -- (3) Explicit 4 * |cosθ| * M₄ * δ⁶ bound on 4th-order remainders
    (∀ (R : ℝ → ℝ → ℝ) (M₄ : ℝ), 0 ≤ M₄ →
      (∀ u ∈ Set.Icc (-δ) δ, IntervalIntegrable (fun v => haarMotherWavelet δ u * haarMotherWavelet δ v * R u v) MeasureTheory.volume (-δ) δ) →
      (∀ u ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-δ) δ, |R u v| ≤ M₄ * δ ^ 4) →
      |cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
        haarMotherWavelet δ u * haarMotherWavelet δ v * R u v)| ≤
          4 * |cosθ| * M₄ * δ ^ 6) := by
  obtain ⟨hm0, hm1, hm2, hm3⟩ := haarMotherWavelet_moments hδ
  have hi0 : IntervalIntegrable (fun v => haarMotherWavelet δ v * (1 : ℝ)) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ continuous_const
  have hi1 : IntervalIntegrable (fun v => haarMotherWavelet δ v * v) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ continuous_id
  have hi2 : IntervalIntegrable (fun v => haarMotherWavelet δ v * v ^ 2) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ (continuous_pow 2)
  have hi3 : IntervalIntegrable (fun v => haarMotherWavelet δ v * v ^ 3) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ (continuous_pow 3)
  have hinner : ∀ u : ℝ,
      ∫ v in (-δ)..δ, haarMotherWavelet δ u * haarMotherWavelet δ v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
        haarMotherWavelet δ u *
          (-(δ ^ 2) * (c₂ + c₁₂ * u + c₂₁ * u ^ 2) + (-(δ ^ 4) / 2) * c₀₃) := by
    intro u
    have hsplit : ∀ v : ℝ,
        haarMotherWavelet δ u * haarMotherWavelet δ v *
            obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
          (haarMotherWavelet δ u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3)) *
              (haarMotherWavelet δ v * (1 : ℝ)) +
          (haarMotherWavelet δ u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2)) *
              (haarMotherWavelet δ v * v) +
          (haarMotherWavelet δ u * (c₂₂ + c₁₂' * u)) *
              (haarMotherWavelet δ v * v ^ 2) +
          (haarMotherWavelet δ u * c₀₃) *
              (haarMotherWavelet δ v * v ^ 3) := by
      intro v; unfold obliqueCubicPoly; ring
    simp_rw [hsplit]
    have ha := hi0.const_mul (haarMotherWavelet δ u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3))
    have hb := hi1.const_mul (haarMotherWavelet δ u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2))
    have hc := hi2.const_mul (haarMotherWavelet δ u * (c₂₂ + c₁₂' * u))
    have hd := hi3.const_mul (haarMotherWavelet δ u * c₀₃)
    rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
        intervalIntegral.integral_add (ha.add hb) hc,
        intervalIntegral.integral_add ha hb]
    simp_rw [intervalIntegral.integral_const_mul]
    have hm0' : ∫ v in (-δ)..δ, haarMotherWavelet δ v * (1 : ℝ) = 0 := by
      simpa [mul_one] using hm0
    rw [hm0', hm1, hm2, hm3]
    ring
  have hmain :
      cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
          haarMotherWavelet δ u * haarMotherWavelet δ v *
            obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
        cosθ * δ ^ 4 * c₁₂ := by
    simp_rw [hinner]
    have hrew : ∀ u : ℝ,
        haarMotherWavelet δ u *
            (-(δ ^ 2) * (c₂ + c₁₂ * u + c₂₁ * u ^ 2) + (-(δ ^ 4) / 2) * c₀₃) =
          (-(δ ^ 2) * c₂ + (-(δ ^ 4) / 2) * c₀₃) * (haarMotherWavelet δ u * (1 : ℝ)) +
          (-(δ ^ 2) * c₁₂) * (haarMotherWavelet δ u * u) +
          (-(δ ^ 2) * c₂₁) * (haarMotherWavelet δ u * u ^ 2) := fun u => by ring
    simp_rw [hrew]
    have hu0 := hi0.const_mul (-(δ ^ 2) * c₂ + (-(δ ^ 4) / 2) * c₀₃)
    have hu1 := hi1.const_mul (-(δ ^ 2) * c₁₂)
    have hu2 := hi2.const_mul (-(δ ^ 2) * c₂₁)
    rw [intervalIntegral.integral_add (hu0.add hu1) hu2,
        intervalIntegral.integral_add hu0 hu1]
    simp_rw [intervalIntegral.integral_const_mul]
    have hm0' : ∫ u in (-δ)..δ, haarMotherWavelet δ u * (1 : ℝ) = 0 := by
      simpa [mul_one] using hm0
    rw [hm0', hm1, hm2]
    ring
  refine ⟨hmain, fun hc => by rw [hmain, hc]; ring, ?_⟩
  intro R M₄ hM₄ _hInt hR
  rw [abs_mul]
  have hle : (-δ) ≤ δ := by linarith
  have hhaar_le : ∀ z : ℝ, |haarMotherWavelet δ z| ≤ 1 := by
    intro z; unfold haarMotherWavelet
    split_ifs <;> norm_num
  have hinner_bd : ∀ u ∈ Set.Icc (-δ) δ,
      |∫ v in (-δ)..δ, haarMotherWavelet δ u * haarMotherWavelet δ v * R u v| ≤
        (M₄ * δ ^ 4) * (2 * δ) := by
    intro u hu
    have hpt : ∀ v ∈ Set.uIoc (-δ) δ,
        ‖haarMotherWavelet δ u * haarMotherWavelet δ v * R u v‖ ≤ M₄ * δ ^ 4 := by
      intro v hv
      rw [Set.uIoc_of_le hle] at hv
      have hv_icc : v ∈ Set.Icc (-δ) δ := ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |haarMotherWavelet δ u| * |haarMotherWavelet δ v| ≤ 1 := by
        nlinarith [hhaar_le u, hhaar_le v, abs_nonneg (haarMotherWavelet δ u),
          abs_nonneg (haarMotherWavelet δ v)]
      have h2 : |R u v| ≤ M₄ * δ ^ 4 := hR u hu v hv_icc
      nlinarith [abs_nonneg (R u v), mul_nonneg hM₄ (pow_nonneg hδ.le 4)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hnorm
    have habs : |δ - -δ| = 2 * δ := by
      rw [abs_of_pos (by linarith)]; ring
    rw [habs] at hnorm
    exact hnorm
  have houter_pt : ∀ u ∈ Set.uIoc (-δ) δ,
      ‖∫ v in (-δ)..δ, haarMotherWavelet δ u * haarMotherWavelet δ v * R u v‖ ≤
        (M₄ * δ ^ 4) * (2 * δ) := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    rw [Real.norm_eq_abs]
    exact hinner_bd u ⟨hu.1.le, hu.2⟩
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const houter_pt
  rw [Real.norm_eq_abs] at houter
  have habs : |δ - -δ| = 2 * δ := by
    rw [abs_of_pos (by linarith)]; ring
  rw [habs] at houter
  have hbound : |∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
      haarMotherWavelet δ u * haarMotherWavelet δ v * R u v| ≤ 4 * M₄ * δ ^ 6 := by
    linarith [show (M₄ * δ ^ 4) * (2 * δ) * (2 * δ) = 4 * M₄ * δ ^ 6 by ring]
  have hfinal := mul_le_mul_of_nonneg_left hbound (abs_nonneg cosθ)
  linarith [show |cosθ| * (4 * M₄ * δ ^ 6) = 4 * |cosθ| * M₄ * δ ^ 6 by ring]

/-! ## Section 7: Smooth `tanh` Oblique Curvature Leak & Inverse Activation Dichotomy (Theorem 2.7) -/

/-- Exact symmetric-interval vanishing of any odd function `f (-u) = -f u`. -/
lemma integral_odd_eq_zero {L : ℝ} {f : ℝ → ℝ} (hodd : ∀ u : ℝ, f (-u) = -f u) :
    ∫ u in (-L)..L, f u = 0 := by
  have hcomp : ∫ u in (-L)..L, f (-u) = ∫ u in (-L)..L, f u := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hneg : ∫ u in (-L)..L, f (-u) = -(∫ u in (-L)..L, f u) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- General cubic 2D oblique moment identity for any profile `g : ℝ → ℝ` whose monomial
products `g u * u ^ k` (`k = 0, 1, 2, 3`) are interval-integrable on `[-L, L]`. -/
lemma oblique_cubic_moment_identity {L : ℝ} {g : ℝ → ℝ}
    (hi0 : IntervalIntegrable (fun u => g u * (1 : ℝ)) MeasureTheory.volume (-L) L)
    (hi1 : IntervalIntegrable (fun u => g u * u) MeasureTheory.volume (-L) L)
    (hi2 : IntervalIntegrable (fun u => g u * u ^ 2) MeasureTheory.volume (-L) L)
    (hi3 : IntervalIntegrable (fun u => g u * u ^ 3) MeasureTheory.volume (-L) L)
    (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) :
    let M₀ : ℝ := ∫ u in (-L)..L, g u
    let M₁ : ℝ := ∫ u in (-L)..L, g u * u
    let M₂ : ℝ := ∫ u in (-L)..L, g u * u ^ 2
    let M₃ : ℝ := ∫ u in (-L)..L, g u * u ^ 3
    ∫ u in (-L)..L, ∫ v in (-L)..L,
        g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
      c₀ * M₀ ^ 2 + (c₁ + c₂) * M₀ * M₁ + (c₁₁ + c₂₂) * M₀ * M₂ + c₁₂ * M₁ ^ 2 +
        (c₃₀ + c₀₃) * M₀ * M₃ + (c₂₁ + c₁₂') * M₁ * M₂ := by
  intro M₀ M₁ M₂ M₃
  have hM0_eq : ∫ v in (-L)..L, g v * (1 : ℝ) = M₀ := by simp [M₀]
  have hinner : ∀ u : ℝ,
      ∫ v in (-L)..L, g u * g v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
        (c₀ * M₀ + c₂ * M₁ + c₂₂ * M₂ + c₀₃ * M₃) * (g u * (1 : ℝ)) +
        (c₁ * M₀ + c₁₂ * M₁ + c₁₂' * M₂) * (g u * u) +
        (c₁₁ * M₀ + c₂₁ * M₁) * (g u * u ^ 2) +
        (c₃₀ * M₀) * (g u * u ^ 3) := by
    intro u
    have hsplit : ∀ v : ℝ,
        g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
          (g u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3)) * (g v * (1 : ℝ)) +
          (g u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2)) * (g v * v) +
          (g u * (c₂₂ + c₁₂' * u)) * (g v * v ^ 2) +
          (g u * c₀₃) * (g v * v ^ 3) := by
      intro v; unfold obliqueCubicPoly; ring
    simp_rw [hsplit]
    have ha := hi0.const_mul (g u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3))
    have hb := hi1.const_mul (g u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2))
    have hc := hi2.const_mul (g u * (c₂₂ + c₁₂' * u))
    have hd := hi3.const_mul (g u * c₀₃)
    rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
        intervalIntegral.integral_add (ha.add hb) hc,
        intervalIntegral.integral_add ha hb]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [hM0_eq]
    dsimp [M₁, M₂, M₃]
    ring
  simp_rw [hinner]
  have hu0 := hi0.const_mul (c₀ * M₀ + c₂ * M₁ + c₂₂ * M₂ + c₀₃ * M₃)
  have hu1 := hi1.const_mul (c₁ * M₀ + c₁₂ * M₁ + c₁₂' * M₂)
  have hu2 := hi2.const_mul (c₁₁ * M₀ + c₂₁ * M₁)
  have hu3 := hi3.const_mul (c₃₀ * M₀)
  rw [intervalIntegral.integral_add ((hu0.add hu1).add hu2) hu3,
      intervalIntegral.integral_add (hu0.add hu1) hu2,
      intervalIntegral.integral_add hu0 hu1]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hM0_eq]
  dsimp [M₁, M₂, M₃]
  ring

private lemma real_tanh_neg (z : ℝ) : Real.tanh (-z) = -Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
  ring

private lemma tanhSlope_even (z : ℝ) : tanhSlope (-z) = tanhSlope z := by
  unfold tanhSlope
  rw [real_tanh_neg]
  ring

private lemma tanhD2_odd (z : ℝ) : tanhD2 (-z) = -tanhD2 z := by
  unfold tanhD2
  rw [real_tanh_neg, tanhSlope_even]
  ring

private lemma real_tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hz) (Real.cosh_pos z)

/-- Exact 1D moments of the smooth `tanh` 2nd-jet derivative `tanhD2 u = -2 tanh(u) sech²(u)`
on `[-L, L]` for `L > 0`:
- `M₀ = 0`, `M₂ = 0` (by exact oddness),
- `M₁ = -2 * (Real.tanh L - L * tanhSlope L) < 0` (exact closed form via FTC),
- `0 < Real.tanh L - L * tanhSlope L`. -/
lemma tanhD2_moments {L : ℝ} (hL : 0 < L) :
    (∫ u in (-L)..L, tanhD2 u = 0) ∧
    (∫ u in (-L)..L, tanhD2 u * u = -2 * (Real.tanh L - L * tanhSlope L)) ∧
    (∫ u in (-L)..L, tanhD2 u * u ^ 2 = 0) ∧
    (0 < Real.tanh L - L * tanhSlope L) := by
  have htanh_all := (theorem_2_3_tanh_second_jet_mother_wavelet (X := ℝ) (k := 1) le_rfl 0 0
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)).2.2
  have hdtanh : ∀ z : ℝ, HasDerivAt Real.tanh (tanhSlope z) z := fun z => (htanh_all.1 z).1
  have hslope_pos : ∀ z : ℝ, 0 < tanhSlope z := fun z => (htanh_all.1 z).2.1
  have hdtanhSlope : ∀ z : ℝ, HasDerivAt tanhSlope (tanhD2 z) z := fun z => (htanh_all.2.1 z).1
  have hdtanhD2 : ∀ z : ℝ, HasDerivAt tanhD2 (tanhD3 z) z := fun z => (htanh_all.2.2.1 z).1
  have hcont_tanhD2 : Continuous tanhD2 := continuous_iff_continuousAt.mpr fun z =>
    (hdtanhD2 z).continuousAt
  have hm0 : ∫ u in (-L)..L, tanhD2 u = 0 := integral_odd_eq_zero tanhD2_odd
  have hm2 : ∫ u in (-L)..L, tanhD2 u * u ^ 2 = 0 :=
    integral_odd_eq_zero (fun u => by rw [tanhD2_odd]; ring)
  have hm1 : ∫ u in (-L)..L, tanhD2 u * u = -2 * (Real.tanh L - L * tanhSlope L) := by
    have hderiv : ∀ x ∈ Set.uIcc (-L) L,
        HasDerivAt (fun t : ℝ => t * tanhSlope t - Real.tanh t) (tanhD2 x * x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t * tanhSlope t)
          (1 * tanhSlope x + x * tanhD2 x) x := (hasDerivAt_id x).mul (hdtanhSlope x)
      refine (h1.sub (hdtanh x)).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun u : ℝ => tanhD2 u * u) MeasureTheory.volume (-L) L :=
      (hcont_tanhD2.mul continuous_id).intervalIntegrable (-L) L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        tanhSlope_even L, real_tanh_neg L]
    ring
  have hpos : 0 < Real.tanh L - L * tanhSlope L := by
    let φ : ℝ → ℝ := fun t => Real.tanh t - t * tanhSlope t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-t * tanhD2 t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s * tanhSlope s)
          (1 * tanhSlope t + t * tanhD2 t) t := (hasDerivAt_id t).mul (hdtanhSlope t)
      refine ((hdtanh t).sub h1).congr_deriv ?_
      ring
    have hcont : ContinuousOn φ (Set.Icc 0 L) :=
      fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 L) :=
      fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope φ hL hcont hdiff
    have hc_deriv : deriv φ c = -c * tanhD2 c := (hφ_deriv c).deriv
    rw [hc_deriv] at hderiv_eq
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hneg_pos : 0 < -c * tanhD2 c := by
      have hrew : -c * tanhD2 c = 2 * c * Real.tanh c * tanhSlope c := by
        unfold tanhD2; ring
      rw [hrew]
      have h1 : 0 < c := hc.1
      have h2 : 0 < Real.tanh c := real_tanh_pos_of_pos h1
      have h3 : 0 < tanhSlope c := hslope_pos c
      positivity
    have hslope_pos' : 0 < (φ L - φ 0) / (L - 0) := by linarith
    rw [hφ0, sub_zero, sub_zero, div_pos_iff_of_pos_right hL] at hslope_pos'
    exact hslope_pos'
  exact ⟨hm0, hm1, hm2, hpos⟩

/-- **Theorem 2.7 (Smooth `tanh` Oblique Curvature Leak & Inverse Characterization of Underperforming Activations)**:
For any symmetric window `L > 0`, oblique angle cosine `cosθ : ℝ`, and cubic Taylor coefficients
`c₀, c₁, c₂, c₁₁, c₂₂, c₁₂, c₃₀, c₂₁, c₁₂', c₀₃ : ℝ`:
1. **General Cubic Moment-Characterization Identity**:
   For any derivative profile `g : ℝ → ℝ` with integrable moments `M_k = ∫_{-L}^L u^k g(u) du`
   (`k = 0, 1, 2, 3`),
   `∫∫ g(u) g(v) P₃(u, v) = c₀ M₀² + (c₁ + c₂) M₀ M₁ + (c₁₁ + c₂₂) M₀ M₂ + c₁₂ M₁² + (c₃₀ + c₀₃) M₀ M₃ + (c₂₁ + c₁₂') M₁ M₂`.
2. **Inverse Failure Mode 1 (DC-Crosstalk Obstruction when `M₀ ≠ 0`)**:
   - Any continuous strictly positive slope `g > 0` on `[-L, L]` has `M₀ > 0`, producing
     unavoidable `cosθ * c₀ * M₀² ≠ 0` background-density crosstalk on constant density `c₀ ≠ 0`.
   - Concretely, the un-differenced 1st-jet `tanh` slope `tanhSlope` satisfies
     `∫_{-L}^L tanhSlope u du = 2 * Real.tanh L > 0`, incurring `4 * cosθ * c₀ * (Real.tanh L)²`
     DC crosstalk whenever `cosθ ≠ 0` and `c₀ ≠ 0`.
3. **Inverse Failure Mode 2 (Mixed-Hessian Blindness for Even Zero-Mean Profiles)**:
   Any even integrable profile `g (-u) = g u` with `M₀ = 0` automatically has `M₁ = 0` and `M₃ = 0`,
   so the entire cubic oblique cross-term vanishes identically (`= 0`) even when `c₁₂ ≠ 0` and
   `cosθ ≠ 0` — rendering the activation blind to mixed-Hessian curvature.
4. **Exact Smooth `tanh` 2nd-Jet Oblique Mixed-Hessian Curvature-Leak Theorem (`tanhD2`)**:
   The 2nd-jet `tanh` derivative `tanhD2 u = -2 tanh(u) sech²(u)` lies in the exact sweet spot
   (`M₀ = 0, M₂ = 0, M₁ = -2 (Real.tanh L - L * tanhSlope L) < 0`), cancelling all 9 non-mixed
   cubic monomials identically and isolating the mixed Hessian `c₁₂`:
   `cosθ * ∫∫ tanhD2 u * tanhD2 v * P₃(u, v) = cosθ * (4 * (Real.tanh L - L * tanhSlope L)²) * c₁₂`
   with strictly positive sensitivity `0 < 4 * (Real.tanh L - L * tanhSlope L)²`, and every
   4th-order remainder `|R u v| ≤ M₄ * L⁴` is bounded by `4 * |cosθ| * M₄ * L⁶`. -/
theorem theorem_2_7_tanh_oblique_leak_and_activation_dichotomy
    {L : ℝ} (hL : 0 < L) (cosθ : ℝ)
    (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) :
    -- (1) General cubic moment-characterization identity
    (∀ (g : ℝ → ℝ),
      IntervalIntegrable (fun u => g u * (1 : ℝ)) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 2) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 3) MeasureTheory.volume (-L) L →
      ∫ u in (-L)..L, ∫ v in (-L)..L,
          g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
        c₀ * (∫ u in (-L)..L, g u) ^ 2 +
        (c₁ + c₂) * (∫ u in (-L)..L, g u) * (∫ u in (-L)..L, g u * u) +
        (c₁₁ + c₂₂) * (∫ u in (-L)..L, g u) * (∫ u in (-L)..L, g u * u ^ 2) +
        c₁₂ * (∫ u in (-L)..L, g u * u) ^ 2 +
        (c₃₀ + c₀₃) * (∫ u in (-L)..L, g u) * (∫ u in (-L)..L, g u * u ^ 3) +
        (c₂₁ + c₁₂') * (∫ u in (-L)..L, g u * u) * (∫ u in (-L)..L, g u * u ^ 2)) ∧
    -- (2) Failure Mode 1: DC-crosstalk obstruction for positive slopes & concrete tanhSlope witness
    ((∀ (g : ℝ → ℝ), Continuous g → (∀ u ∈ Set.Icc (-L) L, 0 < g u) →
        0 < ∫ u in (-L)..L, g u ∧
        (cosθ ≠ 0 → c₀ ≠ 0 →
          cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
            g u * g v * obliqueCubicPoly c₀ 0 0 0 0 0 0 0 0 0 u v) ≠ 0)) ∧
      (∫ u in (-L)..L, tanhSlope u = 2 * Real.tanh L ∧
        0 < 2 * Real.tanh L ∧
        cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
          tanhSlope u * tanhSlope v * obliqueCubicPoly c₀ 0 0 0 0 0 0 0 0 0 u v) =
          cosθ * c₀ * (2 * Real.tanh L) ^ 2)) ∧
    -- (3) Failure Mode 2: Even zero-mean profiles are completely blind to mixed Hessian c₁₂
    (∀ (g : ℝ → ℝ),
      (∀ u : ℝ, g (-u) = g u) →
      (∫ u in (-L)..L, g u = 0) →
      IntervalIntegrable (fun u => g u * (1 : ℝ)) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 2) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 3) MeasureTheory.volume (-L) L →
      cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
        g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) = 0) ∧
    -- (4) Exact smooth tanh 2nd-jet oblique mixed-Hessian leak + O(L⁶) remainder bound
    (0 < 4 * (Real.tanh L - L * tanhSlope L) ^ 2 ∧
      cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
          tanhD2 u * tanhD2 v *
            obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
        cosθ * (4 * (Real.tanh L - L * tanhSlope L) ^ 2) * c₁₂ ∧
      (∀ (R : ℝ → ℝ → ℝ) (M₄ : ℝ), 0 ≤ M₄ →
        (∀ u ∈ Set.Icc (-L) L, ∀ v ∈ Set.Icc (-L) L, |R u v| ≤ M₄ * L ^ 4) →
        |cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v)| ≤
          4 * |cosθ| * M₄ * L ^ 6)) := by
  have htanh_all := (theorem_2_3_tanh_second_jet_mother_wavelet (X := ℝ) (k := 1) le_rfl 0 0
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)).2.2
  have hdtanh : ∀ z : ℝ, HasDerivAt Real.tanh (tanhSlope z) z := fun z => (htanh_all.1 z).1
  have hdtanhSlope : ∀ z : ℝ, HasDerivAt tanhSlope (tanhD2 z) z := fun z => (htanh_all.2.1 z).1
  have hdtanhD2 : ∀ z : ℝ, HasDerivAt tanhD2 (tanhD3 z) z := fun z => (htanh_all.2.2.1 z).1
  have htanhD2_le : ∀ z : ℝ, |tanhD2 z| ≤ 1 := fun z => (htanh_all.2.1 z).2
  have hcont_tanhSlope : Continuous tanhSlope := continuous_iff_continuousAt.mpr fun z =>
    (hdtanhSlope z).continuousAt
  have hcont_tanhD2 : Continuous tanhD2 := continuous_iff_continuousAt.mpr fun z =>
    (hdtanhD2 z).continuousAt
  refine ⟨fun g hi0 hi1 hi2 hi3 =>
      oblique_cubic_moment_identity hi0 hi1 hi2 hi3 c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Failure Mode 1 (general strictly positive continuous slope)
    intro g hg_cont hg_pos
    have hM0_pos : 0 < ∫ u in (-L)..L, g u :=
      intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn
        (fun u hu => (hg_pos u ⟨hu.1.le, hu.2⟩).le) ⟨0, ⟨by linarith, by linarith⟩, hg_pos 0 ⟨by linarith, by linarith⟩⟩
    refine ⟨hM0_pos, ?_⟩
    intro hcos hc0
    have hid := oblique_cubic_moment_identity
      ((hg_cont.mul continuous_const).intervalIntegrable (-L) L)
      ((hg_cont.mul continuous_id).intervalIntegrable (-L) L)
      ((hg_cont.mul (continuous_pow 2)).intervalIntegrable (-L) L)
      ((hg_cont.mul (continuous_pow 3)).intervalIntegrable (-L) L)
      c₀ 0 0 0 0 0 0 0 0 0
    simp only [zero_mul, add_zero] at hid
    rw [hid]
    exact mul_ne_zero hcos (mul_ne_zero hc0 (pow_ne_zero 2 hM0_pos.ne'))
  · -- Failure Mode 1 (concrete tanhSlope witness)
    have hM0_slope : ∫ u in (-L)..L, tanhSlope u = 2 * Real.tanh L := by
      have hint : IntervalIntegrable tanhSlope MeasureTheory.volume (-L) L :=
        hcont_tanhSlope.intervalIntegrable (-L) L
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdtanh x) hint,
          real_tanh_neg L]
      ring
    have h2tanh_pos : 0 < 2 * Real.tanh L := by
      have := real_tanh_pos_of_pos hL; linarith
    have hid := oblique_cubic_moment_identity
      ((hcont_tanhSlope.mul continuous_const).intervalIntegrable (-L) L)
      ((hcont_tanhSlope.mul continuous_id).intervalIntegrable (-L) L)
      ((hcont_tanhSlope.mul (continuous_pow 2)).intervalIntegrable (-L) L)
      ((hcont_tanhSlope.mul (continuous_pow 3)).intervalIntegrable (-L) L)
      c₀ 0 0 0 0 0 0 0 0 0
    simp only [zero_mul, add_zero] at hid
    refine ⟨hM0_slope, h2tanh_pos, ?_⟩
    rw [hid, hM0_slope]
    ring
  · -- Failure Mode 2 (even zero-mean profile => M₁ = M₃ = 0 => total cubic leak = 0)
    intro g heven hM0 hi0 hi1 hi2 hi3
    have hM1 : ∫ u in (-L)..L, g u * u = 0 :=
      integral_odd_eq_zero (fun u => by rw [heven]; ring)
    have hM3 : ∫ u in (-L)..L, g u * u ^ 3 = 0 :=
      integral_odd_eq_zero (fun u => by rw [heven]; ring)
    have hid := oblique_cubic_moment_identity hi0 hi1 hi2 hi3 c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃
    rw [hid, hM0, hM1, hM3]
    ring
  · -- Smooth tanh 2nd-jet (tanhD2) exact oblique mixed-Hessian leak + O(L⁶) remainder bound
    obtain ⟨hm0, hm1, hm2, hsens_pos⟩ := tanhD2_moments hL
    have hcoeff_pos : 0 < 4 * (Real.tanh L - L * tanhSlope L) ^ 2 := by positivity
    have hid := oblique_cubic_moment_identity
      ((hcont_tanhD2.mul continuous_const).intervalIntegrable (-L) L)
      ((hcont_tanhD2.mul continuous_id).intervalIntegrable (-L) L)
      ((hcont_tanhD2.mul (continuous_pow 2)).intervalIntegrable (-L) L)
      ((hcont_tanhD2.mul (continuous_pow 3)).intervalIntegrable (-L) L)
      c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃
    have hexact :
        cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
            tanhD2 u * tanhD2 v *
              obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
          cosθ * (4 * (Real.tanh L - L * tanhSlope L) ^ 2) * c₁₂ := by
      rw [hid, hm0, hm1, hm2]
      ring
    refine ⟨hcoeff_pos, hexact, ?_⟩
    intro R M₄ hM₄ hR
    rw [abs_mul]
    have hle : (-L) ≤ L := by linarith
    have hinner_bd : ∀ u ∈ Set.Icc (-L) L,
        |∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v| ≤ (M₄ * L ^ 4) * (2 * L) := by
      intro u hu
      have hpt : ∀ v ∈ Set.uIoc (-L) L,
          ‖tanhD2 u * tanhD2 v * R u v‖ ≤ M₄ * L ^ 4 := by
        intro v hv
        rw [Set.uIoc_of_le hle] at hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |tanhD2 u| * |tanhD2 v| ≤ 1 := by
          nlinarith [htanhD2_le u, htanhD2_le v, abs_nonneg (tanhD2 u), abs_nonneg (tanhD2 v)]
        have h2 : |R u v| ≤ M₄ * L ^ 4 := hR u hu v ⟨hv.1.le, hv.2⟩
        nlinarith [abs_nonneg (R u v), mul_nonneg hM₄ (pow_nonneg hL.le 4)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hnorm
      have habs : |L - -L| = 2 * L := by rw [abs_of_pos (by linarith)]; ring
      rw [habs] at hnorm
      exact hnorm
    have houter_pt : ∀ u ∈ Set.uIoc (-L) L,
        ‖∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v‖ ≤ (M₄ * L ^ 4) * (2 * L) := by
      intro u hu
      rw [Set.uIoc_of_le hle] at hu
      rw [Real.norm_eq_abs]
      exact hinner_bd u ⟨hu.1.le, hu.2⟩
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const houter_pt
    rw [Real.norm_eq_abs] at houter
    have habs : |L - -L| = 2 * L := by rw [abs_of_pos (by linarith)]; ring
    rw [habs] at houter
    have hbound : |∫ u in (-L)..L, ∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v| ≤ 4 * M₄ * L ^ 6 := by
      linarith [show (M₄ * L ^ 4) * (2 * L) * (2 * L) = 4 * M₄ * L ^ 6 by ring]
    have hfinal := mul_le_mul_of_nonneg_left hbound (abs_nonneg cosθ)
    linarith [show |cosθ| * (4 * M₄ * L ^ 6) = 4 * |cosθ| * M₄ * L ^ 6 by ring]

/-! ## Section 8: Depth-2 `ReLU` `m`-Dimensional `ℓ¹`-Pyramid Wavelet Packet (Theorem 2.8) -/

/-- Depth-2 `ReLU` composition of `m` Layer-1 compactly supported hat wavelets with threshold
`(m - 1) * δ + τ`: `relu ((∑ j, reluHatWavelet δ (u j)) - ((m - 1) * δ + τ))`. -/
def depth2ReluPyramid {m : ℕ} (δ τ : ℝ) (u : Fin m → ℝ) : ℝ :=
  relu ((∑ j : Fin m, reluHatWavelet δ (u j)) - (((m : ℝ) - 1) * δ + τ))

/-- **Theorem 2.8 (Exact Depth-2 `ReLU` `m`-Dimensional `ℓ¹`-Pyramid Mother Wavelet Packet)**:
For any dimension `m ≥ 1`, scale `δ > 0`, threshold `0 < τ < δ`, and coordinates `u : Fin m → ℝ`:
1. **Exact Closed-Form `ℓ¹`-Pyramid Identity**:
   `depth2ReluPyramid δ τ u = max ((δ - τ) - ∑ j, |u j|) 0` identically for every `u : Fin m → ℝ`.
2. **Strict Compact Cross-Polytope Support**:
   - `∑ j, |u j| ≥ δ - τ → depth2ReluPyramid δ τ u = 0`,
   - `depth2ReluPyramid δ τ 0 = δ - τ`,
   - `∑ j, |u j| < δ - τ → 0 < depth2ReluPyramid δ τ u`. -/
theorem theorem_2_8_depth2_relu_l1_pyramid_wavelet_packet
    {m : ℕ} (hm : 1 ≤ m) {δ τ : ℝ} (hδ : 0 < δ) (hτ0 : 0 < τ) (hτδ : τ < δ) :
    (∀ u : Fin m → ℝ,
      depth2ReluPyramid δ τ u = max ((δ - τ) - ∑ j : Fin m, |u j|) 0) ∧
    (∀ u : Fin m → ℝ, δ - τ ≤ ∑ j : Fin m, |u j| → depth2ReluPyramid δ τ u = 0) ∧
    depth2ReluPyramid δ τ (fun _ : Fin m => (0 : ℝ)) = δ - τ ∧
    (∀ u : Fin m → ℝ, ∑ j : Fin m, |u j| < δ - τ → 0 < depth2ReluPyramid δ τ u) := by
  have hhat := (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.1
  have hhat_le : ∀ z : ℝ, reluHatWavelet δ z ≤ δ := by
    intro z
    rw [hhat z]
    exact max_le (by linarith [abs_nonneg z]) hδ.le
  have hid : ∀ u : Fin m → ℝ,
      depth2ReluPyramid δ τ u = max ((δ - τ) - ∑ j : Fin m, |u j|) 0 := by
    intro u
    unfold depth2ReluPyramid relu
    by_cases hall : ∀ j : Fin m, |u j| ≤ δ
    · have hsum : ∑ j : Fin m, reluHatWavelet δ (u j) = (m : ℝ) * δ - ∑ j : Fin m, |u j| := by
        have hterm : ∀ j : Fin m, reluHatWavelet δ (u j) = δ - |u j| := fun j => by
          rw [hhat (u j), max_eq_left (by linarith [hall j])]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      congr 1
      ring
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hj₀_zero : reluHatWavelet δ (u j₀) = 0 :=
        (theorem_2_4_relu_kink_haar_and_hat_wavelets hδ).2.2.1 (u j₀) hj₀.le
      have hsum_le : ∑ j : Fin m, reluHatWavelet δ (u j) ≤ ((m : ℝ) - 1) * δ := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin m => reluHatWavelet δ (u j))
          (Finset.mem_univ j₀)
        rw [hj₀_zero, zero_add] at hsplit
        rw [← hsplit]
        calc
          ∑ j ∈ Finset.univ.erase j₀, reluHatWavelet δ (u j)
            ≤ ∑ _j ∈ Finset.univ.erase j₀, δ :=
              Finset.sum_le_sum fun j _ => hhat_le (u j)
          _ = (((Finset.univ.erase j₀).card : ℕ) : ℝ) * δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((m : ℝ) - 1) * δ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
                Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]
      have hnorm_ge : δ < ∑ j : Fin m, |u j| := by
        have hsingle : |u j₀| ≤ ∑ j : Fin m, |u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ j₀)
        linarith
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro u hu
    rw [hid u, max_eq_right (by linarith)]
  · rw [hid (fun _ => 0)]
    simp only [abs_zero, Finset.sum_const_zero, sub_zero]
    exact max_eq_left (by linarith)
  · intro u hu
    rw [hid u, max_eq_left (by linarith)]
    linarith

/-! ## Section 9: RMSNorm Tangential Projection & Softmax Attention Internal Ratchet (Theorem 2.9) -/

/-- Orthogonal tangential projection `P_{h^\perp}(v) = v - (⟨h, v⟩ / ‖h‖²) • h` appearing in the
exact Jacobian of RMSNorm / LayerNorm. -/
def rmsTangentialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h v : E) : E :=
  v - (inner ℝ h v / ‖h‖ ^ 2) • h

/-- Softmax 1st-jet covariance `Cov_p(δs, v) = ∑_t p_t (δs_t - E_p[δs]) • v_t`. -/
def attnFirstJetCov {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    (p δs : Fin T → ℝ) (v : Fin T → E) : E :=
  let μ := ∑ t : Fin T, p t * δs t
  ∑ t : Fin T, (p t * (δs t - μ)) • v t

/-- Softmax 2nd-jet mother wavelet `Cov_p((δs - E_p[δs])², v) = ∑_t p_t ((δs_t - μ)² - Var_p) • v_t`. -/
def attnSecondJetCov {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    (p δs : Fin T → ℝ) (v : Fin T → E) : E :=
  let μ := ∑ t : Fin T, p t * δs t
  let var := ∑ t : Fin T, p t * (δs t - μ) ^ 2
  ∑ t : Fin T, (p t * ((δs t - μ) ^ 2 - var)) • v t

/-- **Theorem 2.9 (RMSNorm Tangential Projection & Softmax Attention Internal Ratchet)**:
1. **RMSNorm Tangential Projection**: For any nonzero hidden state `h ≠ 0`:
   - Every radial shift `c • h` is annihilated: `rmsTangentialProj h (c • h) = 0`.
   - Every orthogonal normal split (`⟨h, δ⟩ = 0`) passes through unattenuated:
     `rmsTangentialProj h δ = δ`.
   - The output is always orthogonal to `h`: `⟨h, rmsTangentialProj h v⟩ = 0`.
2. **Softmax Attention Internal Ratchet**: For any attention distribution `p : Fin T → ℝ`
   (`0 ≤ p t`, `∑ p t = 1`) sharpening onto a dominant token `t*` with tail mass
   `1 - p t* ≤ ε` (`0 ≤ ε`), any bounded score split `|δs t| ≤ B_s` (`0 ≤ B_s`) and bounded
   values `‖v t‖ ≤ B_v` (`0 ≤ B_v`):
   - `‖attnFirstJetCov p δs v‖ ≤ 4 * B_s * B_v * ε`, and
   - `‖attnSecondJetCov p δs v‖ ≤ 16 * B_s ^ 2 * B_v * ε`.
   In particular, exponential 1-hot sharpening (`ε ≤ (T - 1) * exp (-γ_attn)`) exponentially
   freezes BOTH 1st-order gradients and 2nd-jet head splitting. -/
theorem theorem_2_9_rmsnorm_and_softmax_attention_ratchet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E} (hh : h ≠ 0) :
    -- (1) RMSNorm tangential projection identities
    ((∀ c : ℝ, rmsTangentialProj h (c • h) = 0) ∧
     (∀ δ : E, inner ℝ h δ = 0 → rmsTangentialProj h δ = δ) ∧
     (∀ v : E, inner ℝ h (rmsTangentialProj h v) = 0)) ∧
    -- (2) Softmax Attention internal exponential ratchet on 1st-jet and 2nd-jet covariances
    (∀ {T : ℕ} (p δs : Fin T → ℝ) (v : Fin T → E) (t₀ : Fin T) {ε B_s B_v : ℝ},
      (∀ t : Fin T, 0 ≤ p t) →
      (∑ t : Fin T, p t = 1) →
      1 - p t₀ ≤ ε →
      0 ≤ B_s → 0 ≤ B_v →
      (∀ t : Fin T, |δs t| ≤ B_s) →
      (∀ t : Fin T, ‖v t‖ ≤ B_v) →
      ‖attnFirstJetCov p δs v‖ ≤ 4 * B_s * B_v * ε ∧
      ‖attnSecondJetCov p δs v‖ ≤ 16 * B_s ^ 2 * B_v * ε) := by
  have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hnorm_ne : ‖h‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c
    unfold rmsTangentialProj
    rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ c hnorm_ne, sub_self]
  · intro δ hδ
    unfold rmsTangentialProj
    rw [hδ, zero_div, zero_smul, sub_zero]
  · intro v
    unfold rmsTangentialProj
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_ne, sub_self]
  · intro T p δs v t₀ ε B_s B_v hp_nn hp_sum htail hBs hBv hδs hv
    set μ : ℝ := ∑ t : Fin T, p t * δs t
    set var : ℝ := ∑ t : Fin T, p t * (δs t - μ) ^ 2
    have hpt₀_le1 : p t₀ ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun t _ => hp_nn t) (Finset.mem_univ t₀)
    have herase_sum : ∑ t ∈ Finset.univ.erase t₀, p t = 1 - p t₀ := by
      have hsp := Finset.add_sum_erase Finset.univ p (Finset.mem_univ t₀)
      linarith
    have hμ_abs : |μ| ≤ B_s := by
      calc
        |μ| ≤ ∑ t : Fin T, |p t * δs t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T, p t * B_s := Finset.sum_le_sum fun t _ => by
            rw [abs_mul, abs_of_nonneg (hp_nn t)]
            exact mul_le_mul_of_nonneg_left (hδs t) (hp_nn t)
        _ = (∑ t : Fin T, p t) * B_s := (Finset.sum_mul ..).symm
        _ = B_s := by rw [hp_sum, one_mul]
    have hdiff_le : ∀ t : Fin T, |δs t - μ| ≤ 2 * B_s := fun t => by
      have h1 := abs_sub (δs t) μ
      linarith [hδs t, hμ_abs]
    have hdiff_t0 : |δs t₀ - μ| ≤ 2 * B_s * (1 - p t₀) := by
      have hrew : δs t₀ - μ = ∑ t : Fin T, p t * (δs t₀ - δs t) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        rfl
      rw [hrew]
      have hsp := Finset.add_sum_erase Finset.univ (fun t : Fin T => p t * (δs t₀ - δs t))
        (Finset.mem_univ t₀)
      simp only [sub_self, mul_zero, zero_add] at hsp
      rw [← hsp]
      calc
        |∑ t ∈ Finset.univ.erase t₀, p t * (δs t₀ - δs t)|
          ≤ ∑ t ∈ Finset.univ.erase t₀, |p t * (δs t₀ - δs t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (2 * B_s) := Finset.sum_le_sum fun t _ => by
            rw [abs_mul, abs_of_nonneg (hp_nn t)]
            exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (δs t₀) (δs t), hδs t₀, hδs t]) (hp_nn t)
        _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (2 * B_s) := (Finset.sum_mul ..).symm
        _ = 2 * B_s * (1 - p t₀) := by rw [herase_sum]; ring
    have hvar_nn : 0 ≤ var := Finset.sum_nonneg fun t _ => mul_nonneg (hp_nn t) (sq_nonneg _)
    have hvar_le : var ≤ 4 * B_s ^ 2 * (1 - p t₀) := by
      have hmin : var ≤ ∑ t : Fin T, p t * (δs t - δs t₀) ^ 2 := by
        have hident : ∑ t : Fin T, p t * (δs t - δs t₀) ^ 2 =
            var + (μ - δs t₀) ^ 2 := by
          have hexp : ∀ t : Fin T, p t * (δs t - δs t₀) ^ 2 =
              p t * (δs t - μ) ^ 2 + 2 * (μ - δs t₀) * (p t * (δs t - μ)) +
              p t * (μ - δs t₀) ^ 2 := fun t => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
          have hzero : ∑ t : Fin T, p t * (δs t - μ) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
            exact sub_self μ
          rw [hzero, mul_zero, add_zero]
        linarith [sq_nonneg (μ - δs t₀)]
      have hsp2 := Finset.add_sum_erase Finset.univ (fun t : Fin T => p t * (δs t - δs t₀) ^ 2)
        (Finset.mem_univ t₀)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at hsp2
      rw [← hsp2] at hmin
      calc
        var ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (δs t - δs t₀) ^ 2 := hmin
        _ ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (4 * B_s ^ 2) := Finset.sum_le_sum fun t _ => by
            have hsub : |δs t - δs t₀| ≤ 2 * B_s := by linarith [abs_sub (δs t) (δs t₀), hδs t, hδs t₀]
            have hsq : (δs t - δs t₀) ^ 2 ≤ 4 * B_s ^ 2 := by
              nlinarith [sq_abs (δs t - δs t₀), abs_nonneg (δs t - δs t₀), hsub]
            exact mul_le_mul_of_nonneg_left hsq (hp_nn t)
        _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (4 * B_s ^ 2) := (Finset.sum_mul ..).symm
        _ = 4 * B_s ^ 2 * (1 - p t₀) := by rw [herase_sum]; ring
    have h1_bound : ‖attnFirstJetCov p δs v‖ ≤ 4 * B_s * B_v * ε := by
      unfold attnFirstJetCov
      dsimp only
      have hsum_bd : ‖∑ t : Fin T, (p t * (δs t - μ)) • v t‖ ≤
          ∑ t : Fin T, ‖(p t * (δs t - μ)) • v t‖ := norm_sum_le _ _
      have hsp := Finset.add_sum_erase Finset.univ
        (fun t : Fin T => ‖(p t * (δs t - μ)) • v t‖) (Finset.mem_univ t₀)
      rw [← hsp] at hsum_bd
      have ht0_bd : ‖(p t₀ * (δs t₀ - μ)) • v t₀‖ ≤ 2 * B_s * B_v * (1 - p t₀) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t₀)]
        have h1 : p t₀ * |δs t₀ - μ| ≤ 1 * (2 * B_s * (1 - p t₀)) :=
          mul_le_mul hpt₀_le1 hdiff_t0 (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 (hv t₀) (norm_nonneg _) (by positivity : 0 ≤ 1 * (2 * B_s * (1 - p t₀)))
        linarith
      have herase_bd : ∑ t ∈ Finset.univ.erase t₀, ‖(p t * (δs t - μ)) • v t‖ ≤
          2 * B_s * B_v * (1 - p t₀) := by
        calc
          ∑ t ∈ Finset.univ.erase t₀, ‖(p t * (δs t - μ)) • v t‖
            ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (2 * B_s * B_v) := Finset.sum_le_sum fun t _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t)]
              have h1 := mul_le_mul_of_nonneg_left (hdiff_le t) (hp_nn t)
              have h2 := mul_le_mul h1 (hv t) (norm_nonneg _) (mul_nonneg (hp_nn t) (by positivity))
              linarith
          _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (2 * B_s * B_v) := (Finset.sum_mul ..).symm
          _ = 2 * B_s * B_v * (1 - p t₀) := by rw [herase_sum]; ring
      have h4 : 4 * B_s * B_v * (1 - p t₀) ≤ 4 * B_s * B_v * ε :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      linarith
    have h2_bound : ‖attnSecondJetCov p δs v‖ ≤ 16 * B_s ^ 2 * B_v * ε := by
      unfold attnSecondJetCov
      dsimp only
      have hsum_bd : ‖∑ t : Fin T, (p t * ((δs t - μ) ^ 2 - var)) • v t‖ ≤
          ∑ t : Fin T, ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖ := norm_sum_le _ _
      have hsp := Finset.add_sum_erase Finset.univ
        (fun t : Fin T => ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖) (Finset.mem_univ t₀)
      rw [← hsp] at hsum_bd
      have h1_le : 0 ≤ 1 - p t₀ := by linarith
      have ht0_diff : |(δs t₀ - μ) ^ 2 - var| ≤ 8 * B_s ^ 2 * (1 - p t₀) := by
        have ht0_sq : (δs t₀ - μ) ^ 2 ≤ 4 * B_s ^ 2 * (1 - p t₀) := by
          have hsq1 : (δs t₀ - μ) ^ 2 ≤ 4 * B_s ^ 2 * (1 - p t₀) ^ 2 := by
            nlinarith [sq_abs (δs t₀ - μ), abs_nonneg (δs t₀ - μ), hdiff_t0]
          have hle1 : (1 - p t₀) ^ 2 ≤ 1 - p t₀ := by nlinarith [hp_nn t₀]
          nlinarith [sq_nonneg B_s]
        rw [abs_le]
        constructor <;> linarith [sq_nonneg (δs t₀ - μ)]
      have ht0_bd : ‖(p t₀ * ((δs t₀ - μ) ^ 2 - var)) • v t₀‖ ≤ 8 * B_s ^ 2 * B_v * (1 - p t₀) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t₀)]
        have h1 : p t₀ * |(δs t₀ - μ) ^ 2 - var| ≤ 1 * (8 * B_s ^ 2 * (1 - p t₀)) :=
          mul_le_mul hpt₀_le1 ht0_diff (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 (hv t₀) (norm_nonneg _) (by positivity)
        linarith
      have hvar_4Bs : var ≤ 4 * B_s ^ 2 := by nlinarith [hp_nn t₀, sq_nonneg B_s]
      have herase_bd : ∑ t ∈ Finset.univ.erase t₀, ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖ ≤
          8 * B_s ^ 2 * B_v * (1 - p t₀) := by
        calc
          ∑ t ∈ Finset.univ.erase t₀, ‖(p t * ((δs t - μ) ^ 2 - var)) • v t‖
            ≤ ∑ t ∈ Finset.univ.erase t₀, p t * (8 * B_s ^ 2 * B_v) := Finset.sum_le_sum fun t _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t)]
              have hsq : (δs t - μ) ^ 2 ≤ 4 * B_s ^ 2 := by
                nlinarith [sq_abs (δs t - μ), abs_nonneg (δs t - μ), hdiff_le t]
              have hd : |(δs t - μ) ^ 2 - var| ≤ 8 * B_s ^ 2 := by
                rw [abs_le]
                constructor <;> linarith [sq_nonneg (δs t - μ)]
              have h1 := mul_le_mul_of_nonneg_left hd (hp_nn t)
              have h2 := mul_le_mul h1 (hv t) (norm_nonneg _) (mul_nonneg (hp_nn t) (by positivity))
              linarith
          _ = (∑ t ∈ Finset.univ.erase t₀, p t) * (8 * B_s ^ 2 * B_v) := (Finset.sum_mul ..).symm
          _ = 8 * B_s ^ 2 * B_v * (1 - p t₀) := by rw [herase_sum]; ring
      have h16 : 16 * B_s ^ 2 * B_v * (1 - p t₀) ≤ 16 * B_s ^ 2 * B_v * ε :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      linarith
    exact ⟨h1_bound, h2_bound⟩

/-! ## Section 10: BatchNorm Data-Axis Duality & Multiplicative Parameter Cloud (Theorem 2.10) -/

/-- BatchNorm data-axis tangential projection on a mini-batch of size `m`:
`P_BN(v)_i = v_i - ((∑_j v_j) / m) - ((∑_j zhat_j v_j) / m) * zhat_i`,
which is the exact data-axis (`r`-axis) dual of `rmsTangentialProj` (`s`-axis). -/
def bnDataTangentialProj {m : ℕ} (zhat v : Fin m → ℝ) : Fin m → ℝ :=
  let mR : ℝ := (m : ℝ)
  let mean_v : ℝ := (∑ j : Fin m, v j) / mR
  let dot_zv : ℝ := (∑ j : Fin m, zhat j * v j) / mR
  fun i => v i - mean_v - dot_zv * zhat i

/-- **Theorem 2.10 (BatchNorm Data-Axis Duality & Scale-Relative Multiplicative Cloud)**:
1. **Exact Data-Axis (`r`-Axis) Tangential Projection**:
   For any mini-batch size `m ≥ 1` and any normalized batch-activation vector `zhat : Fin m → ℝ`
   satisfying zero mean `∑ i, zhat i = 0` and unit variance `∑ i, (zhat i)^2 = m`:
   - **DC shell (`r = 0`) annihilation**: `bnDataTangentialProj zhat (fun _ => c) = 0`.
   - **Radial rescaling annihilation**: `bnDataTangentialProj zhat (fun i => c * zhat i) = 0`.
   - **Orthogonal `r ≥ 1` data-shell preservation**: if `∑ i, δ i = 0` and `∑ i, zhat i * δ i = 0`,
     then `bnDataTangentialProj zhat δ = δ`.
   - **Exact orthogonality of output**: for every `v`, `∑ i, bnDataTangentialProj zhat v i = 0` and
     `∑ i, zhat i * bnDataTangentialProj zhat v i = 0`.
2. **Exact Scale-Relative Multiplicative Parameter Cloud Identity**:
   For any channel weight `w : X`, input `x : X`, batch statistics `(μ_B, σ_B)` (`σ_B ≠ 0`), and
   population statistics `(μ_pop, σ_pop)` (`σ_pop ≠ 0`):
   `(⟨w, x⟩ - μ_B) / σ_B = (⟨(σ_pop / σ_B) • w, x⟩ - (σ_pop / σ_B) * μ_B) / σ_pop`,
   proving that mini-batch statistics fluctuations are algebraically identical to a
   **scale-relative (multiplicative) parameter cloud** `w ↦ (σ_pop / σ_B) • w`. -/
theorem theorem_2_10_batchnorm_data_axis_duality_and_multiplicative_cloud
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    -- (1) Exact BatchNorm data-axis (r-axis) tangential projection
    (∀ {m : ℕ}, 1 ≤ m → ∀ (zhat : Fin m → ℝ),
      (∑ i : Fin m, zhat i = 0) →
      (∑ i : Fin m, (zhat i) ^ 2 = (m : ℝ)) →
      (∀ c : ℝ, bnDataTangentialProj zhat (fun _ => c) = fun _ => 0) ∧
      (∀ c : ℝ, bnDataTangentialProj zhat (fun i => c * zhat i) = fun _ => 0) ∧
      (∀ δ : Fin m → ℝ, (∑ i : Fin m, δ i = 0) → (∑ i : Fin m, zhat i * δ i = 0) →
        bnDataTangentialProj zhat δ = δ) ∧
      (∀ v : Fin m → ℝ,
        (∑ i : Fin m, bnDataTangentialProj zhat v i = 0) ∧
        (∑ i : Fin m, zhat i * bnDataTangentialProj zhat v i = 0))) ∧
    -- (2) Exact scale-relative multiplicative parameter cloud identity
    (∀ (w x : X) (μ_B σ_B σ_pop : ℝ), σ_B ≠ 0 → σ_pop ≠ 0 →
      (inner ℝ w x - μ_B) / σ_B =
        (inner ℝ ((σ_pop / σ_B) • w) x - (σ_pop / σ_B) * μ_B) / σ_pop) := by
  refine ⟨?_, ?_⟩
  · intro m hm zhat hmean hvar
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      ext i
      unfold bnDataTangentialProj
      dsimp only
      have h1 : (∑ _j : Fin m, c) / (m : ℝ) = c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ c hm_ne]
      have h2 : (∑ j : Fin m, zhat j * c) / (m : ℝ) = 0 := by
        rw [← Finset.sum_mul, hmean, zero_mul, zero_div]
      rw [h1, h2]
      ring
    · intro c
      ext i
      unfold bnDataTangentialProj
      dsimp only
      have h1 : (∑ j : Fin m, c * zhat j) / (m : ℝ) = 0 := by
        rw [← Finset.mul_sum, hmean, mul_zero, zero_div]
      have h2 : (∑ j : Fin m, zhat j * (c * zhat j)) / (m : ℝ) = c := by
        have hrew : ∀ j : Fin m, zhat j * (c * zhat j) = c * (zhat j) ^ 2 := fun j => by ring
        simp_rw [hrew, ← Finset.mul_sum, hvar, mul_div_cancel_right₀ c hm_ne]
      rw [h1, h2]
      ring
    · intro δ hδ1 hδ2
      ext i
      unfold bnDataTangentialProj
      rw [hδ1, hδ2, zero_div, sub_zero, zero_mul, sub_zero]
    · intro v
      unfold bnDataTangentialProj
      constructor
      · simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hmean, mul_zero, sub_zero,
          mul_div_cancel₀ _ hm_ne, sub_self]
      · have hrew : ∀ i : Fin m,
            zhat i * (v i - (∑ j : Fin m, v j) / (m : ℝ) -
              (∑ j : Fin m, zhat j * v j) / (m : ℝ) * zhat i) =
              zhat i * v i - ((∑ j : Fin m, v j) / (m : ℝ)) * zhat i -
                ((∑ j : Fin m, zhat j * v j) / (m : ℝ)) * (zhat i) ^ 2 := fun i => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hvar, mul_zero, sub_zero,
          div_mul_cancel₀ _ hm_ne, sub_self]
  · intro w x μ_B σ_B σ_pop hσB hσpop
    rw [inner_smul_left, RCLike.conj_to_real]
    field_simp [hσB, hσpop]

end
end
end Paper.Ch2JetWavelets
