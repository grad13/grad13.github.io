module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch2MetricJetCoupling — Metric Birth from Singular Fibers & EoS–Jet Coupling

Formalizes the two exact coupling theorems uniting Manifold Geometry (Part A Gauss–Newton metric)
and Jet Harmonics (Part B / second-order jet `D²Φ`):

1. `theorem_3_1_metric_birth_equation` (Metric Birth from Singular Fibers):
   Along `θ(t) = θ₀ + t • u` with linearized first jet
   `DPhi_t t v = DPhi0 v + t • D2Phi0 u v + R t v` and Part A metric
   `gA_t t v = D2l (DPhi_t t v) (DPhi_t t v)`:
   - **(a)** At `t = 0` with `R 0 v = 0`, `gA_t 0 v = 0` for every `v ∈ LinearMap.ker DPhi0`.
   - **(b)** Exact birth expansion on `v ∈ LinearMap.ker DPhi0`:
     `gA_t t v = t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) + t * (D2l (D2Phi0 u v) (R t v) + D2l (R t v) (D2Phi0 u v)) + D2l (R t v) (R t v)`,
     reducing to `t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v)` when `R t v = 0`, which is strictly
     positive for `t ≠ 0` whenever `D2Phi0 u v ≠ 0` and `D2l` is strictly positive definite.

2. `theorem_3_2_metric_evolution_and_eos_coupling` ($n = 3$ Metric Evolution & EoS Coupling):
   For a pushforward curve `φ : ℝ → F` (`φ(s) = DPhi_{θ + s • w} u`) with `HasDerivAt φ q 0`
   (`q = D2Phi(u, w)`), a constant symmetric continuous bilinear form `B : F →L[ℝ] F →L[ℝ] ℝ`,
   and a loss-side cubic curvature factor `c : ℝ → ℝ` with `HasDerivAt c c' 0`:
   - **(a)** `HasDerivAt (fun s => B (φ s) (φ s)) (2 * B q (φ 0)) 0`.
   - **(b)** `HasDerivAt (fun s => c s * B (φ s) (φ s)) (c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) 0`.
   - **(c)** EoS self-stabilization sign law: when `c' = 0` and `0 < c 0`, a negative
     sharpness-gradient direction (`B q (φ 0) < 0`) strictly decreases sharpness (`deriv < 0`),
     whereas for linear models (`q = 0`, i.e., `D²Φ = 0`) with `c' = 0`, `deriv = 0`.
-/

namespace Paper.Ch2MetricJetCoupling

open Paper.Shared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Metric Birth from Singular Fibers (Theorem 3.1) -/

/-- Linearized first jet along a path `θ(t) = θ₀ + t • u` with first-order differential
`DPhi0 : U →ₗ[ℝ] F`, second-order jet `D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F`, and remainder
`R : ℝ → U → F`: `DPhi_t(t)(v) = DPhi0 v + t • D2Phi0 u v + R t v`. -/
def linearizedFirstJet {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (R : ℝ → U → F)
    (u : U) (t : ℝ) (v : U) : F :=
  DPhi0 v + t • D2Phi0 u v + R t v

/-- Time-dependent Part A pullback metric induced by `linearizedFirstJet` and a bilinear loss
Hessian `D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ`: `g_A(t)(v, v) = D²ℓ(DΦ_t(v), DΦ_t(v))`. -/
def partAMetricAt {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (R : ℝ → U → F) (u : U) (t : ℝ) (v : U) : ℝ :=
  D2l (linearizedFirstJet DPhi0 D2Phi0 R u t v) (linearizedFirstJet DPhi0 D2Phi0 R u t v)

/-- **Theorem 3.1 (Metric Birth Equation from Singular Fibers)**:
1. At `t = 0` with `R 0 v = 0`, the Part A metric vanishes on `LinearMap.ker DPhi0`.
2. For every `v ∈ LinearMap.ker DPhi0` and `t : ℝ`, `partAMetricAt` obeys the exact birth
   expansion in powers of `t` and the remainder `R t v`.
3. When `R t v = 0`, `partAMetricAt` equals `t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v)`.
4. If `D2l` is strictly positive definite, `D2Phi0 u v ≠ 0`, and `t ≠ 0`, then
   `partAMetricAt ... t v > 0` strictly. -/
theorem theorem_3_1_metric_birth_equation
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (R : ℝ → U → F) (u : U) :
    (∀ v ∈ LinearMap.ker DPhi0, R 0 v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u 0 v = 0) ∧
    (∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ,
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) +
          t * (D2l (D2Phi0 u v) (R t v) + D2l (R t v) (D2Phi0 u v)) +
          D2l (R t v) (R t v)) ∧
    (∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ, R t v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v)) ∧
    ((∀ y : F, y ≠ 0 → 0 < D2l y y) →
      ∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ,
        R t v = 0 → D2Phi0 u v ≠ 0 → t ≠ 0 →
        0 < partAMetricAt DPhi0 D2Phi0 D2l R u t v) := by
  have hvanish : ∀ v ∈ LinearMap.ker DPhi0, R 0 v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u 0 v = 0 := by
    intro v hv hR0
    unfold partAMetricAt linearizedFirstJet
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv
    simp [hv0, hR0]
  have hexp : ∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ,
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) +
          t * (D2l (D2Phi0 u v) (R t v) + D2l (R t v) (D2Phi0 u v)) +
          D2l (R t v) (R t v) := by
    intro v hv t
    unfold partAMetricAt linearizedFirstJet
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv
    rw [hv0, zero_add]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hquad : ∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ, R t v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) := by
    intro v hv t hRt
    rw [hexp v hv t, hRt]
    simp only [map_zero, LinearMap.zero_apply, add_zero, mul_zero]
  refine ⟨hvanish, hexp, hquad, ?_⟩
  intro hpos v hv t hRt hq_ne ht_ne
  rw [hquad v hv t hRt]
  exact mul_pos (sq_pos_of_ne_zero ht_ne) (hpos (D2Phi0 u v) hq_ne)

/-! ## Section 2: n = 3 Metric Evolution & EoS Self-Stabilization (Theorem 3.2) -/

/-- Exact derivative of a quadratic metric curve `s ↦ B (φ s) (φ s)` for a constant symmetric
continuous bilinear form `B` along a curve `φ` with `HasDerivAt φ q 0`. -/
lemma metric_curve_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B (φ s) (φ s)) (2 * B q (φ 0)) 0 := by
  have hB_left : HasDerivAt (fun s : ℝ => B (φ s)) (B q) 0 :=
    (B.hasFDerivAt : HasFDerivAt B B (φ 0)).comp_hasDerivAt 0 hφ
  refine (hB_left.clm_apply hφ).congr_deriv ?_
  rw [hB_symm (φ 0) q]
  ring

/-- Exact derivative of `s ↦ c s * B (φ s) (φ s)` combining a loss-side cubic curvature term
`c'` and the second-jet coupling term `2 * c 0 * B q (φ 0)`. -/
lemma weighted_metric_curve_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun s : ℝ => c s * B (φ s) (φ s))
      (c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) 0 := by
  have hB := metric_curve_hasDerivAt B hB_symm φ q hφ
  refine (hc.mul hB).congr_deriv ?_
  ring

/-- **Theorem 3.2 ($n = 3$ Metric Evolution & Edge-of-Stability Coupling)**:
For a constant symmetric continuous bilinear form `B : F →L[ℝ] F →L[ℝ] ℝ`, a tangent-pushforward
curve `φ : ℝ → F` with `HasDerivAt φ q 0` (`q = D²Φ(u, w)`), and a scalar curvature factor
`c : ℝ → ℝ` with `HasDerivAt c c' 0`:
1. **(a) Constant-metric evolution**: `s ↦ B (φ s) (φ s)` has derivative `2 * B q (φ 0)` at `0`.
2. **(b) Cubic + second-jet evolution**: `s ↦ c s * B (φ s) (φ s)` has derivative
   `c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)` at `0`.
3. **(c) EoS self-stabilization sign law**: when `c' = 0` and `0 < c 0`, moving along a
   direction with `B q (φ 0) < 0` strictly decreases sharpness (`deriv < 0`), whereas for
   linear models (`q = 0`, representing `D²Φ = 0`) with `c' = 0`, the sharpness derivative is `0`. -/
theorem theorem_3_2_metric_evolution_and_eos_coupling
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    (HasDerivAt (fun s : ℝ => B (φ s) (φ s)) (2 * B q (φ 0)) 0 ∧
      deriv (fun s : ℝ => B (φ s) (φ s)) 0 = 2 * B q (φ 0)) ∧
    (HasDerivAt (fun s : ℝ => c s * B (φ s) (φ s))
        (c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) 0 ∧
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 =
        c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) ∧
    ((c' = 0 → 0 < c 0 → B q (φ 0) < 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 < 0) ∧
     (q = 0 → c' = 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 = 0)) := by
  have hA := metric_curve_hasDerivAt B hB_symm φ q hφ
  have hB := weighted_metric_curve_hasDerivAt B hB_symm φ q hφ c c' hc
  have hdB : deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 =
      c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0) := hB.deriv
  refine ⟨⟨hA, hA.deriv⟩, ⟨hB, hdB⟩, ?_, ?_⟩
  · intro hc' hc0 hneg
    rw [hdB, hc', zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hneg
  · intro hq hc'
    rw [hdB, hq, hc', zero_mul, zero_add, B.map_zero, zero_apply, mul_zero]

/-- Explicit `(DPhi, D2Phi, u, w)` specialization of Theorem 3.2(c): when `φ 0 = DPhi u` and
`q = D2Phi u w`, EoS self-stabilization holds along any negative sharpness-gradient direction
`B (D2Phi u w) (DPhi u) < 0` when `c' = 0` and `0 < c 0`, while linear models (`D2Phi = 0`)
cannot exhibit EoS self-stabilization when `c' = 0`. -/
lemma eos_coupling_with_second_jet
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F) (u w : U)
    (φ : ℝ → F) (hφ0 : φ 0 = DPhi u) (hφ : HasDerivAt φ (D2Phi u w) 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    (c' = 0 → 0 < c 0 → B (D2Phi u w) (DPhi u) < 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 < 0) ∧
    (D2Phi = 0 → c' = 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 = 0) := by
  have h := theorem_3_2_metric_evolution_and_eos_coupling B hB_symm φ (D2Phi u w) hφ c c' hc
  refine ⟨?_, ?_⟩
  · intro hc' hc0 hneg
    exact h.2.2.1 hc' hc0 (by simpa [hφ0] using hneg)
  · intro hlin hc'
    exact h.2.2.2 (by simp [hlin]) hc'

/-! ## Section 3: Cokernel Schur-Complement Metric Birth & General Bilinear Family Evolution -/

/-- **Theorem 3.1b (True Cokernel Metric Birth via Schur Complement vs. Pure Kernel Rotation)**:
Given `v ∈ ker DPhi0`, `q = D2Phi0 u v`, and a `D2l`-orthogonal decomposition
`q = DPhi0 w_star + q_perp` (so `q_perp` represents the cokernel class `[q] ∈ coker DPhi0`):
1. For every compensating tangent `w : U` (modding out kernel rotation along `im DPhi0`),
   `D2l (t • DPhi0 w + t • q) (t • DPhi0 w + t • q) = t ^ 2 * D2l q_perp q_perp + t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star))`.
2. **True Metric Birth (`q ∉ im DPhi0`, i.e., `q_perp ≠ 0`)**: when `D2l` is strictly positive
   definite and `t ≠ 0`, the Schur complement `t ^ 2 * D2l q_perp q_perp` is strictly positive
   and lower-bounds every compensated tangent `w : U` (attained at `w = -w_star`).
3. **Pure Kernel Rotation (`q ∈ im DPhi0`, i.e., `q_perp = 0`)**: choosing `w = -w_star`
   gives `t • DPhi0 w + t • q = 0` and zero metric, proving that `q ≠ 0` alone does not imply
   rank increase. -/
theorem theorem_3_1b_cokernel_schur_metric_birth
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (u v w_star : U) (q_perp : F)
    (hdecomp : D2Phi0 u v = DPhi0 w_star + q_perp)
    (horth_l : ∀ w : U, D2l q_perp (DPhi0 w) = 0)
    (horth_r : ∀ w : U, D2l (DPhi0 w) q_perp = 0) :
    (∀ t : ℝ, ∀ w : U,
      D2l (t • DPhi0 w + t • D2Phi0 u v) (t • DPhi0 w + t • D2Phi0 u v) =
        t ^ 2 * D2l q_perp q_perp +
          t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star))) ∧
    ((∀ y : F, y ≠ 0 → 0 < D2l y y) → ∀ t : ℝ, t ≠ 0 → q_perp ≠ 0 →
      0 < t ^ 2 * D2l q_perp q_perp ∧
      ∀ w : U, t ^ 2 * D2l q_perp q_perp ≤
        D2l (t • DPhi0 w + t • D2Phi0 u v) (t • DPhi0 w + t • D2Phi0 u v)) ∧
    (q_perp = 0 → ∀ t : ℝ,
      t • DPhi0 (-w_star) + t • D2Phi0 u v = 0 ∧
      D2l (t • DPhi0 (-w_star) + t • D2Phi0 u v) (t • DPhi0 (-w_star) + t • D2Phi0 u v) = 0) := by
  have hexpand : ∀ t : ℝ, ∀ w : U,
      D2l (t • DPhi0 w + t • D2Phi0 u v) (t • DPhi0 w + t • D2Phi0 u v) =
        t ^ 2 * D2l q_perp q_perp +
          t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star)) := by
    intro t w
    have hvec : t • DPhi0 w + t • D2Phi0 u v = t • DPhi0 (w + w_star) + t • q_perp := by
      rw [hdecomp, map_add, smul_add, smul_add]
      abel
    rw [hvec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      horth_l, horth_r, mul_zero, add_zero, zero_add]
    ring
  refine ⟨hexpand, ?_, ?_⟩
  · intro hpos t ht hqp
    have hschur : 0 < t ^ 2 * D2l q_perp q_perp :=
      mul_pos (sq_pos_of_ne_zero ht) (hpos q_perp hqp)
    refine ⟨hschur, fun w => ?_⟩
    rw [hexpand t w]
    have hnonneg : 0 ≤ D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star)) := by
      by_cases hz : DPhi0 (w + w_star) = 0
      · simp [hz]
      · exact (hpos _ hz).le
    have hterm : 0 ≤ t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star)) :=
      mul_nonneg (sq_nonneg t) hnonneg
    linarith
  · intro hqp t
    have hvec : t • DPhi0 (-w_star) + t • D2Phi0 u v = 0 := by
      rw [hdecomp, hqp, add_zero, map_neg, smul_neg, neg_add_cancel]
    refine ⟨hvec, ?_⟩
    rw [hvec]
    simp

/-- **Theorem 3.2b (General Differentiable Bilinear Family Metric Evolution)**:
For an arbitrary differentiable family of continuous bilinear forms `B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)`
with `HasDerivAt B B' 0` and `B 0` symmetric (covering matrix-valued Fisher metrics `I(η(s))` in
any output/sample dimension `NC`), along a curve `φ : ℝ → F` with `HasDerivAt φ q 0`:
`HasDerivAt (fun s => B s (φ s) (φ s)) (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0`. -/
theorem theorem_3_2b_bilinear_family_metric_evolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (B' : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : HasDerivAt B B' 0) (hB0_symm : ∀ x y : F, B 0 x y = B 0 y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B s (φ s) (φ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0 ∧
    deriv (fun s : ℝ => B s (φ s) (φ s)) 0 =
      B' (φ 0) (φ 0) + 2 * B 0 q (φ 0) := by
  have h1 := hB.clm_apply hφ
  have h2 := h1.clm_apply hφ
  have h3 : HasDerivAt (fun s : ℝ => B s (φ s) (φ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0 := by
    refine h2.congr_deriv ?_
    simp only [add_apply, hB0_symm (φ 0) q]
    ring
  exact ⟨h3, h3.deriv⟩

/-! ## Section 4: Stationary Saddle Auto-Metric Birth & Non-Asymptotic Finite-t Rank Birth -/

/-- **Corollary 3.1c (Stationary Saddle Automatic Metric Birth)**:
At a stationary point `D_θ L = 0` (`∀ w, Dl (DPhi0 w) = 0`), any Part B negative-curvature
escape direction `v ∈ ker DPhi0` with `Dl (D2Phi0 v v) < 0` automatically forces
`D2Phi0 v v ∉ LinearMap.range DPhi0` (so `[D2Phi0 v v] ≠ 0 ∈ coker DPhi0`, ruling out pure
kernel rotation and guaranteeing `Θ(t²)` Metric Birth). -/
theorem theorem_3_1c_stationary_saddle_auto_metric_birth
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ)
    (hstat : ∀ w : U, Dl (DPhi0 w) = 0)
    (v : U) (hneg : Dl (D2Phi0 v v) < 0) :
    D2Phi0 v v ∉ LinearMap.range DPhi0 := by
  rintro ⟨w, hw⟩
  have h0 : Dl (D2Phi0 v v) = 0 := by
    rw [← hw]
    exact hstat w
  linarith

/-- **Theorem 3.1d (Non-Asymptotic Finite-`t` Strict Positive Definiteness on `W₀ ⊕ ℝv`)**:
Let `F` be a real inner-product space and `W₀` a complementary subspace to `ker DPhi0` on which
`DPhi0` is coercive (`‖DPhi0 w‖ ≥ c0 * ‖w‖`), with `q = DPhi0 w_star + q_perp`,
`q_perp ⊥ im DPhi0`, `‖q_perp‖ > 0`, and `D2l` strictly positive definite (`∀ y ≠ 0, 0 < D2l y y`).
Whenever the nonlinear remainder `E_t(w, α) := y_t(w, α) - (DPhi0 w + α • t • q)` satisfies the
explicit finite-step bound `‖E_t(w, α)‖ < ‖DPhi0 (w + (α * t) • w_star) + (α * t) • q_perp‖`
for all `(w, α) ≠ (0, 0)` (in particular whenever `0 < |t| < t_birth` for an explicit Lipschitz
remainder bound), `y_t(w, α) ≠ 0` and hence `0 < D2l (y_t w α) (y_t w α)` strictly on all of
`(W₀ × ℝ) \ {(0, 0)}` — proving a genuine rank increase `rank(g_A(t)) ≥ rank(g_A(0)) + 1`. -/
theorem theorem_3_1d_finite_t_rank_birth
    {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hD2l_pos : ∀ y : F, y ≠ 0 → 0 < D2l y y)
    (w_star : U) (q_perp : F) (hqp : q_perp ≠ 0)
    (horth : ∀ w : U, @inner ℝ F _ q_perp (DPhi0 w) = 0)
    (c0 : ℝ) (hc0 : 0 < c0)
    (W0 : Submodule ℝ U) (hcoerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖DPhi0 w‖)
    (t : ℝ) (ht : t ≠ 0)
    (y_t : U → ℝ → F)
    (hrem : ∀ w ∈ W0, ∀ α : ℝ, (w ≠ 0 ∨ α ≠ 0) →
      ‖y_t w α - (DPhi0 w + (α * t) • (DPhi0 w_star + q_perp))‖ <
        ‖DPhi0 w + (α * t) • (DPhi0 w_star + q_perp)‖) :
    ∀ w ∈ W0, ∀ α : ℝ, (w ≠ 0 ∨ α ≠ 0) →
      0 < ‖DPhi0 w + (α * t) • (DPhi0 w_star + q_perp)‖ ∧
      y_t w α ≠ 0 ∧ 0 < D2l (y_t w α) (y_t w α) := by
  intro w hw α hne
  set y0 := DPhi0 w + (α * t) • (DPhi0 w_star + q_perp)
  have hy0_pos : 0 < ‖y0‖ := by
    by_cases hα : α = 0
    · have hw_ne : w ≠ 0 := hne.resolve_right (not_not.mpr hα)
      have hy0_eq : y0 = DPhi0 w := by simp [y0, hα]
      rw [hy0_eq]
      exact lt_of_lt_of_le (mul_pos hc0 (norm_pos_iff.mpr hw_ne)) (hcoerc w hw)
    · have hy0_eq : y0 = DPhi0 (w + (α * t) • w_star) + (α * t) • q_perp := by
        simp only [y0, map_add, map_smul, smul_add]; abel
      have hy0_ne : y0 ≠ 0 := by
        intro hzero
        have hinner := congrArg (fun z => @inner ℝ F _ q_perp z) hzero
        rw [hy0_eq, inner_add_right, horth, zero_add, inner_smul_right, inner_zero_right] at hinner
        have hαt : α * t ≠ 0 := mul_ne_zero hα ht
        have hqp2 : @inner ℝ F _ q_perp q_perp ≠ 0 :=
          (real_inner_self_pos.mpr hqp).ne'
        exact mul_ne_zero hαt hqp2 hinner
      exact norm_pos_iff.mpr hy0_ne
  have hlt := hrem w hw α hne
  have hy_ne : y_t w α ≠ 0 := by
    intro hy0
    have hnorm : ‖y_t w α - y0‖ = ‖y0‖ := by rw [hy0, zero_sub, norm_neg]
    linarith
  exact ⟨hy0_pos, hy_ne, hD2l_pos (y_t w α) hy_ne⟩

/-- **Theorem 3.2c (Full Hessian `H_L = H_A + H_B` Third-Jet Directional Derivative & Singular Drift)**:
Along a parameter curve `θ(s) = θ₀ + s w`, let `B(s) = D²ℓ(Φ(θ(s)))` (with `HasDerivAt B B' 0`,
symmetric `B 0`), `φ(s) = DΦ_{θ(s)} u` (`HasDerivAt φ q 0`, `q = D²Φ₀(u, w)`),
`g(s) = Dℓ(Φ(θ(s)))` (`HasDerivAt g g' 0`, where `g' y = D²ℓ(DΦ₀ w, y)`), and
`ψ(s) = D²Φ_{θ(s)}(u, u)` (`HasDerivAt ψ c3 0`, `c3 = D³Φ₀(u, u, w)`). Then:
1. **Full 3-jet directional Hessian derivative**:
   `d/ds|_0 (B(s)(φ(s), φ(s)) + g(s)(ψ(s))) = B'(φ 0, φ 0) + 2 B(0)(q, φ 0) + g'(ψ 0) + g(0)(c3)`.
2. **Singular specialization (`u ∈ K₁`, i.e., `φ 0 = 0`)**:
   `d/ds|_0 H_A(u, u) = 0`, while `d/ds|_0 H_L(u, u) = g'(ψ 0) + g(0)(c3)` governs singular
   curvature drift completely. -/
theorem theorem_3_2c_full_hessian_directional_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (B' : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : HasDerivAt B B' 0) (hB0_symm : ∀ x y : F, B 0 x y = B 0 y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (g : ℝ → (F →L[ℝ] ℝ)) (g' : F →L[ℝ] ℝ) (hg : HasDerivAt g g' 0)
    (ψ : ℝ → F) (c3 : F) (hψ : HasDerivAt ψ c3 0) :
    (deriv (fun s : ℝ => B s (φ s) (φ s) + g s (ψ s)) 0 =
      B' (φ 0) (φ 0) + 2 * B 0 q (φ 0) + (g' (ψ 0) + g 0 c3)) ∧
    (φ 0 = 0 →
      deriv (fun s : ℝ => B s (φ s) (φ s)) 0 = 0 ∧
      deriv (fun s : ℝ => B s (φ s) (φ s) + g s (ψ s)) 0 = g' (ψ 0) + g 0 c3) := by
  have hA := (theorem_3_2b_bilinear_family_metric_evolution B B' hB hB0_symm φ q hφ).1
  have hB_part : HasDerivAt (fun s : ℝ => g s (ψ s)) (g' (ψ 0) + g 0 c3) 0 :=
    hg.clm_apply hψ
  have hL : HasDerivAt (fun s : ℝ => B s (φ s) (φ s) + g s (ψ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0) + (g' (ψ 0) + g 0 c3)) 0 :=
    hA.add hB_part
  refine ⟨hL.deriv, ?_⟩
  intro hφ0
  refine ⟨?_, ?_⟩
  · rw [hA.deriv, hφ0]
    simp only [map_zero, mul_zero, add_zero]
  · rw [hL.deriv, hφ0]
    simp only [map_zero, mul_zero, add_zero, zero_add]

end
end
end Paper.Ch2MetricJetCoupling
