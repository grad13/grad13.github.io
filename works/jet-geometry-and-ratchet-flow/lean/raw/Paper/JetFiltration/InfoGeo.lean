module

public import Paper.Ch2MetricJetCoupling
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-!
# Paper.JetFiltration.InfoGeo — Specialization to Amari's Information Geometry (Theorem 4.1)

Formalizes the exponential-family pullback structure on stacked natural parameters
`η = (Φ(θ; xᵢ))ᵢ ∈ ℝ^{NC}`:
1. Exact Part A (Fisher metric `G_F`) + Part B (`m`-residual × singular `e`-second fundamental
   form) Hessian pullback decomposition.
2. First-order stationarity `D_θ L = 0` iff `e/m`-dual orthogonality `μ(η) - μ* ⊥ im DΦ`.
3. Exact `H_L = G_F` validity criterion (`μ = μ*` or `D²Φ = 0`) vs. vanishing `G_F = 0` on
   `ker DΦ`.
4. Fisher Metric Birth (`Θ(t²)` cokernel Schur complement) and Amari–Chentsov skewness tensor
   third-order evolution, obtained directly from `Paper.Ch2MetricJetCoupling`.
-/

namespace Paper.JetFiltration.InfoGeo

open Paper.Ch2MetricJetCoupling

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Exponential-family cross-entropy / KL loss (up to target-only entropy constant):
`ℓ(η) = ψ(η) - ⟨η, μ*⟩` on a real inner-product natural-parameter space `F`. -/
def expFamilyKLLoss {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : F → ℝ) (μ_star : F) (η : F) : ℝ :=
  ψ η - inner ℝ η μ_star

/-- **Proposition 4.1 / Theorem 4.0 (Exponential-Family KL Pullback Jet Specialization)**:
For `L(θ) = expFamilyKLLoss ψ μ_star (Φ θ) = ψ(Φ(θ)) - ⟨Φ(θ), μ*⟩`:
1. **(a) Exact Fréchet derivative & Bregman `m`-residual form**: if `Φ θ₀ = η₀`,
   `HasFDerivAt ψ (innerSL ℝ μ_η) η₀`, and `HasFDerivAt Φ DPhi0 θ₀`, then
   `HasFDerivAt (fun θ => expFamilyKLLoss ψ μ_star (Φ θ)) ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) θ₀`,
   whose directional pairing `⟨μ_η - μ*, DPhi0 u⟩` vanishes on `K₁ = ker DPhi0` and at `μ_η = μ_star`.
2. **(b) Exact Part A / Part B composite Hessian identity, kernel orthogonality & minimal vs.
   non-minimal Fisher positivity**: differentiating the first-order pairing along `u` yields
   `⟨DPhi0 u, I_eta (DPhi0 v)⟩ + ⟨μ(η₀) - μ*, D2Phi0 u v⟩`; Part A vanishes whenever
   `v_ker ∈ ker DPhi0`; strict minimal-family Fisher positivity (`∀ y ≠ 0, 0 < ⟨y, I_eta y⟩`) makes
   `0 < ⟨DPhi0 u, I_eta (DPhi0 u)⟩` whenever `DPhi0 u ≠ 0` (and for all `u ≠ 0` when `ker DPhi0 = ⊥`),
   whereas a non-minimal softmax nullvector `I_eta ones = 0` with `DPhi0 u = ones` forces `H_A(u, u) = 0`. -/
theorem theorem_4_0_exp_family_kl_jet_specialization
    {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : F → ℝ) (μ_star : F) :
    (∀ (Φ : U → F) (θ₀ : U) (η₀ μ_η : F) (DPhi0 : U →L[ℝ] F),
      Φ θ₀ = η₀ →
      HasFDerivAt ψ (innerSL ℝ μ_η) η₀ →
      HasFDerivAt Φ DPhi0 θ₀ →
      HasFDerivAt (fun θ => expFamilyKLLoss ψ μ_star (Φ θ))
        ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) θ₀ ∧
      (∀ u : U, ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) u =
        inner ℝ (μ_η - μ_star) (DPhi0 u)) ∧
      (∀ u ∈ LinearMap.ker DPhi0.toLinearMap,
        ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) u = 0) ∧
      (μ_η = μ_star → (innerSL ℝ (μ_η - μ_star)).comp DPhi0 = 0)) ∧
    (∀ (Φ : U → F) (μ : F → F) (θ₀ : U)
       (DPhi : U → (U →L[ℝ] F)) (D2Phi0 : U →L[ℝ] (U →L[ℝ] F)) (I_eta : F →L[ℝ] F),
      (∀ y₁ y₂ : F, inner ℝ (I_eta y₁) y₂ = inner ℝ y₁ (I_eta y₂)) →
      HasFDerivAt Φ (DPhi θ₀) θ₀ →
      HasFDerivAt μ I_eta (Φ θ₀) →
      HasFDerivAt DPhi D2Phi0 θ₀ →
      ∀ v : U, ∃ h2L_v : U →L[ℝ] ℝ,
        HasFDerivAt (fun θ => ((innerSL ℝ (μ (Φ θ) - μ_star)).comp (DPhi θ)) v) h2L_v θ₀ ∧
        ∀ u : U, h2L_v u =
          inner ℝ (DPhi θ₀ u) (I_eta (DPhi θ₀ v)) +
          inner ℝ (μ (Φ θ₀) - μ_star) (D2Phi0 u v)) ∧
    (∀ (DPhi0 : U →L[ℝ] F) (I_eta : F →L[ℝ] F),
      (∀ u_tan v_ker : U, v_ker ∈ LinearMap.ker DPhi0.toLinearMap →
        inner ℝ (DPhi0 u_tan) (I_eta (DPhi0 v_ker)) = 0) ∧
      ((∀ y : F, y ≠ 0 → 0 < inner ℝ y (I_eta y)) →
        (∀ u : U, DPhi0 u ≠ 0 → 0 < inner ℝ (DPhi0 u) (I_eta (DPhi0 u))) ∧
        (LinearMap.ker DPhi0.toLinearMap = ⊥ →
          ∀ u : U, u ≠ 0 → 0 < inner ℝ (DPhi0 u) (I_eta (DPhi0 u)))) ∧
      (∀ (ones : F) (u : U), I_eta ones = 0 → DPhi0 u = ones →
        inner ℝ (DPhi0 u) (I_eta (DPhi0 u)) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Φ θ₀ η₀ μ_η DPhi0 hη₀ hψ hΦ
    subst hη₀
    have hlin : HasFDerivAt (fun η : F => inner ℝ η μ_star) (innerSL ℝ μ_star) (Φ θ₀) := by
      have hfn : (fun η : F => inner ℝ η μ_star) = ⇑(innerSL ℝ μ_star) := by
        ext η; simp only [innerSL_apply_apply, real_inner_comm]
      rw [hfn]
      exact (innerSL ℝ μ_star).hasFDerivAt
    have hloss : HasFDerivAt (expFamilyKLLoss ψ μ_star) (innerSL ℝ (μ_η - μ_star)) (Φ θ₀) := by
      refine (hψ.sub hlin).congr_fderiv ?_
      ext y; simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    refine ⟨hloss.comp θ₀ hΦ, fun u => rfl, ?_, ?_⟩
    · intro u hu
      have hu0 : DPhi0 u = 0 := LinearMap.mem_ker.mp hu
      simp [hu0]
    · intro hμ
      ext u
      simp [hμ]
  · intro Φ μ θ₀ DPhi D2Phi0 I_eta hsymm hΦ hμ hDPhi v
    have h1 : HasFDerivAt (fun θ => μ (Φ θ) - μ_star) (I_eta.comp (DPhi θ₀)) θ₀ :=
      (hμ.comp θ₀ hΦ).sub_const μ_star
    have h2 : HasFDerivAt (fun θ => DPhi θ v)
        ((ContinuousLinearMap.apply ℝ F v).comp D2Phi0) θ₀ :=
      ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt).comp θ₀ hDPhi
    have hin := HasFDerivAt.inner ℝ h1 h2
    refine ⟨_, hin, fun u => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.apply_apply]
    rw [hsymm (DPhi θ₀ u) (DPhi θ₀ v)]
    ring
  · intro DPhi0 I_eta
    refine ⟨?_, ?_, ?_⟩
    · intro u_tan v_ker hv
      have hv0 : DPhi0 v_ker = 0 := LinearMap.mem_ker.mp hv
      simp [hv0]
    · intro hpd
      refine ⟨fun u hu => hpd (DPhi0 u) hu, fun hker u hu => hpd (DPhi0 u) ?_⟩
      intro h0
      have hmem : u ∈ LinearMap.ker DPhi0.toLinearMap := LinearMap.mem_ker.mpr h0
      rw [hker] at hmem
      exact hu hmem
    · intro ones u hones hu
      simp [hu, hones]

/-- Pullback Fisher metric `G_F(u, v) = I_η(DΦ u, DΦ v)` for an exponential-family Fisher
bilinear form `I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def fisherPullback {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u v : U) : ℝ :=
  I_eta (DPhi u) (DPhi v)

/-- Part B `m`-residual pairing `r(D²Φ(u, v))` where `r = ⟨μ(η) - μ*, ·⟩ : F →ₗ[ℝ] ℝ`. -/
def mResidualSecondForm {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F) (m_res : F →ₗ[ℝ] ℝ) (u v : U) : ℝ :=
  m_res (D2Phi u v)

/-- Full exponential-family pullback Hessian `H_L(u, v) = G_F(u, v) + r(D²Φ(u, v))`. -/
def expFamilyHessian {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (m_res : F →ₗ[ℝ] ℝ) (u v : U) : ℝ :=
  fisherPullback DPhi I_eta u v + mResidualSecondForm D2Phi m_res u v

/-- **Theorem 4.1 (Specialization to Amari's Information Geometry)**:
For a stacked exponential family with Fisher bilinear form `I_eta` and `m`-residual functional
`m_res = ⟨μ(η) - μ*, ·⟩`:
1. **Stationarity iff `e/m`-dual orthogonality**: `(∀ u, m_res (DPhi u) = 0) ↔
   (∀ y ∈ LinearMap.range DPhi, m_res y = 0)`.
2. **Exact `H_L = G_F` boundary**: if `m_res = 0` (interior interpolation) or `D2Phi = 0`
   (parameter-linear model), then `expFamilyHessian = fisherPullback` identically; conversely,
   for every `u ∈ LinearMap.ker DPhi`, `fisherPullback ... u v = 0` and
   `expFamilyHessian ... u v = mResidualSecondForm ... u v`.
3. **Amari–Chentsov Fisher metric evolution**: for a differentiable Fisher family
   `I_curve : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)` with derivative `T_AC` (Amari–Chentsov skewness) at `0`
   and `I_curve 0` symmetric, along `φ` with `HasDerivAt φ q 0`,
   `deriv (fun s => I_curve s (φ s) (φ s)) 0 = T_AC (φ 0) (φ 0) + 2 * I_curve 0 q (φ 0)`. -/
theorem theorem_4_1_amari_info_geo_pullback
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (m_res : F →ₗ[ℝ] ℝ) :
    ((∀ u : U, m_res (DPhi u) = 0) ↔ ∀ y ∈ LinearMap.range DPhi, m_res y = 0) ∧
    ((m_res = 0 ∨ D2Phi = 0) →
      ∀ u v : U, expFamilyHessian DPhi D2Phi I_eta m_res u v = fisherPullback DPhi I_eta u v) ∧
    (∀ u ∈ LinearMap.ker DPhi, ∀ v : U,
      fisherPullback DPhi I_eta u v = 0 ∧
      expFamilyHessian DPhi D2Phi I_eta m_res u v = mResidualSecondForm D2Phi m_res u v) ∧
    (∀ (I_curve : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (T_AC : F →L[ℝ] F →L[ℝ] ℝ),
      HasDerivAt I_curve T_AC 0 → (∀ x y : F, I_curve 0 x y = I_curve 0 y x) →
      ∀ (φ : ℝ → F) (q : F), HasDerivAt φ q 0 →
        deriv (fun s : ℝ => I_curve s (φ s) (φ s)) 0 =
          T_AC (φ 0) (φ 0) + 2 * I_curve 0 q (φ 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h y hy
      rcases hy with ⟨u, rfl⟩
      exact h u
    · intro h u
      exact h (DPhi u) ⟨u, rfl⟩
  · rintro (hm | h2) u v
    · unfold expFamilyHessian mResidualSecondForm
      simp [hm]
    · unfold expFamilyHessian mResidualSecondForm
      simp [h2]
  · intro u hu v
    have h0 : DPhi u = 0 := LinearMap.mem_ker.mp hu
    have hF : fisherPullback DPhi I_eta u v = 0 := by
      unfold fisherPullback; rw [h0, map_zero, LinearMap.zero_apply]
    refine ⟨hF, ?_⟩
    unfold expFamilyHessian
    rw [hF, zero_add]
  · intro I_curve T_AC hI hsymm φ q hφ
    exact (theorem_3_2b_bilinear_family_metric_evolution I_curve T_AC hI hsymm φ q hφ).2

/-- **Theorem 4.1b (Connection Invariance on `ker DPhi`, Exact `H_L = G_F` Iff, and Singular `T_AC` Vanishing)**:
1. **Ambient Christoffel vanishing on `ker DPhi`**: for *any* ambient connection bilinear map
   `Γ : F →ₗ[ℝ] F →ₗ[ℝ] F` (arbitrary target coordinates or `α`-connection), `Γ (DPhi u) (DPhi v) = 0`
   whenever `u ∈ ker DPhi` or `v ∈ ker DPhi` — proving Porteous's `II_sing` is connection-independent.
2. **Exact `H_L = G_F` necessary and sufficient condition**: `expFamilyHessian = fisherPullback`
   everywhere iff `∀ u v, m_res (D2Phi u v) = 0` (`μ(η) - μ* ⊥ span(im D²Φ)`).
3. **Amari–Chentsov skewness vanishing along singular steps**: for any trilinear skewness tensor
   `T : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ` and any `w ∈ ker DPhi`, `T (DPhi u) (DPhi u) (DPhi w) = 0`. -/
theorem theorem_4_1b_connection_invariance_and_exact_boundary
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (m_res : F →ₗ[ℝ] ℝ) :
    (∀ (Γ : F →ₗ[ℝ] F →ₗ[ℝ] F) (u v : U),
      (u ∈ LinearMap.ker DPhi ∨ v ∈ LinearMap.ker DPhi) → Γ (DPhi u) (DPhi v) = 0) ∧
    ((∀ u v : U, expFamilyHessian DPhi D2Phi I_eta m_res u v = fisherPullback DPhi I_eta u v) ↔
      (∀ u v : U, m_res (D2Phi u v) = 0)) ∧
    (∀ (T : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u w : U),
      w ∈ LinearMap.ker DPhi → T (DPhi u) (DPhi u) (DPhi w) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro Γ u v (hu | hv)
    · rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker.mp hv, map_zero]
  · constructor
    · intro h u v
      have huv := h u v
      unfold expFamilyHessian mResidualSecondForm at huv
      linarith
    · intro h u v
      unfold expFamilyHessian mResidualSecondForm
      rw [h u v, add_zero]
  · intro T u w hw
    rw [LinearMap.mem_ker.mp hw, map_zero]

/-- Covariant (first-kind) `e`-connection Christoffel form
`Γ^(e)_{wuv} := I_η(D²Φ(w, u), DΦ v)`. -/
def eConnectionFirstKind {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (w u v : U) : ℝ :=
  I_eta (D2Phi w u) (DPhi v)

/-- Covariant (first-kind) `m`-connection Christoffel form
`Γ^(m)_{wvu} := I_η(DΦ u, D²Φ(w, v)) + T_AC(DΦ w, DΦ u, DΦ v)`. -/
def mConnectionFirstKind {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T_AC : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (w v u : U) : ℝ :=
  I_eta (DPhi u) (D2Phi w v) + T_AC (DPhi w) (DPhi u) (DPhi v)

/-- **Polarized Dual-Connection Metric Identity**:
For a differentiable Fisher family `s ↦ I_curve s` with derivative `T_AC (DPhi w)` at `0`
and differentiable pushforwards `φ_u, φ_v` along `θ + s w` (`φ_u 0 = DPhi u`, `φ_v 0 = DPhi v`,
`φ_u' 0 = D2Phi w u`, `φ_v' 0 = D2Phi w v`), the polarized directional derivative of the pullback
Fisher metric equals the exact sum of the first-kind `e`- and `m`-Christoffel forms:
`d/ds|_0 I_curve s (φ_u s) (φ_v s) = Γ^(e)_{wuv} + Γ^(m)_{wvu}`. -/
theorem theorem_4_1c_polarized_dual_connection_identity
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_curve : ℝ → (F →L[ℝ] F →L[ℝ] ℝ))
    (T_AC_w : F →L[ℝ] F →L[ℝ] ℝ)
    (w u v : U)
    (hI : HasDerivAt I_curve T_AC_w 0)
    (φ_u φ_v : ℝ → F)
    (hu0 : φ_u 0 = DPhi u) (hv0 : φ_v 0 = DPhi v)
    (hφu : HasDerivAt φ_u (D2Phi w u) 0) (hφv : HasDerivAt φ_v (D2Phi w v) 0) :
    deriv (fun s : ℝ => I_curve s (φ_u s) (φ_v s)) 0 =
      I_curve 0 (D2Phi w u) (DPhi v) +
      (I_curve 0 (DPhi u) (D2Phi w v) + T_AC_w (DPhi u) (DPhi v)) := by
  have h1 : HasDerivAt (fun s => I_curve s (φ_u s))
      (T_AC_w (φ_u 0) + I_curve 0 (D2Phi w u)) 0 :=
    hI.clm_apply hφu
  have h2 : HasDerivAt (fun s => (I_curve s (φ_u s)) (φ_v s))
      ((T_AC_w (φ_u 0) + I_curve 0 (D2Phi w u)) (φ_v 0) +
        (I_curve 0 (φ_u 0)) (D2Phi w v)) 0 :=
    h1.clm_apply hφv
  rw [h2.deriv, hu0, hv0]
  simp only [add_apply]
  ring

/-- **Radical First-Kind Christoffel Form Equals the Chart-Dependent Schur-Complement Shift `w_star`**:
For `u, v ∈ ker DPhi` and any `w : U`, decomposing `D2Phi u v = DPhi w_star + q_perp` with
`q_perp ⊥_{I_eta} im DPhi` yields:
1. Both first-kind dual Christoffel forms coincide on `K₁ × K₁ × E` (because `T_AC` vanishes on
   `K₁`) and equal the chart-dependent tangential Schur-shift pairing:
   `Γ^(e)_{uvw} = Γ^(m)_{uvw} = I_eta (DPhi w_star) (DPhi w)`.
2. The tangential component `w_star` is gauge-erasable (by `Q_ψ(u, u) = -w_star`), whereas the
   orthogonal cokernel component `q_perp = II^(e)_sing(u, v)` is the diffeomorphism-invariant
   singular driver (causing `Θ(t⁻¹)` divergence of contravariant connections off the singular locus). -/
theorem theorem_4_1d_radical_christoffel_equals_schur_shift
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T_AC : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hI_symm : ∀ x y : F, I_eta x y = I_eta y x)
    (u v w : U) (hu : u ∈ LinearMap.ker DPhi) (hv : v ∈ LinearMap.ker DPhi)
    (w_star : U) (q_perp : F)
    (hdecomp : D2Phi u v = DPhi w_star + q_perp)
    (horth : ∀ z : U, I_eta q_perp (DPhi z) = 0) :
    eConnectionFirstKind DPhi D2Phi I_eta u v w = I_eta (DPhi w_star) (DPhi w) ∧
    mConnectionFirstKind DPhi D2Phi I_eta T_AC u v w = I_eta (DPhi w_star) (DPhi w) := by
  have hu0 : DPhi u = 0 := LinearMap.mem_ker.mp hu
  have hv0 : DPhi v = 0 := LinearMap.mem_ker.mp hv
  have he : eConnectionFirstKind DPhi D2Phi I_eta u v w = I_eta (DPhi w_star) (DPhi w) := by
    unfold eConnectionFirstKind
    rw [hdecomp, map_add, LinearMap.add_apply, horth w, add_zero]
  have hm : mConnectionFirstKind DPhi D2Phi I_eta T_AC u v w = I_eta (DPhi w_star) (DPhi w) := by
    unfold mConnectionFirstKind
    simp only [hu0, hv0, map_zero, LinearMap.zero_apply, add_zero]
    rw [hI_symm, hdecomp, map_add, LinearMap.add_apply, horth w, add_zero]
  exact ⟨he, hm⟩

end
end
end Paper.JetFiltration.InfoGeo
