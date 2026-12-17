module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.AntiLazy.RatchetMetric
public import Paper.Library.AntiLazy.RatchetMetricContraction
public import Paper.Library.AntiLazy.UniversalTwoJetSecant
public import Paper.Library.AntiLazy.GaussNewtonResidualContraction
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Chapter 14 Part 1 — Shear-Free Ratchet Metric, 2-Jet Secant Cocycle & Gauss–Newton Contraction

Assembles the core Sec 14.3 monograph theorems from `Paper.Library.AntiLazy`:
- `shear_invariance_det_and_schur`
- `ratchet_log_det_telescope`
- `universal_twojet_secant_diff`
- `areaPairing_primal_dual_shear`
- `contrast_gram_cocycle_assembly`
- `prop_P7_gauss_newton_contraction_and_residual_dissipation`
-/

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.ShearFreeRatchetCocycle

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.AntiLazy.RatchetMetric
open Paper.Library.AntiLazy.RatchetMetric.Sym2Metric
open Paper.Library.AntiLazy.UniversalTwoJetSecant
open Paper.Library.AntiLazy.GaussNewtonResidualContraction

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Exact Shear Cancellation in Wedge Area & Schur Quotient**:
Under `A = [[1 + α, 0], [β, 1 + γ]]`, `det(G') = (1 + α)² (1 + γ)² det(G)` (zero `β` dependence)
and `schurFine(G') = (1 + γ)² schurFine(G)` (zero `α` and `β` dependence). -/
theorem shear_invariance_det_and_schur (G : Sym2Metric) (α β γ : ℝ) (hα : 1 + α ≠ 0) :
    let G' := G.congruence (1 + α) 0 β (1 + γ)
    G'.det = (1 + α) ^ 2 * (1 + γ) ^ 2 * G.det ∧
    G'.schurFine = (1 + γ) ^ 2 * G.schurFine := by
  dsimp only
  have hdet : (G.congruence (1 + α) 0 β (1 + γ)).det = (1 + α) ^ 2 * (1 + γ) ^ 2 * G.det := by
    rw [det_congruence]; ring
  refine ⟨hdet, ?_⟩
  by_cases hcc : G.gCC = 0
  · have hcc' : (G.congruence (1 + α) 0 β (1 + γ)).gCC = 0 := by
      unfold Sym2Metric.congruence; rw [hcc]; ring
    simp [Sym2Metric.schurFine, hcc, hcc']
  · unfold Sym2Metric.schurFine
    have hcc' : (G.congruence (1 + α) 0 β (1 + γ)).gCC = (1 + α) ^ 2 * G.gCC := by
      unfold Sym2Metric.congruence; ring
    rw [hdet, hcc']; field_simp [hα, hcc]


/-- **Log-Volume Ratchet Telescoping**:
Along a metric Ratchet trajectory, `log det G(N) - log det G(0) ≥ 2 ∑_{t < N} log(ρ t)`. -/
theorem ratchet_log_det_telescope (G : ℕ → Sym2Metric) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hρ : ∀ t < N, 0 < ρ t)
    (hstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (ρ t)) :
    2 * ∑ t ∈ Finset.range N, Real.log (ρ t) ≤ Real.log (G N).det - Real.log (G 0).det := by
  have hratchet := ratchet_metric_induction G ρ N hG0 hρ hstep
  have hprod_pos : 0 < ∏ t ∈ Finset.range N, ρ t :=
    Finset.prod_pos fun t ht => hρ t (Finset.mem_range.mp ht)
  have hlog_le := Real.log_le_log (mul_pos (pow_pos hprod_pos 2) hG0.2) hratchet.2.2.2
  rw [Real.log_mul (ne_of_gt (pow_pos hprod_pos 2)) (ne_of_gt hG0.2), Real.log_pow,
    Real.log_prod (fun t ht => ne_of_gt (hρ t (Finset.mem_range.mp ht)))] at hlog_le
  norm_num at hlog_le
  linarith


/-- **Exact Universal 2-Jet Bridge Identity (`Theorem 2.1(1)`)**:
for every `(W : OrderKJetMotherWavelet)` and `(a, b, a', b')`, the sibling secant asymmetry
decomposes linearly in `(b, b')` with exact discrete 2-jet coefficients (zero MVT). -/
theorem universal_twojet_secant_diff (W : OrderKJetMotherWavelet) (a b a' b' : ℝ) :
    let u1 := a + b
    let u2 := a - b
    let v1 := a' + b'
    let v2 := a' - b'
    (chordSecant W u1 v1 - chordSecant W u2 v2) / 2 =
      b * ((divTwoJet W u1 u2 v1 + divTwoJet W u1 u2 v2) / 2) +
        b' * ((divTwoJet W v1 v2 u1 + divTwoJet W v1 v2 u2) / 2) := by
  dsimp only
  symm
  calc b * ((divTwoJet W (a + b) (a - b) (a' + b') +
              divTwoJet W (a + b) (a - b) (a' - b')) / 2) +
        b' * ((divTwoJet W (a' + b') (a' - b') (a + b) +
              divTwoJet W (a' + b') (a' - b') (a - b)) / 2)
      = (divTwoJet W (a + b) (a - b) (a' + b') * (2 * b) +
          divTwoJet W (a + b) (a - b) (a' - b') * (2 * b) +
          divTwoJet W (a' + b') (a' - b') (a + b) * (2 * b') +
          divTwoJet W (a' + b') (a' - b') (a - b) * (2 * b')) / 4 := by ring
    _ = (divTwoJet W (a + b) (a - b) (a' + b') * ((a + b) - (a - b)) +
          divTwoJet W (a + b) (a - b) (a' - b') * ((a + b) - (a - b)) +
          divTwoJet W (a' + b') (a' - b') (a + b) * ((a' + b') - (a' - b')) +
          divTwoJet W (a' + b') (a' - b') (a - b) * ((a' + b') - (a' - b'))) / 4 := by
        rw [show (2 : ℝ) * b = (a + b) - (a - b) by ring,
            show (2 : ℝ) * b' = (a' + b') - (a' - b') by ring]
    _ = ((chordSecant W (a + b) (a' + b') - chordSecant W (a - b) (a' + b')) +
          (chordSecant W (a + b) (a' - b') - chordSecant W (a - b) (a' - b')) +
          (chordSecant W (a' + b') (a + b) - chordSecant W (a' - b') (a + b)) +
          (chordSecant W (a' + b') (a - b) - chordSecant W (a' - b') (a - b))) / 4 := by
        rw [divTwoJet_mul_sub, divTwoJet_mul_sub, divTwoJet_mul_sub, divTwoJet_mul_sub]
    _ = (chordSecant W (a + b) (a' + b') - chordSecant W (a - b) (a' - b')) / 2 := by
        rw [chordSecant_symm W (a' + b') (a + b), chordSecant_symm W (a' - b') (a + b),
            chordSecant_symm W (a' + b') (a - b), chordSecant_symm W (a' - b') (a - b)]
        ring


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


/-- **Exact One-Step Discrete Ratchet Metric Cocycle Assembly (`G' = A G Aᵀ + E`)**:
When one finite step updates the contrast feature columns `[c', s'] = [c, s] M + [rC, rF]` with
upper-triangular column action `M = [[1 + α, β], [0, 1 + γ]]`, the contrast Gram metric transforms
by lower-triangular congruence `A = Mᵀ = [[1 + α, 0], [β, 1 + γ]]` plus `ratchetDefectVectors`. -/
theorem contrast_gram_cocycle_assembly {m : ℕ} (c s rC rF : Fin m → ℝ) (α β γ : ℝ) :
    let c_lin : Fin m → ℝ := fun i => (1 + α) * c i
    let s_lin : Fin m → ℝ := fun i => β * c i + (1 + γ) * s i
    let c' : Fin m → ℝ := fun i => c_lin i + rC i
    let s' : Fin m → ℝ := fun i => s_lin i + rF i
    Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.ofVectors c' s' =
      (Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.ofVectors c s).congruence (1 + α) 0 β (1 + γ) +
        ratchetDefectVectors c_lin s_lin rC rF := by
  dsimp only
  rw [Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.ofVectors_congruence]
  simp only [zero_mul, add_zero]
  ext
  · simp only [Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.ofVectors,
      Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.add_gCC, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.ofVectors,
      Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.add_gCF, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.ofVectors,
      Paper.Library.AntiLazy.RatchetMetric.Sym2Metric.add_gFF, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end
end

/-- **Horizon-Free Residual-Dissipation Perturbation Stability**:
Splitting each step difference operator into a contractive Gauss–Newton component
`0 ⪯ η G_t^GN ⪯ 2 I` and a Cross-Hessian residual `‖H_t^res v‖ ≤ h_t ‖v‖` bounds the finite-step
perturbation across any horizon `N` by `exp(C_res) (‖Δ 0‖ + ∑_{t < N} ‖ξ t‖)` whenever the
residual dissipation is summable (`∑_{t < N} η h_t ≤ C_res`). -/
theorem prop_P7_gauss_newton_contraction_and_residual_dissipation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G_GN H_res : ℕ → (E →ₗ[ℝ] E)) (ξ Δ : ℕ → E) (η : ℝ) (h : ℕ → ℝ)
    (hη : 0 ≤ η)
    (hsym : ∀ t x y, inner ℝ (G_GN t x) y = inner ℝ x (G_GN t y))
    (hpsd : ∀ t x, 0 ≤ inner ℝ (G_GN t x) x)
    (hub : ∀ t x, η * inner ℝ (G_GN t x) x ≤ 2 * ‖x‖ ^ 2)
    (hres : ∀ t x, ‖H_res t x‖ ≤ h t * ‖x‖)
    (hh_nn : ∀ t, 0 ≤ h t)
    (hstep : ∀ t, Δ (t + 1) = (Δ t - η • G_GN t (Δ t)) - η • H_res t (Δ t) + ξ t) :
    (∀ t, ‖Δ (t + 1)‖ ≤ Real.exp (η * h t) * ‖Δ t‖ + ‖ξ t‖) ∧
    (∀ (N : ℕ) (C_res : ℝ),
      ∑ t ∈ Finset.range N, η * h t ≤ C_res →
      ‖Δ N‖ ≤ Real.exp C_res * (‖Δ 0‖ + ∑ t ∈ Finset.range N, ‖ξ t‖)) := by
  have hone : ∀ t : ℕ, ‖Δ (t + 1)‖ ≤ Real.exp (η * h t) * ‖Δ t‖ + ‖ξ t‖ := by
    intro t
    have hgn : ‖Δ t - η • G_GN t (Δ t)‖ ≤ ‖Δ t‖ := by
      have hgn' : ‖Δ t - (η • G_GN t) (Δ t)‖ ≤ ‖Δ t‖ := by
        refine (gauss_newton_self_adjoint_contraction (η • G_GN t) ?_ ?_ ?_ (Δ t)).2
        · intro x y; simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
            conj_trivial, hsym t x y]
        · intro x; simp only [LinearMap.smul_apply, inner_smul_left, conj_trivial]
          exact mul_nonneg hη (hpsd t x)
        · intro x; simp only [LinearMap.smul_apply, inner_smul_left, conj_trivial]
          exact hub t x
      simpa only [LinearMap.smul_apply] using hgn'
    have hsmul : ‖η • H_res t (Δ t)‖ ≤ η * (h t * ‖Δ t‖) := by
      rw [norm_smul, Real.norm_of_nonneg hη]
      exact mul_le_mul_of_nonneg_left (hres t (Δ t)) hη
    have h1 : ‖(Δ t - η • G_GN t (Δ t)) - η • H_res t (Δ t)‖ ≤ (η * h t + 1) * ‖Δ t‖ := by
      have hsub := norm_sub_le (Δ t - η • G_GN t (Δ t)) (η • H_res t (Δ t))
      linarith
    have hexp : (η * h t + 1) * ‖Δ t‖ ≤ Real.exp (η * h t) * ‖Δ t‖ :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (η * h t)) (norm_nonneg _)
    rw [hstep t]
    have hadd := norm_add_le ((Δ t - η • G_GN t (Δ t)) - η • H_res t (Δ t)) (ξ t)
    linarith
  refine ⟨hone, ?_⟩
  have hind : ∀ N : ℕ,
      ‖Δ N‖ ≤ Real.exp (∑ t ∈ Finset.range N, η * h t) *
        (‖Δ 0‖ + ∑ t ∈ Finset.range N, ‖ξ t‖) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h_et_ge1 : 1 ≤ Real.exp (η * h k) :=
        Real.one_le_exp (mul_nonneg hη (hh_nn k))
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range k, η * h t :=
        Finset.sum_nonneg fun t _ => mul_nonneg hη (hh_nn t)
      have h_esum_ge1 : 1 ≤ Real.exp (∑ t ∈ Finset.range k, η * h t) :=
        Real.one_le_exp hsum_nn
      have hprod_ge1 : 1 ≤ Real.exp (∑ t ∈ Finset.range k, η * h t) * Real.exp (η * h k) :=
        one_le_mul_of_one_le_of_one_le h_esum_ge1 h_et_ge1
      have hmul_ih : Real.exp (η * h k) * ‖Δ k‖ ≤
          Real.exp (η * h k) *
            (Real.exp (∑ t ∈ Finset.range k, η * h t) *
              (‖Δ 0‖ + ∑ t ∈ Finset.range k, ‖ξ t‖)) :=
        mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
      have hmul_xi : ‖ξ k‖ ≤
          (Real.exp (∑ t ∈ Finset.range k, η * h t) * Real.exp (η * h k)) * ‖ξ k‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod_ge1 (norm_nonneg (ξ k))
      have hstep_k := hone k
      linarith
  intro N C_res hCres
  exact le_trans (hind N) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hCres)
    (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)))

end Paper.Chapters.Ch14_RatchetMetricFlow.Part1_FlowAndRelativity.ShearFreeRatchetCocycle
