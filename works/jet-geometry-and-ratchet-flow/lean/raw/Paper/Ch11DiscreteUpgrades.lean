module

public import Paper.Shared
public import Paper.Ch3Uncertainty
import Mathlib.Tactic

/-!
# Paper.Ch11DiscreteUpgrades — Complete Finite-Step & Finite-Graph Discretization Upgrades

Formalizes the three non-asymptotic discretization upgrades (`0 sorry`, `0 admit`,
`0 native_decide`, Mathlib `v4.35.0`):

1. `theorem_3_5_discrete_one_step_eos_and_metric_birth` (Ch. 3, Theorem 3.5):
   Exact finite-step pulled-back metric difference identity (zero derivatives), exact
   finite-step Metric Birth on `ker J₀`, and necessary-and-sufficient 1-step EoS cooling
   equivalence.
2. `theorem_4_2_discrete_bregman_partA_partB_and_displacement_bound` (Ch. 4, Theorem 4.2):
   Exact finite-step Bregman Part A / dual-residual decomposition, symmetric finite-step
   splitting identity, necessary-and-sufficient finite-step descent & Part A lock (`p₀ = y`),
   and practical strong-convexity / Pinsker displacement bound `‖φ₁ - φ₀‖ ≤ (2 / μ) * ‖p₀ - y‖`.
3. `theorem_7_4_discrete_graph_dag_uncertainty` (Ch. 7, Theorem 7.4):
   Exact discrete graph-DAG uncertainty principle for any `L`-Lipschitz activation
   (including `relu` and `Real.tanh`), practical computable capacity lower bound, and
   coarse-subtracted splitting bound.
4. `concrete_realistic_O1_discrete_witnesses`:
   Concrete `O(1)` non-vacuity witnesses for 1-step EoS cooling, Metric Birth, quadratic
   Bregman Part A lock & Pinsker displacement bound, and exact equality saturation in the
   2-node `relu` discrete graph uncertainty bound.
-/

namespace Paper.Ch11DiscreteUpgrades

open Paper.Shared
open Paper.Ch3Uncertainty
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Finite-Step Discrete Metric Evolution & EoS (Theorem 3.5) -/

/-- **Theorem 3.5 (Exact Finite-Step Discrete Metric Evolution, Metric Birth, and EoS)**:
For any real inner product space `H`, vectors `j0 dj : H` (representing `J₀ v` and `ΔJ v`
with `j1 = j0 + dj`), and scalars `c0 c1 : ℝ`:
- **(a)** Exact finite-step metric difference identity (zero derivatives):
  `c1 * ‖j0 + dj‖ ^ 2 - c0 * ‖j0‖ ^ 2 = (c1 - c0) * ‖j0‖ ^ 2 + 2 * c1 * inner ℝ dj j0 + c1 * ‖dj‖ ^ 2`.
- **(b)** Exact finite-step Metric Birth: if `j0 = 0`, then `c0 * ‖j0‖ ^ 2 = 0` and
  `c1 * ‖j0 + dj‖ ^ 2 = c1 * ‖dj‖ ^ 2` (strictly positive whenever `0 < c1` and `dj ≠ 0`).
- **(c)** Practical 1-step EoS cooling equivalence:
  `c1 * ‖j0 + dj‖ ^ 2 ≤ c0 * ‖j0‖ ^ 2 ↔ c1 * (2 * inner ℝ dj j0 + ‖dj‖ ^ 2) ≤ (c0 - c1) * ‖j0‖ ^ 2`. -/
theorem theorem_3_5_discrete_one_step_eos_and_metric_birth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j0 dj : H) (c0 c1 : ℝ) :
    (c1 * ‖j0 + dj‖ ^ 2 - c0 * ‖j0‖ ^ 2 =
      (c1 - c0) * ‖j0‖ ^ 2 + 2 * c1 * inner ℝ dj j0 + c1 * ‖dj‖ ^ 2) ∧
    (j0 = 0 →
      c0 * ‖j0‖ ^ 2 = 0 ∧
      c1 * ‖j0 + dj‖ ^ 2 = c1 * ‖dj‖ ^ 2 ∧
      (0 < c1 → dj ≠ 0 → 0 < c1 * ‖j0 + dj‖ ^ 2)) ∧
    (c1 * ‖j0 + dj‖ ^ 2 ≤ c0 * ‖j0‖ ^ 2 ↔
      c1 * (2 * inner ℝ dj j0 + ‖dj‖ ^ 2) ≤ (c0 - c1) * ‖j0‖ ^ 2) := by
  have hnorm_add : ‖j0 + dj‖ ^ 2 = ‖j0‖ ^ 2 + 2 * inner ℝ dj j0 + ‖dj‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq j0,
      ← real_inner_self_eq_norm_sq dj, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm j0 dj]
    ring
  have hdiff : c1 * ‖j0 + dj‖ ^ 2 - c0 * ‖j0‖ ^ 2 =
      (c1 - c0) * ‖j0‖ ^ 2 + 2 * c1 * inner ℝ dj j0 + c1 * ‖dj‖ ^ 2 := by
    rw [hnorm_add]
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · intro hj0
    subst hj0
    refine ⟨by simp, by simp, ?_⟩
    intro hc1 hdj
    have hnorm_pos : 0 < ‖dj‖ := norm_pos_iff.mpr hdj
    have hsq_pos : 0 < ‖dj‖ ^ 2 := sq_pos_of_pos hnorm_pos
    simpa using mul_pos hc1 hsq_pos
  · have hlin :
        c1 * ‖j0 + dj‖ ^ 2 - c0 * ‖j0‖ ^ 2 =
          c1 * (2 * inner ℝ dj j0 + ‖dj‖ ^ 2) - (c0 - c1) * ‖j0‖ ^ 2 := by
      rw [hdiff]
      ring
    constructor <;> intro h <;> linarith [hlin]

/-! ## Section 2: Discrete Bregman Information Geometry (Theorem 4.2) -/

/-- Bregman divergence of `ψ : Z → ℝ` relative to dual mean parameter `p0` at `φ0`:
`bregmanDiv ψ p0 φ0 φ1 = ψ φ1 - ψ φ0 - inner ℝ p0 (φ1 - φ0)`. -/
def bregmanDiv {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) (p0 φ0 φ1 : Z) : ℝ :=
  ψ φ1 - ψ φ0 - inner ℝ p0 (φ1 - φ0)

/-- Exponential-family / cross-entropy loss `expLoss ψ y φ = ψ φ - inner ℝ y φ`. -/
def expLoss {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) (y φ : Z) : ℝ :=
  ψ φ - inner ℝ y φ

/-- **Theorem 4.2 (Exact Finite-Step Discrete Bregman Part A / Part B Decomposition & Pinsker Barrier)**:
For any real inner product space `Z`, `ψ : Z → ℝ`, and `p0 y φ0 φ1 φp φm : Z`:
- **(a)** Exact finite-step Bregman decomposition (zero derivatives):
  `expLoss ψ y φ1 - expLoss ψ y φ0 = bregmanDiv ψ p0 φ0 φ1 + inner ℝ (p0 - y) (φ1 - φ0)`.
- **(b)** Exact symmetric finite-step splitting identity with `d2 := (1/2 : ℝ) • (φp + φm - (2 : ℝ) • φ0)`.
- **(c)** Practical finite-step descent equivalence and Part A lock (`p0 = y`) under convexity.
- **(d)** Practical strong-convexity / Pinsker finite-step displacement bound:
  `‖φ1 - φ0‖ ≤ (2 / μ) * ‖p0 - y‖`. -/
theorem theorem_4_2_discrete_bregman_partA_partB_and_displacement_bound
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) (p0 y φ0 φ1 φp φm : Z) :
    (expLoss ψ y φ1 - expLoss ψ y φ0 =
      bregmanDiv ψ p0 φ0 φ1 + inner ℝ (p0 - y) (φ1 - φ0)) ∧
    (let d2 : Z := (1 / 2 : ℝ) • (φp + φm - (2 : ℝ) • φ0);
      (expLoss ψ y φp + expLoss ψ y φm) / 2 - expLoss ψ y φ0 =
        (bregmanDiv ψ p0 φ0 φp + bregmanDiv ψ p0 φ0 φm) / 2 + inner ℝ (p0 - y) d2) ∧
    (0 ≤ bregmanDiv ψ p0 φ0 φp → 0 ≤ bregmanDiv ψ p0 φ0 φm →
      let d2 : Z := (1 / 2 : ℝ) • (φp + φm - (2 : ℝ) • φ0);
      ((expLoss ψ y φp + expLoss ψ y φm) / 2 < expLoss ψ y φ0 ↔
        -(inner ℝ (p0 - y) d2) > (bregmanDiv ψ p0 φ0 φp + bregmanDiv ψ p0 φ0 φm) / 2) ∧
      (p0 = y → expLoss ψ y φ0 ≤ (expLoss ψ y φp + expLoss ψ y φm) / 2)) ∧
    (∀ μ : ℝ, 0 < μ →
      (μ / 2) * ‖φ1 - φ0‖ ^ 2 ≤ bregmanDiv ψ p0 φ0 φ1 →
      expLoss ψ y φ1 ≤ expLoss ψ y φ0 →
      ‖φ1 - φ0‖ ≤ (2 / μ) * ‖p0 - y‖) := by
  have hdecomp : ∀ φ : Z, expLoss ψ y φ - expLoss ψ y φ0 =
      bregmanDiv ψ p0 φ0 φ + inner ℝ (p0 - y) (φ - φ0) := by
    intro φ
    unfold expLoss bregmanDiv
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hsymm :
      (expLoss ψ y φp + expLoss ψ y φm) / 2 - expLoss ψ y φ0 =
        (bregmanDiv ψ p0 φ0 φp + bregmanDiv ψ p0 φ0 φm) / 2 +
          inner ℝ (p0 - y) ((1 / 2 : ℝ) • (φp + φm - (2 : ℝ) • φ0)) := by
    have htwo : (2 : ℝ) • φ0 = φ0 + φ0 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    have hd2 : φp + φm - (2 : ℝ) • φ0 = (φp - φ0) + (φm - φ0) := by
      rw [htwo]
      abel
    rw [hd2, real_inner_smul_right, inner_add_right, mul_add]
    have hp := hdecomp φp
    have hm := hdecomp φm
    linarith
  refine ⟨hdecomp φ1, hsymm, ?_, ?_⟩
  · intro hb_p hb_m
    dsimp only
    refine ⟨?_, ?_⟩
    · constructor <;> intro h <;> linarith [hsymm]
    · intro hpy
      have hres0 : inner ℝ (p0 - y) ((1 / 2 : ℝ) • (φp + φm - (2 : ℝ) • φ0)) = 0 := by
        rw [hpy, sub_self, inner_zero_left]
      linarith [hsymm, hres0]
  · intro μ hμ hsc hdec
    have h1 := hdecomp φ1
    have hinner_neg : (μ / 2) * ‖φ1 - φ0‖ ^ 2 ≤ -(inner ℝ (p0 - y) (φ1 - φ0)) := by linarith
    have hcs : -(inner ℝ (p0 - y) (φ1 - φ0)) ≤ ‖p0 - y‖ * ‖φ1 - φ0‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    have hquad : (μ / 2) * ‖φ1 - φ0‖ ^ 2 ≤ ‖p0 - y‖ * ‖φ1 - φ0‖ := le_trans hinner_neg hcs
    rcases eq_or_lt_of_le (norm_nonneg (φ1 - φ0)) with h0 | hpos
    · rw [← h0]
      positivity
    · have hmul : ‖φ1 - φ0‖ * ((μ / 2) * ‖φ1 - φ0‖) ≤ ‖φ1 - φ0‖ * ‖p0 - y‖ := by
        calc ‖φ1 - φ0‖ * ((μ / 2) * ‖φ1 - φ0‖)
            = (μ / 2) * ‖φ1 - φ0‖ ^ 2 := by ring
          _ ≤ ‖p0 - y‖ * ‖φ1 - φ0‖ := hquad
          _ = ‖φ1 - φ0‖ * ‖p0 - y‖ := by ring
      have hlin : (μ / 2) * ‖φ1 - φ0‖ ≤ ‖p0 - y‖ := le_of_mul_le_mul_left hmul hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith [show ‖φ1 - φ0‖ * μ = 2 * ((μ / 2) * ‖φ1 - φ0‖) by ring]

/-! ## Section 3: Discrete Graph-DAG Redundancy-Tension Uncertainty (Theorem 7.4) -/

/-- `k`-unit predictor `f(i) = ∑ m, a m * σ (inner ℝ (w m) (X i) + b m)` on nodes `i : Fin N`. -/
def graphPredictor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N k : ℕ} (σ : ℝ → ℝ) (a : Fin k → ℝ) (w : Fin k → H) (b : Fin k → ℝ)
    (X : Fin N → H) (i : Fin N) : ℝ :=
  ∑ m : Fin k, a m * σ (inner ℝ (w m) (X i) + b m)

/-- Weighted graph Dirichlet energy `∑ i, ∑ j, W i j * (f i - f j) ^ 2`. -/
def graphDirichlet {N : ℕ} (W : Fin N → Fin N → ℝ) (f : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, W i j * (f i - f j) ^ 2

/-- Weighted graph input Dirichlet energy `∑ i, ∑ j, W i j * ‖X i - X j‖ ^ 2`. -/
def graphInputDirichlet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (W : Fin N → Fin N → ℝ) (X : Fin N → H) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, W i j * ‖X i - X j‖ ^ 2

private lemma lipschitz_weighted_sum_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {σ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z1 z2 : ℝ, |σ z1 - σ z2| ≤ L * |z1 - z2|)
    (a : Fin k → ℝ) (d : Fin k → H) (z1 z2 : Fin k → ℝ) (x : H)
    (hdiff : ∀ m : Fin k, |z1 m - z2 m| = |inner ℝ (d m) x|) :
    (∑ m : Fin k, a m * (σ (z1 m) - σ (z2 m))) ^ 2 ≤
      L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖d m‖ ^ 2) * ‖x‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    a (fun m => σ (z1 m) - σ (z2 m))
  have hterm : ∀ m : Fin k, (σ (z1 m) - σ (z2 m)) ^ 2 ≤ L ^ 2 * ‖d m‖ ^ 2 * ‖x‖ ^ 2 := by
    intro m
    have habs : |σ (z1 m) - σ (z2 m)| ≤ L * ‖d m‖ * ‖x‖ := by
      calc |σ (z1 m) - σ (z2 m)|
          ≤ L * |z1 m - z2 m| := hLip (z1 m) (z2 m)
        _ = L * |inner ℝ (d m) x| := by rw [hdiff m]
        _ ≤ L * (‖d m‖ * ‖x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hL
        _ = L * ‖d m‖ * ‖x‖ := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    calc (σ (z1 m) - σ (z2 m)) ^ 2
        ≤ (L * ‖d m‖ * ‖x‖) ^ 2 := hsq
      _ = L ^ 2 * ‖d m‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hsum : ∑ m : Fin k, (σ (z1 m) - σ (z2 m)) ^ 2 ≤
      L ^ 2 * (∑ m : Fin k, ‖d m‖ ^ 2) * ‖x‖ ^ 2 := by
    calc ∑ m : Fin k, (σ (z1 m) - σ (z2 m)) ^ 2
        ≤ ∑ m : Fin k, (L ^ 2 * ‖d m‖ ^ 2 * ‖x‖ ^ 2) := Finset.sum_le_sum fun m _ => hterm m
      _ = L ^ 2 * (∑ m : Fin k, ‖d m‖ ^ 2) * ‖x‖ ^ 2 := by
          have hpt : ∀ m : Fin k, L ^ 2 * ‖d m‖ ^ 2 * ‖x‖ ^ 2 =
              (L ^ 2 * ‖x‖ ^ 2) * ‖d m‖ ^ 2 := fun m => by ring
          simp_rw [hpt, ← Finset.mul_sum]
          ring
  have ha_nn : 0 ≤ ∑ m : Fin k, a m ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg (a m)
  calc (∑ m : Fin k, a m * (σ (z1 m) - σ (z2 m))) ^ 2
      ≤ (∑ m : Fin k, a m ^ 2) * ∑ m : Fin k, (σ (z1 m) - σ (z2 m)) ^ 2 := hcs
    _ ≤ (∑ m : Fin k, a m ^ 2) * (L ^ 2 * (∑ m : Fin k, ‖d m‖ ^ 2) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum ha_nn
    _ = L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖d m‖ ^ 2) * ‖x‖ ^ 2 := by ring

/-- **Theorem 7.4 (Discrete Graph-DAG Redundancy-Tension Uncertainty Principle)**:
For any finite weighted graph `(Fin N, W)` with `0 ≤ W i j`, embeddings `X : Fin N → H`,
`k`-unit parameters `(a, w, b)`, and `L`-Lipschitz activation `σ` (`0 ≤ L`):
- **(a)** Exact discrete graph uncertainty bound:
  `graphDirichlet W f ≤ L ^ 2 * (∑ m, a m ^ 2) * (∑ m, ‖w m‖ ^ 2) * graphInputDirichlet W X`.
- **(b)** Practical computable capacity lower bound whenever `0 < L` and `0 < graphInputDirichlet W X`.
- **(c)** Coarse-subtracted splitting bound for shared bias `b0`, any `wbar : H`, and `p ≥ 0`. -/
theorem theorem_7_4_discrete_graph_dag_uncertainty
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N k : ℕ} (W : Fin N → Fin N → ℝ) (hW : ∀ i j : Fin N, 0 ≤ W i j)
    (X : Fin N → H) (a : Fin k → ℝ) (w : Fin k → H) (b : Fin k → ℝ)
    (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ z1 z2 : ℝ, |σ z1 - σ z2| ≤ L * |z1 - z2|) :
    let f : Fin N → ℝ := graphPredictor σ a w b X
    (graphDirichlet W f ≤
      L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) * graphInputDirichlet W X) ∧
    (0 < L → 0 < graphInputDirichlet W X →
      graphDirichlet W f / (L ^ 2 * graphInputDirichlet W X) ≤
        (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2)) ∧
    (∀ (b0 : ℝ), (∀ m : Fin k, b m = b0) →
      ∀ (wbar : H) (p : Fin N → ℝ), (∀ i : Fin N, 0 ≤ p i) →
        let f_res : Fin N → ℝ := fun i =>
          ∑ m : Fin k, a m * (σ (inner ℝ (w m) (X i) + b0) - σ (inner ℝ wbar (X i) + b0))
        ∑ i : Fin N, p i * (f_res i) ^ 2 ≤
          L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m - wbar‖ ^ 2) *
            (∑ i : Fin N, p i * ‖X i‖ ^ 2)) := by
  intro f
  have hedge : ∀ i j : Fin N,
      (f i - f j) ^ 2 ≤
        L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) * ‖X i - X j‖ ^ 2 := by
    intro i j
    have hf_sub : f i - f j =
        ∑ m : Fin k, a m *
          (σ (inner ℝ (w m) (X i) + b m) - σ (inner ℝ (w m) (X j) + b m)) := by
      unfold f graphPredictor
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hf_sub]
    refine lipschitz_weighted_sum_sq_le hL hLip a w
      (fun m => inner ℝ (w m) (X i) + b m) (fun m => inner ℝ (w m) (X j) + b m) (X i - X j) ?_
    intro m
    have hsub : (inner ℝ (w m) (X i) + b m) - (inner ℝ (w m) (X j) + b m) =
        inner ℝ (w m) (X i - X j) := by
      rw [inner_sub_right]
      ring
    rw [hsub]
  have ha_bound : graphDirichlet W f ≤
      L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) * graphInputDirichlet W X := by
    unfold graphDirichlet graphInputDirichlet
    calc ∑ i : Fin N, ∑ j : Fin N, W i j * (f i - f j) ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            W i j * (L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) *
              ‖X i - X j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hedge i j) (hW i j)
      _ = L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N, W i j * ‖X i - X j‖ ^ 2 := by
          have hpt : ∀ i j : Fin N,
              W i j * (L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) *
                ‖X i - X j‖ ^ 2) =
                (L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2)) *
                  (W i j * ‖X i - X j‖ ^ 2) := fun i j => by ring
          simp_rw [hpt, ← Finset.mul_sum]
  refine ⟨ha_bound, ?_, ?_⟩
  · intro hL_pos hX_pos
    have hden : 0 < L ^ 2 * graphInputDirichlet W X := mul_pos (sq_pos_of_pos hL_pos) hX_pos
    rw [div_le_iff₀ hden]
    calc graphDirichlet W f
        ≤ L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) * graphInputDirichlet W X :=
          ha_bound
      _ = (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m‖ ^ 2) * (L ^ 2 * graphInputDirichlet W X) := by
          ring
  · intro b0 _hb wbar p hp
    dsimp only
    have hnode : ∀ i : Fin N,
        (∑ m : Fin k, a m * (σ (inner ℝ (w m) (X i) + b0) - σ (inner ℝ wbar (X i) + b0))) ^ 2 ≤
          L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m - wbar‖ ^ 2) * ‖X i‖ ^ 2 := by
      intro i
      refine lipschitz_weighted_sum_sq_le hL hLip a (fun m => w m - wbar)
        (fun m => inner ℝ (w m) (X i) + b0) (fun _ => inner ℝ wbar (X i) + b0) (X i) ?_
      intro m
      have hsub : (inner ℝ (w m) (X i) + b0) - (inner ℝ wbar (X i) + b0) =
          inner ℝ (w m - wbar) (X i) := by
        rw [inner_sub_left]
        ring
      rw [hsub]
    calc ∑ i : Fin N, p i *
            (∑ m : Fin k, a m *
              (σ (inner ℝ (w m) (X i) + b0) - σ (inner ℝ wbar (X i) + b0))) ^ 2
        ≤ ∑ i : Fin N, p i *
            (L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m - wbar‖ ^ 2) * ‖X i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnode i) (hp i)
      _ = L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m - wbar‖ ^ 2) *
            (∑ i : Fin N, p i * ‖X i‖ ^ 2) := by
          have hpt : ∀ i : Fin N,
              p i * (L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m - wbar‖ ^ 2) *
                ‖X i‖ ^ 2) =
                (L ^ 2 * (∑ m : Fin k, a m ^ 2) * (∑ m : Fin k, ‖w m - wbar‖ ^ 2)) *
                  (p i * ‖X i‖ ^ 2) := fun i => by ring
          simp_rw [hpt, ← Finset.mul_sum]

/-! ## Section 4: Concrete O(1) Non-Vacuity Witnesses -/

/-- **Concrete `O(1)` Non-Vacuity Witnesses**:
1. **1-step EoS cooling & Metric Birth**: `c0 = 1, c1 = 1/2, j0 = 1, dj = -1/2` gives strict
   cooling `1/8 < 1`; at `j0 = 0, dj = 1`, Metric Birth yields `0` before and `1/2 > 0` after.
2. **Bregman Part A lock & Pinsker displacement bound**: quadratic `ψ(z) = z^2 / 2` (`μ = 1`)
   with `p0 = 0, y = 1, φ0 = 0, φ1 = 1` satisfies strong convexity `1/2 ≤ 1/2`, loss descent
   `-1/2 ≤ 0`, and displacement `‖1 - 0‖ = 1 ≤ 2 = (2 / 1) * ‖0 - 1‖`; at `p0 = y = 1`, symmetric
   splitting locks `expLoss` strictly below the averaged endpoint loss (`-1/2 ≤ 0`).
3. **2-node `relu` (`L = 1`) graph uncertainty equality saturation**: directed edge `0 → 1`
   with `X = (1, 0)`, `a = (1)`, `w = (1)`, `b = (0)` attains exact equality `1 = 1` in
   Theorem 7.4(a)–(b), and exact equality `1/2 = 1/2` in Theorem 7.4(c) at `wbar = 0`. -/
theorem concrete_realistic_O1_discrete_witnesses :
    -- (1) 1-step EoS cooling & Metric Birth
    ((1 / 2 : ℝ) * ‖(1 : ℝ) + (-1 / 2 : ℝ)‖ ^ 2 = 1 / 8 ∧
      (1 / 2 : ℝ) * ‖(1 : ℝ) + (-1 / 2 : ℝ)‖ ^ 2 < (1 : ℝ) * ‖(1 : ℝ)‖ ^ 2 ∧
      (1 : ℝ) * ‖(0 : ℝ)‖ ^ 2 = 0 ∧
      0 < (1 / 2 : ℝ) * ‖(0 : ℝ) + (1 : ℝ)‖ ^ 2) ∧
    -- (2) Bregman Part A / Pinsker displacement bound & Part A lock
    (let ψ : ℝ → ℝ := fun z => z ^ 2 / 2;
      (1 / 2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2 ≤ bregmanDiv ψ 0 0 1 ∧
      expLoss ψ 1 1 ≤ expLoss ψ 1 0 ∧
      ‖(1 : ℝ) - 0‖ ≤ (2 / 1 : ℝ) * ‖(0 : ℝ) - 1‖ ∧
      0 ≤ bregmanDiv ψ 1 1 2 ∧
      0 ≤ bregmanDiv ψ 1 1 0 ∧
      expLoss ψ 1 1 ≤ (expLoss ψ 1 2 + expLoss ψ 1 0) / 2) ∧
    -- (3) 2-node edge graph with relu (L = 1) attaining exact equality in Theorem 7.4
    (let W : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0;
      let X : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0;
      let a : Fin 1 → ℝ := fun _ => 1;
      let w : Fin 1 → ℝ := fun _ => 1;
      let b : Fin 1 → ℝ := fun _ => 0;
      let f := graphPredictor relu a w b X;
      let p : Fin 2 → ℝ := fun _ => 1 / 2;
      let f_res : Fin 2 → ℝ := fun i =>
        ∑ m : Fin 1, a m * (relu (inner ℝ (w m) (X i) + 0) - relu (inner ℝ (0 : ℝ) (X i) + 0));
      (∀ z1 z2 : ℝ, |relu z1 - relu z2| ≤ 1 * |z1 - z2|) ∧
      0 < graphInputDirichlet W X ∧
      graphDirichlet W f =
        1 ^ 2 * (∑ m : Fin 1, a m ^ 2) * (∑ m : Fin 1, ‖w m‖ ^ 2) * graphInputDirichlet W X ∧
      graphDirichlet W f / (1 ^ 2 * graphInputDirichlet W X) =
        (∑ m : Fin 1, a m ^ 2) * (∑ m : Fin 1, ‖w m‖ ^ 2) ∧
      ∑ i : Fin 2, p i * (f_res i) ^ 2 =
        1 ^ 2 * (∑ m : Fin 1, a m ^ 2) * (∑ m : Fin 1, ‖w m - 0‖ ^ 2) *
          (∑ i : Fin 2, p i * ‖X i‖ ^ 2)) := by
  have hinner_real : ∀ u v : ℝ, inner ℝ u v = u * v := fun u v => by simp [mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rw [Real.norm_eq_abs]; norm_num
    refine ⟨?_, by simp, ?_⟩
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
    · rw [Real.norm_eq_abs]; norm_num
  · dsimp only
    unfold bregmanDiv expLoss
    simp only [hinner_real, Real.norm_eq_abs]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · dsimp only
    have hrelu0 : relu 0 = 0 := by unfold relu; norm_num
    have hrelu1 : relu 1 = 1 := by unfold relu; norm_num
    have hin : graphInputDirichlet (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0)
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) = 1 := by
      unfold graphInputDirichlet
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    have hdir : graphDirichlet (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0)
        (graphPredictor relu (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ)) (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) = 1 := by
      unfold graphDirichlet graphPredictor
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [hrelu0, hrelu1]
    have hres : ∑ i : Fin 2, (1 / 2 : ℝ) *
        (∑ m : Fin 1, (1 : ℝ) *
          (relu (inner ℝ (1 : ℝ) (if i = 0 then (1 : ℝ) else 0) + 0) -
           relu (inner ℝ (0 : ℝ) (if i = 0 then (1 : ℝ) else 0) + 0))) ^ 2 = 1 / 2 := by
      rw [Fin.sum_univ_two]
      simp [hrelu0, hrelu1]
    have hpow : ∑ i : Fin 2, (1 / 2 : ℝ) * ‖if i = 0 then (1 : ℝ) else 0‖ ^ 2 = 1 / 2 := by
      rw [Fin.sum_univ_two]
      simp
    refine ⟨relu_one_lipschitz, ?_, ?_, ?_, ?_⟩
    · rw [hin]; norm_num
    · rw [hin, hdir]
      simp
    · rw [hin, hdir]
      simp
    · rw [hres, hpow]
      simp

end
end
end Paper.Ch11DiscreteUpgrades
