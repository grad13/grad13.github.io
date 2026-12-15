module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch1DualPlancherel — Pillar 1: Dual Kronecker–Laplacian Plancherel Identity & Littlewood–Paley Frame Equivalence

Formalises Pillar 1 of *Nonlinear Harmonic Analysis of Feature Learning*:
1. Weighted finite-space `L²(p; E)` inner product, orthogonal data-frequency shell resolutions
   `IsDataShellResolution`, componentwise scalar projector lift `Q_lift`, and joint dual-frequency
   cells `dualBandCell` / `dualCellEnergy`.
2. `theorem_1_1_dual_kronecker_laplacian_plancherel` & `dual_cross_hessian_plancherel`:
   exact parameter/data projection commutation, joint 2D reconstruction, pairwise 2D cell
   orthogonality, and zero-error Dual Plancherel Identity for vector fields and multi-column
   Cross-Hessian operators.
3. `theorem_1_2_symmetry_selection_rule_vanishing`: symmetry selection rule proving exact
   vanishing of all high-stage cells `s > s₀` whenever `g` takes values in `U s₀`.
4. `theorem_1_3_two_sided_littlewood_paley_frame`, `vector_spectral_bracket_from_scalar`, and
   `littlewood_paley_frame_sharpness_witness`: two-sided Littlewood–Paley frame bounds on Kron
   shells, exact isometric equality on tight shells (`lam_lo = lam_hi`), and constructive 2-mode
   sharpness witness attaining both lower and upper bounds with equality.
-/

namespace Paper.Ch1DualPlancherel

open Matrix Paper.Shared
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Weighted Finite-Space `L²(p; E)` Inner Product & Orthogonal Data-Frequency Shells -/

/-- Weighted `L²(p; E)` inner product on `Fin N → E`. -/
def l2Inner {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (f g : Fin N → E) : ℝ :=
  ∑ i : Fin N, p i * inner ℝ (f i) (g i)

/-- Weighted `L²(p; E)` squared norm on `Fin N → E`. -/
def l2NormSq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (g : Fin N → E) : ℝ :=
  ∑ i : Fin N, p i * ‖g i‖ ^ 2

lemma l2Inner_self_eq_l2NormSq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (g : Fin N → E) :
    l2Inner p g g = l2NormSq p g := by
  unfold l2Inner l2NormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_self_eq_norm_sq]

lemma l2NormSq_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (g : Fin N → E) :
    0 ≤ l2NormSq p g := by
  unfold l2NormSq
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg ‖g i‖)

lemma l2Inner_comm {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (f g : Fin N → E) :
    l2Inner p f g = l2Inner p g f := by
  unfold l2Inner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]

lemma l2Inner_sum_left {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (p : Fin N → ℝ) (f : ι → Fin N → E) (g : Fin N → E) :
    l2Inner p (fun i => ∑ a ∈ s, f a i) g = ∑ a ∈ s, l2Inner p (f a) g := by
  unfold l2Inner
  simp_rw [sum_inner, Finset.mul_sum]
  exact Finset.sum_comm

lemma l2Inner_sum_right {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (p : Fin N → ℝ) (f : Fin N → E) (g : ι → Fin N → E) :
    l2Inner p f (fun i => ∑ b ∈ s, g b i) = ∑ b ∈ s, l2Inner p f (g b) := by
  unfold l2Inner
  simp_rw [inner_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- An orthogonal `L²(p)` data-shell decomposition of `Fin N → E` into `R + 1` shells,
compatible with `ℝ`-linear maps on the fiber `E`. -/
structure IsDataShellResolution {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) {R : ℕ} (Q : Fin (R + 1) → (Fin N → E) → (Fin N → E)) : Prop where
  complete : ∀ (g : Fin N → E) (i : Fin N), ∑ r : Fin (R + 1), Q r g i = g i
  orthogonal : ∀ (r r' : Fin (R + 1)), r ≠ r' → ∀ (f g : Fin N → E),
    l2Inner p (Q r f) (Q r' g) = 0
  map_linear : ∀ (r : Fin (R + 1)) (T : E →ₗ[ℝ] E) (g : Fin N → E) (i : Fin N),
    Q r (fun j => T (g j)) i = T (Q r g i)

/-- Parseval identity along any orthogonal data-shell resolution `IsDataShellResolution`. -/
lemma isDataShellResolution_parseval {N R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin N → ℝ} {Q : Fin (R + 1) → (Fin N → E) → (Fin N → E)}
    (hQ : IsDataShellResolution p Q) (g : Fin N → E) :
    l2NormSq p g = ∑ r : Fin (R + 1), l2NormSq p (Q r g) := by
  rw [← l2Inner_self_eq_l2NormSq]
  have hg : g = fun i => ∑ r : Fin (R + 1), Q r g i := funext (fun i => (hQ.complete g i).symm)
  conv_lhs => rw [hg]
  rw [l2Inner_sum_left]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [l2Inner_sum_right, Finset.sum_eq_single r]
  · exact l2Inner_self_eq_l2NormSq p (Q r g)
  · intro r' _ hne
    exact hQ.orthogonal r r' hne.symm g g
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Componentwise lift of scalar `(N × N)` data-shell matrices `Q_mat r` to vector-valued fields
`Fin N → E`. -/
def Q_lift {N R : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (r : Fin (R + 1)) (g : Fin N → E) : Fin N → E :=
  fun i => ∑ j : Fin N, Q_mat r i j • g j

/-- Scalar `p`-orthogonal data-shell projector matrices `Q_mat` satisfying `∑ r, Q_mat r = 1`
and `(Q_mat r)ᵀ * diag(p) * (Q_mat r') = 0` (`r ≠ r'`) automatically induce an
`IsDataShellResolution` on `Fin N → E` via `Q_lift`. -/
lemma qLift_isDataShellResolution {N R : ℕ} (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0) :
    IsDataShellResolution (E := E) p (Q_lift Q_mat) where
  complete := by
    intro g i
    unfold Q_lift
    rw [Finset.sum_comm]
    have hsum_entry : ∀ j : Fin N, ∑ r : Fin (R + 1), Q_mat r i j =
        (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      intro j
      rw [← hQ_sum, Matrix.sum_apply]
    have hpull : ∀ j : Fin N, (∑ r : Fin (R + 1), Q_mat r i j • g j) =
        (∑ r : Fin (R + 1), Q_mat r i j) • g j := by
      intro j
      rw [Finset.sum_smul]
    simp_rw [hpull, hsum_entry, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  orthogonal := by
    intro r r' hne f g
    unfold l2Inner Q_lift
    have hmat := hQ_orth r r' hne
    have hentry : ∀ j k : Fin N, ∑ i : Fin N, p i * (Q_mat r i j * Q_mat r' i k) = 0 := by
      intro j k
      have h0 : (((Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r') j k) = 0 := by
        rw [hmat, Matrix.zero_apply]
      rw [Matrix.mul_apply] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Matrix.transpose_apply]
        ring
      · intro m _ hmi
        simp [hmi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hexpand : ∀ i : Fin N,
        p i * inner ℝ (∑ j : Fin N, Q_mat r i j • f j) (∑ k : Fin N, Q_mat r' i k • g k) =
          ∑ j : Fin N, ∑ k : Fin N,
            (p i * (Q_mat r i j * Q_mat r' i k)) * inner ℝ (f j) (g k) := by
      intro i
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, hentry j k, zero_mul]
  map_linear := by
    intro r T g i
    unfold Q_lift
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]

/-- `bandProj U s` packaged as an `ℝ`-linear map `E →ₗ[ℝ] E`. -/
def bandProjLinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) : E →ₗ[ℝ] E :=
  Fin.cases (U 0).starProjection.toLinearMap
    (fun j => (U j.succ).starProjection.toLinearMap -
      (U j.castSucc).starProjection.toLinearMap) s

@[simp]
lemma bandProjLinear_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (v : E) :
    bandProjLinear U s v = bandProj U s v := by
  cases s using Fin.cases <;> rfl

/-- Joint dual-frequency `(s, r)` projection `Π_s (Q_r g)` on `Fin N → E`. -/
def dualBandCell {N K R : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) : Fin N → E :=
  fun i => bandProj U s (Q_lift Q_mat r g i)

/-- Joint dual-frequency `(s, r)` cell spectral energy `‖Π_s Q_r g‖²_{L²(p)}`. -/
def dualCellEnergy {N K R : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) : ℝ :=
  l2NormSq p (dualBandCell U Q_mat s r g)

lemma dualCellEnergy_nonneg {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) :
    0 ≤ dualCellEnergy p U Q_mat s r g :=
  l2NormSq_nonneg hp (dualBandCell U Q_mat s r g)

/-! ## 2. Exact Dual Kronecker–Laplacian Plancherel Identity & Cell Orthogonality -/

/-- Exact commutation between parameter-space band projections `bandProj U s` and
data-space shell projections `Q_lift Q_mat r`. -/
lemma bandProj_comm_qLift {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) (i : Fin N) :
    bandProj U s (Q_lift Q_mat r g i) =
      Q_lift Q_mat r (fun j => bandProj U s (g j)) i := by
  simp only [← bandProjLinear_apply U s, Q_lift, map_sum, map_smul]

lemma dualBandCell_eq_qLift_bandProj {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) :
    dualBandCell U Q_mat s r g = Q_lift Q_mat r (fun j => bandProj U s (g j)) :=
  funext (bandProj_comm_qLift U Q_mat s r g)

/-- Joint 2D `(s, r)` cell reconstruction of any field `g : Fin N → E`. -/
lemma dualBandCell_sum_reconstruction {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (g : Fin N → E) (i : Fin N) :
    ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualBandCell U Q_mat s r g i = g i := by
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (R + 1),
      ∑ s : Fin (K + 1), dualBandCell U Q_mat s r g i = Q_lift Q_mat r g i := by
    intro r
    unfold dualBandCell
    rw [bandProj_sum_eq_last U, hU_top]
  simp_rw [hinner]
  have hres := qLift_isDataShellResolution E (fun _ => (0 : ℝ)) Q_mat hQ_sum
    (fun _ _ _ => by ext j k; simp [Matrix.mul_apply])
  exact hres.complete g i

/-- Pairwise `L²(p)` orthogonality of distinct 2D dual-frequency cells `(s, r) ≠ (s', r')`. -/
lemma dualBandCell_orthogonal {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    {s s' : Fin (K + 1)} {r r' : Fin (R + 1)} (hne : (s, r) ≠ (s', r'))
    (f g : Fin N → E) :
    l2Inner p (dualBandCell U Q_mat s r f) (dualBandCell U Q_mat s' r' g) = 0 := by
  by_cases hs : s = s'
  · subst hs
    have hr : r ≠ r' := fun hrr => hne (Prod.ext rfl hrr)
    rw [dualBandCell_eq_qLift_bandProj, dualBandCell_eq_qLift_bandProj]
    exact (qLift_isDataShellResolution E p Q_mat hQ_sum hQ_orth).orthogonal r r' hr
      (fun j => bandProj U s (f j)) (fun j => bandProj U s (g j))
  · unfold l2Inner dualBandCell
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [bandProj_orthogonal U hU_mono hs, mul_zero]

/-- Exact zero-error Dual Plancherel Identity on `L²(p; E)`. -/
lemma dual_plancherel_identity {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    (g : Fin N → E) :
    l2NormSq p g = ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualCellEnergy p U Q_mat s r g := by
  have hQ := qLift_isDataShellResolution E p Q_mat hQ_sum hQ_orth
  rw [isDataShellResolution_parseval hQ g]
  have hshell : ∀ r : Fin (R + 1),
      l2NormSq p (Q_lift Q_mat r g) =
        ∑ s : Fin (K + 1), dualCellEnergy p U Q_mat s r g := by
    intro r
    unfold l2NormSq dualCellEnergy dualBandCell
    have hpt : ∀ i : Fin N,
        p i * ‖Q_lift Q_mat r g i‖ ^ 2 =
          ∑ s : Fin (K + 1), p i * ‖bandProj U s (Q_lift Q_mat r g i)‖ ^ 2 := by
      intro i
      have hpars := bandProj_parseval U hU_mono (Q_lift Q_mat r g i)
      rw [hU_top] at hpars
      rw [hpars, Finset.mul_sum]
    simp_rw [hpt]
    exact Finset.sum_comm
  simp_rw [hshell]
  exact Finset.sum_comm

/-- **Theorem 1.1 (Exact Dual Kronecker–Laplacian Plancherel Identity & Cell Orthogonality)**.
For any nested parameter subspace filtration `U₀ ≤ ⋯ ≤ U_K = E` and scalar `p`-orthogonal
data-shell projector resolution `Q_mat`, parameter band projections and data shell projections:
1. commute pointwise;
2. reconstruct every field `g : Fin N → E` across the `(K + 1) × (R + 1)` dual lattice;
3. decompose `L²(p; E)` into pairwise orthogonal 2D cells `(s, r)`; and
4. satisfy the exact zero-error Dual Plancherel Identity. -/
theorem theorem_1_1_dual_kronecker_laplacian_plancherel {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    (f g : Fin N → E) :
    (∀ (s : Fin (K + 1)) (r : Fin (R + 1)) (i : Fin N),
      bandProj U s (Q_lift Q_mat r g i) = Q_lift Q_mat r (fun j => bandProj U s (g j)) i) ∧
    (∀ i : Fin N,
      ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualBandCell U Q_mat s r g i = g i) ∧
    (∀ (s s' : Fin (K + 1)) (r r' : Fin (R + 1)), (s, r) ≠ (s', r') →
      l2Inner p (dualBandCell U Q_mat s r f) (dualBandCell U Q_mat s' r' g) = 0) ∧
    (l2NormSq p g =
      ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualCellEnergy p U Q_mat s r g) :=
  ⟨fun s r i => bandProj_comm_qLift U Q_mat s r g i,
   fun i => dualBandCell_sum_reconstruction U hU_top Q_mat hQ_sum g i,
   fun _ _ _ _ hne => dualBandCell_orthogonal p U hU_mono Q_mat hQ_sum hQ_orth hne f g,
   dual_plancherel_identity p U hU_mono hU_top Q_mat hQ_sum hQ_orth g⟩

/-- **Cross-Hessian / Multi-Column Frobenius Plancherel Corollary**.
Decomposes the `p`-weighted Frobenius energy of an operator family `M : Fin N → Fin d_in → E`
(representing the `d_in` columns of `M(x_i, θ)` in `E`) across all dual `(s, r)` cells without
remainder. -/
theorem dual_cross_hessian_plancherel {N K R d_in : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    (M : Fin N → Fin d_in → E) :
    ∑ i : Fin N, p i * (∑ c : Fin d_in, ‖M i c‖ ^ 2) =
      ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), ∑ c : Fin d_in,
        dualCellEnergy p U Q_mat s r (fun i => M i c) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ c : Fin d_in,
      ∑ i : Fin N, p i * ‖M i c‖ ^ 2 =
        ∑ s : Fin (K + 1), ∑ r : Fin (R + 1),
          dualCellEnergy p U Q_mat s r (fun i => M i c) :=
    fun c => dual_plancherel_identity p U hU_mono hU_top Q_mat hQ_sum hQ_orth (fun i => M i c)
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm

/-! ## 3. Symmetry Selection Rule & Forbidden High-Stage Vanishing -/

/-- Orthogonal projection onto a submodule fixes every vector already in that submodule. -/
lemma starProjection_eq_self_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [W.HasOrthogonalProjection] {v : E} (hv : v ∈ W) :
    (W.starProjection v : E) = v := by
  have hu_mem : v - (W.starProjection v : E) ∈ W :=
    W.sub_mem hv (W.starProjection_apply_mem v)
  have horth : inner ℝ (v - (W.starProjection v : E)) (v - (W.starProjection v : E)) = 0 :=
    W.starProjection_inner_eq_zero v (v - (W.starProjection v : E)) hu_mem
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp horth)).symm

/-- Any vector in `U s₀` has zero projection onto every strictly finer band `s > s₀`. -/
lemma bandProj_eq_zero_of_mem_of_lt {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    {s₀ s : Fin (K + 1)} (hs : s₀ < s) {v : E} (hv : v ∈ U s₀) :
    bandProj U s v = 0 := by
  cases s using Fin.cases with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ j =>
    have hle_cast : s₀ ≤ j.castSucc := Nat.le_of_lt_succ hs
    have hle_succ : s₀ ≤ j.succ := le_of_lt hs
    change ((U j.succ).starProjection v : E) - ((U j.castSucc).starProjection v : E) = 0
    rw [starProjection_eq_self_of_mem (U j.succ) (hU_mono hle_succ hv),
        starProjection_eq_self_of_mem (U j.castSucc) (hU_mono hle_cast hv),
        sub_self]

/-- Data-shell lifting `Q_lift` preserves membership in any parameter submodule `W ≤ E`. -/
lemma qLift_mem_of_mem {N R : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (W : Submodule ℝ E) (r : Fin (R + 1)) {g : Fin N → E} (hg : ∀ i : Fin N, g i ∈ W)
    (i : Fin N) :
    Q_lift Q_mat r g i ∈ W := by
  unfold Q_lift
  exact W.sum_mem fun j _ => W.smul_mem (Q_mat r i j) (hg j)

/-- **Theorem 1.2 (Symmetry Selection Rule & Forbidden High-Stage Vanishing)**.
If `g : Fin N → E` takes values in the coarse symmetry subspace `U s₀` (e.g. per-sample gradients
or Cross-Hessian columns evaluated at `θ ∈ U s₀`), then for every high parameter stage `s > s₀`
and every data frequency shell `r`, both the dual cell field `dualBandCell` and its spectral
energy `dualCellEnergy` vanish identically. -/
theorem theorem_1_2_symmetry_selection_rule_vanishing {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    {s₀ s : Fin (K + 1)} (hs : s₀ < s) (r : Fin (R + 1))
    {g : Fin N → E} (hg : ∀ i : Fin N, g i ∈ U s₀) :
    (∀ i : Fin N, dualBandCell U Q_mat s r g i = 0) ∧
      dualCellEnergy p U Q_mat s r g = 0 := by
  have hcell : ∀ i : Fin N, dualBandCell U Q_mat s r g i = 0 := by
    intro i
    exact bandProj_eq_zero_of_mem_of_lt U hU_mono hs (qLift_mem_of_mem Q_mat (U s₀) r hg i)
  refine ⟨hcell, ?_⟩
  unfold dualCellEnergy l2NormSq
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [hcell i]

/-! ## 4. Two-Sided Littlewood–Paley Tight-Frame Equivalence on Kron Shells -/

/-- Vector-valued `p`-weighted Laplacian Dirichlet energy
`Dir_U(h) = ∑ i, p_i ⟨h_i, ∑ j, (L_U)_{i,j} h_j⟩_E`. -/
def dirichletEnergy {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (L_U : Matrix (Fin N) (Fin N) ℝ) (h : Fin N → E) : ℝ :=
  ∑ i : Fin N, p i * inner ℝ (h i) (∑ j : Fin N, L_U i j • h j)

/-- Coordinate evaluation `v ↦ v.ofLp μ` on `EuclideanSpace ℝ (Fin P)` as an `ℝ`-linear map. -/
private def euclidCoord {P : ℕ} (μ : Fin P) : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ where
  toFun v := v.ofLp μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Constructive lift of a scalar Laplacian spectral bracket on `range(Q_mat r)` to the
vector-valued `EuclideanSpace ℝ (Fin P)` bracket on `range(Q_lift Q_mat r)` by summing
coordinates. -/
lemma vector_spectral_bracket_from_scalar {N R P : ℕ}
    (p : Fin N → ℝ) (L_U : Matrix (Fin N) (Fin N) ℝ)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (r : Fin (R + 1)) {lam_lo lam_hi : ℝ}
    (hscalar : ∀ u ∈ Set.range (Q_mat r).mulVec,
      lam_lo * (∑ i : Fin N, p i * u i ^ 2) ≤
        ∑ i : Fin N, p i * u i * (L_U *ᵥ u) i ∧
      ∑ i : Fin N, p i * u i * (L_U *ᵥ u) i ≤
        lam_hi * (∑ i : Fin N, p i * u i ^ 2))
    (h : Fin N → EuclideanSpace ℝ (Fin P)) :
    lam_lo * l2NormSq p (Q_lift Q_mat r h) ≤
        dirichletEnergy p L_U (Q_lift Q_mat r h) ∧
      dirichletEnergy p L_U (Q_lift Q_mat r h) ≤
        lam_hi * l2NormSq p (Q_lift Q_mat r h) := by
  let u : Fin P → Fin N → ℝ := fun μ => (Q_mat r).mulVec (fun j => (h j).ofLp μ)
  have hu_coord : ∀ (i : Fin N) (μ : Fin P), (Q_lift Q_mat r h i).ofLp μ = u μ i := by
    intro i μ
    change euclidCoord μ (∑ j : Fin N, Q_mat r i j • h j) =
      ∑ j : Fin N, Q_mat r i j * (h j).ofLp μ
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact map_smul (euclidCoord μ) (Q_mat r i j) (h j)
  have hnorm_eq : l2NormSq p (Q_lift Q_mat r h) =
      ∑ μ : Fin P, ∑ i : Fin N, p i * (u μ i) ^ 2 := by
    unfold l2NormSq
    have hpt : ∀ i : Fin N, p i * ‖Q_lift Q_mat r h i‖ ^ 2 =
        ∑ μ : Fin P, p i * (u μ i) ^ 2 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change p i * ((Q_lift Q_mat r h i).ofLp μ * (Q_lift Q_mat r h i).ofLp μ) = _
      rw [hu_coord i μ]
      ring
    simp_rw [hpt]
    exact Finset.sum_comm
  have hdir_eq : dirichletEnergy p L_U (Q_lift Q_mat r h) =
      ∑ μ : Fin P, ∑ i : Fin N, p i * u μ i * (L_U *ᵥ u μ) i := by
    unfold dirichletEnergy
    have hpt : ∀ i : Fin N,
        p i * inner ℝ (Q_lift Q_mat r h i) (∑ j : Fin N, L_U i j • Q_lift Q_mat r h j) =
          ∑ μ : Fin P, p i * u μ i * (L_U *ᵥ u μ) i := by
      intro i
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hsum_coord : (∑ j : Fin N, L_U i j • Q_lift Q_mat r h j).ofLp μ =
          (L_U *ᵥ u μ) i := by
        change euclidCoord μ (∑ j : Fin N, L_U i j • Q_lift Q_mat r h j) =
          ∑ j : Fin N, L_U i j * u μ j
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        change L_U i j * (Q_lift Q_mat r h j).ofLp μ = L_U i j * u μ j
        rw [hu_coord j μ]
      change p i * ((∑ j : Fin N, L_U i j • Q_lift Q_mat r h j).ofLp μ *
          (Q_lift Q_mat r h i).ofLp μ) = _
      rw [hsum_coord, hu_coord i μ]
      ring
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hnorm_eq, hdir_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun μ _ => (hscalar (u μ) ⟨fun j => (h j).ofLp μ, rfl⟩).1,
          Finset.sum_le_sum fun μ _ => (hscalar (u μ) ⟨fun j => (h j).ofLp μ, rfl⟩).2⟩

/-- **Theorem 1.3 (Two-Sided Littlewood–Paley Tight-Frame Equivalence on Kron Shells)**.
If the Laplacian `L_U` satisfies the two-sided spectral bracket `[lam_lo, lam_hi]`
(`0 < lam_lo ≤ lam_hi`) on data shell `range(Q_lift Q_mat r)`, then on every joint dual cell
`(s, r)` the cell energy `dualCellEnergy` is two-sided equivalent to the cell Dirichlet energy
`dirichletEnergy`, and equals `lam_lo⁻¹ * dirichletEnergy` identically on tight single-eigenvalue
Kron shells (`lam_lo = lam_hi`). -/
theorem theorem_1_3_two_sided_littlewood_paley_frame {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1))
    {lam_lo lam_hi : ℝ} (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi)
    (hbracket : ∀ h : Fin N → E,
      lam_lo * l2NormSq p (Q_lift Q_mat r h) ≤ dirichletEnergy p L_U (Q_lift Q_mat r h) ∧
      dirichletEnergy p L_U (Q_lift Q_mat r h) ≤ lam_hi * l2NormSq p (Q_lift Q_mat r h))
    (g : Fin N → E) :
    (lam_hi⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ≤
        dualCellEnergy p U Q_mat s r g ∧
      dualCellEnergy p U Q_mat s r g ≤
        lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g)) ∧
    (lam_lo = lam_hi →
      dualCellEnergy p U Q_mat s r g =
        lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g)) := by
  have hhi : 0 < lam_hi := lt_of_lt_of_le hlo hle
  have hbr := hbracket (fun j => bandProj U s (g j))
  rw [← dualBandCell_eq_qLift_bandProj] at hbr
  change lam_lo * dualCellEnergy p U Q_mat s r g ≤
      dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ∧
    dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ≤
      lam_hi * dualCellEnergy p U Q_mat s r g at hbr
  have hlower : lam_hi⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ≤
      dualCellEnergy p U Q_mat s r g := by
    have hmul := mul_le_mul_of_nonneg_left hbr.2 (inv_nonneg.mpr hhi.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hhi.ne', one_mul] at hmul
  have hupper : dualCellEnergy p U Q_mat s r g ≤
      lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) := by
    have hmul := mul_le_mul_of_nonneg_left hbr.1 (inv_nonneg.mpr hlo.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlo.ne', one_mul] at hmul
  refine ⟨⟨hlower, hupper⟩, fun heq => ?_⟩
  subst heq
  exact le_antisymm hupper hlower

/-- Tight Kron-shell isometric corollary (`lam_lo = lam_hi`). -/
lemma theorem_1_3_tight_kron_shell_isometry {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1))
    {lam : ℝ} (hlam : 0 < lam)
    (hbracket : ∀ h : Fin N → E,
      lam * l2NormSq p (Q_lift Q_mat r h) ≤ dirichletEnergy p L_U (Q_lift Q_mat r h) ∧
      dirichletEnergy p L_U (Q_lift Q_mat r h) ≤ lam * l2NormSq p (Q_lift Q_mat r h))
    (g : Fin N → E) :
    dualCellEnergy p U Q_mat s r g =
      lam⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) :=
  (theorem_1_3_two_sided_littlewood_paley_frame p U Q_mat L_U s r hlam le_rfl hbracket g).2 rfl

/-- **Sharpness Witness for Theorem 1.3 (`littlewood_paley_frame_sharpness_witness`)**.
For any `0 < lam_lo ≤ lam_hi`, constructs a concrete 2-mode probability space (`Fin 2`,
uniform weights `p_i = 1/2`), data shell `Q_mat`, diagonal Laplacian `L_U = diag(lam_lo, lam_hi)`
satisfying the exact two-sided spectral bracket `[lam_lo, lam_hi]`, and two nonzero eigenmodes
`g_lo, g_hi : Fin 2 → ℝ` attaining BOTH the upper bound `lam_lo⁻¹ * Dir` and the lower bound
`lam_hi⁻¹ * Dir` with exact equality. -/
theorem littlewood_paley_frame_sharpness_witness {lam_lo lam_hi : ℝ}
    (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi) :
    ∃ (p : Fin 2 → ℝ) (U : Fin 1 → Submodule ℝ ℝ)
      (_ : ∀ k : Fin 1, (U k).HasOrthogonalProjection)
      (Q_mat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (L_U : Matrix (Fin 2) (Fin 2) ℝ)
      (g_lo g_hi : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 ≤ p i) ∧
      (∑ i : Fin 2, p i = 1) ∧
      (∑ r : Fin 1, Q_mat r = 1) ∧
      (∀ h : Fin 2 → ℝ,
        lam_lo * l2NormSq p (Q_lift Q_mat 0 h) ≤ dirichletEnergy p L_U (Q_lift Q_mat 0 h) ∧
        dirichletEnergy p L_U (Q_lift Q_mat 0 h) ≤ lam_hi * l2NormSq p (Q_lift Q_mat 0 h)) ∧
      0 < dualCellEnergy p U Q_mat 0 0 g_hi ∧
      0 < dualCellEnergy p U Q_mat 0 0 g_lo ∧
      dualCellEnergy p U Q_mat 0 0 g_hi =
        lam_hi⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_hi) ∧
      dualCellEnergy p U Q_mat 0 0 g_lo =
        lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_lo) := by
  let p : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  let U : Fin 1 → Submodule ℝ ℝ := fun _ => ⊤
  let hproj : ∀ k : Fin 1, (U k).HasOrthogonalProjection := fun _ => inferInstance
  let Q_mat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
  let L_U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![lam_lo, lam_hi]
  let g_lo : Fin 2 → ℝ := ![1, 0]
  let g_hi : Fin 2 → ℝ := ![0, 1]
  refine ⟨p, U, hproj, Q_mat, L_U, g_lo, g_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; norm_num [p]
  · simp [p]
  · simp [Q_mat]
  · intro h
    have hql : ∀ i : Fin 2, Q_lift Q_mat 0 h i = h i := by
      intro i
      simp [Q_lift, Q_mat, Matrix.one_apply]
    have hnorm : l2NormSq p (Q_lift Q_mat 0 h) = (1 / 2 : ℝ) * (h 0 ^ 2 + h 1 ^ 2) := by
      simp [l2NormSq, p, hql, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    have hdir : dirichletEnergy p L_U (Q_lift Q_mat 0 h) =
        (1 / 2 : ℝ) * (lam_lo * h 0 ^ 2 + lam_hi * h 1 ^ 2) := by
      simp [dirichletEnergy, p, L_U, hql, Fin.sum_univ_two, Matrix.diagonal_apply]
      ring
    rw [hnorm, hdir]
    have h0sq : 0 ≤ h 0 ^ 2 := sq_nonneg (h 0)
    have h1sq : 0 ≤ h 1 ^ 2 := sq_nonneg (h 1)
    constructor <;> nlinarith
  · have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_hi i = g_hi i := by
      intro i
      have hql : Q_lift Q_mat 0 g_hi i = g_hi i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    simp [dualCellEnergy, l2NormSq, p, hcell, g_hi, Fin.sum_univ_two]
  · have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_lo i = g_lo i := by
      intro i
      have hql : Q_lift Q_mat 0 g_lo i = g_lo i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    simp [dualCellEnergy, l2NormSq, p, hcell, g_lo, Fin.sum_univ_two]
  · have hhi : 0 < lam_hi := lt_of_lt_of_le hlo hle
    have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_hi i = g_hi i := by
      intro i
      have hql : Q_lift Q_mat 0 g_hi i = g_hi i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    have henergy : dualCellEnergy p U Q_mat 0 0 g_hi = 1 / 2 := by
      simp [dualCellEnergy, l2NormSq, p, hcell, g_hi, Fin.sum_univ_two]
    have hdir : dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_hi) = (1 / 2 : ℝ) * lam_hi := by
      simp [dirichletEnergy, p, L_U, hcell, g_hi, Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [henergy, hdir]
    field_simp [hhi.ne']
  · have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_lo i = g_lo i := by
      intro i
      have hql : Q_lift Q_mat 0 g_lo i = g_lo i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    have henergy : dualCellEnergy p U Q_mat 0 0 g_lo = 1 / 2 := by
      simp [dualCellEnergy, l2NormSq, p, hcell, g_lo, Fin.sum_univ_two]
    have hdir : dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_lo) = (1 / 2 : ℝ) * lam_lo := by
      simp [dirichletEnergy, p, L_U, hcell, g_lo, Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [henergy, hdir]
    field_simp [hlo.ne']

end
end
end Paper.Ch1DualPlancherel
