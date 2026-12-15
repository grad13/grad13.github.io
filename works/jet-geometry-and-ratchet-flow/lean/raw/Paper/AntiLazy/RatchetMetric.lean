module

public import Mathlib.Tactic

/-!
# Paper.AntiLazy.RatchetMetric — Time-Dependent `2 × 2` Ratchet Metric Algebra

Depth-, width-, and activation-independent formalization of time-dependent `2 × 2` symmetric
positive-definite metrics `G : ℕ → Sym2Metric` representing the `(C - 1) × (C - 1)` contrast
Gram or pullback Fisher metric along a finite-step trajectory (0 `sorry`, 0 `admit`, 0 P10,
standard 3 axioms only):
1. `Sym2Metric` core invariants (`det`, `trace`, `schurFine`, `quad`, `IsPD`), completing the
   square, variational Schur bound `schurFine ≤ quad u 1`, and exact Gram realization
   `Sym2Metric.ofVectors` with the Lagrange wedge-area identity.
2. Exact congruence (`det_congruence`) and upper-triangular stretch-plus-shear invariance
   (`shear_invariance_det_and_schur`, `ofVectors_shear_invariance`).
3. Matrix-square-root-free relative Loewner ordering `RelLowerBound`, congruence + additive
   leak stability (`congruence_add_relLeak_lower`), finite-horizon multiplicative induction
   (`ratchet_metric_induction`), and log-volume telescoping (`ratchet_log_det_telescope`).
4. Relative private-to-clean Ratchet contraction (`relative_private_clean_contraction`),
   exponential / uniform gap contraction, and `schurFine` specialization.
-/

namespace Paper.AntiLazy.RatchetMetric

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — `Sym2Metric` Structure, Positive Definiteness & Gram Realization -/

/-- Symmetric `2 × 2` metric tensor `[[gCC, gCF], [gCF, gFF]]` on the `(C - 1)`-dimensional
contrast subspace (coarse channel `C`, fine channel `F`). -/
@[ext] structure Sym2Metric where (gCC gCF gFF : ℝ)

namespace Sym2Metric

/-- Componentwise addition of `2 × 2` symmetric metrics. -/
def add (G₁ G₂ : Sym2Metric) : Sym2Metric := ⟨G₁.gCC + G₂.gCC, G₁.gCF + G₂.gCF, G₁.gFF + G₂.gFF⟩
instance : Add Sym2Metric := ⟨Sym2Metric.add⟩
@[simp] lemma add_gCC (G₁ G₂ : Sym2Metric) : (G₁ + G₂).gCC = G₁.gCC + G₂.gCC := rfl
@[simp] lemma add_gCF (G₁ G₂ : Sym2Metric) : (G₁ + G₂).gCF = G₁.gCF + G₂.gCF := rfl
@[simp] lemma add_gFF (G₁ G₂ : Sym2Metric) : (G₁ + G₂).gFF = G₁.gFF + G₂.gFF := rfl

/-- Determinant `gCC * gFF - gCF²` (squared wedge area). -/
def det (G : Sym2Metric) : ℝ := G.gCC * G.gFF - G.gCF ^ 2

/-- Trace `gCC + gFF`. -/
def trace (G : Sym2Metric) : ℝ := G.gCC + G.gFF

/-- Schur complement of the coarse channel: intrinsic fine energy orthogonal to coarse. -/
def schurFine (G : Sym2Metric) : ℝ := G.det / G.gCC

/-- Quadratic form `[u, v] G [u, v]ᵀ = gCC u² + 2 gCF u v + gFF v²`. -/
def quad (G : Sym2Metric) (u v : ℝ) : ℝ :=
  G.gCC * u ^ 2 + 2 * G.gCF * u * v + G.gFF * v ^ 2

/-- Sylvester criterion for strict `2 × 2` positive definiteness: `gCC > 0` and `det > 0`. -/
def IsPD (G : Sym2Metric) : Prop := 0 < G.gCC ∧ 0 < G.det

lemma IsPD.gCC_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.gCC := hG.1
lemma IsPD.det_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.det := hG.2

/-- Any positive-definite `2 × 2` metric has strictly positive fine diagonal `gFF > 0`. -/
lemma IsPD.gFF_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.gFF := by
  have hdet : 0 < G.gCC * G.gFF - G.gCF ^ 2 := hG.2
  have hsq : 0 ≤ G.gCF ^ 2 := sq_nonneg G.gCF
  nlinarith [hG.1]

/-- Any positive-definite `2 × 2` metric has strictly positive Schur fine energy. -/
lemma IsPD.schurFine_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.schurFine :=
  div_pos hG.2 hG.1

lemma det_eq_gCC_mul_schurFine {G : Sym2Metric} (hcc : G.gCC ≠ 0) :
    G.det = G.gCC * G.schurFine := by
  unfold schurFine; field_simp [hcc]

lemma schurFine_eq_sub {G : Sym2Metric} (hcc : G.gCC ≠ 0) :
    G.schurFine = G.gFF - G.gCF ^ 2 / G.gCC := by
  unfold schurFine det; field_simp [hcc]

@[simp] lemma quad_add (G₁ G₂ : Sym2Metric) (u v : ℝ) :
    (G₁ + G₂).quad u v = G₁.quad u v + G₂.quad u v := by
  unfold quad; simp only [add_gCC, add_gCF, add_gFF]; ring

@[simp] lemma quad_one_zero (G : Sym2Metric) : G.quad 1 0 = G.gCC := by unfold quad; ring
@[simp] lemma quad_zero_one (G : Sym2Metric) : G.quad 0 1 = G.gFF := by unfold quad; ring

/-- Completing the square: `G.quad u v = gCC (u + (gCF / gCC) v)² + schurFine * v²`. -/
lemma quad_complete_square {G : Sym2Metric} (hcc : G.gCC ≠ 0) (u v : ℝ) :
    G.quad u v = G.gCC * (u + (G.gCF / G.gCC) * v) ^ 2 + G.schurFine * v ^ 2 := by
  unfold quad schurFine det; field_simp [hcc]; ring

/-- The Schur minimizer `u = -gCF / gCC, v = 1` attains `schurFine` exactly. -/
lemma quad_schurMinimizer {G : Sym2Metric} (hcc : G.gCC ≠ 0) :
    G.quad (-(G.gCF / G.gCC)) 1 = G.schurFine := by
  rw [quad_complete_square hcc]; ring

/-- Variational characterization of `schurFine`: `schurFine ≤ quad u 1` when `0 < gCC`. -/
lemma schurFine_le_quad_one {G : Sym2Metric} (hcc : 0 < G.gCC) (u : ℝ) :
    G.schurFine ≤ G.quad u 1 := by
  rw [quad_complete_square (ne_of_gt hcc)]
  have h1 : 0 ≤ G.gCC * (u + (G.gCF / G.gCC) * 1) ^ 2 :=
    mul_nonneg (le_of_lt hcc) (sq_nonneg _)
  linarith

/-- Positive definiteness implies nonnegativity of `quad` everywhere. -/
lemma IsPD.quad_nonneg {G : Sym2Metric} (hG : G.IsPD) (u v : ℝ) : 0 ≤ G.quad u v := by
  rw [quad_complete_square (ne_of_gt hG.1)]
  exact add_nonneg (mul_nonneg (le_of_lt hG.1) (sq_nonneg _))
    (mul_nonneg (le_of_lt hG.schurFine_pos) (sq_nonneg _))

/-- Positive definiteness implies strict positivity of `quad u v` on nonzero vectors `(u, v)`. -/
lemma IsPD.quad_pos {G : Sym2Metric} (hG : G.IsPD) {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < G.quad u v := by
  rw [quad_complete_square (ne_of_gt hG.1)]
  have h1 : 0 ≤ G.gCC * (u + (G.gCF / G.gCC) * v) ^ 2 := mul_nonneg (le_of_lt hG.1) (sq_nonneg _)
  by_cases hv : v = 0
  · subst hv
    have hu := huv.resolve_right (fun h => h rfl)
    have hpos : 0 < G.gCC * (u + (G.gCF / G.gCC) * 0) ^ 2 :=
      mul_pos hG.1 (by simpa using sq_pos_of_ne_zero hu)
    linarith
  · have h2 : 0 < G.schurFine * v ^ 2 := mul_pos hG.schurFine_pos (sq_pos_of_ne_zero hv)
    linarith

/-- Empirical `2 × 2` Gram metric of two contrast vectors `c, s : Fin m → ℝ`. -/
def ofVectors {m : ℕ} (c s : Fin m → ℝ) : Sym2Metric :=
  ⟨∑ i : Fin m, c i ^ 2, ∑ i : Fin m, c i * s i, ∑ i : Fin m, s i ^ 2⟩

private lemma sum_lin_comb_mul {m : ℕ} (c s : Fin m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    ∑ i : Fin m, (a₁ * c i + b₁ * s i) * (a₂ * c i + b₂ * s i) =
      (a₁ * a₂) * (∑ i : Fin m, c i ^ 2) +
        (a₁ * b₂ + b₁ * a₂) * (∑ i : Fin m, c i * s i) +
        (b₁ * b₂) * (∑ i : Fin m, s i ^ 2) := by
  have hpt : ∀ i : Fin m, (a₁ * c i + b₁ * s i) * (a₂ * c i + b₂ * s i) =
      (a₁ * a₂) * c i ^ 2 + (a₁ * b₂ + b₁ * a₂) * (c i * s i) + (b₁ * b₂) * s i ^ 2 :=
    fun i => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma quad_ofVectors {m : ℕ} (c s : Fin m → ℝ) (u v : ℝ) :
    (ofVectors c s).quad u v = ∑ i : Fin m, (u * c i + v * s i) ^ 2 := by
  simp_rw [sq, sum_lin_comb_mul c s u v u v]
  unfold quad ofVectors; ring

lemma det_ofVectors {m : ℕ} (c s : Fin m → ℝ) :
    (ofVectors c s).det =
      (∑ i : Fin m, c i ^ 2) * (∑ i : Fin m, s i ^ 2) - (∑ i : Fin m, c i * s i) ^ 2 := rfl

/-- Congruence transformation `A G Aᵀ` where `A = [[a, b], [c, d]]`. -/
def congruence (G : Sym2Metric) (a b c d : ℝ) : Sym2Metric where
  gCC := a ^ 2 * G.gCC + 2 * a * b * G.gCF + b ^ 2 * G.gFF
  gCF := a * c * G.gCC + (a * d + b * c) * G.gCF + b * d * G.gFF
  gFF := c ^ 2 * G.gCC + 2 * c * d * G.gCF + d ^ 2 * G.gFF

lemma quad_congruence (G : Sym2Metric) (a b c d u v : ℝ) :
    (G.congruence a b c d).quad u v = G.quad (a * u + c * v) (b * u + d * v) := by
  unfold quad congruence; ring

/-- Congruence commutes with Gram realization `ofVectors`. -/
lemma ofVectors_congruence {m : ℕ} (c0 s0 : Fin m → ℝ) (a b c d : ℝ) :
    (ofVectors c0 s0).congruence a b c d =
      ofVectors (fun i => a * c0 i + b * s0 i) (fun i => c * c0 i + d * s0 i) := by
  ext <;> simp only [congruence, ofVectors]
  · have h := sum_lin_comb_mul c0 s0 a b a b; simp only [← sq] at h; rw [h]; ring
  · exact (sum_lin_comb_mul c0 s0 a b c d).symm
  · have h := sum_lin_comb_mul c0 s0 c d c d; simp only [← sq] at h; rw [h]; ring

end Sym2Metric

open Sym2Metric

/-- Exact Lagrange / wedge-area bivector norm-squared identity:
`det (ofVectors c s) = ∑ i, ∑ j, (c i * s j - c j * s i)² / 2`. -/
theorem det_ofVectors_eq_wedge_sum {m : ℕ} (c s : Fin m → ℝ) :
    (ofVectors c s).det = ∑ i : Fin m, ∑ j : Fin m, (c i * s j - c j * s i) ^ 2 / 2 := by
  have hpt : ∀ i j : Fin m, (c i * s j - c j * s i) ^ 2 / 2 =
      (c i ^ 2 * s j ^ 2) / 2 - (c i * s i) * (c j * s j) + (c j ^ 2 * s i ^ 2) / 2 :=
    fun i j => by ring
  have h1 : (∑ i : Fin m, ∑ j : Fin m, c i ^ 2 * s j ^ 2 / 2) =
      (∑ i : Fin m, c i ^ 2) * (∑ j : Fin m, s j ^ 2) / 2 := by
    simp_rw [← Finset.sum_div]; rw [← Finset.sum_mul_sum]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, c j ^ 2 * s i ^ 2 / 2) =
      (∑ i : Fin m, c i ^ 2) * (∑ j : Fin m, s j ^ 2) / 2 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_div]; rw [← Finset.sum_mul_sum]
  have h3 : (∑ i : Fin m, ∑ j : Fin m, (c i * s i) * (c j * s j)) =
      (∑ i : Fin m, c i * s i) ^ 2 := by rw [← Finset.sum_mul_sum, sq]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
  unfold Sym2Metric.det Sym2Metric.ofVectors; ring

/-- Gram determinant is always nonnegative. -/
lemma det_ofVectors_nonneg {m : ℕ} (c s : Fin m → ℝ) : 0 ≤ (ofVectors c s).det := by
  rw [det_ofVectors_eq_wedge_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Non-collinearity of `(c, s)` guarantees strict positive definiteness of `ofVectors c s`. -/
lemma ofVectors_isPD_of_noncollinear {m : ℕ} {c s : Fin m → ℝ}
    (hnc : ∃ i j : Fin m, c i * s j ≠ c j * s i) : (ofVectors c s).IsPD := by
  rcases hnc with ⟨i₀, j₀, hij⟩
  have hcc : 0 < (ofVectors c s).gCC := by
    have hc_ne : c i₀ ≠ 0 ∨ c j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hij (by rw [h.1, h.2]; ring)
    rcases hc_ne with h | h
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h)
        (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ i₀))
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h)
        (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ j₀))
  have hdet : 0 < (ofVectors c s).det := by
    rw [det_ofVectors_eq_wedge_sum]
    have hterm : 0 < (c i₀ * s j₀ - c j₀ * s i₀) ^ 2 / 2 :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hij)) (by norm_num)
    have h1 := Finset.single_le_sum (f := fun j => (c i₀ * s j - c j * s i₀) ^ 2 / 2)
      (fun _ _ => by positivity) (Finset.mem_univ j₀)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j : Fin m, (c i * s j - c j * s i) ^ 2 / 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i₀)
    linarith
  exact ⟨hcc, hdet⟩

/-! ## Section 2 — Exact Congruence & Shear-Invariance Laws -/

/-- Exact determinant multiplicativity under congruence: `det(A G Aᵀ) = (a d - b c)² det(G)`. -/
theorem det_congruence (G : Sym2Metric) (a b c d : ℝ) :
    (G.congruence a b c d).det = (a * d - b * c) ^ 2 * G.det := by
  unfold Sym2Metric.det Sym2Metric.congruence; ring

/-- Invertible congruence preserves strict positive definiteness. -/
lemma congruence_isPD {G : Sym2Metric} (hG : G.IsPD) {a b c d : ℝ} (hdetA : a * d - b * c ≠ 0) :
    (G.congruence a b c d).IsPD := by
  refine ⟨?_, ?_⟩
  · have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; exact hdetA (by rw [h.1, h.2]; ring)
    have hq : (G.congruence a b c d).gCC = G.quad a b := by
      unfold Sym2Metric.congruence Sym2Metric.quad; ring
    rw [hq]; exact hG.quad_pos hab
  · rw [det_congruence]; exact mul_pos (sq_pos_of_ne_zero hdetA) hG.2

/-- Exact entries under upper-triangular coarse-stretch-plus-shear `A = [[1 + α, 0], [β, 1 + γ]]`. -/
lemma congruence_shear_entries (G : Sym2Metric) (α β γ : ℝ) :
    let G' := G.congruence (1 + α) 0 β (1 + γ)
    G'.gCC = (1 + α) ^ 2 * G.gCC ∧
    G'.gCF = (1 + α) * (β * G.gCC + (1 + γ) * G.gCF) ∧
    G'.gFF = β ^ 2 * G.gCC + 2 * β * (1 + γ) * G.gCF + (1 + γ) ^ 2 * G.gFF := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Sym2Metric.congruence <;> ring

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

/-- Vector-level shear invariance on `ofVectors c s`. -/
theorem ofVectors_shear_invariance {m : ℕ} (c s : Fin m → ℝ) (α β γ : ℝ) (hα : 1 + α ≠ 0) :
    let c' : Fin m → ℝ := fun i => (1 + α) * c i
    let s' : Fin m → ℝ := fun i => β * c i + (1 + γ) * s i
    (ofVectors c' s').det = (1 + α) ^ 2 * (1 + γ) ^ 2 * (ofVectors c s).det ∧
    (ofVectors c' s').schurFine = (1 + γ) ^ 2 * (ofVectors c s).schurFine := by
  dsimp only
  have hc' : (fun i => (1 + α) * c i) = (fun i => (1 + α) * c i + 0 * s i) := by
    funext i; ring
  rw [hc', ← ofVectors_congruence]
  exact shear_invariance_det_and_schur (ofVectors c s) α β γ hα

/-! ## Section 3 — Relative Loewner Ordering & Time-Dependent Ratchet Induction -/

/-- Matrix-square-root-free relative Loewner lower bound (`G₁⁻¹/² G₂ G₁⁻¹/² ⪰ ρ I`):
`ρ * G₁.quad u v ≤ G₂.quad u v` for all `(u, v) ∈ ℝ²`. -/
def RelLowerBound (G₁ G₂ : Sym2Metric) (ρ : ℝ) : Prop :=
  ∀ u v : ℝ, ρ * G₁.quad u v ≤ G₂.quad u v

lemma relLowerBound_refl (G : Sym2Metric) : RelLowerBound G G 1 := fun u v => by simp

lemma relLowerBound_trans {G₁ G₂ G₃ : Sym2Metric} {ρ₁ ρ₂ : ℝ}
    (h12 : RelLowerBound G₁ G₂ ρ₁) (h23 : RelLowerBound G₂ G₃ ρ₂) (hρ₂ : 0 ≤ ρ₂) :
    RelLowerBound G₁ G₃ (ρ₁ * ρ₂) := fun u v => by
  calc (ρ₁ * ρ₂) * G₁.quad u v = ρ₂ * (ρ₁ * G₁.quad u v) := by ring
    _ ≤ ρ₂ * G₂.quad u v := mul_le_mul_of_nonneg_left (h12 u v) hρ₂
    _ ≤ G₃.quad u v := h23 u v

/-- Any congruence preserves `RelLowerBound` unconditionally. -/
lemma relLowerBound_congruence {G₁ G₂ : Sym2Metric} {ρ : ℝ}
    (h : RelLowerBound G₁ G₂ ρ) (a b c d : ℝ) :
    RelLowerBound (G₁.congruence a b c d) (G₂.congruence a b c d) ρ := fun u v => by
  simpa only [quad_congruence] using h (a * u + c * v) (b * u + d * v)

/-- Isotropic conformal scaling `r I` multiplies the quadratic form by `r²`. -/
lemma relLowerBound_congruence_scaled_id (G : Sym2Metric) (r : ℝ) :
    RelLowerBound G (G.congruence r 0 0 r) (r ^ 2) := fun u v => by
  unfold quad congruence; linarith

/-- **Relative Loewner Lower Bound Implies PD, `gCC`, `schurFine`, and `det` Lower Bounds**
via the variational identity `G₂.schurFine = G₂.quad (-G₂.gCF / G₂.gCC) 1`. -/
theorem relLowerBound_implies_det_and_schur {G₁ G₂ : Sym2Metric} {ρ : ℝ}
    (hG₁ : G₁.IsPD) (hρ : 0 < ρ) (hrel : RelLowerBound G₁ G₂ ρ) :
    G₂.IsPD ∧ ρ * G₁.gCC ≤ G₂.gCC ∧ ρ * G₁.schurFine ≤ G₂.schurFine ∧ ρ ^ 2 * G₁.det ≤ G₂.det := by
  have hgCC : ρ * G₁.gCC ≤ G₂.gCC := by simpa only [quad_one_zero] using hrel 1 0
  have hgCC_pos : 0 < G₂.gCC := lt_of_lt_of_le (mul_pos hρ hG₁.1) hgCC
  have hgCC_ne : G₂.gCC ≠ 0 := ne_of_gt hgCC_pos
  have hschur : ρ * G₁.schurFine ≤ G₂.schurFine := by
    calc ρ * G₁.schurFine
        ≤ ρ * G₁.quad (-(G₂.gCF / G₂.gCC)) 1 :=
          mul_le_mul_of_nonneg_left (schurFine_le_quad_one hG₁.1 _) (le_of_lt hρ)
      _ ≤ G₂.quad (-(G₂.gCF / G₂.gCC)) 1 := hrel _ 1
      _ = G₂.schurFine := quad_schurMinimizer hgCC_ne
  have hschur_pos : 0 < G₂.schurFine := lt_of_lt_of_le (mul_pos hρ hG₁.schurFine_pos) hschur
  have hdet_pos : 0 < G₂.det := by rw [det_eq_gCC_mul_schurFine hgCC_ne]; exact mul_pos hgCC_pos hschur_pos
  have hdet : ρ ^ 2 * G₁.det ≤ G₂.det := by
    rw [det_eq_gCC_mul_schurFine (ne_of_gt hG₁.1), det_eq_gCC_mul_schurFine hgCC_ne]
    nlinarith [mul_le_mul hgCC hschur (mul_nonneg (le_of_lt hρ) (le_of_lt hG₁.schurFine_pos))
      (le_of_lt hgCC_pos)]
  exact ⟨⟨hgCC_pos, hdet_pos⟩, hgCC, hschur, hdet⟩

/-- General additive relative-leak perturbation of a `RelLowerBound`. -/
lemma relLowerBound_add_relLeak {G G_cong E : Sym2Metric} {α ε : ℝ}
    (hcong : RelLowerBound G G_cong (1 + α))
    (hleak : ∀ u v : ℝ, |E.quad u v| ≤ ε * G.quad u v) :
    RelLowerBound G (G_cong + E) (1 + α - ε) := by
  intro u v
  have hE : -(ε * G.quad u v) ≤ E.quad u v := (abs_le.mp (hleak u v)).1
  have hc := hcong u v
  rw [quad_add]; linarith

/-- **Congruence + Relative Additive Leak Theorem**:
if `G_next = G.congruence a b c d + E`, `RelLowerBound G (G.congruence a b c d) (1 + α)`,
and `|E.quad u v| ≤ ε * G.quad u v`, then `RelLowerBound G G_next (1 + α - ε)`. -/
theorem congruence_add_relLeak_lower
    (G G_next E : Sym2Metric) (a b c d α ε : ℝ)
    (hnext : G_next = G.congruence a b c d + E)
    (hcong : RelLowerBound G (G.congruence a b c d) (1 + α))
    (hleak : ∀ u v : ℝ, |E.quad u v| ≤ ε * G.quad u v) :
    RelLowerBound G G_next (1 + α - ε) := by
  rw [hnext]; exact relLowerBound_add_relLeak hcong hleak

/-- Corollary when `ε < 1 + α` and `G.IsPD`: `G_next` stays `IsPD` with explicit `schurFine`
and `det` factor `1 + α - ε > 0`. -/
theorem congruence_add_relLeak_isPD
    {G G_next E : Sym2Metric} {a b c d α ε : ℝ}
    (hG : G.IsPD) (hε : ε < 1 + α)
    (hnext : G_next = G.congruence a b c d + E)
    (hcong : RelLowerBound G (G.congruence a b c d) (1 + α))
    (hleak : ∀ u v : ℝ, |E.quad u v| ≤ ε * G.quad u v) :
    G_next.IsPD ∧ (1 + α - ε) * G.schurFine ≤ G_next.schurFine ∧
      (1 + α - ε) ^ 2 * G.det ≤ G_next.det := by
  have h := relLowerBound_implies_det_and_schur hG (sub_pos.mpr hε)
    (congruence_add_relLeak_lower G G_next E a b c d α ε hnext hcong hleak)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Core inductive bridge: multi-step relative lower bound across `t = 0 → N`. -/
lemma ratchet_relLowerBound (G : ℕ → Sym2Metric) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hρ : ∀ t < N, 0 < ρ t)
    (hstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (ρ t)) :
    (G N).IsPD ∧ RelLowerBound (G 0) (G N) (∏ t ∈ Finset.range N, ρ t) := by
  induction N with
  | zero => simpa using ⟨hG0, relLowerBound_refl (G 0)⟩
  | succ N ih =>
    have hprev := ih (fun t ht => hρ t (Nat.lt_succ_of_lt ht))
      (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    have hρN := hρ N (Nat.lt_succ_self N)
    have hstepN := hstep N (Nat.lt_succ_self N)
    refine ⟨(relLowerBound_implies_det_and_schur hprev.1 hρN hstepN).1, ?_⟩
    rw [Finset.prod_range_succ]
    exact relLowerBound_trans hprev.2 hstepN (le_of_lt hρN)

/-- **Finite-Horizon Multiplicative Ratchet Induction**:
From `(G 0).IsPD` and `RelLowerBound (G t) (G (t+1)) (ρ t)` (`0 < ρ t`, `t < N`), yields
`(G N).IsPD` and multiplicative lower bounds on `gCC`, `schurFine`, and `det`. -/
theorem ratchet_metric_induction (G : ℕ → Sym2Metric) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hρ : ∀ t < N, 0 < ρ t)
    (hstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (ρ t)) :
    (G N).IsPD ∧
    (∏ t ∈ Finset.range N, ρ t) * (G 0).gCC ≤ (G N).gCC ∧
    (∏ t ∈ Finset.range N, ρ t) * (G 0).schurFine ≤ (G N).schurFine ∧
    (∏ t ∈ Finset.range N, ρ t) ^ 2 * (G 0).det ≤ (G N).det := by
  have hbridge := ratchet_relLowerBound G ρ N hG0 hρ hstep
  have hprod_pos : 0 < ∏ t ∈ Finset.range N, ρ t :=
    Finset.prod_pos fun t ht => hρ t (Finset.mem_range.mp ht)
  exact relLowerBound_implies_det_and_schur hG0 hprod_pos hbridge.2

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

/-! ## Section 4 — Relative Private-to-Clean Ratchet Contraction Law -/

private lemma step_ratio_le_sub_div {a b δ : ℝ} (ha : 0 < 1 + a) (hgap : b ≤ a - δ) :
    (1 + b) / (1 + a) ≤ 1 - δ / (1 + a) := by
  have hnum : 1 + b ≤ (1 + a) - δ := by linarith
  calc (1 + b) / (1 + a) ≤ ((1 + a) - δ) / (1 + a) :=
        div_le_div_of_nonneg_right hnum (le_of_lt ha)
    _ = 1 - δ / (1 + a) := by rw [sub_div, div_self (ne_of_gt ha)]

/-- **Relative Private-to-Clean Contraction**:
`P N / C N ≤ (∏_{t < N} (1 + β t) / (1 + α t)) * (P 0 / C 0)`. -/
theorem relative_private_clean_contraction (C P α β : ℕ → ℝ) (N : ℕ)
    (hC0 : 0 < C 0) (hP0 : 0 ≤ P 0)
    (hα : ∀ t < N, 0 < 1 + α t) (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hCstep : ∀ t < N, (1 + α t) * C t ≤ C (t + 1))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t) :
    P N / C N ≤ (∏ t ∈ Finset.range N, (1 + β t) / (1 + α t)) * (P 0 / C 0) := by
  have hCbound : ∀ k ≤ N, 0 < C k ∧ (∏ t ∈ Finset.range k, (1 + α t)) * C 0 ≤ C k := by
    intro k hk
    induction k with
    | zero => simpa using hC0
    | succ k ih =>
      have hprev := ih (Nat.le_of_lt hk)
      refine ⟨lt_of_lt_of_le (mul_pos (hα k hk) hprev.1) (hCstep k hk), ?_⟩
      rw [Finset.prod_range_succ,
        show ((∏ t ∈ Finset.range k, (1 + α t)) * (1 + α k)) * C 0 =
          (1 + α k) * ((∏ t ∈ Finset.range k, (1 + α t)) * C 0) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left hprev.2 (le_of_lt (hα k hk))) (hCstep k hk)
  have hPbound : ∀ k ≤ N, P k ≤ (∏ t ∈ Finset.range k, (1 + β t)) * P 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ,
        show ((∏ t ∈ Finset.range k, (1 + β t)) * (1 + β k)) * P 0 =
          (1 + β k) * ((∏ t ∈ Finset.range k, (1 + β t)) * P 0) by ring]
      exact le_trans (hPstep k hk)
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) (hβ k hk))
  obtain ⟨hCN_pos, hCN_low⟩ := hCbound N le_rfl
  have hprod_α : 0 < ∏ t ∈ Finset.range N, (1 + α t) :=
    Finset.prod_pos fun t ht => hα t (Finset.mem_range.mp ht)
  have hprod_β : 0 ≤ ∏ t ∈ Finset.range N, (1 + β t) :=
    Finset.prod_nonneg fun t ht => hβ t (Finset.mem_range.mp ht)
  have hdiv1 := div_le_div_of_nonneg_right (hPbound N le_rfl) (le_of_lt hCN_pos)
  have hdiv2 := div_le_div_of_nonneg_left (mul_nonneg hprod_β hP0) (mul_pos hprod_α hC0) hCN_low
  rw [Finset.prod_div_distrib]
  linarith [show ((∏ t ∈ Finset.range N, (1 + β t)) * P 0) /
      ((∏ t ∈ Finset.range N, (1 + α t)) * C 0) =
      ((∏ t ∈ Finset.range N, (1 + β t)) / (∏ t ∈ Finset.range N, (1 + α t))) * (P 0 / C 0)
    by ring]

/-- **Exponential Ratchet Gap Contraction**: if `β t ≤ α t - δ` for all `t < N`, then
`P N / C N ≤ exp(-δ * ∑_{t < N} 1 / (1 + α t)) * (P 0 / C 0)`. -/
theorem relative_private_clean_contraction_exp (C P α β : ℕ → ℝ) (δ : ℝ) (N : ℕ)
    (hC0 : 0 < C 0) (hP0 : 0 ≤ P 0)
    (hα : ∀ t < N, 0 < 1 + α t) (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hCstep : ∀ t < N, (1 + α t) * C t ≤ C (t + 1))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t)
    (hgap : ∀ t < N, β t ≤ α t - δ) :
    P N / C N ≤ Real.exp (-δ * ∑ t ∈ Finset.range N, 1 / (1 + α t)) * (P 0 / C 0) := by
  have hrat := relative_private_clean_contraction C P α β N hC0 hP0 hα hβ hCstep hPstep
  have hprod_le : ∏ t ∈ Finset.range N, (1 + β t) / (1 + α t) ≤
      ∏ t ∈ Finset.range N, Real.exp (-δ / (1 + α t)) := by
    refine Finset.prod_le_prod₀
      (fun t ht => div_nonneg (hβ t (Finset.mem_range.mp ht))
        (le_of_lt (hα t (Finset.mem_range.mp ht)))) fun t ht => ?_
    have htN := Finset.mem_range.mp ht
    exact le_trans (step_ratio_le_sub_div (hα t htN) (hgap t htN))
      (by linarith [Real.add_one_le_exp (-δ / (1 + α t)),
        show -δ / (1 + α t) = -(δ / (1 + α t)) by ring])
  have hexp_eq : ∏ t ∈ Finset.range N, Real.exp (-δ / (1 + α t)) =
      Real.exp (-δ * ∑ t ∈ Finset.range N, 1 / (1 + α t)) := by
    rw [← Real.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun t _ => by ring
  rw [hexp_eq] at hprod_le
  exact le_trans hrat (mul_le_mul_of_nonneg_right hprod_le (div_nonneg hP0 (le_of_lt hC0)))

/-- **Uniform Exponential & Geometric Contraction** under capped growth `α t ≤ αMax` (`δ ≥ 0`). -/
theorem relative_private_clean_contraction_uniform
    (C P α β : ℕ → ℝ) (δ αMax : ℝ) (N : ℕ)
    (hC0 : 0 < C 0) (hP0 : 0 ≤ P 0) (hδ : 0 ≤ δ)
    (hα : ∀ t < N, 0 < 1 + α t) (hαMax : ∀ t < N, α t ≤ αMax)
    (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hCstep : ∀ t < N, (1 + α t) * C t ≤ C (t + 1))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t)
    (hgap : ∀ t < N, β t ≤ α t - δ) :
    P N / C N ≤ (1 - δ / (1 + αMax)) ^ N * (P 0 / C 0) ∧
    P N / C N ≤ Real.exp (-(N : ℝ) * δ / (1 + αMax)) * (P 0 / C 0) := by
  have hrat := relative_private_clean_contraction C P α β N hC0 hP0 hα hβ hCstep hPstep
  have hP0C0 : 0 ≤ P 0 / C 0 := div_nonneg hP0 (le_of_lt hC0)
  have hgeom_prod : ∏ t ∈ Finset.range N, (1 + β t) / (1 + α t) ≤ (1 - δ / (1 + αMax)) ^ N := by
    calc ∏ t ∈ Finset.range N, (1 + β t) / (1 + α t)
        ≤ ∏ _t ∈ Finset.range N, (1 - δ / (1 + αMax)) :=
          Finset.prod_le_prod₀
            (fun t ht => div_nonneg (hβ t (Finset.mem_range.mp ht))
              (le_of_lt (hα t (Finset.mem_range.mp ht))))
            fun t ht => by
              have htN := Finset.mem_range.mp ht
              have h1 := step_ratio_le_sub_div (hα t htN) (hgap t htN)
              have h2 : δ / (1 + αMax) ≤ δ / (1 + α t) :=
                div_le_div_of_nonneg_left hδ (hα t htN) (by linarith [hαMax t htN])
              linarith
      _ = (1 - δ / (1 + αMax)) ^ N := by simp
  have hexp_raw := relative_private_clean_contraction_exp C P α β δ N hC0 hP0 hα hβ hCstep hPstep hgap
  have hsum_ge : (N : ℝ) / (1 + αMax) ≤ ∑ t ∈ Finset.range N, 1 / (1 + α t) := by
    calc (N : ℝ) / (1 + αMax) = ∑ _t ∈ Finset.range N, 1 / (1 + αMax) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ t ∈ Finset.range N, 1 / (1 + α t) :=
          Finset.sum_le_sum fun t ht => one_div_le_one_div_of_le (hα t (Finset.mem_range.mp ht))
            (by linarith [hαMax t (Finset.mem_range.mp ht)])
  have hexp_arg : -δ * ∑ t ∈ Finset.range N, 1 / (1 + α t) ≤ -(N : ℝ) * δ / (1 + αMax) := by
    nlinarith [show -δ * ((N : ℝ) / (1 + αMax)) = -(N : ℝ) * δ / (1 + αMax) by ring]
  exact ⟨le_trans hrat (mul_le_mul_of_nonneg_right hgeom_prod hP0C0),
    le_trans hexp_raw (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg) hP0C0)⟩

/-- Metric-Ratchet specialization for `schurFine` along a `Sym2Metric` Ratchet trajectory. -/
theorem ratchet_schurFine_private_contraction (G : ℕ → Sym2Metric) (P α β : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hP0 : 0 ≤ P 0)
    (hα : ∀ t < N, 0 < 1 + α t) (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hGstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (1 + α t))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t) :
    P N / (G N).schurFine ≤
      (∏ t ∈ Finset.range N, (1 + β t) / (1 + α t)) * (P 0 / (G 0).schurFine) := by
  have hPD : ∀ t ≤ N, (G t).IsPD := fun t ht =>
    (ratchet_relLowerBound G (fun k => 1 + α k) t hG0
      (fun k hk => hα k (lt_of_lt_of_le hk ht))
      (fun k hk => hGstep k (lt_of_lt_of_le hk ht))).1
  refine relative_private_clean_contraction (fun t => (G t).schurFine) P α β N
    hG0.schurFine_pos hP0 hα hβ ?_ hPstep
  intro t ht
  exact (relLowerBound_implies_det_and_schur (hPD t (Nat.le_of_lt ht))
    (hα t ht) (hGstep t ht)).2.2.1

end
end
end Paper.AntiLazy.RatchetMetric
