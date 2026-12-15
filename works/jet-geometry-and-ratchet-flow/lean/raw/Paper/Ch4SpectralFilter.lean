module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch4SpectralFilter — Pillar 4: Dual-Frequency `(s, r)` Dynamic Filter Law & 2D Spectrogram Dichotomy

Formal verification of Section 4.4 (Pillar 4) of *Nonlinear Harmonic Analysis of Feature Learning*:
1. **CE Residual & Fisher Margin Attenuation + Orthogonal Band-Filter Primitives** (`norm_bandProj_le`,
   idempotent passband preservation, coarse-subspace high-band annihilation, and first-principles
   uniform finite-pool mini-batch pairwise expectation orthogonality on `Ω = Fin m_r → Fin n_pool`).
2. **`theorem_4_1_four_quadrant_dual_frequency_filter`**: Simultaneous four-quadrant dynamic filter
   equations on the 2D parameter-stage `×` data-Kronecker-frequency grid `(s, r) ∈ Fin (K + 1) × Fin (K + 1)`
   at active stage `s₀ : Fin K` inside the local `U s₀.castSucc` tube of radius `δ_tube`.
3. **`theorem_4_2_spectrogram_staircase_vs_corner_dichotomy`**: Exact discrete-time 2D `(s, r)`
   spectrogram dichotomy between the diagonal staircase wave `(0, 0) → (1, 1) → ⋯ → (K - 1, K - 1)`
   prior to memorization on structured hierarchical tasks (`0 < β_s s`) and direct `(K, K)` corner
   excitation with `0` completed coarse stages under 100% randomized labels (`β_s s = 0`).
-/

namespace Paper.Ch4SpectralFilter

open Paper.Shared
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. CE Margin Attenuation & Orthogonal Band-Filter Primitives -/

/-- Logistic cross-entropy prediction probability lies strictly in `(0, 1)`. -/
lemma ceProb_pos_and_lt_one (γ : ℝ) : 0 < ceProb γ ∧ ceProb γ < 1 := by
  unfold ceProb
  have hexp : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  have hden : 0 < 1 + Real.exp (-γ) := by linarith
  refine ⟨div_pos one_pos hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Nonnegativity of the cross-entropy residual `1 - ceProb γ`. -/
lemma ceResidual_nonneg (γ : ℝ) : 0 ≤ 1 - ceProb γ := by
  have h := (ceProb_pos_and_lt_one γ).2
  linarith

/-- Exponential margin damping of the cross-entropy residual: `1 - ceProb γ ≤ exp(-γ)`. -/
lemma ceResidual_le_exp_neg (γ : ℝ) : 1 - ceProb γ ≤ Real.exp (-γ) := by
  unfold ceProb
  have hexp : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  have hden : 0 < 1 + Real.exp (-γ) := by linarith
  have h1 : 1 - 1 / (1 + Real.exp (-γ)) = Real.exp (-γ) / (1 + Real.exp (-γ)) := by
    field_simp
    ring
  rw [h1, div_le_iff₀ hden]
  nlinarith

/-- Saturated-margin CE residual damping: if `γ₀ ≤ γ`, then `1 - ceProb γ ≤ exp(-γ₀)` and
`(1 - ceProb γ)² ≤ exp(-2 γ₀)`. -/
lemma ceResidual_damping_of_ge {γ γ₀ : ℝ} (hγ : γ₀ ≤ γ) :
    1 - ceProb γ ≤ Real.exp (-γ₀) ∧ (1 - ceProb γ) ^ 2 ≤ Real.exp (-2 * γ₀) := by
  have hmono_exp : Real.exp (-γ) ≤ Real.exp (-γ₀) :=
    Real.exp_le_exp.mpr (by linarith)
  have hres : 1 - ceProb γ ≤ Real.exp (-γ₀) :=
    le_trans (ceResidual_le_exp_neg γ) hmono_exp
  have hnn : 0 ≤ 1 - ceProb γ := ceResidual_nonneg γ
  have hsq : (1 - ceProb γ) ^ 2 ≤ (Real.exp (-γ₀)) ^ 2 := by
    nlinarith [Real.exp_pos (-γ₀)]
  have hexp2 : (Real.exp (-γ₀)) ^ 2 = Real.exp (-2 * γ₀) := by
    rw [show -2 * γ₀ = -γ₀ + -γ₀ by ring, Real.exp_add]
    ring
  exact ⟨hres, hexp2 ▸ hsq⟩

/-- Saturated-margin CE Fisher weight damping: if `γ₀ ≤ γ`, then `ceFisherWeight γ ≤ exp(-γ₀)`. -/
lemma ceFisherWeight_le_exp_neg_of_ge {γ γ₀ : ℝ} (hγ : γ₀ ≤ γ) :
    ceFisherWeight γ ≤ Real.exp (-γ₀) :=
  le_trans (ceFisherWeight_le_exp_neg γ) (Real.exp_le_exp.mpr (by linarith))

/-- Orthogonal projection acts as the identity on members of the target subspace `M`. -/
lemma starProjection_eq_self_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℝ E) [M.HasOrthogonalProjection] {v : E} (hv : v ∈ M) :
    (M.starProjection v : E) = v := by
  set d : E := v - (M.starProjection v : E)
  have hd_mem : d ∈ M := M.sub_mem hv (M.starProjection_apply_mem v)
  have horth : inner ℝ d d = 0 := M.starProjection_inner_eq_zero v d hd_mem
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp horth)).symm

/-- Orthogonal projection vanishes on vectors orthogonal to `M`. -/
lemma starProjection_eq_zero_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℝ E) [M.HasOrthogonalProjection] {v : E}
    (horth : ∀ u ∈ M, inner ℝ u v = 0) :
    (M.starProjection v : E) = 0 := by
  set p : E := (M.starProjection v : E)
  have hp_mem : p ∈ M := M.starProjection_apply_mem v
  have h1 : inner ℝ (v - p) p = 0 := M.starProjection_inner_eq_zero v p hp_mem
  have h2 : inner ℝ v p = 0 := by
    rw [real_inner_comm]
    exact horth p hp_mem
  rw [inner_sub_left, h2, zero_sub, neg_eq_zero] at h1
  exact inner_self_eq_zero.mp h1

/-- Orthogonal projection squared-norm contraction via Pythagoras:
`‖M.starProjection v‖² ≤ ‖v‖²`. -/
lemma norm_starProjection_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℝ E) [M.HasOrthogonalProjection] (v : E) :
    ‖(M.starProjection v : E)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set p : E := (M.starProjection v : E)
  set r : E := v - p
  have horth : inner ℝ r p = 0 :=
    M.starProjection_inner_eq_zero v p (M.starProjection_apply_mem v)
  have horth' : inner ℝ p r = 0 := by rw [real_inner_comm]; exact horth
  have hv_eq : v = p + r := by dsimp [p, r]; abel
  have hpyth : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
    rw [hv_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  nlinarith [sq_nonneg ‖r‖]

/-- Additivity of `bandProj U s`. -/
lemma bandProj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (u w : E) :
    bandProj U s (u + w) = bandProj U s u + bandProj U s w := by
  cases s using Fin.cases with
  | zero =>
    exact map_add (U 0).starProjection u w
  | succ j =>
    change (U j.succ).starProjection (u + w) - (U j.castSucc).starProjection (u + w) =
      ((U j.succ).starProjection u - (U j.castSucc).starProjection u) +
        ((U j.succ).starProjection w - (U j.castSucc).starProjection w)
    rw [map_add (U j.succ).starProjection u w, map_add (U j.castSucc).starProjection u w]
    abel

/-- Subtraction linearity of `bandProj U s`. -/
lemma bandProj_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (u w : E) :
    bandProj U s (u - w) = bandProj U s u - bandProj U s w := by
  cases s using Fin.cases with
  | zero =>
    exact map_sub (U 0).starProjection u w
  | succ j =>
    change (U j.succ).starProjection (u - w) - (U j.castSucc).starProjection (u - w) =
      ((U j.succ).starProjection u - (U j.castSucc).starProjection u) -
        ((U j.succ).starProjection w - (U j.castSucc).starProjection w)
    rw [map_sub (U j.succ).starProjection u w, map_sub (U j.castSucc).starProjection u w]
    abel

/-- Scalar-multiplication linearity of `bandProj U s`. -/
lemma bandProj_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (c : ℝ) (v : E) :
    bandProj U s (c • v) = c • bandProj U s v := by
  cases s using Fin.cases with
  | zero =>
    exact map_smul (U 0).starProjection c v
  | succ j =>
    change (U j.succ).starProjection (c • v) - (U j.castSucc).starProjection (c • v) =
      c • ((U j.succ).starProjection v - (U j.castSucc).starProjection v)
    rw [map_smul (U j.succ).starProjection c v, map_smul (U j.castSucc).starProjection c v,
      smul_sub]

/-- **Band Projection Norm Contraction** (`‖bandProj U s v‖ ≤ ‖v‖`), proved via
`Paper.Shared.bandProj_parseval` and orthogonal projection Pythagoras. -/
lemma norm_bandProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin (K + 1)) (v : E) :
    ‖bandProj U s v‖ ≤ ‖v‖ := by
  have hsingle : ‖bandProj U s v‖ ^ 2 ≤ ∑ k : Fin (K + 1), ‖bandProj U k v‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖bandProj U k v‖) (Finset.mem_univ s)
  rw [← bandProj_parseval U hmono v] at hsingle
  have hsq : ‖bandProj U s v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    le_trans hsingle (norm_starProjection_sq_le (U (Fin.last K)) v)
  nlinarith [norm_nonneg (bandProj U s v), norm_nonneg v]

/-- Idempotence of each orthogonal Kronecker band projector `bandProj U s`. -/
lemma bandProj_idem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin (K + 1)) (v : E) :
    bandProj U s (bandProj U s v) = bandProj U s v := by
  cases s using Fin.cases with
  | zero =>
    exact starProjection_eq_self_of_mem (U 0) ((U 0).starProjection_apply_mem v)
  | succ j =>
    set z : E := bandProj U j.succ v
    have hz_mem : z ∈ U j.succ := bandProj_mem U hmono j.succ v
    have hsucc : ((U j.succ).starProjection z : E) = z :=
      starProjection_eq_self_of_mem (U j.succ) hz_mem
    have hcast : ((U j.castSucc).starProjection z : E) = 0 :=
      starProjection_eq_zero_of_orth (U j.castSucc) (fun u hu =>
        bandProj_succ_orth_of_mem U hmono j u v hu)
    change ((U j.succ).starProjection z : E) - ((U j.castSucc).starProjection z : E) = z
    rw [hsucc, hcast, sub_zero]

/-- Any vector `B_diag ∈ Set.range (bandProj U s)` passes through `bandProj U s` unattenuated. -/
lemma bandProj_eq_self_of_mem_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin (K + 1)) {B_diag : E}
    (hB : B_diag ∈ Set.range (bandProj U s)) :
    bandProj U s B_diag = B_diag := by
  rcases hB with ⟨w, rfl⟩
  exact bandProj_idem U hmono s w

/-- Exact symmetry vanishing of high parameter-frequency bands (`s₀ < s`) on `U s₀`. -/
lemma bandProj_eq_zero_of_mem_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) {s₀ s : Fin (K + 1)} (hlt : s₀.val < s.val)
    {g_sym : E} (hmem : g_sym ∈ U s₀) :
    bandProj U s g_sym = 0 := by
  cases s using Fin.cases with
  | zero =>
    exact absurd hlt (Nat.not_lt_zero _)
  | succ j =>
    have hle_cast : s₀ ≤ j.castSucc := by
      change s₀.val ≤ j.val
      have hsucc_val : (j.succ).val = j.val + 1 := rfl
      omega
    have hle_succ : j.castSucc ≤ j.succ := by
      change j.val ≤ j.val + 1
      omega
    have hmem_cast : g_sym ∈ U j.castSucc := hmono hle_cast hmem
    have hmem_succ : g_sym ∈ U j.succ := hmono hle_succ hmem_cast
    change ((U j.succ).starProjection g_sym : E) - ((U j.castSucc).starProjection g_sym : E) = 0
    rw [starProjection_eq_self_of_mem (U j.succ) hmem_succ,
      starProjection_eq_self_of_mem (U j.castSucc) hmem_cast, sub_self]

/-- Parseval high-frequency tail leakage bound outside `U s₀.castSucc`: if `g_sym ∈ U s₀.castSucc`
and `‖v - g_sym‖ ≤ L_g * ‖θ - (U s₀.castSucc).starProjection θ‖` inside tube radius `δ_tube`,
then both every single band `s > s₀` and the entire tail sum `∑_{s > s₀} ‖bandProj U s v‖²`
are bounded by `L_g² δ_tube²`. -/
lemma bandProj_tail_leakage_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s₀ : Fin K) {θ v g_sym : E} {L_g δ_tube : ℝ}
    (hL_nn : 0 ≤ L_g)
    (htube : ‖θ - ((U s₀.castSucc).starProjection θ : E)‖ ≤ δ_tube)
    (hsym : g_sym ∈ U s₀.castSucc)
    (hlip : ‖v - g_sym‖ ≤ L_g * ‖θ - ((U s₀.castSucc).starProjection θ : E)‖) :
    (∀ s : Fin (K + 1), s₀.val < s.val → ‖bandProj U s v‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2) ∧
      (∑ s : Fin (K + 1), (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0)) ≤
        L_g ^ 2 * δ_tube ^ 2 := by
  have hδ_nn : 0 ≤ δ_tube := le_trans (norm_nonneg _) htube
  have hdiff_le : ‖v - g_sym‖ ≤ L_g * δ_tube :=
    le_trans hlip (mul_le_mul_of_nonneg_left htube hL_nn)
  have hdiff_sq : ‖v - g_sym‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2 := by
    have hmul_nn : 0 ≤ L_g * δ_tube := mul_nonneg hL_nn hδ_nn
    nlinarith [norm_nonneg (v - g_sym)]
  have hband_eq : ∀ s : Fin (K + 1), s₀.val < s.val →
      bandProj U s v = bandProj U s (v - g_sym) := by
    intro s hs
    have hzero : bandProj U s g_sym = 0 :=
      bandProj_eq_zero_of_mem_lt U hmono hs hsym
    have hsub := bandProj_sub U s v g_sym
    rw [hzero, sub_zero] at hsub
    exact hsub.symm
  have htail :
      (∑ s : Fin (K + 1), (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0)) ≤
        L_g ^ 2 * δ_tube ^ 2 := by
    have hpt : ∀ s : Fin (K + 1),
        (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0) ≤
          ‖bandProj U s (v - g_sym)‖ ^ 2 := by
      intro s
      by_cases hs : s₀.val < s.val
      · simp [hs, hband_eq s hs]
      · simp only [hs, ↓reduceIte]
        exact sq_nonneg _
    calc (∑ s : Fin (K + 1), (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0))
        ≤ ∑ s : Fin (K + 1), ‖bandProj U s (v - g_sym)‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = ‖((U (Fin.last K)).starProjection (v - g_sym) : E)‖ ^ 2 :=
          (bandProj_parseval U hmono (v - g_sym)).symm
      _ ≤ ‖v - g_sym‖ ^ 2 := norm_starProjection_sq_le (U (Fin.last K)) (v - g_sym)
      _ ≤ L_g ^ 2 * δ_tube ^ 2 := hdiff_sq
  refine ⟨fun s hs => ?_, htail⟩
  have hsingle :
      ‖bandProj U s v‖ ^ 2 ≤
        ∑ s' : Fin (K + 1), (if s₀.val < s'.val then ‖bandProj U s' v‖ ^ 2 else 0) := by
    have hterm : ‖bandProj U s v‖ ^ 2 =
        (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0) := by simp [hs]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun s' : Fin (K + 1) => if s₀.val < s'.val then ‖bandProj U s' v‖ ^ 2 else 0)
      (fun s' _ => by
        by_cases h : s₀.val < s'.val
        · simp only [h, ↓reduceIte]; exact sq_nonneg _
        · simp only [h, ↓reduceIte]; exact le_rfl)
      (Finset.mem_univ s)
  exact le_trans hsingle htail

/-! ## 2. First-Principles Uniform Finite-Pool Mini-Batch Stopband & Holonomy Curl Gate -/

/-- **First-Principles Uniform Finite-Pool Mini-Batch Variance & Band-Stopband Bound**:
On `Ω = Fin m_r → Fin n_pool` (`0 < n_pool`, `0 < m_r`) with uniform draw measure
`finitePoolProb n_pool m_r` and zero-sum pool `∑ u, a_pool u = 0`:
1. `finitePoolProb n_pool m_r` is a strictly positive probability distribution summing to `1`;
2. Distinct draw slots `q₁ ≠ q₂` have exact pairwise expectation orthogonality (proved from first
   principles via coordinate-shift bijections on `Fin m_r → Fin n_pool`, with zero auxiliary
   orthogonality assumptions);
3. Expected squared mini-batch norm equals `((∑ u, ‖a_pool u‖²) / n_pool) / m_r`;
4. Under the shell Poincaré–Cross-Hessian bound `(∑ u, ‖a_pool u‖²) / n_pool ≤ D_cross / lam_r`,
   every band-projected mini-batch fluctuation satisfies
   `𝔼_ω[‖bandProj U s ((1 / m_r) • ∑ q, a_pool (ω q))‖²] ≤ D_cross / (lam_r * m_r)`. -/
lemma finitePool_minibatch_band_stopband {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K n_pool m_r : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (hn : 0 < n_pool) (hm : 0 < m_r)
    (a_pool : Fin n_pool → E) (ha_zero : ∑ u : Fin n_pool, a_pool u = 0)
    {D_cross lam_r : ℝ} (hlam : 0 < lam_r)
    (hpoinc : (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) ≤ D_cross / lam_r)
    (s : Fin (K + 1)) :
    ((∀ ω : Fin m_r → Fin n_pool, 0 < finitePoolProb n_pool m_r ω) ∧
      (∑ ω : Fin m_r → Fin n_pool, finitePoolProb n_pool m_r ω = 1)) ∧
    (∀ q₁ q₂ : Fin m_r, q₁ ≠ q₂ →
      ∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) = 0) ∧
    (∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω *
          ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
      ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) / (m_r : ℝ)) ∧
    (∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω *
          ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
      D_cross / (lam_r * (m_r : ℝ))) := by
  have : NeZero n_pool := ⟨hn.ne'⟩
  have hn_pos : (0 : ℝ) < (n_pool : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m_r : ℝ) := Nat.cast_pos.mpr hm
  have hnm_pos : (0 : ℝ) < (n_pool : ℝ) ^ m_r := pow_pos hn_pos m_r
  have hprob_pos : ∀ ω : Fin m_r → Fin n_pool, 0 < finitePoolProb n_pool m_r ω := fun _ => by
    unfold finitePoolProb
    exact div_pos one_pos hnm_pos
  have hprob_sum : ∑ ω : Fin m_r → Fin n_pool, finitePoolProb n_pool m_r ω = 1 := by
    unfold finitePoolProb
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_one_div_cancel hnm_pos.ne'
  let shiftCoord (q : Fin m_r) (u : Fin n_pool) : Equiv.Perm (Fin m_r → Fin n_pool) :=
    { toFun := fun ω k => if k = q then ω k + u else ω k
      invFun := fun ω k => if k = q then ω k - u else ω k
      left_inv := fun ω => by funext k; by_cases hk : k = q <;> simp [hk]
      right_inv := fun ω => by funext k; by_cases hk : k = q <;> simp [hk] }
  have huncorr : ∀ q₁ q₂ : Fin m_r, q₁ ≠ q₂ →
      ∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) = 0 := by
    intro q₁ q₂ hne
    have hne' : q₂ ≠ q₁ := hne.symm
    set S : ℝ := ∑ ω : Fin m_r → Fin n_pool, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))
    have hshift : ∀ u : Fin n_pool,
        S = ∑ ω : Fin m_r → Fin n_pool, inner ℝ (a_pool (ω q₁ + u)) (a_pool (ω q₂)) := by
      intro u
      dsimp [S]
      rw [← Equiv.sum_comp (shiftCoord q₁ u)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [shiftCoord, hne']
    have hnS : (n_pool : ℝ) * S = 0 := by
      calc (n_pool : ℝ) * S
          = ∑ _u : Fin n_pool, S := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ u : Fin n_pool, ∑ ω : Fin m_r → Fin n_pool,
              inner ℝ (a_pool (ω q₁ + u)) (a_pool (ω q₂)) :=
              Finset.sum_congr rfl fun u _ => hshift u
        _ = ∑ ω : Fin m_r → Fin n_pool, ∑ u : Fin n_pool,
              inner ℝ (a_pool (ω q₁ + u)) (a_pool (ω q₂)) := Finset.sum_comm
        _ = ∑ ω : Fin m_r → Fin n_pool,
              inner ℝ (∑ u : Fin n_pool, a_pool (ω q₁ + u)) (a_pool (ω q₂)) :=
              Finset.sum_congr rfl fun ω _ => (sum_inner _ _ _).symm
        _ = 0 := by
              refine Finset.sum_eq_zero fun ω _ => ?_
              have htr : ∑ u : Fin n_pool, a_pool (ω q₁ + u) = ∑ u : Fin n_pool, a_pool u :=
                Equiv.sum_comp (Equiv.addLeft (ω q₁)) a_pool
              rw [htr, ha_zero, inner_zero_left]
    have hS0 : S = 0 := (mul_eq_zero.mp hnS).resolve_left hn_pos.ne'
    unfold finitePoolProb
    rw [← Finset.mul_sum]
    change (1 / ((n_pool : ℝ) ^ m_r)) * S = 0
    rw [hS0, mul_zero]
  have hmarg : ∀ q : Fin m_r,
      ∑ ω : Fin m_r → Fin n_pool, finitePoolProb n_pool m_r ω * ‖a_pool (ω q)‖ ^ 2 =
        (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) := by
    intro q
    set Tq : ℝ := ∑ ω : Fin m_r → Fin n_pool, ‖a_pool (ω q)‖ ^ 2
    have hshift : ∀ u : Fin n_pool,
        Tq = ∑ ω : Fin m_r → Fin n_pool, ‖a_pool (ω q + u)‖ ^ 2 := by
      intro u
      dsimp [Tq]
      rw [← Equiv.sum_comp (shiftCoord q u)]
      refine Finset.sum_congr rfl fun ω _ => by simp [shiftCoord]
    have hnT : (n_pool : ℝ) * Tq =
        ((n_pool : ℝ) ^ m_r) * ∑ u : Fin n_pool, ‖a_pool u‖ ^ 2 := by
      calc (n_pool : ℝ) * Tq
          = ∑ _u : Fin n_pool, Tq := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ u : Fin n_pool, ∑ ω : Fin m_r → Fin n_pool, ‖a_pool (ω q + u)‖ ^ 2 :=
              Finset.sum_congr rfl fun u _ => hshift u
        _ = ∑ ω : Fin m_r → Fin n_pool, ∑ u : Fin n_pool, ‖a_pool (ω q + u)‖ ^ 2 :=
              Finset.sum_comm
        _ = ∑ _ω : Fin m_r → Fin n_pool, ∑ u : Fin n_pool, ‖a_pool u‖ ^ 2 :=
              Finset.sum_congr rfl fun ω _ =>
                Equiv.sum_comp (Equiv.addLeft (ω q)) (fun v => ‖a_pool v‖ ^ 2)
        _ = ((n_pool : ℝ) ^ m_r) * ∑ u : Fin n_pool, ‖a_pool u‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    unfold finitePoolProb
    rw [← Finset.mul_sum]
    change (1 / ((n_pool : ℝ) ^ m_r)) * Tq = _
    apply mul_left_cancel₀ hn_pos.ne'
    have hlhs :
        (n_pool : ℝ) * ((1 / ((n_pool : ℝ) ^ m_r)) * Tq) =
          (1 / ((n_pool : ℝ) ^ m_r)) * ((n_pool : ℝ) * Tq) := by ring
    rw [hlhs, hnT]
    field_simp [hn_pos.ne', hnm_pos.ne']
  have hvar :
      ∑ ω : Fin m_r → Fin n_pool,
          finitePoolProb n_pool m_r ω *
            ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
        ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) / (m_r : ℝ) := by
    have hpt : ∀ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω *
            ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
          (1 / (m_r : ℝ)) ^ 2 *
            ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r,
              finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) := by
      intro ω
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hm_pos), mul_pow]
      have hinner : ‖∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
          ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun q₁ _ => inner_sum _ _ _
      rw [hinner]
      calc finitePoolProb n_pool m_r ω *
              ((1 / (m_r : ℝ)) ^ 2 *
                ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)))
          = (1 / (m_r : ℝ)) ^ 2 *
              (finitePoolProb n_pool m_r ω *
                ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))) := by
              ring
        _ = (1 / (m_r : ℝ)) ^ 2 *
              ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r,
                finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hdiag :
        (∑ q₁ : Fin m_r, ∑ ω : Fin m_r → Fin n_pool, ∑ q₂ : Fin m_r,
            finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))) =
          (m_r : ℝ) * ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) := by
      have hrow : ∀ q₁ : Fin m_r,
          (∑ ω : Fin m_r → Fin n_pool, ∑ q₂ : Fin m_r,
              finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))) =
            (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) := by
        intro q₁
        rw [Finset.sum_comm, Finset.sum_eq_single q₁]
        · simpa [real_inner_self_eq_norm_sq] using hmarg q₁
        · intro q₂ _ hne
          exact huncorr q₁ q₂ hne.symm
        · intro h
          exact absurd (Finset.mem_univ q₁) h
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiag]
    field_simp [hm_pos.ne']
  have hstop :
      ∑ ω : Fin m_r → Fin n_pool,
          finitePoolProb n_pool m_r ω *
            ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
        D_cross / (lam_r * (m_r : ℝ)) := by
    have hband_le :
        ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
          ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 := by
      refine Finset.sum_le_sum fun ω _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hprob_pos ω).le
      have hnb := norm_bandProj_le U hmono s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))
      nlinarith [norm_nonneg (bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)))]
    calc ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2
        ≤ ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) / (m_r : ℝ) :=
          hvar ▸ hband_le
      _ ≤ (D_cross / lam_r) / (m_r : ℝ) :=
          div_le_div_of_nonneg_right hpoinc hm_pos.le
      _ = D_cross / (lam_r * (m_r : ℝ)) := by
          have hlam_ne : lam_r ≠ 0 := hlam.ne'
          rw [div_div]
  exact ⟨⟨hprob_pos, hprob_sum⟩, huncorr, hvar, hstop⟩

/-- **Discrete Holonomy Tube Commutator Bound**:
Two-step mini-batch updates remaining within radius `δ_tube` of a local tube anchor `c`
have squared commutator norm `‖sgdComm g₁ g₂ η θ‖² ≤ 4 δ_tube²`.
(Excess tension shrinkage toward `1 / k` is governed separately by exact redundant-energy
dilution in `Ch3RedundantEnergy.theorem_3_5_redundant_energy_dilution`.) -/
lemma holonomy_curl_tube_gate {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → E) {η δ_tube : ℝ} {θ c : E}
    (hstep₁₂ : ‖sgdStep g₂ η (sgdStep g₁ η θ) - c‖ ≤ δ_tube)
    (hstep₂₁ : ‖sgdStep g₁ η (sgdStep g₂ η θ) - c‖ ≤ δ_tube) :
    ‖sgdComm g₁ g₂ η θ‖ ^ 2 ≤ 4 * δ_tube ^ 2 := by
  have hδ_nn : 0 ≤ δ_tube := le_trans (norm_nonneg _) hstep₁₂
  have hcomm_eq : sgdComm g₁ g₂ η θ =
      (sgdStep g₂ η (sgdStep g₁ η θ) - c) - (sgdStep g₁ η (sgdStep g₂ η θ) - c) := by
    unfold sgdComm
    abel
  have hcomm_norm : ‖sgdComm g₁ g₂ η θ‖ ≤ 2 * δ_tube := by
    rw [hcomm_eq]
    calc ‖(sgdStep g₂ η (sgdStep g₁ η θ) - c) - (sgdStep g₁ η (sgdStep g₂ η θ) - c)‖
        ≤ ‖sgdStep g₂ η (sgdStep g₁ η θ) - c‖ + ‖sgdStep g₁ η (sgdStep g₂ η θ) - c‖ :=
          norm_sub_le _ _
      _ ≤ δ_tube + δ_tube := add_le_add hstep₁₂ hstep₂₁
      _ = 2 * δ_tube := by ring
  nlinarith [norm_nonneg (sgdComm g₁ g₂ η θ)]

/-! ## 3. Theorem 4.1 — Four-Quadrant Dual-Frequency `(s, r)` Dynamic Filter Law -/

/-- **Theorem 4.1 (Four-Quadrant Dual-Frequency `(s, r)` Dynamic Filter Law at Active Stage `s₀`)**:
On the 2D parameter-stage `×` Kronecker-data-frequency grid `(s, r) ∈ Fin (K + 1) × Fin (K + 1)`
at active expansion stage `s₀ : Fin K`, when prior stages `s < s₀` have saturated at margin
`γ s ≥ γ₀ > 0` and iterates reside in the local `U s₀.castSucc` tube
`‖θ - (U s₀.castSucc).starProjection θ‖ ≤ δ_tube`:
1. **Quadrant I (`s.val < s₀.val` — Frozen Saturated Low-Frequency Band)**:
   `1 - ceProb (γ s) ≤ exp(-γ₀)` and `ceFisherWeight (γ s) ≤ exp(-γ₀)`, exponentially damping
   cell gradient energy `E_cell s r ≤ exp(-2 γ₀) * E_ref s r` and Fisher curvature
   `F_cell s r ≤ exp(-γ₀) * Λ_ref s r`.
2. **Quadrant II (`(s₀.castSucc, s₀.castSucc)` — Resonant Diagonal Passband)**:
   Coherent diagonal signal `B_diag ∈ Set.range (bandProj U s₀.castSucc)` with `0 < β_res ≤ ‖B_diag‖`
   passes unattenuated (`bandProj U s₀.castSucc B_diag = B_diag`,
   `‖bandProj U s₀.castSucc B_diag‖² ≥ β_res²`), driving strictly positive 1-step margin gain
   `≥ η * (β_res / 2) > 0` whenever mini-batch fluctuation satisfies `‖A_bar‖ ≤ β_res / 2`.
3. **Quadrant III (`s.val ≤ s₀.val ∧ s₀.val < r.val` — Data High-Frequency Stopband)**:
   Over the uniform finite-pool mini-batch product space `Ω = Fin m_r → Fin n_pool` (`0 < n_pool`,
   `0 < m_r`), any zero-sum shell residual pool `a_pool` (`∑ u, a_pool u = 0`) obeying
   `(∑ u, ‖a_pool u‖²) / n_pool ≤ D_cross / lam_r` (`0 < lam_r`) satisfies exact pairwise
   expectation orthogonality on `Ω` and double suppression
   `𝔼_ω[‖bandProj U s ((1 / m_r) • ∑ q, a_pool (ω q))‖²] ≤ D_cross / (lam_r * m_r)`.
4. **Quadrant IV (`s₀.val < s.val` — Parameter High-Frequency Gated Stopband)**:
   Exact symmetry vanishing `bandProj U s g_sym = 0` on `U s₀.castSucc` + Lipschitz tube leakage
   `‖bandProj U s (g θ)‖² ≤ L_g² δ_tube²` (`= 0` at `δ_tube = 0`), together with the discrete
   holonomy tube commutator bound `‖sgdComm g₁ g₂ η θ‖² ≤ 4 δ_tube²`. -/
theorem theorem_4_1_four_quadrant_dual_frequency_filter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U)
    (s₀ : Fin K)
    {θ c B_diag g_sym : E}
    {γ₀ δ_tube η β_res L_g : ℝ}
    (γ : Fin (K + 1) → ℝ)
    (E_cell E_ref F_cell Λ_ref : Fin (K + 1) → Fin (K + 1) → ℝ)
    (g g₁ g₂ : E → E)
    (hγ₀ : 0 < γ₀)
    (hη : 0 < η)
    (hγ_sat : ∀ s : Fin (K + 1), s.val < s₀.val → γ₀ ≤ γ s)
    (hE_ref_nn : ∀ s r : Fin (K + 1), 0 ≤ E_ref s r)
    (hΛ_ref_nn : ∀ s r : Fin (K + 1), 0 ≤ Λ_ref s r)
    (hE_att : ∀ s r : Fin (K + 1), s.val < s₀.val →
      E_cell s r ≤ (1 - ceProb (γ s)) ^ 2 * E_ref s r)
    (hF_att : ∀ s r : Fin (K + 1), s.val < s₀.val →
      F_cell s r ≤ ceFisherWeight (γ s) * Λ_ref s r)
    (htube : ‖θ - ((U s₀.castSucc).starProjection θ : E)‖ ≤ δ_tube)
    (hB_range : B_diag ∈ Set.range (bandProj U s₀.castSucc))
    (hβ_pos : 0 < β_res)
    (hβ_le : β_res ≤ ‖B_diag‖)
    (hL_nn : 0 ≤ L_g)
    (hsym : g_sym ∈ U s₀.castSucc)
    (hlip : ‖g θ - g_sym‖ ≤ L_g * ‖θ - ((U s₀.castSucc).starProjection θ : E)‖)
    (hstep₁₂ : ‖sgdStep g₂ η (sgdStep g₁ η θ) - c‖ ≤ δ_tube)
    (hstep₂₁ : ‖sgdStep g₁ η (sgdStep g₂ η θ) - c‖ ≤ δ_tube) :
    -- Quadrant I: Frozen Saturated Low-Frequency Band (s.val < s₀.val)
    (Real.exp (-γ₀) < 1 ∧
      ∀ s r : Fin (K + 1), s.val < s₀.val →
        1 - ceProb (γ s) ≤ Real.exp (-γ₀) ∧
        ceFisherWeight (γ s) ≤ Real.exp (-γ₀) ∧
        E_cell s r ≤ Real.exp (-2 * γ₀) * E_ref s r ∧
        F_cell s r ≤ Real.exp (-γ₀) * Λ_ref s r) ∧
    -- Quadrant II: Resonant Diagonal Passband ((s₀.castSucc, s₀.castSucc))
    (bandProj U s₀.castSucc B_diag = B_diag ∧
      β_res ^ 2 ≤ ‖bandProj U s₀.castSucc B_diag‖ ^ 2 ∧
      0 < η * (β_res / 2) ∧
      (∀ A_bar : E, ‖A_bar‖ ≤ β_res / 2 →
        η * (β_res / 2) ≤
          inner ℝ ((‖B_diag‖⁻¹) • B_diag) (bandProj U s₀.castSucc (η • (B_diag + A_bar))) ∧
        η * (β_res / 2) ≤ ‖bandProj U s₀.castSucc (η • (B_diag + A_bar))‖)) ∧
    -- Quadrant III: Data High-Frequency Stopband (s.val ≤ s₀.val ∧ s₀.val < r.val)
    (∀ s r : Fin (K + 1), s.val ≤ s₀.val ∧ s₀.val < r.val →
      ∀ {n_pool m_r : ℕ}, 0 < n_pool → 0 < m_r →
      ∀ (a_pool : Fin n_pool → E) {D_cross lam_r : ℝ},
        (∑ u : Fin n_pool, a_pool u = 0) →
        0 < lam_r →
        (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) ≤ D_cross / lam_r →
        (∀ q₁ q₂ : Fin m_r, q₁ ≠ q₂ →
          ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) = 0) ∧
        (∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
          D_cross / (lam_r * (m_r : ℝ)))) ∧
    -- Quadrant IV: Parameter High-Frequency Gated Stopband (s₀.val < s.val)
    ((∀ s : Fin (K + 1), s₀.val < s.val →
        bandProj U s g_sym = 0 ∧
        ‖bandProj U s (g θ)‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2 ∧
        (δ_tube = 0 → ‖bandProj U s (g θ)‖ ^ 2 = 0)) ∧
      ‖sgdComm g₁ g₂ η θ‖ ^ 2 ≤ 4 * δ_tube ^ 2) := by
  have hγ₀_damping : Real.exp (-γ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hγ₀])
  -- (I) Quadrant I: Frozen Saturated Low-Frequency Band
  have hQI : ∀ s r : Fin (K + 1), s.val < s₀.val →
      1 - ceProb (γ s) ≤ Real.exp (-γ₀) ∧
      ceFisherWeight (γ s) ≤ Real.exp (-γ₀) ∧
      E_cell s r ≤ Real.exp (-2 * γ₀) * E_ref s r ∧
      F_cell s r ≤ Real.exp (-γ₀) * Λ_ref s r := by
    intro s r hs
    have hsat := hγ_sat s hs
    have ⟨hres_le, hres_sq_le⟩ := ceResidual_damping_of_ge hsat
    have hfish_le := ceFisherWeight_le_exp_neg_of_ge hsat
    have hE_le : E_cell s r ≤ Real.exp (-2 * γ₀) * E_ref s r :=
      le_trans (hE_att s r hs) (mul_le_mul_of_nonneg_right hres_sq_le (hE_ref_nn s r))
    have hF_le : F_cell s r ≤ Real.exp (-γ₀) * Λ_ref s r :=
      le_trans (hF_att s r hs) (mul_le_mul_of_nonneg_right hfish_le (hΛ_ref_nn s r))
    exact ⟨hres_le, hfish_le, hE_le, hF_le⟩
  -- (II) Quadrant II: Resonant Diagonal Passband
  have hQII :
      bandProj U s₀.castSucc B_diag = B_diag ∧
      β_res ^ 2 ≤ ‖bandProj U s₀.castSucc B_diag‖ ^ 2 ∧
      0 < η * (β_res / 2) ∧
      (∀ A_bar : E, ‖A_bar‖ ≤ β_res / 2 →
        η * (β_res / 2) ≤
          inner ℝ ((‖B_diag‖⁻¹) • B_diag) (bandProj U s₀.castSucc (η • (B_diag + A_bar))) ∧
        η * (β_res / 2) ≤ ‖bandProj U s₀.castSucc (η • (B_diag + A_bar))‖) := by
    have hB_proj : bandProj U s₀.castSucc B_diag = B_diag :=
      bandProj_eq_self_of_mem_range U hmono s₀.castSucc hB_range
    have hB_sq : β_res ^ 2 ≤ ‖bandProj U s₀.castSucc B_diag‖ ^ 2 := by
      rw [hB_proj]
      nlinarith [norm_nonneg B_diag]
    have hgain_pos : 0 < η * (β_res / 2) := mul_pos hη (half_pos hβ_pos)
    refine ⟨hB_proj, hB_sq, hgain_pos, fun A_bar hA => ?_⟩
    have hB_pos : 0 < ‖B_diag‖ := lt_of_lt_of_le hβ_pos hβ_le
    set u_res : E := (‖B_diag‖⁻¹) • B_diag
    have hu_norm : ‖u_res‖ = 1 := by
      dsimp [u_res]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos),
        inv_mul_cancel₀ hB_pos.ne']
    have hu_B : inner ℝ u_res B_diag = ‖B_diag‖ := by
      dsimp [u_res]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hB_pos.ne']
    have hproj_step :
        bandProj U s₀.castSucc (η • (B_diag + A_bar)) =
          η • (B_diag + bandProj U s₀.castSucc A_bar) := by
      rw [bandProj_smul, bandProj_add, hB_proj]
    have hnoise_abs : -inner ℝ u_res (bandProj U s₀.castSucc A_bar) ≤ β_res / 2 := by
      have hcs : inner ℝ (-u_res) (bandProj U s₀.castSucc A_bar) ≤
          ‖-u_res‖ * ‖bandProj U s₀.castSucc A_bar‖ :=
        real_inner_le_norm (-u_res) (bandProj U s₀.castSucc A_bar)
      rw [inner_neg_left, norm_neg, hu_norm, one_mul] at hcs
      exact le_trans hcs (le_trans (norm_bandProj_le U hmono s₀.castSucc A_bar) hA)
    have hdir :
        η * (β_res / 2) ≤
          inner ℝ u_res (bandProj U s₀.castSucc (η • (B_diag + A_bar))) := by
      rw [hproj_step, inner_smul_right, inner_add_right, hu_B]
      have hdiff : β_res / 2 ≤ ‖B_diag‖ + inner ℝ u_res (bandProj U s₀.castSucc A_bar) := by
        linarith
      exact mul_le_mul_of_nonneg_left hdiff hη.le
    have hnorm_step :
        η * (β_res / 2) ≤ ‖bandProj U s₀.castSucc (η • (B_diag + A_bar))‖ := by
      have hcs := real_inner_le_norm u_res (bandProj U s₀.castSucc (η • (B_diag + A_bar)))
      rw [hu_norm, one_mul] at hcs
      exact le_trans hdir hcs
    exact ⟨hdir, hnorm_step⟩
  -- (III) Quadrant III: Data High-Frequency Stopband
  have hQIII :
      ∀ s r : Fin (K + 1), s.val ≤ s₀.val ∧ s₀.val < r.val →
        ∀ {n_pool m_r : ℕ}, 0 < n_pool → 0 < m_r →
        ∀ (a_pool : Fin n_pool → E) {D_cross lam_r : ℝ},
          (∑ u : Fin n_pool, a_pool u = 0) →
          0 < lam_r →
          (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) ≤ D_cross / lam_r →
          (∀ q₁ q₂ : Fin m_r, q₁ ≠ q₂ →
            ∑ ω : Fin m_r → Fin n_pool,
              finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) = 0) ∧
          (∑ ω : Fin m_r → Fin n_pool,
              finitePoolProb n_pool m_r ω *
                ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
            D_cross / (lam_r * (m_r : ℝ))) := by
    intro s _r _hsr _n_pool _m_r hn hm a_pool _D_cross _lam_r ha_zero hlam hpoinc
    have hres := finitePool_minibatch_band_stopband U hmono hn hm a_pool ha_zero hlam hpoinc s
    exact ⟨hres.2.1, hres.2.2.2⟩
  -- (IV) Quadrant IV: Parameter High-Frequency Gated Stopband
  have hQIV :
      (∀ s : Fin (K + 1), s₀.val < s.val →
        bandProj U s g_sym = 0 ∧
        ‖bandProj U s (g θ)‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2 ∧
        (δ_tube = 0 → ‖bandProj U s (g θ)‖ ^ 2 = 0)) ∧
      ‖sgdComm g₁ g₂ η θ‖ ^ 2 ≤ 4 * δ_tube ^ 2 := by
    have hleak := (bandProj_tail_leakage_le U hmono s₀ hL_nn htube hsym hlip).1
    have hgate := holonomy_curl_tube_gate g₁ g₂ hstep₁₂ hstep₂₁
    refine ⟨fun s hs => ?_, hgate⟩
    have hzero : bandProj U s g_sym = 0 :=
      bandProj_eq_zero_of_mem_lt U hmono hs hsym
    have hsq : ‖bandProj U s (g θ)‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2 := hleak s hs
    refine ⟨hzero, hsq, fun hδ0 => ?_⟩
    have hsq0 : ‖bandProj U s (g θ)‖ ^ 2 ≤ 0 := by
      simpa [hδ0] using hsq
    exact le_antisymm hsq0 (sq_nonneg _)
  exact ⟨⟨hγ₀_damping, hQI⟩, hQII, hQIII, hQIV⟩

/-! ## 4. 2D `(s, r)` Spectrogram Grid Partition & Stage-Hitting Staircase Primitives -/

/-- Cumulative discrete-time stage-hitting staircase `T : ℕ → ℕ`:
`T 0 = 0` and `T (s + 1) = T s + ⌈γ₀ / (η * (β_s s / 2))⌉₊` for `s < K` (stabilizing at `T K`
for indices above `K`). -/
def stageHittingTime {K : ℕ} (γ₀ η : ℝ) (β_s : Fin K → ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : n < K then
      stageHittingTime γ₀ η β_s n + Nat.ceil (γ₀ / (η * (β_s ⟨n, h⟩ / 2)))
    else
      stageHittingTime γ₀ η β_s n

/-- Step recurrence of `stageHittingTime` at stage `s : Fin K`. -/
lemma stageHittingTime_succ {K : ℕ} (γ₀ η : ℝ) (β_s : Fin K → ℝ) (s : Fin K) :
    stageHittingTime γ₀ η β_s (s.val + 1) =
      stageHittingTime γ₀ η β_s s.val + Nat.ceil (γ₀ / (η * (β_s s / 2))) := by
  rw [stageHittingTime]
  simp only [s.isLt, ↓reduceDIte]

/-- Strict 1-stage monotonicity `T s < T (s + 1)` whenever `0 < γ₀`, `0 < η`, and `0 < β_s s`. -/
lemma stageHittingTime_strict_step {K : ℕ} {γ₀ η : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ : ∀ s : Fin K, 0 < β_s s) (s : Fin K) :
    stageHittingTime γ₀ η β_s s.val < stageHittingTime γ₀ η β_s (s.val + 1) := by
  rw [stageHittingTime_succ]
  have hden : 0 < η * (β_s s / 2) := mul_pos hη (half_pos (hβ s))
  have hpos : 0 < Nat.ceil (γ₀ / (η * (β_s s / 2))) :=
    Nat.ceil_pos.mpr (div_pos hγ₀ hden)
  omega

/-- Strict pairwise staircase monotonicity `T i < T j` across `0 ≤ i < j ≤ K`. -/
lemma stageHittingTime_strictMono_le {K : ℕ} {γ₀ η : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ : ∀ s : Fin K, 0 < β_s s)
    {i j : ℕ} (hij : i < j) (hj : j ≤ K) :
    stageHittingTime γ₀ η β_s i < stageHittingTime γ₀ η β_s j := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hm_lt : m < K := Nat.lt_of_succ_le hj
    have hstep := stageHittingTime_strict_step hγ₀ hη hβ ⟨m, hm_lt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact lt_trans (ih hlt (Nat.le_of_lt hm_lt)) hstep
    · exact hstep

/-- Weak monotonicity `T i ≤ T j` for `i ≤ j ≤ K`. -/
lemma stageHittingTime_mono_le {K : ℕ} {γ₀ η : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ : ∀ s : Fin K, 0 < β_s s)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    stageHittingTime γ₀ η β_s i ≤ stageHittingTime γ₀ η β_s j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (stageHittingTime_strictMono_le hγ₀ hη hβ hlt hj).le

/-- Sum of spectrogram energy across all cells `(s', r') ≠ (s_act, r_act)`. -/
def offDiagEnergySum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ)
    (s_act r_act : Fin (K + 1)) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if (s', r') = (s_act, r_act) then 0 else E_mat s' r'

/-- Saturated coarse off-diagonal quadrant energy sum at active stage `s : Fin K`:
`s' ≤ s ∧ r' ≤ s ∧ (s', r') ≠ (s, s)`. -/
def quadILowSum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if s'.val ≤ s.val ∧ r'.val ≤ s.val ∧ (s', r') ≠ (s.castSucc, s.castSucc) then
      E_mat s' r'
    else 0

/-- Data high-frequency stopband quadrant energy sum at active stage `s : Fin K`:
`s' ≤ s ∧ s < r'`. -/
def quadIIIHighDataSum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if s'.val ≤ s.val ∧ s.val < r'.val then E_mat s' r' else 0

/-- Parameter high-frequency stopband quadrant energy sum at active stage `s : Fin K`:
`s < s'`. -/
def quadIVHighParamSum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if s.val < s'.val then E_mat s' r' else 0

/-- Exact total-energy split of the 2D `(s, r)` spectrogram into one target cell plus
`offDiagEnergySum`. -/
lemma totalEnergy_eq_cell_add_offDiag {K : ℕ}
    (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s_act r_act : Fin (K + 1)) :
    (∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1), E_mat s' r') =
      E_mat s_act r_act + offDiagEnergySum E_mat s_act r_act := by
  unfold offDiagEnergySum
  have hsplit : ∀ s' r' : Fin (K + 1),
      E_mat s' r' =
        (if s' = s_act ∧ r' = r_act then E_mat s_act r_act else 0) +
          (if (s', r') = (s_act, r_act) then 0 else E_mat s' r') := by
    intro s' r'
    by_cases hs : s' = s_act <;> by_cases hr : r' = r_act <;> simp [hs, hr]
  have hsum :
      (∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1), E_mat s' r') =
        ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
          ((if s' = s_act ∧ r' = r_act then E_mat s_act r_act else 0) +
            (if (s', r') = (s_act, r_act) then 0 else E_mat s' r')) :=
    Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun r' _ => hsplit s' r'
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single s_act]
  · rw [Finset.sum_eq_single r_act]
    · simp
    · intro r' _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ r_act) h
  · intro s' _ hne
    exact Finset.sum_eq_zero fun r' _ => by simp [hne]
  · intro h
    exact absurd (Finset.mem_univ s_act) h

/-- Exact 3-quadrant disjoint partition of `offDiagEnergySum E_mat s.castSucc s.castSucc`. -/
lemma offDiagEnergySum_eq_three_quadrants {K : ℕ}
    (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) :
    offDiagEnergySum E_mat s.castSucc s.castSucc =
      quadILowSum E_mat s + quadIIIHighDataSum E_mat s + quadIVHighParamSum E_mat s := by
  unfold offDiagEnergySum quadILowSum quadIIIHighDataSum quadIVHighParamSum
  have hpt : ∀ s' r' : Fin (K + 1),
      (if (s', r') = (s.castSucc, s.castSucc) then 0 else E_mat s' r') =
        ((if s'.val ≤ s.val ∧ r'.val ≤ s.val ∧ (s', r') ≠ (s.castSucc, s.castSucc) then
            E_mat s' r' else 0) +
          (if s'.val ≤ s.val ∧ s.val < r'.val then E_mat s' r' else 0)) +
          (if s.val < s'.val then E_mat s' r' else 0) := by
    intro s' r'
    by_cases hs_gt : s.val < s'.val
    · have hs_not_le : ¬ (s'.val ≤ s.val) := by omega
      have hne : (s', r') ≠ (s.castSucc, s.castSucc) := by
        intro heq
        have hs_eq : s' = s.castSucc := congrArg Prod.fst heq
        have hval : s'.val = s.val := by simpa using congrArg Fin.val hs_eq
        omega
      simp [hs_gt, hs_not_le, hne]
    · have hs_le : s'.val ≤ s.val := by omega
      by_cases hr_gt : s.val < r'.val
      · have hr_not_le : ¬ (r'.val ≤ s.val) := by omega
        have hne : (s', r') ≠ (s.castSucc, s.castSucc) := by
          intro heq
          have hr_eq : r' = s.castSucc := congrArg Prod.snd heq
          have hval : r'.val = s.val := by simpa using congrArg Fin.val hr_eq
          omega
        simp [hs_gt, hs_le, hr_gt, hr_not_le, hne]
      · have hr_le : r'.val ≤ s.val := by omega
        by_cases heq : (s', r') = (s.castSucc, s.castSucc) <;>
          simp [hs_gt, hs_le, hr_gt, hr_le, heq]
  simp_rw [hpt, Finset.sum_add_distrib]

/-- Every individual off-diagonal cell of a nonnegative spectrogram is bounded by
`offDiagEnergySum`. -/
lemma cell_le_offDiagEnergySum {K : ℕ}
    {E_mat : Fin (K + 1) → Fin (K + 1) → ℝ}
    (hnn : ∀ s' r' : Fin (K + 1), 0 ≤ E_mat s' r')
    {s_act r_act s' r' : Fin (K + 1)} (hne : (s', r') ≠ (s_act, r_act)) :
    E_mat s' r' ≤ offDiagEnergySum E_mat s_act r_act := by
  unfold offDiagEnergySum
  have hterm : E_mat s' r' = (if (s', r') = (s_act, r_act) then 0 else E_mat s' r') := by
    simp [hne]
  rw [hterm]
  have hrow :
      (if (s', r') = (s_act, r_act) then 0 else E_mat s' r') ≤
        ∑ v : Fin (K + 1), (if (s', v) = (s_act, r_act) then 0 else E_mat s' v) :=
    Finset.single_le_sum
      (f := fun v : Fin (K + 1) => if (s', v) = (s_act, r_act) then 0 else E_mat s' v)
      (fun v _ => by
        by_cases h : (s', v) = (s_act, r_act)
        · simp only [h, ↓reduceIte]; exact le_rfl
        · simp only [h, ↓reduceIte]; exact hnn s' v)
      (Finset.mem_univ r')
  have hcol :
      (∑ v : Fin (K + 1), (if (s', v) = (s_act, r_act) then 0 else E_mat s' v)) ≤
        ∑ u : Fin (K + 1), ∑ v : Fin (K + 1),
          (if (u, v) = (s_act, r_act) then 0 else E_mat u v) :=
    Finset.single_le_sum
      (f := fun u : Fin (K + 1) =>
        ∑ v : Fin (K + 1), if (u, v) = (s_act, r_act) then 0 else E_mat u v)
      (fun u _ => Finset.sum_nonneg fun v _ => by
        by_cases h : (u, v) = (s_act, r_act)
        · simp only [h, ↓reduceIte]; exact le_rfl
        · simp only [h, ↓reduceIte]; exact hnn u v)
      (Finset.mem_univ s')
  exact le_trans hrow hcol

/-- Count of coarse stages `s : Fin K` that have reached saturation margin `γ₀` at step `t`. -/
def completedCoarseStages {K : ℕ} (γ₀ : ℝ) (m_stage : Fin K → ℕ → ℝ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin K => γ₀ ≤ m_stage s t)).card

/-! ## 5. Theorem 4.2 — 2D `(s, r)` Spectrogram Dichotomy: Diagonal Staircase vs. `(K, K)` Corner -/

/-- **Theorem 4.2 (2D `(s, r)` Spectrogram Dichotomy: Diagonal Staircase Wave vs. Direct `(K, K)`
Memorization Corner)**:
Under the 4-quadrant dynamic filter on the discrete-time 2D `(s, r)` spectrogram:
1. **Structured Hierarchical Task (`0 < β_s s` for all `s : Fin K`)**:
   - The cumulative stage-hitting staircase `T := stageHittingTime γ₀ η β_s` satisfies
     `0 = T 0 < T 1 < ⋯ < T K < T_mem`;
   - Sequential resonant margin growth drives every coarse stage `s : Fin K` to saturation
     `γ₀ ≤ m_stage_struct s (T (s + 1))` (`completedCoarseStages γ₀ m_stage_struct (T K) = K`)
     while noisy memorization margin stays strictly unmemorized (`m_noisy_struct t < γ_mem`)
     across the entire coarse staircase `0 ≤ t ≤ T K`;
   - **Diagonal Staircase Dominance**: during every active window `t ∈ [T s, T (s + 1))`,
     whenever `exp(-2 γ₀) * E_low_tot + D_high_tot / (lam_high * m_batch) + L_g² δ_tube² < β_s s²`,
     the diagonal resonant cell `(s.castSucc, s.castSucc)` strictly dominates both the sum of all
     off-diagonal quadrants (`offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc`)
     and every individual off-diagonal cell `(s', r') ≠ (s.castSucc, s.castSucc)`.
2. **100% Randomized Labels (`β_rand s = 0` for all `s : Fin K`)**:
   - **Zero Coarse Saturation at All Times**: coarse coherent energy `(β_rand s)² = 0`,
     `∀ t s, m_stage_rand s t < γ₀`, and `∀ t, completedCoarseStages γ₀ m_stage_rand t = 0`;
   - **Direct `(K, K)` Corner Excitation**: non-vanishing memorization gradient energy `E_tot > 0`
     concentrated in `(Fin.last K, Fin.last K)` excites `E_rand t (Fin.last K) (Fin.last K) = E_tot > 0`
     immediately from `t = 0` onward (and remains strictly corner-dominant under any off-corner
     leakage `≤ ε_leak` with `2 * ε_leak < E_tot`), driving `m_noisy_rand` to `γ_mem` at
     `T_mem_rand := ⌈γ_mem / Δ_mem⌉₊` with `0` completed coarse stages. -/
theorem theorem_4_2_spectrogram_staircase_vs_corner_dichotomy
    {K m_batch T_mem : ℕ}
    {γ₀ η E_low_tot D_high_tot lam_high L_g δ_tube γ_mem δ_mem_leak E_tot Δ_mem ε_leak : ℝ}
    (β_s β_rand : Fin K → ℝ)
    (E_spec E_rand E_rand_leaky : ℕ → Fin (K + 1) → Fin (K + 1) → ℝ)
    (m_stage_struct m_stage_rand : Fin K → ℕ → ℝ)
    (m_noisy_struct m_noisy_rand : ℕ → ℝ)
    (hγ₀ : 0 < γ₀)
    (hη : 0 < η)
    (hγ_mem : 0 < γ_mem)
    -- Structured hierarchical task hypotheses
    (hβ_pos : ∀ s : Fin K, 0 < β_s s)
    (hT_mem_sep : stageHittingTime γ₀ η β_s K < T_mem)
    (hE_spec_nn : ∀ t : ℕ, ∀ s' r' : Fin (K + 1), 0 ≤ E_spec t s' r')
    (hQII_res : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      β_s s ^ 2 ≤ E_spec t s.castSucc s.castSucc)
    (hQI_bound : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadILowSum (E_spec t) s ≤ Real.exp (-2 * γ₀) * E_low_tot)
    (hQIII_bound : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadIIIHighDataSum (E_spec t) s ≤ D_high_tot / (lam_high * (m_batch : ℝ)))
    (hQIV_bound : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadIVHighParamSum (E_spec t) s ≤ L_g ^ 2 * δ_tube ^ 2)
    (hdom_gap : ∀ s : Fin K,
      Real.exp (-2 * γ₀) * E_low_tot + D_high_tot / (lam_high * (m_batch : ℝ)) +
        L_g ^ 2 * δ_tube ^ 2 < β_s s ^ 2)
    (hm_struct_entry : ∀ s : Fin K, 0 ≤ m_stage_struct s (stageHittingTime γ₀ η β_s s.val))
    (hm_struct_gain : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      m_stage_struct s t + η * (β_s s / 2) ≤ m_stage_struct s (t + 1))
    (hm_struct_freeze : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s (s.val + 1) ≤ t →
      m_stage_struct s t ≤ m_stage_struct s (t + 1))
    (hδ_mem_nn : 0 ≤ δ_mem_leak)
    (hnoisy_struct_init : m_noisy_struct 0 = 0)
    (hnoisy_struct_step : ∀ t : ℕ, t < stageHittingTime γ₀ η β_s K →
      m_noisy_struct (t + 1) ≤ m_noisy_struct t + δ_mem_leak)
    (hnoisy_struct_cap : (stageHittingTime γ₀ η β_s K : ℝ) * δ_mem_leak < γ_mem)
    -- 100% randomized labels hypotheses
    (hβ_rand_zero : ∀ s : Fin K, β_rand s = 0)
    (hm_rand_init : ∀ s : Fin K, m_stage_rand s 0 = 0)
    (hm_rand_noninc : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s (t + 1) ≤ m_stage_rand s t)
    (hE_tot_pos : 0 < E_tot)
    (hE_rand_tot : ∀ t : ℕ, ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), E_rand t s r = E_tot)
    (hE_rand_supp : ∀ t : ℕ, ∀ s r : Fin (K + 1),
      (s, r) ≠ (Fin.last K, Fin.last K) → E_rand t s r = 0)
    (hE_leaky_tot : ∀ t : ℕ, ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), E_rand_leaky t s r = E_tot)
    (hE_leaky_off : ∀ t : ℕ,
      offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) ≤ ε_leak)
    (hε_leak_gap : 2 * ε_leak < E_tot)
    (hΔ_mem_pos : 0 < Δ_mem)
    (hnoisy_rand_init : 0 ≤ m_noisy_rand 0)
    (hnoisy_rand_step : ∀ t : ℕ, m_noisy_rand t + Δ_mem ≤ m_noisy_rand (t + 1)) :
    let T := stageHittingTime γ₀ η β_s
    let T_mem_rand := Nat.ceil (γ_mem / Δ_mem)
    -- Branch 1: Structured Hierarchical Diagonal Staircase Wave
    ((T 0 = 0 ∧
        (∀ s : Fin K, T (s.val + 1) = T s.val + Nat.ceil (γ₀ / (η * (β_s s / 2)))) ∧
        (∀ s : Fin K, T s.val < T (s.val + 1)) ∧
        (∀ {i j : ℕ}, i < j → j ≤ K → T i < T j) ∧
        T K < T_mem) ∧
      ((∀ s : Fin K, γ₀ ≤ m_stage_struct s (T (s.val + 1))) ∧
        completedCoarseStages γ₀ m_stage_struct (T K) = K ∧
        (∀ t : ℕ, t ≤ T K → m_noisy_struct t < γ_mem)) ∧
      (∀ s : Fin K, ∀ t : ℕ, T s.val ≤ t → t < T (s.val + 1) →
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc ∧
        (∀ s' r' : Fin (K + 1), (s', r') ≠ (s.castSucc, s.castSucc) →
          E_spec t s' r' < E_spec t s.castSucc s.castSucc))) ∧
    -- Branch 2: 100% Randomized Labels Direct (K, K) Corner Excitation
    (((∀ s : Fin K, (β_rand s) ^ 2 = 0) ∧
        (∀ t : ℕ, ∀ s : Fin K, m_stage_rand s t < γ₀) ∧
        (∀ t : ℕ, completedCoarseStages γ₀ m_stage_rand t = 0)) ∧
      ((∀ t : ℕ,
          E_rand t (Fin.last K) (Fin.last K) = E_tot ∧
          0 < E_rand t (Fin.last K) (Fin.last K) ∧
          offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) <
            E_rand t (Fin.last K) (Fin.last K)) ∧
        (∀ t : ℕ,
          E_tot - ε_leak ≤ E_rand_leaky t (Fin.last K) (Fin.last K) ∧
          offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) <
            E_rand_leaky t (Fin.last K) (Fin.last K))) ∧
      (0 < T_mem_rand ∧
        γ_mem ≤ m_noisy_rand T_mem_rand ∧
        completedCoarseStages γ₀ m_stage_rand T_mem_rand = 0)) := by
  dsimp only
  -- Branch 1a: Staircase hitting times
  have hT_stair :
      stageHittingTime γ₀ η β_s 0 = 0 ∧
      (∀ s : Fin K,
        stageHittingTime γ₀ η β_s (s.val + 1) =
          stageHittingTime γ₀ η β_s s.val + Nat.ceil (γ₀ / (η * (β_s s / 2)))) ∧
      (∀ s : Fin K,
        stageHittingTime γ₀ η β_s s.val < stageHittingTime γ₀ η β_s (s.val + 1)) ∧
      (∀ {i j : ℕ}, i < j → j ≤ K →
        stageHittingTime γ₀ η β_s i < stageHittingTime γ₀ η β_s j) ∧
      stageHittingTime γ₀ η β_s K < T_mem :=
    ⟨rfl, stageHittingTime_succ γ₀ η β_s,
      stageHittingTime_strict_step hγ₀ hη hβ_pos,
      fun hij hj => stageHittingTime_strictMono_le hγ₀ hη hβ_pos hij hj,
      hT_mem_sep⟩
  -- Branch 1b: Sequential stage saturation & pre-memorization separation
  have hsat_each : ∀ s : Fin K,
      γ₀ ≤ m_stage_struct s (stageHittingTime γ₀ η β_s (s.val + 1)) := by
    intro s
    set T_s := stageHittingTime γ₀ η β_s s.val
    set Δ_s := Nat.ceil (γ₀ / (η * (β_s s / 2)))
    have hsucc : stageHittingTime γ₀ η β_s (s.val + 1) = T_s + Δ_s :=
      stageHittingTime_succ γ₀ η β_s s
    have hgain_d : ∀ d : ℕ, d ≤ Δ_s →
        m_stage_struct s T_s + (d : ℝ) * (η * (β_s s / 2)) ≤ m_stage_struct s (T_s + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hd_le : d ≤ Δ_s := Nat.le_of_succ_le hd
        have hd_lt : T_s + d < stageHittingTime γ₀ η β_s (s.val + 1) := by
          rw [hsucc]; omega
        have hstep := hm_struct_gain s (T_s + d) (Nat.le_add_right T_s d) hd_lt
        have hprev := ih hd_le
        push_cast
        have hadd : T_s + (d + 1) = (T_s + d) + 1 := by omega
        rw [hadd]
        linarith
    have hfull := hgain_d Δ_s le_rfl
    rw [← hsucc] at hfull
    have hrate_pos : 0 < η * (β_s s / 2) := mul_pos hη (half_pos (hβ_pos s))
    have hceil : γ₀ / (η * (β_s s / 2)) ≤ (Δ_s : ℝ) := Nat.le_ceil _
    have hγ_le_prod : γ₀ ≤ (Δ_s : ℝ) * (η * (β_s s / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hceil hrate_pos.le
      rwa [div_mul_cancel₀ γ₀ hrate_pos.ne'] at hmul
    linarith [hm_struct_entry s]
  have hsat_persist : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s (s.val + 1) ≤ t → γ₀ ≤ m_stage_struct s t := by
    intro s t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction k with
    | zero => simpa using hsat_each s
    | succ k ih =>
      have hle : stageHittingTime γ₀ η β_s (s.val + 1) ≤
          stageHittingTime γ₀ η β_s (s.val + 1) + k := Nat.le_add_right _ _
      have hfr := hm_struct_freeze s (stageHittingTime γ₀ η β_s (s.val + 1) + k) hle
      have hadd : stageHittingTime γ₀ η β_s (s.val + 1) + (k + 1) =
          (stageHittingTime γ₀ η β_s (s.val + 1) + k) + 1 := by omega
      rw [hadd]
      exact le_trans ih hfr
  have hcomp_K :
      completedCoarseStages γ₀ m_stage_struct (stageHittingTime γ₀ η β_s K) = K := by
    unfold completedCoarseStages
    have hall : ∀ s : Fin K, γ₀ ≤ m_stage_struct s (stageHittingTime γ₀ η β_s K) := by
      intro s
      have hle_T : stageHittingTime γ₀ η β_s (s.val + 1) ≤ stageHittingTime γ₀ η β_s K :=
        stageHittingTime_mono_le hγ₀ hη hβ_pos (Nat.succ_le_of_lt s.isLt) le_rfl
      exact hsat_persist s _ hle_T
    rw [Finset.filter_eq_self.mpr (fun s _ => hall s), Finset.card_univ, Fintype.card_fin]
  have hnoisy_unmem :
      ∀ t : ℕ, t ≤ stageHittingTime γ₀ η β_s K → m_noisy_struct t < γ_mem := by
    have hdrift : ∀ t : ℕ, t ≤ stageHittingTime γ₀ η β_s K →
        m_noisy_struct t ≤ (t : ℝ) * δ_mem_leak := by
      intro t ht
      induction t with
      | zero => simp [hnoisy_struct_init]
      | succ t ih =>
        have ht_lt : t < stageHittingTime γ₀ η β_s K := Nat.lt_of_succ_le ht
        have hprev := ih (Nat.le_of_lt ht_lt)
        have hst := hnoisy_struct_step t ht_lt
        push_cast
        linarith
    intro t ht
    have ht_cast : (t : ℝ) ≤ (stageHittingTime γ₀ η β_s K : ℝ) := Nat.cast_le.mpr ht
    have hle_cap : (t : ℝ) * δ_mem_leak ≤ (stageHittingTime γ₀ η β_s K : ℝ) * δ_mem_leak :=
      mul_le_mul_of_nonneg_right ht_cast hδ_mem_nn
    exact lt_of_le_of_lt (le_trans (hdrift t ht) hle_cap) hnoisy_struct_cap
  -- Branch 1c: Diagonal Staircase Dominance across every stage window [T s, T (s + 1))
  have hdiag_dom :
      ∀ s : Fin K, ∀ t : ℕ,
        stageHittingTime γ₀ η β_s s.val ≤ t →
        t < stageHittingTime γ₀ η β_s (s.val + 1) →
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc ∧
        (∀ s' r' : Fin (K + 1), (s', r') ≠ (s.castSucc, s.castSucc) →
          E_spec t s' r' < E_spec t s.castSucc s.castSucc) := by
    intro s t ht_lo ht_hi
    have hoff_le :
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc ≤
          Real.exp (-2 * γ₀) * E_low_tot + D_high_tot / (lam_high * (m_batch : ℝ)) +
            L_g ^ 2 * δ_tube ^ 2 := by
      rw [offDiagEnergySum_eq_three_quadrants (E_spec t) s]
      linarith [hQI_bound s t ht_lo ht_hi, hQIII_bound s t ht_lo ht_hi,
        hQIV_bound s t ht_lo ht_hi]
    have hoff_lt :
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc :=
      lt_of_le_of_lt hoff_le (lt_of_lt_of_le (hdom_gap s) (hQII_res s t ht_lo ht_hi))
    refine ⟨hoff_lt, fun s' r' hne => ?_⟩
    exact lt_of_le_of_lt (cell_le_offDiagEnergySum (hE_spec_nn t) hne) hoff_lt
  -- Branch 2a: Zero coarse saturation at all times under 100% randomized labels
  have hcoh_zero : ∀ s : Fin K, (β_rand s) ^ 2 = 0 := fun s => by simp [hβ_rand_zero s]
  have hm_rand_le_zero : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s t ≤ 0 := by
    intro t
    induction t with
    | zero => intro s; simp [hm_rand_init s]
    | succ t ih => intro s; exact le_trans (hm_rand_noninc t s) (ih s)
  have hm_rand_lt_γ₀ : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s t < γ₀ :=
    fun t s => lt_of_le_of_lt (hm_rand_le_zero t s) hγ₀
  have hcomp_rand_zero : ∀ t : ℕ, completedCoarseStages γ₀ m_stage_rand t = 0 := by
    intro t
    unfold completedCoarseStages
    rw [Finset.filter_eq_empty_iff.mpr (fun s _ => not_le_of_gt (hm_rand_lt_γ₀ t s)),
      Finset.card_empty]
  -- Branch 2b: Direct (Fin.last K, Fin.last K) corner excitation from t = 0 onward
  have hcorner_exact :
      ∀ t : ℕ,
        E_rand t (Fin.last K) (Fin.last K) = E_tot ∧
        0 < E_rand t (Fin.last K) (Fin.last K) ∧
        offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) <
          E_rand t (Fin.last K) (Fin.last K) := by
    intro t
    have hoff_zero : offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) = 0 := by
      unfold offDiagEnergySum
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun r' _ => ?_
      by_cases heq : (s', r') = (Fin.last K, Fin.last K)
      · simp [heq]
      · simp [heq, hE_rand_supp t s' r' heq]
    have hsplit := totalEnergy_eq_cell_add_offDiag (E_rand t) (Fin.last K) (Fin.last K)
    rw [hE_rand_tot t, hoff_zero, add_zero] at hsplit
    have hcell_eq : E_rand t (Fin.last K) (Fin.last K) = E_tot := hsplit.symm
    refine ⟨hcell_eq, hcell_eq ▸ hE_tot_pos, ?_⟩
    rw [hoff_zero, hcell_eq]
    exact hE_tot_pos
  have hcorner_leaky :
      ∀ t : ℕ,
        E_tot - ε_leak ≤ E_rand_leaky t (Fin.last K) (Fin.last K) ∧
        offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) <
          E_rand_leaky t (Fin.last K) (Fin.last K) := by
    intro t
    have hsplit := totalEnergy_eq_cell_add_offDiag (E_rand_leaky t) (Fin.last K) (Fin.last K)
    rw [hE_leaky_tot t] at hsplit
    have hoff := hE_leaky_off t
    refine ⟨by linarith, by linarith⟩
  -- Branch 2c: Direct memorization at T_mem_rand with 0 completed coarse stages
  have hmem_rand_hit : γ_mem ≤ m_noisy_rand (Nat.ceil (γ_mem / Δ_mem)) := by
    have hacc : ∀ n : ℕ, (n : ℝ) * Δ_mem ≤ m_noisy_rand n := by
      intro n
      induction n with
      | zero => simpa using hnoisy_rand_init
      | succ n ih =>
        have hst := hnoisy_rand_step n
        push_cast
        linarith
    have hceil : γ_mem / Δ_mem ≤ (Nat.ceil (γ_mem / Δ_mem) : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil hΔ_mem_pos.le
    rw [div_mul_cancel₀ γ_mem hΔ_mem_pos.ne'] at hmul
    exact le_trans hmul (hacc (Nat.ceil (γ_mem / Δ_mem)))
  have hT_mem_rand_pos : 0 < Nat.ceil (γ_mem / Δ_mem) :=
    Nat.ceil_pos.mpr (div_pos hγ_mem hΔ_mem_pos)
  exact ⟨⟨hT_stair, ⟨hsat_each, hcomp_K, hnoisy_unmem⟩, hdiag_dom⟩,
    ⟨⟨hcoh_zero, hm_rand_lt_γ₀, hcomp_rand_zero⟩, ⟨hcorner_exact, hcorner_leaky⟩,
      ⟨hT_mem_rand_pos, hmem_rand_hit, hcomp_rand_zero (Nat.ceil (γ_mem / Δ_mem))⟩⟩⟩

/-! ## Section 4: Multi-Point Diffusion ASGD & Scale-Relative Pinch (Theorem 4.3) -/

/-- Quadratic loss `Q(θ) = (1 / 2) ⟨θ, H θ⟩ - ⟨b, θ⟩` for a linear operator `H : E →ₗ[ℝ] E`. -/
def quadLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →ₗ[ℝ] E) (b θ : E) : ℝ :=
  (1 / 2) * inner ℝ θ (H θ) - inner ℝ b θ

/-- 2-layer homogeneous `ReLU` unit `v * relu(⟨w, x⟩)`. -/
def reluTwoLayerUnit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (v : ℝ) (w x : X) : ℝ :=
  v * relu (inner ℝ w x)

/-- **Theorem 4.3 (Multi-Point Diffusion ASGD, Delayed Negative Damping & Scale-Relative Pinch)**:
1. **Centered Multi-Point Cloud = Forward Heat-Kernel Curvature Smoothing**:
   For any self-adjoint linear Hessian `H : E →ₗ[ℝ] E` (`⟨u, H v⟩ = ⟨H u, v⟩`) and any finite
   centered worker cloud `δ : Fin M → E` (`1 ≤ M`, `∑ m, δ m = 0`), the cloud-averaged quadratic
   loss eliminates all 1st-order drift identically and adds the exact curvature penalty:
   `(1 / M) * ∑ m, quadLoss H b (θ + δ m) = quadLoss H b θ + (1 / (2 * M)) * ∑ m, ⟨δ m, H (δ m)⟩`.
2. **Naive Delayed ASGD Negative Damping (Eigenmode Overshoot)**:
   Evaluating the gradient `g(θ) = H θ - b` at an uncentered delayed point `θ_del = θ + (η * τ) • g(θ)`
   along an eigenmode `H (g(θ)) = λ • g(θ)` (`η, τ, λ > 0`) strictly amplifies the step:
   `H θ_del - b = (1 + η * τ * λ) • (H θ - b)` with `1 < 1 + η * τ * λ`.
3. **Homogeneous `ReLU` Scale-Relative Cloud Invariance (Closing the `R → ∞` Escape Loophole)**:
   For `reluTwoLayerUnit v w x = v * relu(⟨w, x⟩)` and any norm scale `R > 0`:
   - `reluTwoLayerUnit (R * v) (R • w) x = R ^ 2 * reluTwoLayerUnit v w x`, and
   - under scale-relative cloud perturbations `(ρ * R * δv, (ρ * R) • δw)`,
     `reluTwoLayerUnit (R * v + ρ * R * δv) (R • w + (ρ * R) • δw) x = R ^ 2 * reluTwoLayerUnit (v + ρ * δv) (w + ρ • δw) x`,
     keeping the signal-to-noise ratio strictly invariant in `R` (unlike fixed additive noise). -/
theorem theorem_4_3_asgd_multipoint_diffusion_and_scale_relative_pinch
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    -- (1) Centered multi-point cloud = exact forward heat-kernel curvature smoothing
    (∀ (H : E →ₗ[ℝ] E) (b θ : E) {M : ℕ}, 1 ≤ M →
      (∀ u v : E, inner ℝ u (H v) = inner ℝ (H u) v) →
      ∀ (δ : Fin M → E), (∑ m : Fin M, δ m = 0) →
      (1 / (M : ℝ)) * (∑ m : Fin M, quadLoss H b (θ + δ m)) =
        quadLoss H b θ + (1 / (2 * (M : ℝ))) * (∑ m : Fin M, inner ℝ (δ m) (H (δ m)))) ∧
    -- (2) Naive delayed ASGD negative damping / eigenmode amplification
    (∀ (H : E →ₗ[ℝ] E) (b θ : E) {η τ lam : ℝ}, 0 < η → 0 < τ → 0 < lam →
      H (H θ - b) = lam • (H θ - b) →
      H (θ + (η * τ) • (H θ - b)) - b = (1 + η * τ * lam) • (H θ - b) ∧
      1 < 1 + η * τ * lam) ∧
    -- (3) Homogeneous ReLU R² scaling & scale-relative cloud invariance
    (∀ (v δv ρ : ℝ) (w δw x : X) {R : ℝ}, 0 < R →
      reluTwoLayerUnit (R * v) (R • w) x = R ^ 2 * reluTwoLayerUnit v w x ∧
      reluTwoLayerUnit (R * v + ρ * R * δv) (R • w + (ρ * R) • δw) x =
        R ^ 2 * reluTwoLayerUnit (v + ρ * δv) (w + ρ • δw) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H b θ M hM hsym δ hδ0
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hterm : ∀ m : Fin M,
        quadLoss H b (θ + δ m) =
          quadLoss H b θ + (inner ℝ (H θ) (δ m) - inner ℝ b (δ m)) +
            (1 / 2) * inner ℝ (δ m) (H (δ m)) := by
      intro m
      unfold quadLoss
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
        hsym θ (δ m), real_inner_comm (δ m) (H θ)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← inner_sum, hδ0, inner_zero_right,
      sub_self, add_zero, ← Finset.mul_sum]
    field_simp [hM_ne]
  · intro H b θ η τ lam hη hτ hlam heig
    refine ⟨?_, by nlinarith [mul_pos hη hτ]⟩
    rw [map_add, map_smul, heig, smul_smul, add_smul, one_smul]
    abel
  · intro v δv ρ w δw x R hR
    have hrelu_hom : ∀ (t : ℝ), relu (R * t) = R * relu t := by
      intro t
      unfold relu
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hR.le ht), mul_zero]
      · rw [max_eq_left ht, max_eq_left (mul_nonneg hR.le ht)]
    have h1 : reluTwoLayerUnit (R * v) (R • w) x = R ^ 2 * reluTwoLayerUnit v w x := by
      unfold reluTwoLayerUnit
      rw [inner_smul_left, RCLike.conj_to_real, hrelu_hom]
      ring
    have h2 : reluTwoLayerUnit (R * v + ρ * R * δv) (R • w + (ρ * R) • δw) x =
        R ^ 2 * reluTwoLayerUnit (v + ρ * δv) (w + ρ • δw) x := by
      have hw : R • w + (ρ * R) • δw = R • (w + ρ • δw) := by
        rw [smul_add, smul_smul, mul_comm R ρ]
      have hv : R * v + ρ * R * δv = R * (v + ρ * δv) := by ring
      rw [hw, hv]
      unfold reluTwoLayerUnit
      rw [inner_smul_left, RCLike.conj_to_real, hrelu_hom]
      ring
    exact ⟨h1, h2⟩

end
end
end Paper.Ch4SpectralFilter
