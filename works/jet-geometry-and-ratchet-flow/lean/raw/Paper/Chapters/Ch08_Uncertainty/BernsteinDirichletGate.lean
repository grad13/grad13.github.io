module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
public import Paper.Library.HarmonicFrames.Uncertainty.TensionSplitBounds
public import Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch08_Uncertainty.BernsteinDirichletGate

Chapter 8 proofs of the Neural Bernstein–Dirichlet Gate (`theorem_3_3_neural_bernstein_dirichlet_gate`) and Relative-Dimension Tension Renormalization (`theorem_3_5_relative_dimension_tension_renormalization`).
-/

namespace Paper.Chapters.Ch08_Uncertainty.BernsteinDirichletGate

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.Uncertainty.ActivationLipschitzTaylor
open Paper.Library.HarmonicFrames.Uncertainty.TensionSplitBounds
open Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 3.3 (Neural Bernstein–Nikolskii Frequency Gate)**:
Suppose `Y : Fin N → ℝ` lies in a high-frequency data-space Laplacian band
`lam_high * (∑ i, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y` (`0 < lam_high`) with energy
`E_Y ≤ ∑ i, p i * Y i ^ 2` (`0 < E_Y`), and the coarse predictor `f_coarse` is orthogonal in
`L²(p)` to `Y` (`∑ i, p i * Y i * f_coarse (x i) = 0`):
1. **Pythagorean Coarse Separation & Dirichlet Band Lower Bound**:
   `∑ i, p i * (Y i - f_coarse (x i)) ^ 2 = (∑ i, p i * Y i ^ 2) + (∑ i, p i * f_coarse (x i) ^ 2) ≥ E_Y`,
   `lam_high * E_Y ≤ dirichletEnergy1D p L_U Y`, and for any spectral upper bound
   `dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i, p i * Y i ^ 2)` (`0 < lam_max`),
   `dirichletEnergy1D p L_U Y / lam_max ≤ ∑ i, p i * (Y i - f_coarse (x i)) ^ 2`.
2. **Smooth Heisenberg Frequency Gate**:
   Whenever finite-step SGD confines `ccTension a - 1 / (k : ℝ) ≤ Δτ_max` and
   `∑ j, ‖w j - w_bar‖ ^ 2 ≤ δ_split_sq` inside the quadratic shift tube
   `((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq) ^ 2 ≤ E_Y / 16` and strictly below the
   Heisenberg threshold `Δτ_max * δ_split_sq < E_Y / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)`,
   `f_θ` is mathematically forbidden from fitting `Y`:
   `∑ i, p i * (f_θ (x i) - Y i) ^ 2 > E_Y / 4`. -/
theorem theorem_3_3_neural_bernstein_dirichlet_gate
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ σ' : ℝ → ℝ} {L_σ L_σ' : ℝ} (hL : 0 < L_σ) (hL' : 0 ≤ L_σ')
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (Y : Fin N → ℝ) {lam_high E_Y : ℝ} (hlam : 0 < lam_high) (hEY : 0 < E_Y)
    (h_band : lam_high * (∑ i : Fin N, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y)
    (h_energy : E_Y ≤ ∑ i : Fin N, p i * Y i ^ 2)
    (h_orth : ∑ i : Fin N, p i * Y i * coarsePredictor σ v_out w (x i) = 0)
    {Δτ_max δ_split_sq : ℝ}
    (h_pinch_τ : ccTension a - 1 / (k : ℝ) ≤ Δτ_max)
    (h_pinch_w : ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ≤ δ_split_sq)
    (h_quad_tube : ((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq) ^ 2 ≤ E_Y / 16)
    (h_below_heisenberg : Δτ_max * δ_split_sq < E_Y / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)) :
    (∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (∑ i : Fin N, p i * Y i ^ 2) +
          (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) ∧
      E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 ∧
      lam_high * E_Y ≤ dirichletEnergy1D p L_U Y ∧
      (∀ lam_max : ℝ, 0 < lam_max →
        dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
        dirichletEnergy1D p L_U Y / lam_max ≤
          ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)) ∧
    (E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2) := by
  -- Part 1: Pythagorean identity & coarse separation
  have hpyth : ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
      (∑ i : Fin N, p i * Y i ^ 2) +
        (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) := by
    have hpt : ∀ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (p i * Y i ^ 2 + p i * coarsePredictor σ v_out w (x i) ^ 2) -
          2 * (p i * Y i * coarsePredictor σ v_out w (x i)) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h_orth,
      mul_zero, sub_zero]
  have hcoarse_nn : 0 ≤ ∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hsep_EY : E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
    linarith
  have hdir_low : lam_high * E_Y ≤ dirichletEnergy1D p L_U Y :=
    le_trans (mul_le_mul_of_nonneg_left h_energy hlam.le) h_band
  have hdir_ratio : ∀ lam_max : ℝ, 0 < lam_max →
      dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
      dirichletEnergy1D p L_U Y / lam_max ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
    intro lam_max hlam_max h_ub
    have h1 : dirichletEnergy1D p L_U Y / lam_max ≤ ∑ i : Fin N, p i * Y i ^ 2 := by
      rw [div_le_iff₀ hlam_max]
      linarith
    linarith
  -- Part 2: Contrapositive of Theorem 3.2 at `η_high = Real.sqrt E_Y`
  have hgate : E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 := by
    by_contra hnot
    have hle_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ E_Y / 4 :=
      le_of_not_gt hnot
    set η_high : ℝ := Real.sqrt E_Y
    have hη_pos : 0 < η_high := Real.sqrt_pos.mpr hEY
    have hη_sq : η_high ^ 2 = E_Y := Real.sq_sqrt hEY.le
    have hsep_η : η_high ^ 2 ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
      rw [hη_sq]; exact hsep_EY
    have hfit_η : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤
        (η_high / 2) ^ 2 := by
      rw [div_pow, hη_sq]
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hδ_nn : 0 ≤ δ_split_sq :=
      le_trans (Finset.sum_nonneg fun j _ => sq_nonneg _) h_pinch_w
    have hlhs_nn : 0 ≤ (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq := by positivity
    have hquad_η : (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq ≤ η_high / 4 := by
      have hsq_le : (((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * δ_split_sq)) ^ 2 ≤
          (η_high / 4) ^ 2 := by
        rw [div_pow, hη_sq]
        linarith
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hlhs_nn, Real.sqrt_sq (by positivity)] at hrt
      exact hrt
    obtain ⟨_, _, _, h32, _⟩ :=
      theorem_3_2_smooth_excess_tension_heisenberg_bound hk hL hL' hLip hQuad hv ha w
        hp hp_sum x hR hx h_pinch_w Y hη_pos hquad_η hsep_η hfit_η
    rw [hη_sq] at h32
    have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
      rw [ccTension_excess_identity hk ha]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have hΔτ_nn : 0 ≤ Δτ_max := le_trans hex_nn h_pinch_τ
    have hprod_le : (ccTension a - 1 / (k : ℝ)) *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ≤ Δτ_max * δ_split_sq :=
      mul_le_mul h_pinch_τ h_pinch_w (Finset.sum_nonneg fun j _ => sq_nonneg _) hΔτ_nn
    linarith
  exact ⟨⟨hpyth, hsep_EY, hdir_low, hdir_ratio⟩, hgate⟩

/-! ## 6. Theorem 3.4 — Explicit 2-Unit Antisymmetric Dipole Saturation Witness -/

/-- **Theorem 3.5 (Relative-Dimension `D₂ / D₁` Tension Degeneration & Dimensionless Renormalization)**:
1. **Universal Lower Bound & Exact Symmetry Characterization for `relTension`**:
   For any finite refinement ratio `k ≥ 1` and any valid allocation `IsCCAlloc a` (`∑ a_j = 1`),
   `1 ≤ relTension a`, with `relTension a = 1 ↔ ∀ j, a j = 1 / k`.
2. **Exact Collapse of Unnormalized Tension under `k = D₂ / D₁ → ∞` (50%-Dead Counterexample)**:
   For every `r ≥ 1` (refinement ratio `k = 2 * r`), the 50%-dead allocation `halfDeadAlloc r`
   satisfies `IsCCAlloc (halfDeadAlloc r)`, yet its unnormalized tension and excess tension both
   decay as `1 / k`:
   - `ccTension (halfDeadAlloc r) = 2 / (2 * r : ℝ)`,
   - `ccTension (halfDeadAlloc r) - 1 / (2 * r : ℝ) = 1 / (2 * r : ℝ)`,
   so sending `k = D₂ / D₁ → ∞` collapses unnormalized `τ_k` and `Δτ_k` to `0` despite 50% dead
   units — whereas the dimensionless relative tension stays identically invariant:
   - `relTension (halfDeadAlloc r) = 2` for every `r ≥ 1`. -/
theorem theorem_3_5_relative_dimension_tension_renormalization :
    -- (1) Universal lower bound & exact symmetry characterization for relTension
    (∀ {k : ℕ}, 1 ≤ k → ∀ {a : Fin k → ℝ}, IsCCAlloc a →
      1 ≤ relTension a ∧ (relTension a = 1 ↔ ∀ j : Fin k, a j = 1 / (k : ℝ))) ∧
    -- (2) Exact 50%-dead counterexample: unnormalized τ_k, Δτ_k = O(1/k) → 0, relTension = 2
    (∀ {r : ℕ}, 1 ≤ r →
      IsCCAlloc (halfDeadAlloc r) ∧
      ccTension (halfDeadAlloc r) = 2 / ((2 * r : ℕ) : ℝ) ∧
      ccTension (halfDeadAlloc r) - 1 / ((2 * r : ℕ) : ℝ) = 1 / ((2 * r : ℕ) : ℝ) ∧
      relTension (halfDeadAlloc r) = 2) := by
  refine ⟨?_, ?_⟩
  · intro k hk a ha
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hex := ccTension_excess_identity hk ha
    have hsum_nn : 0 ≤ ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hrel_eq : relTension a - 1 = (k : ℝ) * ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by
      unfold relTension
      have h1 : ccTension a = 1 / (k : ℝ) + ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by linarith
      rw [h1, mul_add]
      field_simp [hk_ne]
      ring
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h1
      have hmul0 : (k : ℝ) * ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 := by linarith
      have hsum0 : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hk_ne
      intro j
      have hj0 : (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    · intro hall
      have hsum0 : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hall j, sub_self, sq, mul_zero]
      rw [hsum0, mul_zero] at hrel_eq
      linarith
  · intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hcard : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card = r := by
      have hbij : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b _
          refine ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, ?_⟩
          exact Fin.ext rfl
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have halloc : IsCCAlloc (halfDeadAlloc r) := by
      unfold IsCCAlloc halfDeadAlloc
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hr_ne]
    have htens : ccTension (halfDeadAlloc r) = 2 / ((2 * r : ℕ) : ℝ) := by
      unfold ccTension halfDeadAlloc
      have hpt : ∀ j : Fin (2 * r),
          (if j.val < r then 1 / (r : ℝ) else 0) ^ 2 =
            if j.val < r then (1 / (r : ℝ)) ^ 2 else 0 := fun j => by
        split_ifs <;> norm_num
      simp_rw [hpt]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      field_simp [hr_ne]
    have hexcess : ccTension (halfDeadAlloc r) - 1 / ((2 * r : ℕ) : ℝ) = 1 / ((2 * r : ℕ) : ℝ) := by
      rw [htens]; ring
    have hrel : relTension (halfDeadAlloc r) = 2 := by
      unfold relTension
      rw [htens]
      have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2r_ne]
    exact ⟨halloc, htens, hexcess, hrel⟩

end
end
end Paper.Chapters.Ch08_Uncertainty.BernsteinDirichletGate
