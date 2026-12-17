module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.SpectralFilter.BandFilterPrimitives
public import Paper.Library.SpectralFilter.FinitePoolStopband
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch11_SpectralFilterFlatMinima.FourQuadrantFilterLaw

Monograph Chapter 11 theorems on the dual-frequency `(s, r)` dynamic filter law and multi-point
diffusion ASGD:
1. `theorem_4_1_four_quadrant_dual_frequency_filter`: Simultaneous four-quadrant dynamic filter
   equations on the 2D parameter-stage `×` Kronecker-data-frequency grid `(s, r)` at active
   stage `s₀ : Fin K` inside the local `U s₀.castSucc` tube of radius `δ_tube`.
2. `theorem_4_3_asgd_multipoint_diffusion_and_scale_relative_pinch`: Centered multi-point cloud
   curvature smoothing, delayed ASGD negative damping, and homogeneous `ReLU` scale-relative cloud
   invariance.
-/

namespace Paper.Chapters.Ch11_SpectralFilterFlatMinima.FourQuadrantFilterLaw

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.SpectralFilter.BandFilterPrimitives
open Paper.Library.SpectralFilter.FinitePoolStopband
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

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

/-- **Theorem 4.3 (Multi-Point Diffusion ASGD, Delayed Negative Damping & Scale-Relative Pinch)**:
1. Centered multi-point cloud averaging eliminates 1st-order drift and adds exact curvature penalty.
2. Naive delayed ASGD amplifies eigenmodes by `1 + η * τ * lam > 1`.
3. Homogeneous `ReLU` scale-relative cloud perturbations preserve signal-to-noise ratio in `R`. -/
theorem theorem_4_3_asgd_multipoint_diffusion_and_scale_relative_pinch
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    (∀ (H : E →ₗ[ℝ] E) (b θ : E) {M : ℕ}, 1 ≤ M →
      (∀ u v : E, inner ℝ u (H v) = inner ℝ (H u) v) →
      ∀ (δ : Fin M → E), (∑ m : Fin M, δ m = 0) →
      (1 / (M : ℝ)) * (∑ m : Fin M, quadLoss H b (θ + δ m)) =
        quadLoss H b θ + (1 / (2 * (M : ℝ))) * (∑ m : Fin M, inner ℝ (δ m) (H (δ m)))) ∧
    (∀ (H : E →ₗ[ℝ] E) (b θ : E) {η τ lam : ℝ}, 0 < η → 0 < τ → 0 < lam →
      H (H θ - b) = lam • (H θ - b) →
      H (θ + (η * τ) • (H θ - b)) - b = (1 + η * τ * lam) • (H θ - b) ∧
      1 < 1 + η * τ * lam) ∧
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
end Paper.Chapters.Ch11_SpectralFilterFlatMinima.FourQuadrantFilterLaw
