module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

/-!
# `Paper.Library.BareRandomInit.Closure.QuadrantHealing` — Derivative-Free Quadrant-Healing Monotonicity

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus/limits/`MeasureTheory`,
`0` concrete activation tokens) proof of derivative-free all-neuron quadrant-healing monotonicity
(`OrderKJetMotherWavelet.quadrant_healing_simultaneous_step_mono`) across all `(M2)` mother
wavelets.
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Closure.QuadrantHealing

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

noncomputable section
set_option autoImplicit false

/-- Odd symmetric wavelet contrast `Φ_W(z_2, u) = W.σ(z_2 + u) - W.σ(z_2 - u)`. -/
def symWaveletContrast (W : OrderKJetMotherWavelet) (z_2 u : ℝ) : ℝ :=
  W.σ (z_2 + u) - W.σ (z_2 - u)

private lemma symWaveletContrast_neg (W : OrderKJetMotherWavelet) (z_2 u : ℝ) :
    symWaveletContrast W z_2 (-u) = -symWaveletContrast W z_2 u := by
  unfold symWaveletContrast; ring_nf

private lemma symWaveletContrast_mono (W : OrderKJetMotherWavelet) (z_2 : ℝ) {u₁ u₂ : ℝ}
    (h : u₁ ≤ u₂) : symWaveletContrast W z_2 u₁ ≤ symWaveletContrast W z_2 u₂ := by
  unfold symWaveletContrast
  linarith [W.hσ_mono (z_2 + u₁) (z_2 + u₂) (by linarith),
    W.hσ_mono (z_2 - u₂) (z_2 - u₁) (by linarith)]

private lemma symWaveletContrast_nonneg (W : OrderKJetMotherWavelet) (z_2 : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ symWaveletContrast W z_2 u := by
  have h0 : symWaveletContrast W z_2 0 = 0 := by unfold symWaveletContrast; ring_nf
  linarith [symWaveletContrast_mono W z_2 hu]

private lemma symWaveletContrast_le_two_lip (W : OrderKJetMotherWavelet) (z_2 : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : symWaveletContrast W z_2 u ≤ 2 * W.L_σ * u := by
  have hl := W.hσ_lip (z_2 + u) (z_2 - u)
  have h2u : |2 * u| = 2 * u := abs_of_nonneg (by linarith)
  rw [show (z_2 + u) - (z_2 - u) = 2 * u by ring, h2u] at hl
  exact (le_abs_self _).trans (hl.trans_eq (by ring))

private lemma quadrant_healing_pos_u (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {η q c_2 B_max u w s : ℝ} (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc2 : 0 ≤ c_2) (hs0 : 0 ≤ s) (hs1 : s ≤ B_max)
    (hceil : 2 * η ^ 2 * c_2 * W.L_σ * B_max ≤ 1) (hu : 0 ≤ u) :
    w * symWaveletContrast W z_2 u ≤
      (w + η * q * c_2 * symWaveletContrast W z_2 u) *
        symWaveletContrast W z_2 (u + η * q * s * w) := by
  set u' := u + η * q * s * w; set w' := w + η * q * c_2 * symWaveletContrast W z_2 u
  set φ := symWaveletContrast W z_2 u
  have hφ_nn : 0 ≤ φ := symWaveletContrast_nonneg W z_2 hu
  rcases le_or_gt 0 w with hw | hw
  · have hu_le : u ≤ u' := le_add_of_nonneg_right (by positivity)
    have hw_le : w ≤ w' := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul hw_le (symWaveletContrast_mono W z_2 hu_le) hφ_nn (hw.trans hw_le)
  · set b := -w; have hb_pos : 0 < b := neg_pos.mpr hw
    have hlhs : w * φ = -(b * φ) := by dsimp [b]; ring
    have hlhs_np : w * φ ≤ 0 := by rw [hlhs]; linarith [mul_nonneg hb_pos.le hφ_nn]
    rcases le_or_gt 0 u' with hu' | hu'
    · have hφ'_nn : 0 ≤ symWaveletContrast W z_2 u' := symWaveletContrast_nonneg W z_2 hu'
      rcases le_or_gt 0 w' with hw' | hw'
      · exact hlhs_np.trans (mul_nonneg hw' hφ'_nn)
      · have hu'_le : u' ≤ u := by
          dsimp [u']; have : η * q * s * w = -(η * q * s * b) := by dsimp [b]; ring
          linarith [show 0 ≤ η * q * s * b by positivity]
        have hnw'_le : -w' ≤ b := by
          dsimp [w', b]; linarith [show 0 ≤ η * q * c_2 * symWaveletContrast W z_2 u by positivity]
        have hm := mul_le_mul hnw'_le (symWaveletContrast_mono W z_2 hu'_le) hφ'_nn hb_pos.le
        rw [neg_mul] at hm
        rw [hlhs]; linarith
    · rcases le_or_gt w' 0 with hw' | hw'
      · have hrew : w' * symWaveletContrast W z_2 u' = (-w') * symWaveletContrast W z_2 (-u') := by
          rw [symWaveletContrast_neg]; ring
        have hnw' : 0 ≤ -w' := by linarith
        have hnu' : 0 ≤ -u' := by linarith
        exact hlhs_np.trans (by rw [hrew]; exact mul_nonneg hnw' (symWaveletContrast_nonneg W z_2 hnu'))
      · exfalso
        have hqs_le : q * s ≤ B_max := by nlinarith [hs1.trans' hs0]
        have hu_lt : u < η * B_max * b := by
          have h1 : u < η * (q * s) * b := by
            have heq : η * (q * s) * b = -(η * q * s * w) := by dsimp [b]; ring
            dsimp [u'] at hu'; linarith
          have h2 := mul_le_mul_of_nonneg_left hqs_le (mul_nonneg hη hb_pos.le)
          linarith [show η * b * (q * s) = η * (q * s) * b by ring,
            show η * b * B_max = η * B_max * b by ring]
        have hb_lt : b < 2 * η * c_2 * W.L_σ * u := by
          have h1 : b < η * q * c_2 * φ := by dsimp [w'] at hw'; dsimp [b, φ]; linarith
          have h2 : η * q * c_2 * φ ≤ 2 * η * c_2 * W.L_σ * u :=
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hη) hc2)
              (symWaveletContrast_le_two_lip W z_2 hu) hφ_nn (by positivity)).trans_eq (by ring)
          linarith
        have hm := mul_le_mul_of_nonneg_left hu_lt.le
          (by have := W.hL_pos; positivity : 0 ≤ 2 * η * c_2 * W.L_σ)
        linarith [mul_le_mul_of_nonneg_right hceil hb_pos.le,
          show 2 * η * c_2 * W.L_σ * (η * B_max * b) = (2 * η ^ 2 * c_2 * W.L_σ * B_max) * b by ring]

/-- **Derivative-Free All-Neuron Quadrant-Healing Monotonicity** across all `(M2)` wavelets. -/
theorem OrderKJetMotherWavelet.quadrant_healing_simultaneous_step_mono
    (W : OrderKJetMotherWavelet) (z_2 : ℝ) {η q c_2 B_max : ℝ}
    (hη : 0 ≤ η) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc2 : 0 ≤ c_2) (hS : 0 ≤ B_max)
    (hceil : 2 * η ^ 2 * c_2 * W.L_σ * B_max ≤ 1) :
    (∀ (u w s : ℝ), 0 ≤ s → s ≤ B_max →
      w * symWaveletContrast W z_2 u ≤
        (w + η * q * c_2 * symWaveletContrast W z_2 u) *
          symWaveletContrast W z_2 (u + η * q * s * w)) ∧
    (∀ {m : ℕ} (u w s : Fin m → ℝ), (∀ i : Fin m, 0 ≤ s i ∧ s i ≤ B_max) →
      (∑ i : Fin m, w i * symWaveletContrast W z_2 (u i) ≤
        ∑ i : Fin m, (w i + η * q * c_2 * symWaveletContrast W z_2 (u i)) *
          symWaveletContrast W z_2 (u i + η * q * s i * w i)) ∧
      (∀ i₀ : Fin m, W.h ≤ u i₀ → 0 ≤ w i₀ →
        (∑ i : Fin m, w i * symWaveletContrast W z_2 (u i)) +
          η * q * c_2 * (symWaveletContrast W z_2 W.h) ^ 2 ≤
        ∑ i : Fin m, (w i + η * q * c_2 * symWaveletContrast W z_2 (u i)) *
          symWaveletContrast W z_2 (u i + η * q * s i * w i))) := by
  have _ := hS
  have hone : ∀ (u w s : ℝ), 0 ≤ s → s ≤ B_max →
      w * symWaveletContrast W z_2 u ≤
        (w + η * q * c_2 * symWaveletContrast W z_2 u) *
          symWaveletContrast W z_2 (u + η * q * s * w) := fun u w s hs0 hs1 => by
    rcases le_or_gt 0 u with hu | hu
    · exact quadrant_healing_pos_u W z_2 hη hq0 hq1 hc2 hs0 hs1 hceil hu
    · have hneg := quadrant_healing_pos_u W z_2 hη hq0 hq1 hc2 hs0 hs1 hceil (w := -w) (u := -u) (by linarith)
      rw [symWaveletContrast_neg, show -u + η * q * s * -w = -(u + η * q * s * w) by ring,
        symWaveletContrast_neg] at hneg
      calc w * symWaveletContrast W z_2 u
          = (-w) * -symWaveletContrast W z_2 u := by ring
        _ ≤ (-w + η * q * c_2 * -symWaveletContrast W z_2 u) *
              -symWaveletContrast W z_2 (u + η * q * s * w) := hneg
        _ = (w + η * q * c_2 * symWaveletContrast W z_2 u) *
              symWaveletContrast W z_2 (u + η * q * s * w) := by ring
  refine ⟨hone, fun {m} u w s hs => ⟨Finset.sum_le_sum fun i _ => hone (u i) (w i) (s i) (hs i).1 (hs i).2, ?_⟩⟩
  intro i₀ hui₀ hwi₀
  rw [← Finset.add_sum_erase Finset.univ (fun i => w i * symWaveletContrast W z_2 (u i)) (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i =>
      (w i + η * q * c_2 * symWaveletContrast W z_2 (u i)) *
        symWaveletContrast W z_2 (u i + η * q * s i * w i)) (Finset.mem_univ i₀)]
  have hrest := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i₀) =>
    hone (u i) (w i) (s i) (hs i).1 (hs i).2
  have hφh_nn : 0 ≤ symWaveletContrast W z_2 W.h := symWaveletContrast_nonneg W z_2 W.hh_pos.le
  have hφ0_ge : symWaveletContrast W z_2 W.h ≤ symWaveletContrast W z_2 (u i₀) :=
    symWaveletContrast_mono W z_2 hui₀
  have hφ'_ge : symWaveletContrast W z_2 (u i₀) ≤
      symWaveletContrast W z_2 (u i₀ + η * q * s i₀ * w i₀) :=
    symWaveletContrast_mono W z_2 (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (mul_nonneg hη hq0) (hs i₀).1) hwi₀))
  have hw'_nn : 0 ≤ w i₀ + η * q * c_2 * symWaveletContrast W z_2 (u i₀) :=
    add_nonneg hwi₀ (mul_nonneg (mul_nonneg (mul_nonneg hη hq0) hc2) (hφh_nn.trans hφ0_ge))
  have hterm : w i₀ * symWaveletContrast W z_2 (u i₀) +
      η * q * c_2 * (symWaveletContrast W z_2 W.h) ^ 2 ≤
      (w i₀ + η * q * c_2 * symWaveletContrast W z_2 (u i₀)) *
        symWaveletContrast W z_2 (u i₀ + η * q * s i₀ * w i₀) := by
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφh_nn hφ0_ge 2)
      (mul_nonneg (mul_nonneg hη hq0) hc2)
    have hmul := mul_le_mul_of_nonneg_left hφ'_ge hw'_nn
    linarith [show (w i₀ + η * q * c_2 * symWaveletContrast W z_2 (u i₀)) *
        symWaveletContrast W z_2 (u i₀) =
      w i₀ * symWaveletContrast W z_2 (u i₀) +
        η * q * c_2 * (symWaveletContrast W z_2 (u i₀)) ^ 2 by ring]
  linarith [hrest, hterm]

end
end Paper.Library.BareRandomInit.Closure.QuadrantHealing
