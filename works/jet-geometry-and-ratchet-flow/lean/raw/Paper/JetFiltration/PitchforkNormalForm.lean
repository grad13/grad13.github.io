module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.JetFiltration.PitchforkNormalForm — Quadratic-Jet Normal Form Pitchfork Gradient Descent

Formalizes the end-to-end gradient-descent dynamics on the quadratic-jet normal form
`Φ(r) = Φ₀ + (1 / 2) r² q` (`q ⊥ im DΦ₀`) with squared loss `ℓ(y) = (1 / 2) ‖y - y*‖²`,
where `μ_B = -⟨Φ₀ - y*, q⟩ > 0` and `(r*)² = 2 μ_B / ‖q‖²`:
`r_{t+1} = r_t + η μ_B r_t (1 - r_t² / (r*)²)`.
-/

namespace Paper.JetFiltration.PitchforkNormalForm

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Exact gradient-descent step on the quadratic-jet normal form `Φ(r) = Φ₀ + (1 / 2) r² q`. -/
def pitchforkStep (η μ_B r_star r : ℝ) : ℝ :=
  r + η * μ_B * r * (1 - r ^ 2 / r_star ^ 2)

/-- **Theorem 2.2b (End-to-End Pitchfork GD on the Quadratic-Jet Normal Form)**:
For `η > 0`, `μ_B > 0`, `r_star > 0` with `η * μ_B ≤ 1 / 2`, along
`r (t + 1) = pitchforkStep η μ_B r_star (r t)`:
1. **Non-overshoot monotonic invariance**: if `0 < r 0 ≤ r_star`, then `0 < r t`,
   `r t ≤ r (t + 1)`, and `r t ≤ r_star` for all `t : ℕ`.
2. **Phase I Part B escape rate**: whenever `0 < r t ≤ r_esc < r_star`,
   `(1 + η * μ_B * (1 - r_esc ^ 2 / r_star ^ 2)) * r t ≤ r (t + 1)`.
3. **Exact equilibrium and Part A curvature at `r_star`**: `pitchforkStep η μ_B r_star r_star = r_star`,
   and the loss-gradient derivative `-μ_B * (1 - 3 * r_star ^ 2 / r_star ^ 2)` equals `2 * μ_B > 0`.
4. **Sharp local linear convergence for `r 0 ≥ r_star / 2`**: if `r_star / 2 ≤ r 0 ≤ r_star`, then
   `|r t - r_star| ≤ (1 - (3 / 4) * η * μ_B) ^ t * |r 0 - r_star|` for all `t : ℕ`. -/
theorem theorem_2_2b_pitchfork_normal_form_gd
    {η μ_B r_star : ℝ} (hη : 0 < η) (hμ : 0 < μ_B) (hrs : 0 < r_star)
    (hstep : η * μ_B ≤ 1 / 2) :
    (∀ (r : ℕ → ℝ), (∀ t, r (t + 1) = pitchforkStep η μ_B r_star (r t)) →
      0 < r 0 → r 0 ≤ r_star →
      ∀ t, 0 < r t ∧ r t ≤ r (t + 1) ∧ r t ≤ r_star) ∧
    (∀ (r_esc r : ℝ), 0 < r → r ≤ r_esc → r_esc < r_star →
      (1 + η * μ_B * (1 - r_esc ^ 2 / r_star ^ 2)) * r ≤ pitchforkStep η μ_B r_star r) ∧
    (pitchforkStep η μ_B r_star r_star = r_star ∧
      -μ_B * (1 - 3 * r_star ^ 2 / r_star ^ 2) = 2 * μ_B) ∧
    (∀ (r : ℕ → ℝ), (∀ t, r (t + 1) = pitchforkStep η μ_B r_star (r t)) →
      r_star / 2 ≤ r 0 → r 0 ≤ r_star →
      ∀ t, |r t - r_star| ≤ (1 - (3 / 4) * η * μ_B) ^ t * |r 0 - r_star|) := by
  have hrs2 : 0 < r_star ^ 2 := sq_pos_of_pos hrs
  have hημ : 0 < η * μ_B := mul_pos hη hμ
  have hinv_step : ∀ x : ℝ, 0 < x → x ≤ r_star →
      0 < pitchforkStep η μ_B r_star x ∧
      x ≤ pitchforkStep η μ_B r_star x ∧
      pitchforkStep η μ_B r_star x ≤ r_star := by
    intro x hx hxr
    have hx2 : x ^ 2 ≤ r_star ^ 2 := by nlinarith
    have hfrac : x ^ 2 / r_star ^ 2 ≤ 1 := (div_le_one hrs2).mpr hx2
    have hinc : 0 ≤ η * μ_B * x * (1 - x ^ 2 / r_star ^ 2) :=
      mul_nonneg (mul_nonneg hημ.le hx.le) (by linarith)
    have hge : x ≤ pitchforkStep η μ_B r_star x := by
      unfold pitchforkStep; linarith
    have hpos : 0 < pitchforkStep η μ_B r_star x := lt_of_lt_of_le hx hge
    have hle : pitchforkStep η μ_B r_star x ≤ r_star := by
      unfold pitchforkStep
      have hfactor : 1 - x ^ 2 / r_star ^ 2 = (r_star - x) * (r_star + x) / r_star ^ 2 := by
        field_simp [hrs2.ne']; ring
      have hprod : x * (r_star + x) ≤ 2 * r_star ^ 2 := by nlinarith
      have hbound : x * (1 - x ^ 2 / r_star ^ 2) ≤ 2 * (r_star - x) := by
        rw [hfactor]
        have h1 : x * ((r_star - x) * (r_star + x) / r_star ^ 2) =
            (r_star - x) * (x * (r_star + x)) / r_star ^ 2 := by ring
        rw [h1, div_le_iff₀ hrs2]
        nlinarith
      have hmul : η * μ_B * (x * (1 - x ^ 2 / r_star ^ 2)) ≤ (1 / 2) * (2 * (r_star - x)) := by
        have hnn : 0 ≤ x * (1 - x ^ 2 / r_star ^ 2) := mul_nonneg hx.le (by linarith)
        nlinarith
      nlinarith
    exact ⟨hpos, hge, hle⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hrec hr0 hrle
    have hpair : ∀ t, 0 < r t ∧ r t ≤ r_star := by
      intro t
      induction t with
      | zero => exact ⟨hr0, hrle⟩
      | succ k ih =>
        rw [hrec k]
        exact ⟨(hinv_step (r k) ih.1 ih.2).1, (hinv_step (r k) ih.1 ih.2).2.2⟩
    intro t
    have ht := hpair t
    exact ⟨ht.1, by rw [hrec t]; exact (hinv_step (r t) ht.1 ht.2).2.1, ht.2⟩
  · intro r_esc r hr hre hlt
    unfold pitchforkStep
    have hsq : r ^ 2 ≤ r_esc ^ 2 := by nlinarith
    have hdiv : r ^ 2 / r_star ^ 2 ≤ r_esc ^ 2 / r_star ^ 2 :=
      div_le_div_of_nonneg_right hsq hrs2.le
    have hcoeff : 0 ≤ η * μ_B * r := mul_nonneg hημ.le hr.le
    nlinarith
  · constructor
    · unfold pitchforkStep
      rw [div_self hrs2.ne', sub_self, mul_zero, add_zero]
    · have : 3 * r_star ^ 2 / r_star ^ 2 = 3 := by field_simp [hrs2.ne']
      rw [this]; ring
  · intro r hrec hlo hrle
    have hbounds : ∀ t, r_star / 2 ≤ r t ∧ r t ≤ r_star := by
      intro t
      induction t with
      | zero => exact ⟨hlo, hrle⟩
      | succ k ih =>
        rw [hrec k]
        have hpos_k : 0 < r k := by linarith
        have hst := hinv_step (r k) hpos_k ih.2
        exact ⟨le_trans ih.1 hst.2.1, hst.2.2⟩
    have hstep_contract : ∀ x : ℝ, r_star / 2 ≤ x → x ≤ r_star →
        r_star - pitchforkStep η μ_B r_star x ≤ (1 - (3 / 4) * η * μ_B) * (r_star - x) := by
      intro x hxlo hxhi
      unfold pitchforkStep
      have hfactor : 1 - x ^ 2 / r_star ^ 2 = (r_star - x) * (r_star + x) / r_star ^ 2 := by
        field_simp [hrs2.ne']; ring
      have hprod : (3 / 4) * r_star ^ 2 ≤ x * (r_star + x) := by nlinarith
      have hbound : (3 / 4) * (r_star - x) ≤ x * (1 - x ^ 2 / r_star ^ 2) := by
        rw [hfactor]
        have h1 : x * ((r_star - x) * (r_star + x) / r_star ^ 2) =
            (r_star - x) * (x * (r_star + x)) / r_star ^ 2 := by ring
        rw [h1, le_div_iff₀ hrs2]
        nlinarith
      have hmul : η * μ_B * ((3 / 4) * (r_star - x)) ≤ η * μ_B * (x * (1 - x ^ 2 / r_star ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound hημ.le
      linarith
    have hgap : ∀ t, r_star - r t ≤ (1 - (3 / 4) * η * μ_B) ^ t * (r_star - r 0) := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [hrec k, pow_succ']
        have hk := hbounds k
        have hc_nonneg : 0 ≤ 1 - (3 / 4) * η * μ_B := by linarith
        calc
          r_star - pitchforkStep η μ_B r_star (r k)
              ≤ (1 - (3 / 4) * η * μ_B) * (r_star - r k) := hstep_contract (r k) hk.1 hk.2
          _ ≤ (1 - (3 / 4) * η * μ_B) * ((1 - (3 / 4) * η * μ_B) ^ k * (r_star - r 0)) :=
              mul_le_mul_of_nonneg_left ih hc_nonneg
          _ = (1 - (3 / 4) * η * μ_B) * (1 - (3 / 4) * η * μ_B) ^ k * (r_star - r 0) := by ring
    intro t
    have ht_le : r t ≤ r_star := (hbounds t).2
    rw [abs_of_nonpos (sub_nonpos.mpr ht_le), abs_of_nonpos (sub_nonpos.mpr hrle)]
    simpa [neg_sub] using hgap t

end
end
end Paper.JetFiltration.PitchforkNormalForm
