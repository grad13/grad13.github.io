module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.JetFiltration.PitchforkNormalForm — Quadratic-Jet Pitchfork Step Primitives

Reusable definition and single-step invariance / contraction helpers for the quadratic-jet
normal form gradient-descent step `r_{t+1} = r_t + η μ_B r_t (1 - r_t² / (r*)²)`.
The full trajectory theorem is proved in `Paper.Chapters.Ch03_SingularFiltration.PitchforkNormalForm`.
-/

namespace Paper.Library.JetFiltration.PitchforkNormalForm

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Exact gradient-descent step on the quadratic-jet normal form `Φ(r) = Φ₀ + (1 / 2) r² q`. -/
def pitchforkStep (η μ_B r_star r : ℝ) : ℝ :=
  r + η * μ_B * r * (1 - r ^ 2 / r_star ^ 2)

/-- Single-step non-overshoot monotonicity on `(0, r_star]` under `η * μ_B ≤ 1 / 2`. -/
lemma pitchforkStep_invariant
    {η μ_B r_star x : ℝ} (hη : 0 < η) (hμ : 0 < μ_B) (hrs : 0 < r_star)
    (hstep : η * μ_B ≤ 1 / 2) (hx : 0 < x) (hxr : x ≤ r_star) :
    0 < pitchforkStep η μ_B r_star x ∧
    x ≤ pitchforkStep η μ_B r_star x ∧
    pitchforkStep η μ_B r_star x ≤ r_star := by
  have hrs2 : 0 < r_star ^ 2 := sq_pos_of_pos hrs
  have hημ : 0 < η * μ_B := mul_pos hη hμ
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

/-- Single-step local linear contraction on `[r_star / 2, r_star]`. -/
lemma pitchforkStep_local_contraction
    {η μ_B r_star x : ℝ} (hη : 0 < η) (hμ : 0 < μ_B) (hrs : 0 < r_star)
    (hxlo : r_star / 2 ≤ x) (hxhi : x ≤ r_star) :
    r_star - pitchforkStep η μ_B r_star x ≤ (1 - (3 / 4) * η * μ_B) * (r_star - x) := by
  have hrs2 : 0 < r_star ^ 2 := sq_pos_of_pos hrs
  have hημ : 0 < η * μ_B := mul_pos hη hμ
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

end
end
end Paper.Library.JetFiltration.PitchforkNormalForm
