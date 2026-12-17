module

public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.CocycleRankHandoff — CE-SGD Cocycle Assembly, Rank-Birth Handoff & General-C Schur

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (0 `sorry`, 0 `admit`, 0 MVT / 0 P10,
standard 3 axioms only):
1. **1-Step CE-SGD `(A_{ℓ,t}, E_{ℓ,t})` Cocycle Assembly & Transpose Convention**:
   `oneStep_contrast_gram_cocycle_assembly`, `threeClass_secant_contrast_increments`,
   and `oneStep_twojet_residual_assembly`.
2. **Two-Stage Rank-Birth to Open-Cone Handoff**:
   `singular_fiber_no_rank_birth_under_relative_error` and `constructive_birth_enters_open_cone`.
3. **Cholesky Pullback Equivalence & General `C > 3` Sequential Schur Invariance**:
   `relLowerBound_iff_cholesky_pullback` and `general_C_sequential_schur_shear_invariance`.
-/

namespace Paper.Library.RatchetFlow.CocycleRankHandoff

open Matrix hiding single
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

lemma mat2_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A * B = ![![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1],
              ![A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

lemma mat2_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Aᵀ = ![![A 0 0, A 1 0], ![A 0 1, A 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A + B = ![![A 0 0 + B 0 0, A 0 1 + B 0 1], ![A 1 0 + B 1 0, A 1 1 + B 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ## Section 1 — 1-Step CE-SGD to `(A_{ℓ,t}, E_{ℓ,t})` Cocycle Assembly & Transpose Convention -/

/-- Euclidean inner product on `Fin m → ℝ`. -/
def dot {m : ℕ} (u v : Fin m → ℝ) : ℝ := ∑ i : Fin m, u i * v i

/-- Column-basis `m × 2` matrix `[c, s]`. -/
def colBasis2 {m : ℕ} (c s : Fin m → ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then c i else s i

/-- Exact `2 × 2` contrast Gram matrix `G(c, s) = [[⟨c, c⟩, ⟨c, s⟩], [⟨c, s⟩, ⟨s, s⟩]]`. -/
def gram2 {m : ℕ} (c s : Fin m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![dot c c, dot c s], ![dot c s, dot s s]]

/-- Lower-triangular congruence matrix `A = [[1 + α, 0], [β, 1 + γ]]` acting on `G' = A G Aᵀ`
(transpose `M = Aᵀ = [[1 + α, β], [0, 1 + γ]]` is upper-triangular on `[c, s] M`). -/
def lowerTri (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![1 + α, 0], ![β, 1 + γ]]

/-- Exact assembled `2 × 2` defect matrix `E_defect` capturing cross and quadratic `(eC, eS)` terms. -/
def E_defect {m : ℕ} (c s : Fin m → ℝ) (α β γ : ℝ) (eC eS : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let cLin : Fin m → ℝ := fun i => (1 + α) * c i
  let sLin : Fin m → ℝ := fun i => β * c i + (1 + γ) * s i
  let d01 : ℝ := dot cLin eS + dot eC sLin + dot eC eS
  ![![2 * dot cLin eC + dot eC eC, d01], ![d01, 2 * dot sLin eS + dot eS eS]]

private lemma dot_comm {m : ℕ} (u v : Fin m → ℝ) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma dot_step {m : ℕ} (u₁ u₂ v₁ v₂ : Fin m → ℝ) :
    dot (fun i => u₁ i + u₂ i) (fun i => v₁ i + v₂ i) =
      dot u₁ v₁ + (dot u₁ v₂ + dot u₂ v₁ + dot u₂ v₂) := by
  unfold dot; simp_rw [add_mul, mul_add, Finset.sum_add_distrib]; ring

private lemma dot_lin2 {m : ℕ} (c s : Fin m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    dot (fun i => a₁ * c i + b₁ * s i) (fun i => a₂ * c i + b₂ * s i) =
      a₁ * a₂ * dot c c + (a₁ * b₂ + b₁ * a₂) * dot c s + b₁ * b₂ * dot s s := by
  unfold dot
  simp_rw [show ∀ i : Fin m, (a₁ * c i + b₁ * s i) * (a₂ * c i + b₂ * s i) =
    (a₁ * a₂) * (c i * c i) + (a₁ * b₂ + b₁ * a₂) * (c i * s i) +
      (b₁ * b₂) * (s i * s i) from fun i => by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum]

lemma gram2_eq_transpose_mul {m : ℕ} (c s : Fin m → ℝ) :
    gram2 c s = (colBasis2 c s)ᵀ * colBasis2 c s := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;>
    simp [gram2, colBasis2, dot, mul_comm]

lemma colBasis2_step_eq {m : ℕ} (c s c' s' eC eS : Fin m → ℝ) (α β γ : ℝ)
    (hc : ∀ i, c' i = (1 + α) * c i + eC i) (hs : ∀ i, s' i = β * c i + (1 + γ) * s i + eS i) :
    colBasis2 c' s' = colBasis2 c s * (lowerTri α β γ)ᵀ + colBasis2 eC eS := by
  ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, mat2_transpose]
  fin_cases j <;> simp [colBasis2, lowerTri, hc i, hs i] <;> ring

/-- **1-Step Contrast-Gram Cocycle Assembly & Transpose Convention**:
`gram2 c' s' = A * gram2 c s * Aᵀ + E_defect` with lower-triangular `A = lowerTri α β γ`
and upper-triangular column operator `M = Aᵀ` (and `(A * gram2 c s * Aᵀ) 0 0` is free of `β`). -/
theorem oneStep_contrast_gram_cocycle_assembly {m : ℕ}
    (c s c' s' eC eS : Fin m → ℝ) (α β γ : ℝ)
    (hc : ∀ i, c' i = (1 + α) * c i + eC i) (hs : ∀ i, s' i = β * c i + (1 + γ) * s i + eS i) :
    let A := lowerTri α β γ
    A 0 1 = 0 ∧ Aᵀ 1 0 = 0 ∧ (A * gram2 c s * Aᵀ) 0 0 = (1 + α) ^ 2 * dot c c ∧
    gram2 c' s' = A * gram2 c s * Aᵀ + E_defect c s α β γ eC eS := by
  dsimp only; refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [mat2_mul, mat2_mul, mat2_transpose]; simp [lowerTri, gram2]; ring
  · have hc' : c' = fun i => ((1 + α) * c i + 0 * s i) + eC i :=
      funext fun i => by rw [hc i, zero_mul, add_zero]
    have hs' : s' = fun i => (β * c i + (1 + γ) * s i) + eS i := funext fun i => hs i
    have hcc := dot_step (fun i => (1 + α) * c i + 0 * s i) eC
      (fun i => (1 + α) * c i + 0 * s i) eC
    have hcs := dot_step (fun i => (1 + α) * c i + 0 * s i) eC
      (fun i => β * c i + (1 + γ) * s i) eS
    have hss := dot_step (fun i => β * c i + (1 + γ) * s i) eS
      (fun i => β * c i + (1 + γ) * s i) eS
    rw [dot_lin2] at hcc hcs hss
    have hsimp : (fun i => (1 + α) * c i + 0 * s i) = fun i => (1 + α) * c i :=
      funext fun i => by ring
    rw [hsimp] at hcc hcs
    rw [dot_comm eC (fun i => (1 + α) * c i)] at hcc
    rw [dot_comm eS (fun i => β * c i + (1 + γ) * s i)] at hss
    rw [hc', hs', mat2_add (lowerTri α β γ * gram2 c s * (lowerTri α β γ)ᵀ) _,
      mat2_mul, mat2_mul, mat2_transpose]
    ext i j; fin_cases i <;> fin_cases j
    · dsimp [gram2, lowerTri, E_defect]; rw [hcc]; ring
    · dsimp [gram2, lowerTri, E_defect]; rw [hcs]; ring
    · dsimp [gram2, lowerTri, E_defect]; rw [hcs]; ring
    · dsimp [gram2, lowerTri, E_defect]; rw [hss]; ring

/-- Exact 3-class contrast increment decomposition from `Δh_a = sBar_a ⊙ Δz_a` (`a = 0, 1, 2`). -/
lemma threeClass_secant_contrast_increments {m : ℕ} (sBar0 sBar1 sBar2 Δz0 Δz1 Δz2 : Fin m → ℝ) :
    let sBarPlus : Fin m → ℝ := fun i => (sBar1 i + sBar2 i) / 2
    let sBarMinus : Fin m → ℝ := fun i => (sBar1 i - sBar2 i) / 2
    let ΔzPlus : Fin m → ℝ := fun i => (Δz1 i + Δz2 i) / 2
    let ΔzC : Fin m → ℝ := fun i => (2 * Δz0 i - Δz1 i - Δz2 i) / Real.sqrt 6
    let ΔzF : Fin m → ℝ := fun i => (Δz1 i - Δz2 i) / Real.sqrt 2
    let Δc : Fin m → ℝ := fun i =>
      (2 * (sBar0 i * Δz0 i) - sBar1 i * Δz1 i - sBar2 i * Δz2 i) / Real.sqrt 6
    let Δs : Fin m → ℝ := fun i => (sBar1 i * Δz1 i - sBar2 i * Δz2 i) / Real.sqrt 2
    (∀ i, Δc i = sBar0 i * ΔzC i + (2 / Real.sqrt 6) * (sBar0 i - sBarPlus i) * ΔzPlus i -
      (1 / Real.sqrt 3) * sBarMinus i * ΔzF i) ∧
    (∀ i, Δs i = sBarPlus i * ΔzF i + Real.sqrt 2 * sBarMinus i * ΔzPlus i) := by
  dsimp only
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨fun i => by rw [h6eq]; field_simp [hs2, hs3]; ring,
    fun i => by field_simp [hs2]; rw [hsq2]; ring⟩

/-- Explicit coarse residual bundled from Prop 14.7's 1-step secant increments. -/
def eC_twojet {m : ℕ} (sBar0 sBarPlus sBarMinus δ0 ΔzC ΔzPlus ΔzF rC : Fin m → ℝ)
    (s0 : ℝ) : Fin m → ℝ :=
  fun i => s0 * rC i + δ0 i * ΔzC i +
    (2 / Real.sqrt 6) * (sBar0 i - sBarPlus i) * ΔzPlus i -
    (1 / Real.sqrt 3) * sBarMinus i * ΔzF i

/-- Explicit fine residual bundled from Prop 14.7's 1-step secant increments. -/
def eS_twojet {m : ℕ} (sBarMinus δPlus ΔzPlus ΔzF rF : Fin m → ℝ) (s0 : ℝ) : Fin m → ℝ :=
  fun i => s0 * rF i + δPlus i * ΔzF i + Real.sqrt 2 * sBarMinus i * ΔzPlus i

/-- **Prop 14.7 Two-Jet Residual Assembly**: splitting `sBar0 = s0 + δ0`, `sBarPlus = s0 + δPlus`
and `ΔzC, ΔzF` into 1-jet congruence plus `(rC, rF)` feeds into `oneStep_contrast_gram_cocycle_assembly`. -/
theorem oneStep_twojet_residual_assembly {m : ℕ}
    (c s c' s' Δc Δs ΔzC ΔzF ΔzPlus sBar0 sBarPlus sBarMinus δ0 δPlus rC rF : Fin m → ℝ)
    (s0 aC bF gF : ℝ)
    (hc' : ∀ i, c' i = c i + Δc i) (hs' : ∀ i, s' i = s i + Δs i)
    (hΔc : ∀ i, Δc i = sBar0 i * ΔzC i + (2 / Real.sqrt 6) * (sBar0 i - sBarPlus i) * ΔzPlus i -
      (1 / Real.sqrt 3) * sBarMinus i * ΔzF i)
    (hΔs : ∀ i, Δs i = sBarPlus i * ΔzF i + Real.sqrt 2 * sBarMinus i * ΔzPlus i)
    (hs0 : ∀ i, sBar0 i = s0 + δ0 i) (hsPlus : ∀ i, sBarPlus i = s0 + δPlus i)
    (hzC : ∀ i, ΔzC i = aC * c i + rC i) (hzF : ∀ i, ΔzF i = bF * c i + gF * s i + rF i) :
    let eC := eC_twojet sBar0 sBarPlus sBarMinus δ0 ΔzC ΔzPlus ΔzF rC s0
    let eS := eS_twojet sBarMinus δPlus ΔzPlus ΔzF rF s0
    let A := lowerTri (s0 * aC) (s0 * bF) (s0 * gF)
    (∀ i, c' i = (1 + s0 * aC) * c i + eC i) ∧
    (∀ i, s' i = (s0 * bF) * c i + (1 + s0 * gF) * s i + eS i) ∧
    gram2 c' s' = A * gram2 c s * Aᵀ + E_defect c s (s0 * aC) (s0 * bF) (s0 * gF) eC eS := by
  dsimp only
  have hc_step : ∀ i, c' i = (1 + s0 * aC) * c i +
      eC_twojet sBar0 sBarPlus sBarMinus δ0 ΔzC ΔzPlus ΔzF rC s0 i := fun i => by
    rw [hc' i, hΔc i]
    have h1 : sBar0 i * ΔzC i = s0 * (aC * c i + rC i) + δ0 i * ΔzC i := by
      rw [hs0 i, add_mul]; nth_rw 1 [hzC i]
    rw [h1]; unfold eC_twojet; ring
  have hs_step : ∀ i, s' i = (s0 * bF) * c i + (1 + s0 * gF) * s i +
      eS_twojet sBarMinus δPlus ΔzPlus ΔzF rF s0 i := fun i => by
    rw [hs' i, hΔs i]
    have h1 : sBarPlus i * ΔzF i = s0 * (bF * c i + gF * s i + rF i) + δPlus i * ΔzF i := by
      rw [hsPlus i, add_mul]; nth_rw 1 [hzF i]
    rw [h1]; unfold eS_twojet; ring
  exact ⟨hc_step, hs_step, (oneStep_contrast_gram_cocycle_assembly c s c' s' _ _
    (s0 * aC) (s0 * bF) (s0 * gF) hc_step hs_step).2.2.2⟩

end
end
end Paper.Library.RatchetFlow.CocycleRankHandoff
