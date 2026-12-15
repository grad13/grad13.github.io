module

public import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# Paper.MultilayerSGD.MultilayerJetBundle — Universal Dinh-Invariant Mean–Variance Law & Multilayer Jet Bundle

Unifies the two halves of the monograph into a single exact finite-step algebraic spine
(zero `sorry`, zero Taylor remainders, zero `η → 0`, zero P10 calculus axioms):
1. `theorem_15_9_dinh_invariant_interface_mean_variance_law`: exact interface mean–variance
   decomposition `(A1)`, Dinh gauge invariance `(A7)`, 2×2 area law `(A2)` & coherent shear
   dilution `(A3)` (Laplacian valley information accumulating into the mean over frozen variance),
   and simultaneous `L`-layer K-tension AM–GM lower bound `(A6)` (no layerwise time-scale split).
2. `theorem_15_10_multilayer_jet_cascade_and_architectures`: exact pairwise cross-layer 3-jet
   identity `2 * J₃^{cross} = J₂² - ∑ ρ_V² ≤ J₂²`, data-Laplacian distortion split (CNN vs. MLP),
   plain MLP jet ceiling `L ≤ θ / ρ_min`, and ResNet `ε`-perturbation (`O(1)` at `ε = 1 / L`).
-/

namespace Paper.MultilayerSGD.MultilayerJetBundle

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Interface Mean–Variance Primitives & Dinh Gauge Invariance -/

/-- Euclidean inner product `∑ j, u j * v j` on `Fin m → ℝ`. -/
def vecDot {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, u j * v j

/-- Squared Euclidean norm `∑ j, (u j) ^ 2` on `Fin m → ℝ`. -/
def vecSqNorm {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (u j) ^ 2

/-- Squared bivector area `A_V² = ‖h‖² ‖p‖² - ⟨h, p⟩²` of an interface pair `(h, p)`. -/
def interfaceAreaSq {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  vecSqNorm h * vecSqNorm p - (vecDot h p) ^ 2

/-- Variance (dispersion) part `D_V = ‖p - (⟨h, p⟩ / ‖h‖²) h‖²` of `p` orthogonal to `h`. -/
def interfaceDispersion {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  vecSqNorm (fun j => p j - (vecDot h p / vecSqNorm h) * h j)

/-- Dinh-invariant interface tension `τ_V = ‖h‖² ‖p‖² / ⟨h, p⟩² = sec² θ_V`. -/
def interfaceTension {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  vecSqNorm h * vecSqNorm p / (vecDot h p) ^ 2

/-- Interface permeability `p_V = τ_V⁻¹ = ⟨h, p⟩² / (‖h‖² ‖p‖²) = cos² θ_V`. -/
def interfacePermeability {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  (vecDot h p) ^ 2 / (vecSqNorm h * vecSqNorm p)

/-- Variance-to-mean² ratio `tan² θ_V = A_V² / ⟨h, p⟩²`. -/
def interfaceTanSq {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  interfaceAreaSq h p / (vecDot h p) ^ 2

lemma vecSqNorm_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ vecSqNorm u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma vecDot_comm {m : ℕ} (u v : Fin m → ℝ) : vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma vecDot_add_left {m : ℕ} (u₁ u₂ v : Fin m → ℝ) :
    vecDot (fun j => u₁ j + u₂ j) v = vecDot u₁ v + vecDot u₂ v := by
  unfold vecDot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecDot_add_right {m : ℕ} (u v₁ v₂ : Fin m → ℝ) :
    vecDot u (fun j => v₁ j + v₂ j) = vecDot u v₁ + vecDot u v₂ := by
  unfold vecDot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecDot_smul_left {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    vecDot (fun j => c * u j) v = c * vecDot u v := by
  unfold vecDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecDot_smul_right {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    vecDot u (fun j => c * v j) = c * vecDot u v := by
  unfold vecDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecSqNorm_smul {m : ℕ} (c : ℝ) (u : Fin m → ℝ) :
    vecSqNorm (fun j => c * u j) = c ^ 2 * vecSqNorm u := by
  unfold vecSqNorm; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecSqNorm_add {m : ℕ} (u v : Fin m → ℝ) :
    vecSqNorm (fun j => u j + v j) = vecSqNorm u + 2 * vecDot u v + vecSqNorm v := by
  unfold vecSqNorm vecDot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecSqNorm_add_of_orth {m : ℕ} {u v : Fin m → ℝ} (huv : vecDot u v = 0) :
    vecSqNorm (fun j => u j + v j) = vecSqNorm u + vecSqNorm v := by
  rw [vecSqNorm_add, huv]; ring

/-- Exact Cauchy–Schwarz / Lagrange bivector identity: `interfaceAreaSq h p ≥ 0`. -/
lemma interfaceAreaSq_nonneg {m : ℕ} (h p : Fin m → ℝ) : 0 ≤ interfaceAreaSq h p := by
  have hlag : 2 * interfaceAreaSq h p =
      ∑ i : Fin m, ∑ j : Fin m, (h i * p j - h j * p i) ^ 2 := by
    unfold interfaceAreaSq vecSqNorm vecDot
    have h1 :
        ∑ i : Fin m, ∑ j : Fin m, (h i * p j - h j * p i) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (h i) ^ 2 * (p j) ^ 2)
          - 2 * (∑ i : Fin m, ∑ j : Fin m, (h i * p i) * (h j * p j))
          + (∑ i : Fin m, ∑ j : Fin m, (h j) ^ 2 * (p i) ^ 2) := by
      have hpt : ∀ i j : Fin m, (h i * p j - h j * p i) ^ 2 =
          (h i) ^ 2 * (p j) ^ 2 - 2 * ((h i * p i) * (h j * p j)) + (h j) ^ 2 * (p i) ^ 2 :=
        fun i j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((h i * p i) * (h j * p j)) =
          2 * ∑ i : Fin m, ∑ j : Fin m, (h i * p i) * (h j * p j) := by
        simp_rw [← Finset.mul_sum]
      rw [h2]
    rw [h1]
    have hA : ∑ i : Fin m, ∑ j : Fin m, (h i) ^ 2 * (p j) ^ 2 =
        (∑ i : Fin m, (h i) ^ 2) * (∑ j : Fin m, (p j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have hB : ∑ i : Fin m, ∑ j : Fin m, (h j) ^ 2 * (p i) ^ 2 =
        (∑ i : Fin m, (h i) ^ 2) * (∑ j : Fin m, (p j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    have hC : ∑ i : Fin m, ∑ j : Fin m, (h i * p i) * (h j * p j) =
        (∑ i : Fin m, h i * p i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [hA, hB, hC]
    ring
  have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (h i * p j - h j * p i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Exact mean–variance split `(A1)`: `‖p‖² = F² / ‖h‖² + D_V` and `A_V² = ‖h‖² D_V`. -/
lemma interface_mean_variance_split {m : ℕ} (h p : Fin m → ℝ) (hh : 0 < vecSqNorm h) :
    vecSqNorm p = (vecDot h p) ^ 2 / vecSqNorm h + interfaceDispersion h p ∧
    interfaceAreaSq h p = vecSqNorm h * interfaceDispersion h p := by
  have hne : vecSqNorm h ≠ 0 := hh.ne'
  set c : ℝ := vecDot h p / vecSqNorm h
  have hdisp : interfaceDispersion h p =
      vecSqNorm p - 2 * c * vecDot h p + c ^ 2 * vecSqNorm h := by
    unfold interfaceDispersion
    change vecSqNorm (fun j => p j - c * h j) = vecSqNorm p - 2 * c * vecDot h p + c ^ 2 * vecSqNorm h
    unfold vecSqNorm vecDot
    have hpt : ∀ j : Fin m, (p j - c * h j) ^ 2 =
        (p j) ^ 2 - (2 * c) * (h j * p j) + c ^ 2 * (h j) ^ 2 := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hpt j,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsimp : interfaceDispersion h p = vecSqNorm p - (vecDot h p) ^ 2 / vecSqNorm h := by
    rw [hdisp]
    dsimp [c]
    field_simp [hne]
    ring
  refine ⟨by linarith, ?_⟩
  unfold interfaceAreaSq
  rw [hsimp]
  field_simp [hne]

/-- Exact 2×2 in-plane + orthogonal out-of-plane area law `(A2)`. -/
lemma interface_area_step_law {m : ℕ} (h p x y : Fin m → ℝ)
    (m11 m12 m21 m22 : ℝ)
    (hhx : vecDot h x = 0) (hpx : vecDot p x = 0)
    (hhy : vecDot h y = 0) (hpy : vecDot p y = 0) :
    let u : Fin m → ℝ := fun j => m11 * h j + m12 * p j
    let v : Fin m → ℝ := fun j => m21 * h j + m22 * p j
    let h' : Fin m → ℝ := fun j => u j + x j
    let p' : Fin m → ℝ := fun j => v j + y j
    interfaceAreaSq h' p' =
      (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p +
      (vecSqNorm u * vecSqNorm y + vecSqNorm x * vecSqNorm v - 2 * vecDot u v * vecDot x y) +
      interfaceAreaSq x y ∧
    (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p ≤ interfaceAreaSq h' p' := by
  intro u v h' p'
  have hux : vecDot u x = 0 := by
    change vecDot (fun j => m11 * h j + m12 * p j) x = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhx, hpx]; ring
  have huy : vecDot u y = 0 := by
    change vecDot (fun j => m11 * h j + m12 * p j) y = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhy, hpy]; ring
  have hvx : vecDot v x = 0 := by
    change vecDot (fun j => m21 * h j + m22 * p j) x = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhx, hpx]; ring
  have hvy : vecDot v y = 0 := by
    change vecDot (fun j => m21 * h j + m22 * p j) y = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhy, hpy]; ring
  have hxv : vecDot x v = 0 := by rw [vecDot_comm, hvx]
  have hnh' : vecSqNorm h' = vecSqNorm u + vecSqNorm x := vecSqNorm_add_of_orth hux
  have hnp' : vecSqNorm p' = vecSqNorm v + vecSqNorm y := vecSqNorm_add_of_orth hvy
  have hdhp' : vecDot h' p' = vecDot u v + vecDot x y := by
    change vecDot (fun j => u j + x j) (fun j => v j + y j) = vecDot u v + vecDot x y
    rw [vecDot_add_left, vecDot_add_right u v y, vecDot_add_right x v y, huy, hxv]
    ring
  have hnu : vecSqNorm u = m11 ^ 2 * vecSqNorm h + 2 * m11 * m12 * vecDot h p + m12 ^ 2 * vecSqNorm p := by
    change vecSqNorm (fun j => m11 * h j + m12 * p j) = _
    rw [vecSqNorm_add, vecSqNorm_smul, vecSqNorm_smul, vecDot_smul_left, vecDot_smul_right]
    ring
  have hnv : vecSqNorm v = m21 ^ 2 * vecSqNorm h + 2 * m21 * m22 * vecDot h p + m22 ^ 2 * vecSqNorm p := by
    change vecSqNorm (fun j => m21 * h j + m22 * p j) = _
    rw [vecSqNorm_add, vecSqNorm_smul, vecSqNorm_smul, vecDot_smul_left, vecDot_smul_right]
    ring
  have hduv : vecDot u v =
      m11 * m21 * vecSqNorm h + (m11 * m22 + m12 * m21) * vecDot h p + m12 * m22 * vecSqNorm p := by
    change vecDot (fun j => m11 * h j + m12 * p j) (fun j => m21 * h j + m22 * p j) = _
    rw [vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right, vecDot_comm p h]
    have hhh : vecDot h h = vecSqNorm h := by
      unfold vecDot vecSqNorm
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpp : vecDot p p = vecSqNorm p := by
      unfold vecDot vecSqNorm
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hhh, hpp]
    ring
  have hgram : interfaceAreaSq u v = (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p := by
    unfold interfaceAreaSq
    rw [hnu, hnv, hduv]
    ring
  have heq : interfaceAreaSq h' p' =
      (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p +
      (vecSqNorm u * vecSqNorm y + vecSqNorm x * vecSqNorm v - 2 * vecDot u v * vecDot x y) +
      interfaceAreaSq x y := by
    rw [← hgram]
    unfold interfaceAreaSq
    rw [hnh', hnp', hdhp']
    ring
  refine ⟨heq, ?_⟩
  have hAxy : 0 ≤ interfaceAreaSq x y := interfaceAreaSq_nonneg x y
  have hAuv : 0 ≤ interfaceAreaSq u v := interfaceAreaSq_nonneg u v
  have hcs_uv : (vecDot u v) ^ 2 ≤ vecSqNorm u * vecSqNorm v := by
    unfold interfaceAreaSq at hAuv; linarith
  have hcs_xy : (vecDot x y) ^ 2 ≤ vecSqNorm x * vecSqNorm y := by
    unfold interfaceAreaSq at hAxy; linarith
  have hcross_nn :
      0 ≤ vecSqNorm u * vecSqNorm y + vecSqNorm x * vecSqNorm v - 2 * vecDot u v * vecDot x y := by
    have hhelper : ∀ A B C : ℝ, 0 ≤ A → 0 ≤ B → C ^ 2 ≤ A * B → 0 ≤ A + B - 2 * C := by
      intro A B C hA hB hC
      have h1 : (2 * C) ^ 2 ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
      nlinarith [sq_nonneg (A + B - 2 * C)]
    have hsq_bound : (vecDot u v * vecDot x y) ^ 2 ≤
        (vecSqNorm u * vecSqNorm y) * (vecSqNorm x * vecSqNorm v) := by
      have h1 : (vecDot u v * vecDot x y) ^ 2 = (vecDot u v) ^ 2 * (vecDot x y) ^ 2 := by ring
      rw [h1]
      calc (vecDot u v) ^ 2 * (vecDot x y) ^ 2
          ≤ (vecSqNorm u * vecSqNorm v) * (vecSqNorm x * vecSqNorm y) :=
            mul_le_mul hcs_uv hcs_xy (sq_nonneg _) (mul_nonneg (vecSqNorm_nonneg u) (vecSqNorm_nonneg v))
        _ = (vecSqNorm u * vecSqNorm y) * (vecSqNorm x * vecSqNorm v) := by ring
    have h := hhelper (vecSqNorm u * vecSqNorm y) (vecSqNorm x * vecSqNorm v) (vecDot u v * vecDot x y)
      (mul_nonneg (vecSqNorm_nonneg u) (vecSqNorm_nonneg y))
      (mul_nonneg (vecSqNorm_nonneg x) (vecSqNorm_nonneg v)) hsq_bound
    linarith
  linarith

/-- Product of `(1 + a V)` is at least `1 + ∑ V, a V` for nonnegative `a`. -/
lemma prod_one_add_ge_one_add_sum {L : ℕ} (a : Fin L → ℝ) (ha : ∀ V, 0 ≤ a V) :
    1 + ∑ V : Fin L, a V ≤ ∏ V : Fin L, (1 + a V) := by
  have hgen : ∀ (s : Finset (Fin L)), 1 + ∑ V ∈ s, a V ≤ ∏ V ∈ s, (1 + a V) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert V s hVs ih =>
      rw [Finset.sum_insert hVs, Finset.prod_insert hVs]
      have haV : 0 ≤ a V := ha V
      have hsum_nn : 0 ≤ ∑ U ∈ s, a U := Finset.sum_nonneg fun U _ => ha U
      have hprod_ge : 1 + ∑ U ∈ s, a U ≤ ∏ U ∈ s, (1 + a U) := ih
      nlinarith
  exact hgen Finset.univ

/-! ## 2. Theorem 15.9 — Universal Dinh-Invariant Mean–Variance Interface Law & Joint K-Tension -/

/-- **Theorem 15.9 (Universal Dinh-Invariant Mean–Variance Law, Shear Dilution & Joint K-Tension)**:
1. **Mean–Variance Split `(A1)`**: At any hidden interface `(h, p)` with `‖h‖² > 0`,
   `‖p‖² = F²/‖h‖² + D_V`, `A_V² = ‖h‖² D_V ≥ 0`, `τ_V = 1 + tan²θ_V`, and
   `p_V = (1 + tan²θ_V)⁻¹` (when `F ≠ 0`).
2. **Dinh Gauge Invariance `(A7)`**: Under `(h, p) ↦ (λ • h, λ⁻¹ • p)` (`λ ≠ 0`),
   `F`, `A_V²`, and `τ_V` are strictly invariant.
3. **Laplacian Valley Accumulation via Shear Dilution `(A3)`**: Under a coherent shear
   `p⁺ = p + g • h`, variance/area `A_V²` is strictly invariant while the valley signal accumulates
   into the mean `F⁺ = F + g‖h‖²`, diluting `tan²θ⁺ = tan²θ · F² / (F⁺)²`.
4. **Simultaneous Joint `L`-Layer K-Tension Lower Bound `(A6)`** (zero layerwise time-scale
   separation): if `K_0, ..., K_L ≥ 0` obey `∏ k, K k = C_F * ∏ V, (1 + r V)` (`C_F ≥ 0`, `r V ≥ 0`),
   then `((∑ k, K k) / (L + 1)) ^ (L + 1) ≥ C_F * ∏ V, (1 + r V) ≥ C_F * (1 + ∑ V, r V)`. -/
theorem theorem_15_9_dinh_invariant_interface_mean_variance_law
    {m L : ℕ} (h p : Fin m → ℝ) {lam g C_F : ℝ}
    (hh : 0 < vecSqNorm h) (hF : vecDot h p ≠ 0) (hlam : lam ≠ 0)
    (hF_plus : vecDot h p + g * vecSqNorm h ≠ 0)
    (K : Fin (L + 1) → ℝ) (hK_nn : ∀ k, 0 ≤ K k)
    (r : Fin L → ℝ) (hr_nn : ∀ V, 0 ≤ r V) (hCF : 0 ≤ C_F)
    (hprod : ∏ k : Fin (L + 1), K k = C_F * ∏ V : Fin L, (1 + r V)) :
    -- (1) Mean–variance split & permeability
    (vecSqNorm p = (vecDot h p) ^ 2 / vecSqNorm h + interfaceDispersion h p ∧
      interfaceAreaSq h p = vecSqNorm h * interfaceDispersion h p ∧
      interfaceTension h p = 1 + interfaceTanSq h p ∧
      interfacePermeability h p = (1 + interfaceTanSq h p)⁻¹) ∧
    -- (2) Dinh gauge invariance
    (vecDot (fun j => lam * h j) (fun j => lam⁻¹ * p j) = vecDot h p ∧
      interfaceAreaSq (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceAreaSq h p ∧
      interfaceTension (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceTension h p) ∧
    -- (3) Coherent shear invariance of area & exact valley-mean dilution
    (let p_plus : Fin m → ℝ := fun j => p j + g * h j;
      interfaceAreaSq h p_plus = interfaceAreaSq h p ∧
      vecDot h p_plus = vecDot h p + g * vecSqNorm h ∧
      interfaceTanSq h p_plus =
        interfaceTanSq h p * ((vecDot h p) ^ 2 / (vecDot h p_plus) ^ 2)) ∧
    -- (4) Simultaneous joint K-tension lower bound (AM–GM, no time-scale separation)
    (C_F * (1 + ∑ V : Fin L, r V) ≤ C_F * ∏ V : Fin L, (1 + r V) ∧
      C_F * ∏ V : Fin L, (1 + r V) ≤ ((∑ k : Fin (L + 1), K k) / ((L + 1 : ℕ) : ℝ)) ^ (L + 1)) := by
  -- (1) Mean-variance split
  have hmv := interface_mean_variance_split h p hh
  have hF2 : (vecDot h p) ^ 2 ≠ 0 := pow_ne_zero 2 hF
  have hτ : interfaceTension h p = 1 + interfaceTanSq h p := by
    unfold interfaceTension interfaceTanSq interfaceAreaSq
    field_simp [hF2]
    ring
  have hperm : interfacePermeability h p = (1 + interfaceTanSq h p)⁻¹ := by
    rw [← hτ]
    unfold interfacePermeability interfaceTension
    rw [inv_div]
  -- (2) Dinh gauge invariance
  have hdinh_dot : vecDot (fun j => lam * h j) (fun j => lam⁻¹ * p j) = vecDot h p := by
    rw [vecDot_smul_left, vecDot_smul_right, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
  have hdinh_area :
      interfaceAreaSq (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceAreaSq h p := by
    unfold interfaceAreaSq
    rw [vecSqNorm_smul, vecSqNorm_smul, hdinh_dot]
    have hl2 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam]
    calc lam ^ 2 * vecSqNorm h * ((lam⁻¹) ^ 2 * vecSqNorm p) - (vecDot h p) ^ 2
        = (lam ^ 2 * (lam⁻¹) ^ 2) * (vecSqNorm h * vecSqNorm p) - (vecDot h p) ^ 2 := by ring
      _ = vecSqNorm h * vecSqNorm p - (vecDot h p) ^ 2 := by rw [hl2, one_mul]
  have hdinh_tau :
      interfaceTension (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceTension h p := by
    unfold interfaceTension
    rw [vecSqNorm_smul, vecSqNorm_smul, hdinh_dot]
    have hl2 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam]
    calc lam ^ 2 * vecSqNorm h * ((lam⁻¹) ^ 2 * vecSqNorm p) / (vecDot h p) ^ 2
        = (lam ^ 2 * (lam⁻¹) ^ 2) * (vecSqNorm h * vecSqNorm p) / (vecDot h p) ^ 2 := by ring
      _ = vecSqNorm h * vecSqNorm p / (vecDot h p) ^ 2 := by rw [hl2, one_mul]
  -- (3) Coherent shear dilution
  have hshear_dot : vecDot h (fun j => p j + g * h j) = vecDot h p + g * vecSqNorm h := by
    rw [vecDot_add_right, vecDot_smul_right]
    have hhh : vecDot h h = vecSqNorm h := by
      unfold vecDot vecSqNorm
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hhh]
  have hshear_area : interfaceAreaSq h (fun j => p j + g * h j) = interfaceAreaSq h p := by
    unfold interfaceAreaSq
    rw [hshear_dot, vecSqNorm_add, vecSqNorm_smul, vecDot_smul_right, vecDot_comm p h]
    ring
  have hshear_tan :
      interfaceTanSq h (fun j => p j + g * h j) =
        interfaceTanSq h p *
          ((vecDot h p) ^ 2 / (vecDot h (fun j => p j + g * h j)) ^ 2) := by
    unfold interfaceTanSq
    rw [hshear_area, hshear_dot]
    have hFp2 : (vecDot h p + g * vecSqNorm h) ^ 2 ≠ 0 := pow_ne_zero 2 hF_plus
    field_simp [hF2, hFp2]
  -- (4) Joint K-tension AM-GM lower bound
  have hprod_lb : C_F * (1 + ∑ V : Fin L, r V) ≤ C_F * ∏ V : Fin L, (1 + r V) :=
    mul_le_mul_of_nonneg_left (prod_one_add_ge_one_add_sum r hr_nn) hCF
  have hamgm :
      C_F * ∏ V : Fin L, (1 + r V) ≤
        ((∑ k : Fin (L + 1), K k) / ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by
    rw [← hprod]
    have hLpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L)
    have hw_sum : ∑ _k : Fin (L + 1), (((L + 1 : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hLpos.ne'
    have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin (L + 1) => (((L + 1 : ℕ) : ℝ)⁻¹)) K
      (fun _ _ => inv_nonneg.mpr hLpos.le) hw_sum (fun k _ => hK_nn k)
    have hprod_nn : 0 ≤ ∏ k : Fin (L + 1), K k := Finset.prod_nonneg fun k _ => hK_nn k
    have hlhs : ∏ k : Fin (L + 1), K k ^ (((L + 1 : ℕ) : ℝ)⁻¹) =
        (∏ k : Fin (L + 1), K k) ^ (((L + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Real.finsetProd_rpow _ _ (fun k _ => hK_nn k)]
    have hrhs : ∑ k : Fin (L + 1), (((L + 1 : ℕ) : ℝ)⁻¹) * K k =
        (∑ k : Fin (L + 1), K k) / ((L + 1 : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rw [hlhs, hrhs] at hmean
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hmean (L + 1)
    have hcancel :
        ((∏ k : Fin (L + 1), K k) ^ (((L + 1 : ℕ) : ℝ)⁻¹)) ^ (L + 1) =
          ∏ k : Fin (L + 1), K k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn,
        inv_mul_cancel₀ hLpos.ne', Real.rpow_one]
    linarith
  exact ⟨⟨hmv.1, hmv.2, hτ, hperm⟩,
    ⟨hdinh_dot, hdinh_area, hdinh_tau⟩,
    ⟨hshear_area, hshear_dot, hshear_tan⟩,
    ⟨hprod_lb, hamgm⟩⟩

/-! ## 3. Theorem 15.10 — Multilayer 2-Jet / 3-Jet Cascade, Laplacian Distortion & ResNet Law -/

/-- Total dimensionless 2-jet cascade budget `J₂(L) = ∑_{V=1}^L ρ_V`. -/
def jet2Budget {L : ℕ} (ρ : Fin L → ℝ) : ℝ :=
  ∑ V : Fin L, ρ V

/-- Pairwise cross-layer emergent 3-jet cascade `J₃^{cross}(L) = ∑_{U < V} ρ_U ρ_V`. -/
def jet3CrossCascade {L : ℕ} (ρ : Fin L → ℝ) : ℝ :=
  ∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V

/-- Exact elementary identity: `2 * ∑_{U < V} ρ_U ρ_V = (∑_V ρ_V)² - ∑_V ρ_V²`. -/
lemma two_mul_jet3CrossCascade {L : ℕ} (ρ : Fin L → ℝ) :
    2 * jet3CrossCascade ρ = (jet2Budget ρ) ^ 2 - ∑ V : Fin L, (ρ V) ^ 2 := by
  unfold jet3CrossCascade jet2Budget
  have hsq : (∑ V : Fin L, ρ V) ^ 2 = ∑ U : Fin L, ∑ V : Fin L, ρ U * ρ V := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by rw [Finset.mul_sum]
  rw [hsq]
  have hsplit : ∀ U : Fin L,
      ∑ V : Fin L, ρ U * ρ V =
        (∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V) +
        (∑ V ∈ Finset.univ.filter (fun V : Fin L => V < U), ρ U * ρ V) +
        (ρ U) ^ 2 := by
    intro U
    have hlt_eq : Finset.univ.filter (fun V : Fin L => V ≠ U) =
        Finset.univ.filter (fun V : Fin L => U < V) ∪
        Finset.univ.filter (fun V : Fin L => V < U) := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h => (ne_iff_lt_or_gt.mp h).symm, fun h => by
        rcases h with h | h
        · exact h.ne'
        · exact h.ne⟩
    have hdisj : Disjoint (Finset.univ.filter (fun V : Fin L => U < V))
        (Finset.univ.filter (fun V : Fin L => V < U)) := by
      rw [Finset.disjoint_filter]
      intro V _ h1 h2
      exact lt_asymm h1 h2
    have hadd : ∑ V : Fin L, ρ U * ρ V =
        (∑ V ∈ Finset.univ.filter (fun V : Fin L => V ≠ U), ρ U * ρ V) + ρ U * ρ U := by
      have := Finset.add_sum_erase Finset.univ (fun V : Fin L => ρ U * ρ V) (Finset.mem_univ U)
      have herase : Finset.univ.erase U = Finset.univ.filter (fun V : Fin L => V ≠ U) := by
        ext V; simp [Finset.mem_erase]
      rw [herase] at this
      linarith
    rw [hadd, hlt_eq, Finset.sum_union hdisj, sq]
  have htot :
      ∑ U : Fin L, ∑ V : Fin L, ρ U * ρ V =
        (∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V) +
        (∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => V < U), ρ U * ρ V) +
        ∑ U : Fin L, (ρ U) ^ 2 := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym :
      ∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => V < U), ρ U * ρ V =
        ∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
    split_ifs <;> ring
  rw [htot, hsym]
  ring

/-- **Theorem 15.10 (Multilayer 2-Jet / 3-Jet Cascade, Laplacian Distortion & ResNet Identity Law)**:
1. **Exact Cross-Layer 3-Jet Domination**:
   `2 * J₃^{cross}(L) = J₂(L)² - ∑_V ρ_V²`, so `J₃^{cross}(L) ≤ J₂(L)² / 2`, and inside the
   jet-coherence window `J₂(L) ≤ θ`, combined nonlinear leakage obeys
   `J₂(L) + J₃^{cross}(L) ≤ θ + θ² / 2`.
2. **Data-Laplacian Distortion Split (CNN vs. MLP)**:
   Decomposing per-layer Laplacian band leakage as `δ_tot(V) = δ₁(V) + ρ(V)` (1-jet band
   non-commutativity + 2-jet activation wavelet defect), a shift-equivariant CNN (`δ₁ = 0`)
   strictly reduces cumulative Laplacian distortion by `≥ L * δ_min` relative to an MLP with
   `δ₁_MLP(V) ≥ δ_min`.
3. **Plain MLP Ceiling & ResNet Identity-Jet `ε`-Perturbation**:
   - Plain MLP with `ρ_V ≥ ρ_min > 0` forces `J₂(L) ≥ L * ρ_min`, so `J₂(L) ≤ θ` imposes the
     jet-coherence ceiling `(L : ℝ) ≤ θ / ρ_min`.
   - ResNet (`ρ_res(V) = ε * ρ(V)`) rescales `J₂(ρ_res) = ε * J₂(ρ)` and
     `J₃^{cross}(ρ_res) = ε² * J₃^{cross}(ρ) ≤ ε² * J₂(ρ)² / 2`; at `ε = 1 / L` (`L ≥ 1`) with
     `ρ_V ≤ ρ_max`, both `J₂(ρ_res) ≤ ρ_max` and `J₃^{cross}(ρ_res) ≤ ρ_max² / 2` stay uniform
     in depth `L`. -/
theorem theorem_15_10_multilayer_jet_cascade_and_architectures
    {L : ℕ} (ρ δ1_mlp : Fin L → ℝ) {θ ρ_min ρ_max δ_min ε : ℝ}
    (hρ_nn : ∀ V, 0 ≤ ρ V)
    (hθ_nn : 0 ≤ θ) (hJ2_le : jet2Budget ρ ≤ θ)
    (hδ1 : ∀ V, δ_min ≤ δ1_mlp V)
    (hρ_min_pos : 0 < ρ_min) (hρ_ge : ∀ V, ρ_min ≤ ρ V)
    (hρ_le : ∀ V, ρ V ≤ ρ_max) (hρ_max_nn : 0 ≤ ρ_max)
    (hL_pos : 0 < L) :
    -- (1) Exact 3-jet domination & jet-coherence window
    (2 * jet3CrossCascade ρ = (jet2Budget ρ) ^ 2 - ∑ V : Fin L, (ρ V) ^ 2 ∧
      jet3CrossCascade ρ ≤ (jet2Budget ρ) ^ 2 / 2 ∧
      jet2Budget ρ + jet3CrossCascade ρ ≤ θ + θ ^ 2 / 2) ∧
    -- (2) Data-Laplacian distortion split: CNN (δ1 = 0) vs MLP (δ1 ≥ δ_min)
    (∑ V : Fin L, ((0 : ℝ) + ρ V) + (L : ℝ) * δ_min ≤ ∑ V : Fin L, (δ1_mlp V + ρ V)) ∧
    -- (3) Plain MLP jet-coherence depth ceiling
    ((L : ℝ) * ρ_min ≤ jet2Budget ρ ∧ (L : ℝ) ≤ θ / ρ_min) ∧
    -- (4) ResNet ε-perturbation & depth-uniform O(1) scaling at ε = 1 / L
    (jet2Budget (fun V => ε * ρ V) = ε * jet2Budget ρ ∧
      jet3CrossCascade (fun V => ε * ρ V) = ε ^ 2 * jet3CrossCascade ρ ∧
      jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max ∧
      jet3CrossCascade (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max ^ 2 / 2) := by
  -- (1) Cross-layer 3-jet domination
  have hid := two_mul_jet3CrossCascade ρ
  have hsq_nn : 0 ≤ ∑ V : Fin L, (ρ V) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ2_nn : 0 ≤ jet2Budget ρ := Finset.sum_nonneg fun V _ => hρ_nn V
  have hJ3_ub : jet3CrossCascade ρ ≤ (jet2Budget ρ) ^ 2 / 2 := by linarith
  have hwin : jet2Budget ρ + jet3CrossCascade ρ ≤ θ + θ ^ 2 / 2 := by
    have hsq_le : (jet2Budget ρ) ^ 2 ≤ θ ^ 2 := by nlinarith
    linarith
  -- (2) CNN vs MLP Laplacian distortion split
  have hcnn_mlp :
      ∑ V : Fin L, ((0 : ℝ) + ρ V) + (L : ℝ) * δ_min ≤ ∑ V : Fin L, (δ1_mlp V + ρ V) := by
    have hsum_δ : (L : ℝ) * δ_min ≤ ∑ V : Fin L, δ1_mlp V := by
      calc (L : ℝ) * δ_min = ∑ _V : Fin L, δ_min := by simp
        _ ≤ ∑ V : Fin L, δ1_mlp V := Finset.sum_le_sum fun V _ => hδ1 V
    simp_rw [zero_add, Finset.sum_add_distrib]
    linarith
  -- (3) Plain MLP depth ceiling
  have hmlp_lb : (L : ℝ) * ρ_min ≤ jet2Budget ρ := by
    unfold jet2Budget
    calc (L : ℝ) * ρ_min = ∑ _V : Fin L, ρ_min := by simp
      _ ≤ ∑ V : Fin L, ρ V := Finset.sum_le_sum fun V _ => hρ_ge V
  have hmlp_ceil : (L : ℝ) ≤ θ / ρ_min := by
    rw [le_div_iff₀ hρ_min_pos]
    linarith
  -- (4) ResNet ε-perturbation & depth-uniformity at ε = 1 / L
  have hres_J2 : ∀ c : ℝ, jet2Budget (fun V => c * ρ V) = c * jet2Budget ρ := by
    intro c
    unfold jet2Budget
    rw [Finset.mul_sum]
  have hres_J3 : ∀ c : ℝ, jet3CrossCascade (fun V => c * ρ V) = c ^ 2 * jet3CrossCascade ρ := by
    intro c
    unfold jet3CrossCascade
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => by ring
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hJ2_ub_L : jet2Budget ρ ≤ (L : ℝ) * ρ_max := by
    unfold jet2Budget
    calc ∑ V : Fin L, ρ V ≤ ∑ _V : Fin L, ρ_max := Finset.sum_le_sum fun V _ => hρ_le V
      _ = (L : ℝ) * ρ_max := by simp
  have hres_unif_J2 : jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max := by
    rw [hres_J2]
    have h1 := mul_le_mul_of_nonneg_left hJ2_ub_L (inv_nonneg.mpr hL_real_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hL_real_pos.ne', one_mul] at h1
    exact h1
  have hres_unif_J3 : jet3CrossCascade (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max ^ 2 / 2 := by
    have h3 := two_mul_jet3CrossCascade (fun V => ((L : ℝ)⁻¹) * ρ V)
    have hsq_res : 0 ≤ ∑ V : Fin L, (((L : ℝ)⁻¹) * ρ V) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hJ2_res_nn : 0 ≤ jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V) := by
      rw [hres_J2]
      exact mul_nonneg (inv_nonneg.mpr hL_real_pos.le) hJ2_nn
    have hsq_le : (jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V)) ^ 2 ≤ ρ_max ^ 2 := by
      nlinarith
    linarith
  exact ⟨⟨hid, hJ3_ub, hwin⟩, hcnn_mlp, ⟨hmlp_lb, hmlp_ceil⟩,
    ⟨hres_J2 ε, hres_J3 ε, hres_unif_J2, hres_unif_J3⟩⟩

end
end
end Paper.MultilayerSGD.MultilayerJetBundle
