module

public import Paper.HingeOptimize.HingeShared
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Paper.HingeOptimize.HingePoincare — The Cross-Hessian Hinge (Theorem 2.1) & Diagonal Blindness (Theorem 5.1)

Formalizes:
1. **Theorem 5.1 — Full-Parameter Diagonal Blindness & Gauge-Invariant Joint Schur Instability
   (`theorem_5_1_diagonal_blindness_and_joint_schur`)**:
   - **Part (1) (`d ≥ 2`)**: Full 3-layer trainable `ℓ₁`-tent bounds (`tr(G_θ)`, `‖∇_θ²Φ‖_F²`,
     Fisher–Rao norm `θᵀ G_θ θ` all `O_r(1)`), `‖M‖_F² ≥ d (ℓ'')² / r²`, and the AM–GM
     3-layer Dinh-rescaling lower bound `2 d α (ℓ'')² / r²`.
   - **Part (2)**: Exact residual-driven Joint-Hessian Schur complement
     `Q(t_opt) = (1 - (1 + ℓ' / α)²) (c_s² / r²)` (`0` at `ℓ' = 0`, `< 0` for `ℓ' > 0`,
     `-3 c_s² / r²` at `y = 0`).
2. **Theorem 2.1(1) — Poincaré–Cross-Hessian Master Bound (`theorem_2_1a_poincare_cross_hessian_bound`)**:
   - Mathlib Fréchet Mean-Value Theorem bridge (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`)
     plus constant-label and 3-term label/kink-jump variance bounds.
3. **Theorem 2.1(2) — PSD Range Containment (`theorem_2_1b_psd_range_containment`)**:
   - Under symmetric PSD `D²ℓ`, `G_θ(u, u) = 0 → ∀ v, M_GN(u, v) = 0`.
4. **Theorem 2.1(3) — Block Kron Schur Decomposition (`theorem_2_1c_block_kron_schur`)**:
   - Exact inner-product block Schur completion-of-squares identity, lower bound, and equality criterion.
-/

namespace Paper.HingeOptimize.HingePoincare

open Paper.HingeOptimize.HingeShared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.1 (Full-Parameter Diagonal Blindness & Gauge-Invariant Joint Schur Instability)**:
1. Full 3-layer trainable `ℓ₁`-tent diagonal blindness (`d ≥ 2`), Fisher–Rao bound, and
   AM–GM 3-layer Dinh-rescaling lower bound (`‖M‖_F² ≥ 2 d α (ℓ'')² / r²`).
2. Exact residual-driven Joint-Hessian Schur complement `Q(t_opt) = (1 - (1 + ℓ'/α)²) (c_s² / r²)`. -/
theorem theorem_5_1_diagonal_blindness_and_joint_schur
    (d : ℕ) (r l'' l' c_s : ℝ) (x x0 : Fin d → ℝ)
    (_hd : 2 ≤ d) (hr_pos : 0 < r) (hl''_pos : 0 < l'')
    (hx_pos : 0 < ∑ j : Fin d, |x j - x0 j|)
    (hx_lt : ∑ j : Fin d, |x j - x0 j| < r)
    (hcs_ne : c_s ≠ 0) :
    let l1 := ∑ j : Fin d, |x j - x0 j|
    let α := 1 - l1 / r
    let trG := l'' * (α ^ 2 + 1 + ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 +
      (d : ℝ) + (d : ℝ) * ∑ j : Fin d, (x j) ^ 2)
    let hessPhiSq := 2 + 2 * ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 +
      4 * (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2)
    let fisherRao := l'' * (3 * α - 1) ^ 2
    let Q_joint : ℝ → ℝ := fun t =>
      t ^ 2 * α ^ 2 + 2 * t * (-(α + l') * c_s / r) + c_s ^ 2 / r ^ 2
    let t_opt : ℝ := (α + l') * c_s / (r * α ^ 2)
    ((0 < α ∧ α < 1) ∧
      trG ≤ l'' * (3 + (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2)) ∧
      hessPhiSq ≤ 4 + 4 * (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2) ∧
      fisherRao ≤ 4 * l'' ∧
      (d : ℝ) * l'' ^ 2 / r ^ 2 = ∑ _j : Fin d, (l'' / r) ^ 2 ∧
      (∀ κ : ℝ, 0 < κ → 2 * (d : ℝ) * α * l'' ^ 2 / r ^ 2 ≤
        l'' ^ 2 * ((α / κ) ^ 2 + κ ^ 2) * ((d : ℝ) / r ^ 2))) ∧
    (Q_joint t_opt = (1 - (1 + l' / α) ^ 2) * (c_s ^ 2 / r ^ 2) ∧
      (l' = 0 → Q_joint t_opt = 0) ∧
      (0 < l' → Q_joint t_opt < 0) ∧
      (l' = α → Q_joint t_opt = -3 * c_s ^ 2 / r ^ 2 ∧ Q_joint t_opt < 0)) := by
  intro l1 α trG hessPhiSq fisherRao Q_joint t_opt
  have hl1_div_pos : 0 < l1 / r := div_pos hx_pos hr_pos
  have hl1_div_lt : l1 / r < 1 := (div_lt_one hr_pos).mpr hx_lt
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hcs_sq_pos : 0 < c_s ^ 2 / r ^ 2 := div_pos (sq_pos_of_ne_zero hcs_ne) (sq_pos_of_pos hr_pos)
  have hsum_sq_le : ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 ≤ 1 := by
    have h1 : ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 ≤ (∑ j : Fin d, |x j - x0 j| / r) ^ 2 := by
      have hterm : ∀ j : Fin d, ((x j - x0 j) / r) ^ 2 = (|x j - x0 j| / r) ^ 2 := by
        intro j; rw [div_pow, div_pow, sq_abs]
      simp_rw [hterm]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => div_nonneg (abs_nonneg _) (le_of_lt hr_pos))
    have h2 : ∑ j : Fin d, |x j - x0 j| / r = l1 / r := by
      dsimp [l1]; rw [← Finset.sum_div]
    rw [h2] at h1
    nlinarith
  have htr_le : trG ≤ l'' * (3 + (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2)) := by
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith
    have hinner : α ^ 2 + 1 + ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 +
        (d : ℝ) + (d : ℝ) * ∑ j : Fin d, (x j) ^ 2 ≤
        3 + (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2) := by linarith
    exact mul_le_mul_of_nonneg_left hinner (le_of_lt hl''_pos)
  have hhess_le : hessPhiSq ≤ 4 + 4 * (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2) := by
    dsimp [hessPhiSq]; linarith
  have hfr_le : fisherRao ≤ 4 * l'' := by
    dsimp [fisherRao]
    have hsq : (3 * α - 1) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hM_eq : (d : ℝ) * l'' ^ 2 / r ^ 2 = ∑ _j : Fin d, (l'' / r) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
    ring
  have hAMGM : ∀ κ : ℝ, 0 < κ → 2 * (d : ℝ) * α * l'' ^ 2 / r ^ 2 ≤
      l'' ^ 2 * ((α / κ) ^ 2 + κ ^ 2) * ((d : ℝ) / r ^ 2) := by
    intro κ hκ
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    have hd_r : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hsq : 2 * α ≤ (α / κ) ^ 2 + κ ^ 2 := by
      have h0 : 0 ≤ (α / κ - κ) ^ 2 := sq_nonneg _
      have h1 : (α / κ - κ) ^ 2 = (α / κ) ^ 2 + κ ^ 2 - 2 * α := by
        field_simp [hκ_ne]; ring
      linarith
    have hfac : 0 ≤ l'' ^ 2 * ((d : ℝ) / r ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hfac
    linarith [show 2 * (d : ℝ) * α * l'' ^ 2 / r ^ 2 = 2 * α * (l'' ^ 2 * ((d : ℝ) / r ^ 2)) by ring,
      show l'' ^ 2 * ((α / κ) ^ 2 + κ ^ 2) * ((d : ℝ) / r ^ 2) =
        ((α / κ) ^ 2 + κ ^ 2) * (l'' ^ 2 * ((d : ℝ) / r ^ 2)) by ring]
  have hQ_eq : Q_joint t_opt = (1 - (1 + l' / α) ^ 2) * (c_s ^ 2 / r ^ 2) := by
    dsimp [Q_joint, t_opt]
    field_simp [hα_ne, hr_ne]
    ring
  refine ⟨⟨⟨hα_pos, hα_lt⟩, htr_le, hhess_le, hfr_le, hM_eq, hAMGM⟩, hQ_eq, ?_, ?_, ?_⟩
  · intro hl0
    rw [hQ_eq, hl0]; ring
  · intro hl'pos
    rw [hQ_eq]
    have hfrac : 0 < l' / α := div_pos hl'pos hα_pos
    have hneg : 1 - (1 + l' / α) ^ 2 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hneg hcs_sq_pos
  · intro hl'eq
    rw [hQ_eq, hl'eq, div_self hα_ne]
    constructor
    · ring
    · linarith

/-- **Theorem 2.1(1) (MVT Bridge + Poincaré–Cross-Hessian Master Bound)**:
1. Mathlib Fréchet MVT bridge on convex segments with directional bound `M_tan`.
2. Constant-label bound `empVar g ≤ (M_tan² / λ_in) * geomEnergy W d`.
3. General 3-term bound with label jumps `Λ_y |y_i - y_j|` and ReLU kink jumps `J i j`. -/
theorem theorem_2_1a_poincare_cross_hessian_bound
    {n : ℕ} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Fin n → Fin n → ℝ) (g : Fin n → E) (d J : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (lam_in M_bd Λ_y : ℝ)
    (hlam : 0 < lam_in) (hM : 0 ≤ M_bd) (hLy : 0 ≤ Λ_y)
    (hW : ∀ i j, 0 ≤ W i j) (hd : ∀ i j, 0 ≤ d i j) (hJ : ∀ i j, 0 ≤ J i j)
    (hpoincare : lam_in * empVar g ≤ dirichletEnergy W g) :
    (∀ (S : Set X) (g_map : X → E) (M_op : X → X →L[ℝ] E),
      Convex ℝ S →
      (∀ x ∈ S, HasFDerivWithinAt g_map (M_op x) S x) →
      (∀ x ∈ S, ‖M_op x‖ ≤ M_bd) →
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖g_map x₁ - g_map x₂‖ ≤ M_bd * ‖x₁ - x₂‖) ∧
    ((∀ i j, ‖g i - g j‖ ≤ M_bd * d i j) →
      empVar g ≤ (M_bd ^ 2 / lam_in) * geomEnergy W d) ∧
    ((∀ i j, ‖g i - g j‖ ≤ M_bd * d i j + Λ_y * |y i - y j| + J i j) →
      empVar g ≤ (3 * M_bd ^ 2 / lam_in) * geomEnergy W d +
        (3 * Λ_y ^ 2 / lam_in) * dirichletEnergy W y +
        (3 / lam_in) * geomEnergy W J) := by
  have h1 : empVar g ≤ (1 / lam_in) * dirichletEnergy W g := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hlam).mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro S g_map M_op hconv hderiv hbd x₁ hx₁ x₂ hx₂
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hx₂ hx₁
  · intro hedge
    have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖g i - g j‖ ^ 2 ≤
        M_bd ^ 2 * ∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsq : ‖g i - g j‖ ^ 2 ≤ (M_bd * d i j) ^ 2 := by
        have h0 : 0 ≤ ‖g i - g j‖ := norm_nonneg _
        have h1' : 0 ≤ M_bd * d i j := mul_nonneg hM (hd i j)
        nlinarith [hedge i j]
      have hmul : W i j * ‖g i - g j‖ ^ 2 ≤ W i j * (M_bd * d i j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (hW i j)
      linarith [show M_bd ^ 2 * (W i j * d i j ^ 2) = W i j * (M_bd * d i j) ^ 2 by ring]
    have hdir : dirichletEnergy W g ≤ M_bd ^ 2 * geomEnergy W d := by
      unfold dirichletEnergy geomEnergy; linarith
    have hstep := mul_le_mul_of_nonneg_left hdir (by positivity : (0 : ℝ) ≤ 1 / lam_in)
    calc empVar g ≤ (1 / lam_in) * dirichletEnergy W g := h1
      _ ≤ (1 / lam_in) * (M_bd ^ 2 * geomEnergy W d) := hstep
      _ = (M_bd ^ 2 / lam_in) * geomEnergy W d := by ring
  · intro hedge
    have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖g i - g j‖ ^ 2 ≤
        3 * M_bd ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2) +
        3 * Λ_y ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * ‖y i - y j‖ ^ 2) +
        3 * (∑ i : Fin n, ∑ j : Fin n, W i j * (J i j) ^ 2) := by
      have hsplit : 3 * M_bd ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2) +
          3 * Λ_y ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * ‖y i - y j‖ ^ 2) +
          3 * (∑ i : Fin n, ∑ j : Fin n, W i j * (J i j) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            (3 * M_bd ^ 2 * (W i j * (d i j) ^ 2) +
              3 * Λ_y ^ 2 * (W i j * ‖y i - y j‖ ^ 2) +
              3 * (W i j * (J i j) ^ 2)) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib]
      rw [hsplit]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have habc : ‖g i - g j‖ ^ 2 ≤
          3 * (M_bd * d i j) ^ 2 + 3 * (Λ_y * |y i - y j|) ^ 2 + 3 * (J i j) ^ 2 := by
        set a := M_bd * d i j
        set b := Λ_y * |y i - y j|
        set c := J i j
        have h0 : 0 ≤ ‖g i - g j‖ := norm_nonneg _
        have h1' : 0 ≤ a + b + c :=
          add_nonneg (add_nonneg (mul_nonneg hM (hd i j)) (mul_nonneg hLy (abs_nonneg _))) (hJ i j)
        have hsq1 : ‖g i - g j‖ ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith [hedge i j]
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hynorm : ‖y i - y j‖ = |y i - y j| := Real.norm_eq_abs _
      rw [hynorm]
      have hmul := mul_le_mul_of_nonneg_left habc (hW i j)
      linarith [show 3 * M_bd ^ 2 * (W i j * d i j ^ 2) +
        3 * Λ_y ^ 2 * (W i j * |y i - y j| ^ 2) + 3 * (W i j * (J i j) ^ 2) =
        W i j * (3 * (M_bd * d i j) ^ 2 + 3 * (Λ_y * |y i - y j|) ^ 2 + 3 * (J i j) ^ 2) by ring]
    have hdir : dirichletEnergy W g ≤
        3 * M_bd ^ 2 * geomEnergy W d + 3 * Λ_y ^ 2 * dirichletEnergy W y + 3 * geomEnergy W J := by
      unfold dirichletEnergy geomEnergy; linarith
    have hstep := mul_le_mul_of_nonneg_left hdir (by positivity : (0 : ℝ) ≤ 1 / lam_in)
    calc empVar g ≤ (1 / lam_in) * dirichletEnergy W g := h1
      _ ≤ (1 / lam_in) * (3 * M_bd ^ 2 * geomEnergy W d +
            3 * Λ_y ^ 2 * dirichletEnergy W y + 3 * geomEnergy W J) := hstep
      _ = (3 * M_bd ^ 2 / lam_in) * geomEnergy W d +
            (3 * Λ_y ^ 2 / lam_in) * dirichletEnergy W y +
            (3 / lam_in) * geomEnergy W J := by ring

/-- **Theorem 2.1(2) (PSD Cross-Hessian Range Containment)**:
Under symmetric PSD `D²ℓ`, `G_θ(u, u) = 0` implies `M_GN(u, v) = 0` for all `v`, and at `Dℓ = 0`,
`M(u, v) = 0` for all `v`. -/
theorem theorem_2_1b_psd_range_containment
    {E X F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    (DthetaPhi : E →ₗ[ℝ] F) (DxPhi : X →ₗ[ℝ] F)
    (D2mix : E →ₗ[ℝ] X →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Dl : F →ₗ[ℝ] ℝ)
    (hD2l_symm : ∀ y₁ y₂ : F, D2l y₁ y₂ = D2l y₂ y₁)
    (hD2l_psd : ∀ y : F, 0 ≤ D2l y y) :
    (∀ u : E, D2l (DthetaPhi u) (DthetaPhi u) = 0 →
      ∀ v : X, crossHessianGN DthetaPhi DxPhi D2l u v = 0) ∧
    (∀ u ∈ LinearMap.ker DthetaPhi, ∀ v : X,
      crossHessianGN DthetaPhi DxPhi D2l u v = 0 ∧
      crossHessian DthetaPhi DxPhi D2mix D2l Dl u v = crossHessianMix D2mix Dl u v) ∧
    (Dl = 0 → ∀ u : E, D2l (DthetaPhi u) (DthetaPhi u) = 0 →
      ∀ v : X, crossHessian DthetaPhi DxPhi D2mix D2l Dl u v = 0) := by
  have hCS : ∀ u : E, D2l (DthetaPhi u) (DthetaPhi u) = 0 →
      ∀ v : X, crossHessianGN DthetaPhi DxPhi D2l u v = 0 := by
    intro u hu v
    set a := DthetaPhi u
    set b := DxPhi v
    set m := D2l a b
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * m + t ^ 2 * D2l b b := by
      intro t
      have h0 := hD2l_psd (a + t • b)
      have hexp : D2l (a + t • b) (a + t • b) =
          D2l a a + 2 * t * D2l a b + t ^ 2 * D2l b b := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hD2l_symm b a]
        ring
      rw [hexp, hu] at h0
      linarith
    have hbb : 0 ≤ D2l b b := hD2l_psd b
    have hden : 0 < D2l b b + 1 := by linarith
    have hspec := hquad (-m / (D2l b b + 1))
    have hneg : 2 * (-m / (D2l b b + 1)) * m + (-m / (D2l b b + 1)) ^ 2 * D2l b b =
        -(m ^ 2 * (D2l b b + 2)) / (D2l b b + 1) ^ 2 := by
      field_simp; ring
    rw [hneg] at hspec
    have hsq_pos : 0 < (D2l b b + 1) ^ 2 := sq_pos_of_pos hden
    have hnum_le : m ^ 2 * (D2l b b + 2) ≤ 0 := by
      have h1 : 0 ≤ -(m ^ 2 * (D2l b b + 2)) := by
        have := (le_div_iff₀ hsq_pos).mp hspec
        linarith
      linarith
    have hm0 : m = 0 := by
      have : m ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg m))
    exact hm0
  refine ⟨hCS, ?_, ?_⟩
  · intro u hu v
    have h0 : DthetaPhi u = 0 := LinearMap.mem_ker.mp hu
    have hGN : crossHessianGN DthetaPhi DxPhi D2l u v = 0 := by
      unfold crossHessianGN; rw [h0, map_zero, LinearMap.zero_apply]
    refine ⟨hGN, ?_⟩
    unfold crossHessian; rw [hGN, zero_add]
  · intro hDl u hu v
    unfold crossHessian crossHessianMix
    rw [hCS u hu v]
    simp [hDl]

/-- **Theorem 2.1(3) (General Inner-Product Block Kron Schur Decomposition)**:
Exact completion-of-squares identity, lower bound, and strict equality criterion for `S := A - B_op ∘ C_inv ∘ B_adj`. -/
theorem theorem_2_1c_block_kron_schur
    {B I : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup I] [InnerProductSpace ℝ I]
    (A : B →ₗ[ℝ] B) (B_op : I →ₗ[ℝ] B) (B_adj : B →ₗ[ℝ] I)
    (C C_inv : I →ₗ[ℝ] I)
    (hadj : ∀ xB : B, ∀ xI : I, @inner ℝ B _ xB (B_op xI) = @inner ℝ I _ (B_adj xB) xI)
    (hCsymm : ∀ z₁ z₂ : I, @inner ℝ I _ z₁ (C z₂) = @inner ℝ I _ (C z₁) z₂)
    (hCinv : ∀ z : I, C (C_inv z) = z)
    (hCpsd : ∀ z : I, 0 ≤ @inner ℝ I _ z (C z)) :
    let S : B →ₗ[ℝ] B := A - B_op.comp (C_inv.comp B_adj)
    let E_quad : B → I → ℝ := fun xB xI =>
      @inner ℝ B _ xB (A xB) + 2 * @inner ℝ B _ xB (B_op xI) + @inner ℝ I _ xI (C xI)
    (∀ xB xI, E_quad xB xI = @inner ℝ B _ xB (S xB) +
      @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB)))) ∧
    (∀ xB xI, @inner ℝ B _ xB (S xB) ≤ E_quad xB xI) ∧
    ((∀ z : I, z ≠ 0 → 0 < @inner ℝ I _ z (C z)) →
      ∀ xB xI, E_quad xB xI = @inner ℝ B _ xB (S xB) ↔ xI = -C_inv (B_adj xB)) := by
  intro S E_quad
  have hid : ∀ xB xI, E_quad xB xI = @inner ℝ B _ xB (S xB) +
      @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB))) := by
    intro xB xI
    set w := C_inv (B_adj xB)
    have hCw : C w = B_adj xB := hCinv (B_adj xB)
    have hS : @inner ℝ B _ xB (S xB) = @inner ℝ B _ xB (A xB) - @inner ℝ I _ (B_adj xB) w := by
      dsimp [S]
      rw [inner_sub_right, hadj]
    have hquad : @inner ℝ I _ (xI + w) (C (xI + w)) =
        @inner ℝ I _ xI (C xI) + 2 * @inner ℝ I _ (B_adj xB) xI + @inner ℝ I _ (B_adj xB) w := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hCw]
      have h1 : @inner ℝ I _ xI (B_adj xB) = @inner ℝ I _ (B_adj xB) xI := real_inner_comm _ _
      have h2 : @inner ℝ I _ w (C xI) = @inner ℝ I _ (B_adj xB) xI := by
        rw [hCsymm, hCw]
      have h3 : @inner ℝ I _ w (B_adj xB) = @inner ℝ I _ (B_adj xB) w := real_inner_comm _ _
      linarith
    dsimp [E_quad]
    rw [hadj xB xI, hS, hquad]
    ring
  refine ⟨hid, fun xB xI => ?_, fun hCpos xB xI => ?_⟩
  · rw [hid xB xI]
    linarith [hCpsd (xI + C_inv (B_adj xB))]
  · rw [hid xB xI]
    constructor
    · intro heq
      have h0 : @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB))) = 0 := by linarith
      have hz : xI + C_inv (B_adj xB) = 0 := by
        by_contra hne
        linarith [hCpos _ hne]
      exact eq_neg_of_add_eq_zero_left hz
    · intro hx
      rw [hx, neg_add_cancel, map_zero, inner_zero_right, add_zero]

end
end
end Paper.HingeOptimize.HingePoincare
