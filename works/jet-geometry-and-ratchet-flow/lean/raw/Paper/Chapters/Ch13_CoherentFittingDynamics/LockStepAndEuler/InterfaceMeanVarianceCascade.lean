module

public import Mathlib.Tactic
public import Paper.Library.MultilayerSGD.MultilayerJetBundle
import Mathlib.Analysis.MeanInequalities

/-!
# `Paper.Chapters.Ch13_CoherentFittingDynamics.LockStepAndEuler.InterfaceMeanVarianceCascade`

Chapter 13 monograph theorems unifying interface mean–variance geometry and the multilayer jet
bundle (`0 sorry`, `0 admit`, `0` Taylor remainders, `0` `η → 0`, `0` P10):
1. `theorem_15_9_dinh_invariant_interface_mean_variance_law`: exact interface mean–variance
   decomposition `(A1)`, Dinh gauge invariance `(A7)`, coherent shear dilution `(A3)`, and
   simultaneous `L`-layer K-tension AM–GM lower bound `(A6)`.
2. `theorem_15_10_multilayer_jet_cascade_and_architectures`: exact pairwise cross-layer 3-jet
   identity `2 * J₃^{cross} = J₂² - ∑ ρ_V² ≤ J₂²`, data-Laplacian distortion split (CNN vs. MLP),
   plain MLP jet ceiling `L ≤ θ / ρ_min`, and ResNet `ε`-perturbation (`O(1)` at `ε = 1 / L`).
-/

namespace Paper.Chapters.Ch13_CoherentFittingDynamics.LockStepAndEuler.InterfaceMeanVarianceCascade

open scoped BigOperators
open Paper.Library.MultilayerSGD.MultilayerJetBundle

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Theorem 15.9 — Universal Dinh-Invariant Mean–Variance Interface Law & Joint K-Tension -/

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

/-! ## 2. Theorem 15.10 — Multilayer 2-Jet / 3-Jet Cascade, Laplacian Distortion & ResNet Law -/

/-- **Theorem 15.10 (Multilayer 2-Jet / 3-Jet Cascade, Laplacian Distortion & ResNet Identity Law)**:
1. **Exact Cross-Layer 3-Jet Domination**:
   `2 * J₃^{cross}(L) = J₂(L)² - ∑_V ρ_V²`, so `J₃^{cross}(L) ≤ J₂(L)² / 2`, and inside the
   jet-coherence window `J₂(L) ≤ θ`, combined nonlinear leakage obeys
   `J₂(L) + J₃^{cross}(L) ≤ θ + θ² / 2`.
2. **Data-Laplacian Distortion Split (CNN vs. MLP)**:
   A shift-equivariant CNN (`δ₁ = 0`) strictly reduces cumulative Laplacian distortion by
   `≥ L * δ_min` relative to an MLP with `δ₁_MLP(V) ≥ δ_min`.
3. **Plain MLP Ceiling & ResNet Identity-Jet `ε`-Perturbation**:
   - Plain MLP with `ρ_V ≥ ρ_min > 0` forces `(L : ℝ) ≤ θ / ρ_min`.
   - ResNet (`ρ_res(V) = ε * ρ(V)`) stays uniform in depth `L` at `ε = 1 / L`. -/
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
end Paper.Chapters.Ch13_CoherentFittingDynamics.LockStepAndEuler.InterfaceMeanVarianceCascade
