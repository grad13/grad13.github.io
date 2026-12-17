module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.PacketsAndDAG.TreeDAGFiltration
public import Paper.Chapters.Ch10_DataAndScaling.TreeDAGSpectralCollapse
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch10_DataAndScaling.FourLeafBundlingWitness

Chapter 10 concrete 4-leaf tree bundling witness (`concrete_4leaf_tree_bundling_witness`).
-/

namespace Paper.Chapters.Ch10_DataAndScaling.FourLeafBundlingWitness
open Paper.Definition.TrainingAxioms.T1_DataLaplacian

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.PacketsAndDAG.TreeDAGFiltration
open Paper.Chapters.Ch10_DataAndScaling.TreeDAGSpectralCollapse
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Concrete 4-Leaf Binary Tree Witness (`EuclideanSpace ℝ (Fin 4)`)**:
Demonstrates non-vacuity of Theorems 10.4–10.6 on the 4-leaf binary tree:
`coherentLabel4 ∈ V₁` has zero depth-2 energy and `treeDirichlet = 4`, whereas
`crossBranchXOR4 ∉ V₁` concentrates in shell `2` (`‖bandProj ... 2‖^2 = 4`,
`treeDirichlet = 8 > 4`, depth-1 transfer error `4`, SSL transfer error `0`). -/
theorem concrete_4leaf_tree_bundling_witness :
    Monotone fourLeafFiltration ∧ fourLeafFiltration (Fin.last 2) = ⊤ ∧
    fourLeafLam 0 = 0 ∧ StrictMono fourLeafLam ∧
    coherentLabel4 ∈ fourLeafFiltration 1 ∧
    bandProj fourLeafFiltration 2 coherentLabel4 = 0 ∧
    ‖bandProj fourLeafFiltration 2 coherentLabel4‖ ^ 2 = 0 ∧
    treeDirichlet fourLeafFiltration fourLeafLam coherentLabel4 = 4 ∧
    treeDirichlet fourLeafFiltration fourLeafLam coherentLabel4 ≤
      fourLeafLam 1 * ‖coherentLabel4 - bandProj fourLeafFiltration 0 coherentLabel4‖ ^ 2 ∧
    crossBranchXOR4 ∉ fourLeafFiltration 1 ∧
    bandProj fourLeafFiltration 2 crossBranchXOR4 = crossBranchXOR4 ∧
    ‖bandProj fourLeafFiltration 2 crossBranchXOR4‖ ^ 2 = 4 ∧
    treeDirichlet fourLeafFiltration fourLeafLam crossBranchXOR4 = 8 ∧
    4 < treeDirichlet fourLeafFiltration fourLeafLam crossBranchXOR4 ∧
    ‖crossBranchXOR4 - ((fourLeafFiltration 2).starProjection crossBranchXOR4 :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 0 ∧
    ‖crossBranchXOR4 - ((fourLeafFiltration 1).starProjection crossBranchXOR4 :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 4 := by
  have hmono : Monotone fourLeafFiltration := fun a b hab v hv => by
    fin_cases a <;> fin_cases b <;> simp [fourLeafFiltration] at hv ⊢ <;>
      try (first | exact hv | exact absurd hab (by decide) |
        exact ⟨hv.1, hv.2.1.symm.trans hv.2.2⟩)
  have htop : fourLeafFiltration (Fin.last 2) = ⊤ := rfl
  have hcoh_mem : coherentLabel4 ∈ fourLeafFiltration 1 := ⟨rfl, rfl⟩
  have hcoh_b0 : bandProj fourLeafFiltration 0 coherentLabel4 = 0 := by
    change (constSubspace4.starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [constSubspace4_starProjection]; ext i
    simp only [toEuclid4, coherentLabel4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.zero_apply]
    norm_num
  have hcoh_b1 : bandProj fourLeafFiltration 1 coherentLabel4 = coherentLabel4 := by
    change ((fourLeafFiltration 1).starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) -
      ((fourLeafFiltration 0).starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) =
        coherentLabel4
    rw [starProjection_eq_self_of_mem (fourLeafFiltration 1) hcoh_mem,
      show ((fourLeafFiltration 0).starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) = 0
        from hcoh_b0, sub_zero]
  have hcoh_b2 : bandProj fourLeafFiltration 2 coherentLabel4 = 0 :=
    bandProj_eq_zero_of_mem_lt fourLeafFiltration hmono (by decide : (1 : Fin 3) < 2) hcoh_mem
  have hcoh_norm : ‖coherentLabel4‖ ^ 2 = 4 := by
    rw [norm_sq_euclid4]
    simp only [coherentLabel4, toEuclid4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hcoh_dir : treeDirichlet fourLeafFiltration fourLeafLam coherentLabel4 = 4 := by
    unfold treeDirichlet; rw [Fin.sum_univ_three, hcoh_b0, hcoh_b1, hcoh_b2]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, hcoh_norm,
      fourLeafLam]
    norm_num
  have hxor_p0 : ((fourLeafFiltration 0).starProjection crossBranchXOR4 :
      EuclideanSpace ℝ (Fin 4)) = 0 := by
    change (constSubspace4.starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [constSubspace4_starProjection]; ext i
    simp only [toEuclid4, crossBranchXOR4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.zero_apply]
    norm_num
  have hxor_p1 : ((fourLeafFiltration 1).starProjection crossBranchXOR4 :
      EuclideanSpace ℝ (Fin 4)) = 0 := by
    change (pairSubspace4.starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [pairSubspace4_starProjection]; ext i
    fin_cases i <;>
      simp only [toEuclid4, crossBranchXOR4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.zero_apply] <;>
      norm_num
  have hxor_b1 : bandProj fourLeafFiltration 1 crossBranchXOR4 = 0 := by
    change ((fourLeafFiltration 1).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) -
      ((fourLeafFiltration 0).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [hxor_p1, hxor_p0, sub_self]
  have hxor_b2 : bandProj fourLeafFiltration 2 crossBranchXOR4 = crossBranchXOR4 := by
    change ((fourLeafFiltration 2).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) -
      ((fourLeafFiltration 1).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) =
        crossBranchXOR4
    rw [starProjection_eq_self_of_mem (fourLeafFiltration 2) (htop ▸ Submodule.mem_top),
      hxor_p1, sub_zero]
  have hxor_norm : ‖crossBranchXOR4‖ ^ 2 = 4 := by
    rw [norm_sq_euclid4]
    simp only [crossBranchXOR4, toEuclid4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hxor_dir : treeDirichlet fourLeafFiltration fourLeafLam crossBranchXOR4 = 8 := by
    unfold treeDirichlet; rw [Fin.sum_univ_three, show bandProj fourLeafFiltration 0
      crossBranchXOR4 = 0 from hxor_p0, hxor_b1, hxor_b2]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, hxor_norm,
      fourLeafLam]
    norm_num
  refine ⟨hmono, htop, by norm_num [fourLeafLam], fun _ _ h => Nat.cast_lt.mpr h, hcoh_mem,
    hcoh_b2, by rw [hcoh_b2, norm_zero, zero_pow (by norm_num : 2 ≠ 0)], hcoh_dir,
    by rw [hcoh_dir, hcoh_b0, sub_zero, hcoh_norm]; norm_num [fourLeafLam],
    fun h => by have h01 : crossBranchXOR4 0 = crossBranchXOR4 1 := h.1
                simp only [crossBranchXOR4, toEuclid4, WithLp.ofLp_toLp,
                  Matrix.cons_val_zero, Matrix.cons_val_one] at h01
                norm_num at h01,
    hxor_b2, by rw [hxor_b2, hxor_norm], hxor_dir, by linarith,
    by rw [starProjection_eq_self_of_mem (fourLeafFiltration 2) (htop ▸ Submodule.mem_top),
         sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)],
    by rw [hxor_p1, sub_zero, hxor_norm]⟩

end
end
end Paper.Chapters.Ch10_DataAndScaling.FourLeafBundlingWitness
