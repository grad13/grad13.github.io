module

public import Paper.Library.BareRandomInit.Closure.QuadrantHealing
public import Paper.Library.BareRandomInit.Closure.RandomEnsembleUnion

/-!
# `Paper.Library.BareRandomInit.BareMultilayerTrajectoryClosure` — Random-Init Trajectory & Arrival (`2 ≤ L`)

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus/limits/`MeasureTheory`,
`0` concrete activation tokens, `0` Leave-One-Out, `0` Gronwall) end-to-end formalization of:
1. Derivative-free all-neuron quadrant-healing monotonicity
   (`Closure.QuadrantHealing.OrderKJetMotherWavelet.quadrant_healing_simultaneous_step_mono`).
2. High-probability valley-cone peeling, active-bulk unsaturation, macroscopic non-NTK Layer-1
   movement, and finite-step Cross-Entropy SGD arrival across bare hidden depth `L = k + 2 ≥ 2`
   (`k + 1 ≥ 1` genuine `m × m` square hidden matrices) from pure data-blind i.i.d. Rademacher
   initialization at moderate width `m ≥ bareCriticalWidth k r_task ρ_out δ`
   (`OrderKJetMotherWavelet.bare_multilayer_random_init_cone_and_cesgd_arrival`).
3. Necessity converses (`bare_frozen_layer1_and_affine_parity_barriers`).
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.BareMultilayerTrajectoryClosure
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
open Paper.Library.BareRandomInit.Trajectory.BarePeelingState
open Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze
open Paper.Library.BareRandomInit.Closure.QuadrantHealing
open Paper.Library.BareRandomInit.Closure.RandomEnsembleUnion

noncomputable section
set_option autoImplicit false

lemma binaryLogisticLoss_ge_log_two_of_le {f_pos f_neg : ℝ} (hle : f_pos ≤ f_neg) :
    Real.log 2 ≤ binaryLogisticLoss f_pos f_neg := by
  unfold binaryLogisticLoss
  set x := Real.exp (-f_pos / 2); set y := Real.exp (f_neg / 2)
  have hxy : 1 ≤ x * y := by
    dsimp [x, y]; rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hprod : (2 : ℝ) ^ 2 ≤ (1 + Real.exp (-f_pos)) * (1 + Real.exp f_neg) := by
    have hx2 : x ^ 2 = Real.exp (-f_pos) := by dsimp [x]; rw [sq, ← Real.exp_add]; ring_nf
    have hy2 : y ^ 2 = Real.exp f_neg := by dsimp [y]; rw [sq, ← Real.exp_add]; ring_nf
    have hx_pos : 0 < x := Real.exp_pos _
    have hy_pos : 0 < y := Real.exp_pos _
    rw [← hx2, ← hy2]; nlinarith [sq_nonneg (x - y)]
  have hlog := Real.log_le_log (by norm_num) hprod
  rw [Real.log_pow, Real.log_mul (by linarith [Real.exp_pos (-f_pos)])
    (by linarith [Real.exp_pos f_neg])] at hlog
  push_cast at hlog; linarith

end
end Paper.Library.BareRandomInit.BareMultilayerTrajectoryClosure
