module

public import Paper.Library.AutonomousM2SGD.BareMultilayerBootstrap

/-!
# Chapter 14 (Part 2): Bare Multilayer `(M2)` Anti-Trapped CE-SGD Arrival

Monograph theorem establishing autonomous multilayer CE-SGD arrival with anti-trapped
relay propagation under pure `(M2)` hypotheses.
-/

@[expose] public section

namespace Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.AutonomousArrival.BareMultilayerBootstrapClosure
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq)
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze
open Paper.Library.AutonomousM2SGD.BareMultilayerBootstrap

noncomputable section
set_option autoImplicit false

private lemma bareRelayBackprop_bounds (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {Δ_init : ℝ} (hΔ_eq : Δ_init = W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) (hΔ_pos : 0 < Δ_init) :
    ∀ {k : ℕ} {w_rel w_rel' : Fin k → ℝ} {h_in h_in' : Fin 2 → ℝ},
      (∀ i : Fin k, W.h / Δ_init ≤ w_rel i ∧ w_rel i ≤ w_rel' i) →
      Δ_init ≤ h_in 0 - h_in 1 → h_in 0 - h_in 1 ≤ h_in' 0 - h_in' 1 →
      let bp := bareRelayBackprop W z_2 w_rel h_in
      let bp' := bareRelayBackprop W z_2 w_rel' h_in'
      0 ≤ bp.1 ∧ (∀ i : Fin k, 0 ≤ bp.2.1 i) ∧
        Δ_init ≤ bp.2.2 0 - bp.2.2 1 ∧ bp.2.2 0 - bp.2.2 1 ≤ bp'.2.2 0 - bp'.2.2 1 ∧
        ((∀ i : Fin k, w_rel i = W.h / Δ_init) → h_in 0 - h_in 1 = Δ_init →
          0 < bp.1 ∧ (∀ i : Fin k, 0 < bp.2.1 i) ∧ bp.2.2 0 - bp.2.2 1 = Δ_init)
  | 0, _, _, _, _, _, hΔ_lo, hΔ_inc =>
      ⟨zero_le_one, fun i => Fin.elim0 i, hΔ_lo, hΔ_inc,
        fun _ hEq => ⟨ zero_lt_one, fun i => Fin.elim0 i, hEq ⟩⟩
  | k + 1, w_rel, w_rel', h_in, h_in', hw, hΔ_lo, hΔ_inc => by
      have hh := W.hh_pos
      obtain ⟨hw0_lo, hw0_inc⟩ := hw 0
      have hw0_pos : 0 < w_rel 0 := lt_of_lt_of_le (div_pos hh hΔ_pos) hw0_lo
      have hu_lo : W.h ≤ w_rel 0 * (h_in 0 - h_in 1) := by
        have hm := mul_le_mul hw0_lo hΔ_lo hΔ_pos.le hw0_pos.le
        rwa [div_mul_cancel₀ _ hΔ_pos.ne'] at hm
      have hu_inc : w_rel 0 * (h_in 0 - h_in 1) ≤ w_rel' 0 * (h_in' 0 - h_in' 1) :=
        mul_le_mul hw0_inc hΔ_inc (hΔ_pos.le.trans hΔ_lo) (hw0_pos.le.trans hw0_inc)
      obtain ⟨c0, c1⟩ := bareCrossEval_gap W z_2 (w_rel 0) h_in
      obtain ⟨c0', c1'⟩ := bareCrossEval_gap W z_2 (w_rel' 0) h_in'
      have hnext_lo : Δ_init ≤ bareCrossEval W.σ z_2 (w_rel 0) h_in 0 -
          bareCrossEval W.σ z_2 (w_rel 0) h_in 1 := by
        rw [c0, c1, hΔ_eq]
        linarith [W.hσ_mono (z_2 + W.h) (z_2 + w_rel 0 * (h_in 0 - h_in 1)) (by linarith),
          W.hσ_mono (z_2 - w_rel 0 * (h_in 0 - h_in 1)) (z_2 - W.h) (by linarith)]
      have hnext_inc : bareCrossEval W.σ z_2 (w_rel 0) h_in 0 - bareCrossEval W.σ z_2 (w_rel 0) h_in 1 ≤
          bareCrossEval W.σ z_2 (w_rel' 0) h_in' 0 - bareCrossEval W.σ z_2 (w_rel' 0) h_in' 1 := by
        rw [c0, c1, c0', c1']
        linarith [W.hσ_mono (z_2 + w_rel 0 * (h_in 0 - h_in 1)) (z_2 + w_rel' 0 * (h_in' 0 - h_in' 1)) (by linarith),
          W.hσ_mono (z_2 - w_rel' 0 * (h_in' 0 - h_in' 1)) (z_2 - w_rel 0 * (h_in 0 - h_in 1)) (by linarith)]
      have ih := bareRelayBackprop_bounds W z_2 hΔ_eq hΔ_pos
        (w_rel := fun i => w_rel i.succ) (w_rel' := fun i => w_rel' i.succ)
        (fun i => hw i.succ) hnext_lo hnext_inc
      have hsec_nn : 0 ≤ symSecant W.σ W.h (z_2 + w_rel 0 * (h_in 0 - h_in 1)) +
          symSecant W.σ W.h (z_2 - w_rel 0 * (h_in 0 - h_in 1)) :=
        add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
      simp only [bareRelayBackprop]
      refine ⟨mul_nonneg (mul_nonneg ih.1 hw0_pos.le) hsec_nn, fun i => ?_,
        ih.2.2.1, ih.2.2.2.1, fun hw_eq hEq => ?_⟩
      · refine Fin.cases ?_ (fun j => ih.2.1 j) i
        exact mul_nonneg (mul_nonneg ih.1 hsec_nn) (hΔ_pos.le.trans hΔ_lo)
      · have hu_eq : w_rel 0 * (h_in 0 - h_in 1) = W.h := by
          rw [hw_eq 0, hEq, div_mul_cancel₀ _ hΔ_pos.ne']
        have hnext_eq : bareCrossEval W.σ z_2 (w_rel 0) h_in 0 -
            bareCrossEval W.σ z_2 (w_rel 0) h_in 1 = Δ_init := by
          rw [c0, c1, hu_eq, hΔ_eq]
        obtain ⟨hg_pos, hgr_pos, hout_eq⟩ := ih.2.2.2.2 (fun i => hw_eq i.succ) hnext_eq
        have hsec_pos : 0 < symSecant W.σ W.h (z_2 + w_rel 0 * (h_in 0 - h_in 1)) +
            symSecant W.σ W.h (z_2 - w_rel 0 * (h_in 0 - h_in 1)) := by
          rw [hu_eq]
          have htel := secant_pair_sum_floor_on_h W hh.le le_rfl (z_2 := z_2)
          rw [← hΔ_eq] at htel
          exact pos_of_mul_pos_right (lt_of_lt_of_le hΔ_pos htel) (by positivity : 0 ≤ 2 * W.h)
        refine ⟨mul_pos (mul_pos hg_pos hw0_pos) hsec_pos, fun i => ?_, hout_eq⟩
        refine Fin.cases ?_ (fun j => hgr_pos j) i
        rw [hu_eq] at hsec_pos
        rw [hu_eq, hEq]; exact mul_pos (mul_pos hg_pos hsec_pos) hΔ_pos


/-- **Theorem 4 (`bare_multilayer_m2_antitrapped_cesgd_arrival`)**:
For every `OrderKJetMotherWavelet`, `z_star ∈ W.S_active`, and arbitrary hidden depth `L ≥ 1`,
from anti-trapped zero-readout initialization (`θ_0.v_out = 0`, where first-order hidden NTK
Jacobians vanish identically), simultaneous all-layer `(M2)` CE-SGD at any step size `0 < η ≤ η_max`
strictly updates Layer 1 and all `L - 1` hidden relay layers while driving two-valley Cross-Entropy
loss below `ε_goal`. -/
theorem bare_multilayer_m2_antitrapped_cesgd_arrival (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (L : ℕ) (hL : 1 ≤ L) {d : ℕ} (μ_val : Fin d → ℝ) (hμ_pos : 0 < vecNormSq μ_val)
    {ε_goal : ℝ} (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    ∃ (r : ℕ) (η_max : ℝ),
      r ≤ W.k_star - 2 ∧ 0 < η_max ∧
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let θ_0 : BareMultilayerParam (L - 1) d := bareMultilayerInit W z_2 (L - 1) μ_val
      θ_0.v_out = 0 ∧
      (bareDeepStack z_2 θ_0.w₁ θ_0.w_rel).stackDepth = L ∧
      (∀ η : ℝ, 0 < η → η ≤ η_max →
        ∃ τ : ℕ,
          let θ_τ := bareMultilayerTraj W z_2 μ_val η θ_0 τ
          (bareDeepStack z_2 θ_τ.w₁ θ_τ.w_rel).stackDepth = L ∧
          bareMultilayerValleyLoss W z_2 μ_val θ_τ ≤ ε_goal ∧
          θ_τ.w₁ ≠ θ_0.w₁ ∧
          (∀ i : Fin (L - 1), θ_0.w_rel i < θ_τ.w_rel i)) := by
  have hh := W.hh_pos; have _ := hε_lt
  obtain ⟨_, _, r, hr_le, hgap, _, _⟩ := W.derived_active_ball_secant_floor hz_star
  set z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set Δ_init : ℝ := W.σ (z_2 + W.h) - W.σ (z_2 - W.h)
  have hΔ_pos : 0 < Δ_init := lt_of_lt_of_le (by have := W.hκ_pos; positivity) hgap
  set k : ℕ := L - 1
  have hkL : k + 1 = L := Nat.sub_add_cancel hL
  refine ⟨r, 1, hr_le, zero_lt_one, rfl, (bareDeepStack_depth z_2 _ _).trans hkL, ?_⟩
  intro η hη0 _
  set θ_0 : BareMultilayerParam k d := bareMultilayerInit W z_2 k μ_val
  set α_0 : ℝ := W.h / vecNormSq μ_val
  have hα0_pos : 0 < α_0 := div_pos hh hμ_pos
  let traj := bareMultilayerTraj W z_2 μ_val η θ_0
  have hlogit_eq : ∀ (α v : ℝ) (w_rel : Fin k → ℝ),
      let θ : BareMultilayerParam k d := { w₁ := α • μ_val, w_rel := w_rel, v_out := v }
      let h_1 : Fin 2 → ℝ := ![W.σ (z_2 + α * vecNormSq μ_val), W.σ (z_2 - α * vecNormSq μ_val)]
      let h_L := (bareRelayBackprop W z_2 w_rel h_1).2.2
      (fun j => W.σ (((bareFirstMat θ.w₁).mulVec μ_val) j + z_2)) = h_1 ∧
        bareMultilayerLogit W z_2 θ μ_val = v * (h_L 0 - h_L 1) ∧
        bareMultilayerLogit W z_2 θ (-μ_val) = -(v * (h_L 0 - h_L 1)) := by
    intro α v w_rel θ h_1 h_L
    have hdot_sum : ∑ x, α * μ_val x * μ_val x = α * vecNormSq μ_val := by
      simpa only [dotProduct, Pi.smul_apply, smul_eq_mul] using smul_dot_self α μ_val
    have hh1_pos : (fun j => W.σ (((bareFirstMat θ.w₁).mulVec μ_val) j + z_2)) = h_1 := by
      ext j
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hj with rfl | rfl
      · have h0 : ((bareFirstMat θ.w₁).mulVec μ_val) 0 = α * vecNormSq μ_val := by
          simp [bareFirstMat, θ, Matrix.mulVec, dotProduct, hdot_sum]
        rw [h0]; exact congrArg W.σ (by ring)
      · have h1 : ((bareFirstMat θ.w₁).mulVec μ_val) 1 = -(α * vecNormSq μ_val) := by
          simp [bareFirstMat, θ, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, hdot_sum]
        rw [h1]; exact congrArg W.σ (by ring)
    have hh1_neg : (fun j => W.σ (((bareFirstMat θ.w₁).mulVec (-μ_val)) j + z_2)) = ![h_1 1, h_1 0] := by
      ext j
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hj with rfl | rfl
      · have h0 : ((bareFirstMat θ.w₁).mulVec (-μ_val)) 0 = -(α * vecNormSq μ_val) := by
          simp [bareFirstMat, θ, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, hdot_sum]
        rw [h0]; exact congrArg W.σ (by ring)
      · have h1 : ((bareFirstMat θ.w₁).mulVec (-μ_val)) 1 = α * vecNormSq μ_val := by
          simp [bareFirstMat, θ, Matrix.mulVec, dotProduct, hdot_sum]
        rw [h1]; exact congrArg W.σ (by ring)
    have heval_pos : evalM2Hidden W.σ (bareDeepStack z_2 θ.w₁ w_rel) μ_val = h_L := by
      rw [bareDeepStack_eval_eq, hh1_pos]
    have heval_neg : evalM2Hidden W.σ (bareDeepStack z_2 θ.w₁ w_rel) (-μ_val) = ![h_L 1, h_L 0] := by
      rw [bareDeepStack_eval_eq, hh1_neg, (bareRelayBackprop_eval_and_swap W z_2 w_rel h_1).2]
    refine ⟨hh1_pos, ?_, ?_⟩
    · unfold bareMultilayerLogit evalM2MLP; rw [heval_pos]; simp [Fin.sum_univ_two]; ring
    · unfold bareMultilayerLogit evalM2MLP; rw [heval_neg]; simp [Fin.sum_univ_two]; ring
  have htraj_inv : ∀ t : ℕ, ∃ α : ℝ, (traj t).w₁ = α • μ_val ∧
      α_0 ≤ α ∧ (∀ i : Fin k, W.h / Δ_init ≤ (traj t).w_rel i) ∧ 0 ≤ (traj t).v_out := by
    intro t; induction t with
    | zero => exact ⟨α_0, rfl, le_rfl, fun _ => le_rfl, le_rfl⟩
    | succ t ih =>
      obtain ⟨α, hw1, hα_lo, hw_lo, hv_lo⟩ := ih
      have hl := hlogit_eq α (traj t).v_out (traj t).w_rel
      set h_1 : Fin 2 → ℝ := ![W.σ (z_2 + α * vecNormSq μ_val), W.σ (z_2 - α * vecNormSq μ_val)]
      have hu_lo : W.h ≤ α * vecNormSq μ_val := by
        have := mul_le_mul_of_nonneg_right hα_lo hμ_pos.le
        rwa [div_mul_cancel₀ _ hμ_pos.ne'] at this
      have hh1_lo : Δ_init ≤ h_1 0 - h_1 1 := by
        dsimp [h_1, Δ_init]
        linarith [W.hσ_mono (z_2 + W.h) (z_2 + α * vecNormSq μ_val) (by linarith),
          W.hσ_mono (z_2 - α * vecNormSq μ_val) (z_2 - W.h) (by linarith)]
      have hbp := bareRelayBackprop_bounds W z_2 rfl hΔ_pos (fun i => ⟨hw_lo i, le_rfl⟩) hh1_lo le_rfl
      set bp := bareRelayBackprop W z_2 (traj t).w_rel h_1
      set q := logisticResidual ((traj t).v_out * (bp.2.2 0 - bp.2.2 1))
      have hq_pos := (logisticResidual_bounds ((traj t).v_out * (bp.2.2 0 - bp.2.2 1))).1
      have hsec1 : 0 ≤ symSecant W.σ W.h (z_2 + ((traj t).w₁ ⬝ᵥ μ_val)) +
          symSecant W.σ W.h (z_2 - ((traj t).w₁ ⬝ᵥ μ_val)) :=
        add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
      have hhh : (fun j => W.σ (((bareFirstMat (traj t).w₁).mulVec μ_val) j + z_2)) = h_1 := by
        simpa [hw1] using hl.1
      refine ⟨α + (η / 2) * q * (traj t).v_out * bp.1 *
        (symSecant W.σ W.h (z_2 + ((traj t).w₁ ⬝ᵥ μ_val)) +
          symSecant W.σ W.h (z_2 - ((traj t).w₁ ⬝ᵥ μ_val))), ?_, ?_, ?_, ?_⟩
      · ext l; simp [traj, bareMultilayerTraj, bareMultilayerStep, hhh, bp, q]; rw [hw1]
        simp [Pi.smul_apply, smul_eq_mul]; ring
      · exact hα_lo.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by positivity) hq_pos.le) hv_lo) hbp.1) hsec1))
      · intro i; simp only [traj, bareMultilayerTraj, bareMultilayerStep, hhh]
        exact (hw_lo i).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg
          (mul_nonneg (by positivity) hq_pos.le) hv_lo) (hbp.2.1 i)))
      · simp only [traj, bareMultilayerTraj, bareMultilayerStep, hhh]
        exact hv_lo.trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hη0.le hq_pos.le) (hΔ_pos.le.trans hbp.2.2.1)))
  have hstep_mono : ∀ t : ℕ, ∃ α α' : ℝ,
      (traj t).w₁ = α • μ_val ∧ (traj (t + 1)).w₁ = α' • μ_val ∧ α ≤ α' ∧
      (∀ i : Fin k, (traj t).w_rel i ≤ (traj (t + 1)).w_rel i) ∧
      (traj t).v_out ≤ (traj (t + 1)).v_out ∧
      bareMultilayerValleyLoss W z_2 μ_val (traj (t + 1)) ≤ bareMultilayerValleyLoss W z_2 μ_val (traj t) ∧
      η * logisticResidual (bareMultilayerLogit W z_2 (traj t) μ_val) * Δ_init ≤
        (traj (t + 1)).v_out - (traj t).v_out ∧
      (traj t).v_out * Δ_init ≤ bareMultilayerLogit W z_2 (traj t) μ_val := by
    intro t
    obtain ⟨α, hw1, hα_lo, hw_lo, hv_lo⟩ := htraj_inv t
    have hl := hlogit_eq α (traj t).v_out (traj t).w_rel
    set h_1 : Fin 2 → ℝ := ![W.σ (z_2 + α * vecNormSq μ_val), W.σ (z_2 - α * vecNormSq μ_val)]
    have hhh : (fun j => W.σ (((bareFirstMat (traj t).w₁).mulVec μ_val) j + z_2)) = h_1 := by
      simpa [hw1] using hl.1
    have hu_lo : W.h ≤ α * vecNormSq μ_val := by
      have := mul_le_mul_of_nonneg_right hα_lo hμ_pos.le; rwa [div_mul_cancel₀ _ hμ_pos.ne'] at this
    have hh1_lo : Δ_init ≤ h_1 0 - h_1 1 := by
      dsimp [h_1, Δ_init]
      linarith [W.hσ_mono (z_2 + W.h) (z_2 + α * vecNormSq μ_val) (by linarith),
        W.hσ_mono (z_2 - α * vecNormSq μ_val) (z_2 - W.h) (by linarith)]
    have hbp_t := bareRelayBackprop_bounds W z_2 rfl hΔ_pos (fun i => ⟨hw_lo i, le_rfl⟩) hh1_lo le_rfl
    set bp := bareRelayBackprop W z_2 (traj t).w_rel h_1
    set q := logisticResidual ((traj t).v_out * (bp.2.2 0 - bp.2.2 1))
    have hq_pos := (logisticResidual_bounds ((traj t).v_out * (bp.2.2 0 - bp.2.2 1))).1
    have hsec1 : 0 ≤ symSecant W.σ W.h (z_2 + ((traj t).w₁ ⬝ᵥ μ_val)) +
        symSecant W.σ W.h (z_2 - ((traj t).w₁ ⬝ᵥ μ_val)) :=
      add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
    set α' := α + (η / 2) * q * (traj t).v_out * bp.1 *
      (symSecant W.σ W.h (z_2 + ((traj t).w₁ ⬝ᵥ μ_val)) +
        symSecant W.σ W.h (z_2 - ((traj t).w₁ ⬝ᵥ μ_val)))
    have hw1' : (traj (t + 1)).w₁ = α' • μ_val := by
      ext l; simp [traj, bareMultilayerTraj, bareMultilayerStep, hhh, bp, q, α']; rw [hw1]
      simp [Pi.smul_apply, smul_eq_mul]; ring
    have hα_inc : α ≤ α' := le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) hq_pos.le) hv_lo) hbp_t.1) hsec1)
    have hw_inc : ∀ i : Fin k, (traj t).w_rel i ≤ (traj (t + 1)).w_rel i := fun i => by
      simp only [traj, bareMultilayerTraj, bareMultilayerStep, hhh]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq_pos.le) hv_lo) (hbp_t.2.1 i))
    have hv_inc : (traj t).v_out ≤ (traj (t + 1)).v_out := by
      simp only [traj, bareMultilayerTraj, bareMultilayerStep, hhh]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hη0.le hq_pos.le) (hΔ_pos.le.trans hbp_t.2.2.1))
    set h_1' : Fin 2 → ℝ := ![W.σ (z_2 + α' * vecNormSq μ_val), W.σ (z_2 - α' * vecNormSq μ_val)]
    have hh1_inc : h_1 0 - h_1 1 ≤ h_1' 0 - h_1' 1 := by
      have := mul_le_mul_of_nonneg_right hα_inc hμ_pos.le
      dsimp [h_1, h_1']
      linarith [W.hσ_mono (z_2 + α * vecNormSq μ_val) (z_2 + α' * vecNormSq μ_val) (by linarith),
        W.hσ_mono (z_2 - α' * vecNormSq μ_val) (z_2 - α * vecNormSq μ_val) (by linarith)]
    have hbp_inc := bareRelayBackprop_bounds W z_2 rfl hΔ_pos (fun i => ⟨hw_lo i, hw_inc i⟩) hh1_lo hh1_inc
    have hl_t : bareMultilayerLogit W z_2 (traj t) μ_val = (traj t).v_out * (bp.2.2 0 - bp.2.2 1) ∧
        bareMultilayerLogit W z_2 (traj t) (-μ_val) = -((traj t).v_out * (bp.2.2 0 - bp.2.2 1)) := by
      have heq_t : traj t = { w₁ := α • μ_val, w_rel := (traj t).w_rel, v_out := (traj t).v_out } := by
        cases h : traj t; simp only [h] at hw1 ⊢; rw [hw1]
      have hl_pos := hl.2.1; rw [← heq_t] at hl_pos
      have hl_neg := hl.2.2; rw [← heq_t] at hl_neg
      exact ⟨hl_pos, hl_neg⟩
    have hl' := hlogit_eq α' (traj (t + 1)).v_out (traj (t + 1)).w_rel
    have hl_t1 : bareMultilayerLogit W z_2 (traj (t + 1)) μ_val =
          (traj (t + 1)).v_out * ((bareRelayBackprop W z_2 (traj (t + 1)).w_rel h_1').2.2 0 -
            (bareRelayBackprop W z_2 (traj (t + 1)).w_rel h_1').2.2 1) ∧
        bareMultilayerLogit W z_2 (traj (t + 1)) (-μ_val) =
          -((traj (t + 1)).v_out * ((bareRelayBackprop W z_2 (traj (t + 1)).w_rel h_1').2.2 0 -
            (bareRelayBackprop W z_2 (traj (t + 1)).w_rel h_1').2.2 1)) := by
      have heq_t1 : traj (t + 1) =
          { w₁ := α' • μ_val, w_rel := (traj (t + 1)).w_rel, v_out := (traj (t + 1)).v_out } := by
        cases h : traj (t + 1); simp only [h] at hw1' ⊢; rw [hw1']
      have hl1_pos := hl'.2.1; rw [← heq_t1] at hl1_pos
      have hl1_neg := hl'.2.2; rw [← heq_t1] at hl1_neg
      exact ⟨hl1_pos, hl1_neg⟩
    refine ⟨α, α', hw1, hw1', hα_inc, hw_inc, hv_inc, ?_, ?_, ?_⟩
    · unfold bareMultilayerValleyLoss; rw [hl_t.1, hl_t.2, hl_t1.1, hl_t1.2]
      exact binaryLogisticLoss_sym_anti (mul_le_mul hv_inc hbp_inc.2.2.2.1
        (hΔ_pos.le.trans hbp_t.2.2.1) (hv_lo.trans hv_inc))
    · rw [hl_t.1]
      have hv_step_eq : (traj (t + 1)).v_out - (traj t).v_out = η * q * (bp.2.2 0 - bp.2.2 1) := by
        change (bareMultilayerStep W z_2 μ_val η (traj t)).v_out - (traj t).v_out = _
        simp only [bareMultilayerStep, hhh]
        dsimp [bp, q]
        ring
      rw [hv_step_eq]
      exact mul_le_mul_of_nonneg_left hbp_t.2.2.1 (mul_nonneg hη0.le hq_pos.le)
    · rw [hl_t.1]; exact mul_le_mul_of_nonneg_left hbp_t.2.2.1 hv_lo
  have hstep2_strict : ∃ α_2 : ℝ, (traj 2).w₁ = α_2 • μ_val ∧ α_0 < α_2 ∧
      ∀ i : Fin k, θ_0.w_rel i < (traj 2).w_rel i := by
    have h1_eq : (traj 1).w₁ = α_0 • μ_val ∧ (traj 1).w_rel = θ_0.w_rel ∧ 0 < (traj 1).v_out := by
      have hl0 := hlogit_eq α_0 0 θ_0.w_rel
      have hu0 : α_0 * vecNormSq μ_val = W.h := div_mul_cancel₀ _ hμ_pos.ne'
      set h_10 : Fin 2 → ℝ := ![W.σ (z_2 + W.h), W.σ (z_2 - W.h)]
      have hhh0 : (fun j => W.σ (((bareFirstMat θ_0.w₁).mulVec μ_val) j + z_2)) = h_10 := by
        simpa [θ_0, bareMultilayerInit, α_0, hu0, h_10] using hl0.1
      have hbp0 := (bareRelayBackprop_bounds W z_2 rfl hΔ_pos (w_rel := θ_0.w_rel) (w_rel' := θ_0.w_rel)
        (h_in := h_10) (h_in' := h_10) (fun _ => ⟨le_rfl, le_rfl⟩) le_rfl le_rfl).2.2.2.2
        (fun _ => rfl) rfl
      refine ⟨by ext l; simp [traj, bareMultilayerTraj, bareMultilayerStep, θ_0, bareMultilayerInit, α_0],
        by ext i; simp [traj, bareMultilayerTraj, bareMultilayerStep, θ_0, bareMultilayerInit], ?_⟩
      simp only [traj, bareMultilayerTraj, bareMultilayerStep, hhh0]
      have hv00 : θ_0.v_out = 0 := rfl
      rw [hv00, zero_mul, zero_add, hbp0.2.2]
      exact mul_pos (mul_pos hη0 (logisticResidual_bounds 0).1) hΔ_pos
    have hl1 := hlogit_eq α_0 (traj 1).v_out θ_0.w_rel
    have hu0 : α_0 * vecNormSq μ_val = W.h := div_mul_cancel₀ _ hμ_pos.ne'
    set h_10 : Fin 2 → ℝ := ![W.σ (z_2 + W.h), W.σ (z_2 - W.h)]
    have hhh1 : (fun j => W.σ (((bareFirstMat (traj 1).w₁).mulVec μ_val) j + z_2)) = h_10 := by
      rw [h1_eq.1]; simpa [hu0, h_10] using hl1.1
    have hbp1 := (bareRelayBackprop_bounds W z_2 rfl hΔ_pos (w_rel := θ_0.w_rel) (w_rel' := θ_0.w_rel)
      (h_in := h_10) (h_in' := h_10) (fun _ => ⟨le_rfl, le_rfl⟩) le_rfl le_rfl).2.2.2.2
      (fun _ => rfl) rfl
    have hdot1 : (traj 1).w₁ ⬝ᵥ μ_val = W.h := by
      rw [h1_eq.1, smul_dot_self, hu0]
    have hsec1_pos : 0 < symSecant W.σ W.h (z_2 + ((traj 1).w₁ ⬝ᵥ μ_val)) +
        symSecant W.σ W.h (z_2 - ((traj 1).w₁ ⬝ᵥ μ_val)) := by
      rw [hdot1]
      have htel := secant_pair_sum_floor_on_h W hh.le le_rfl (z_2 := z_2)
      exact pos_of_mul_pos_right (lt_of_lt_of_le hΔ_pos htel) (by positivity : 0 ≤ 2 * W.h)
    set bp := bareRelayBackprop W z_2 θ_0.w_rel h_10
    set q1 := logisticResidual ((traj 1).v_out * (bp.2.2 0 - bp.2.2 1))
    have hq1_pos := (logisticResidual_bounds ((traj 1).v_out * (bp.2.2 0 - bp.2.2 1))).1
    refine ⟨α_0 + (η / 2) * q1 * (traj 1).v_out * bp.1 *
      (symSecant W.σ W.h (z_2 + ((traj 1).w₁ ⬝ᵥ μ_val)) +
        symSecant W.σ W.h (z_2 - ((traj 1).w₁ ⬝ᵥ μ_val))), ?_, ?_, fun i => ?_⟩
    · ext l; change (bareMultilayerStep W z_2 μ_val η (traj 1)).w₁ l = _
      simp only [bareMultilayerStep, hhh1, h1_eq.2.1, bp, q1]
      rw [h1_eq.1]; simp [Pi.smul_apply, smul_eq_mul]; ring
    · exact lt_add_of_pos_right _ (mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hq1_pos)
        h1_eq.2.2) hbp1.1) hsec1_pos)
    · change θ_0.w_rel i < (bareMultilayerStep W z_2 μ_val η (traj 1)).w_rel i
      simp only [bareMultilayerStep, hhh1, h1_eq.2.1]
      exact lt_add_of_pos_right _ (mul_pos (mul_pos (mul_pos (by positivity) hq1_pos)
        h1_eq.2.2) (hbp1.2.1 i))
  set q_min : ℝ := ε_goal / (1 + ε_goal)
  have hq_min : 0 < q_min := div_pos hε_pos (by linarith)
  obtain ⟨τ_hit, hhit, _⟩ := first_hit_of_bounded_step
    (fun t => ε_goal < bareMultilayerValleyLoss W z_2 μ_val (traj t))
    (fun t => (traj t).v_out) (B := 1 / (ε_goal * Δ_init)) (δ := η * q_min * Δ_init)
    le_rfl (by positivity) fun t hgt => by
      obtain ⟨α, _, hw1, _, _, _, _, _, hv_step, hf_lb⟩ := hstep_mono t
      have hl := hlogit_eq α (traj t).v_out (traj t).w_rel
      have heq_t : traj t = { w₁ := α • μ_val, w_rel := (traj t).w_rel, v_out := (traj t).v_out } := by
        cases h : traj t; simp only [h] at hw1 ⊢; rw [hw1]
      have hsym : bareMultilayerValleyLoss W z_2 μ_val (traj t) =
          binaryLogisticLoss (bareMultilayerLogit W z_2 (traj t) μ_val)
            (-bareMultilayerLogit W z_2 (traj t) μ_val) := by
        unfold bareMultilayerValleyLoss
        have h1 := hl.2.1; rw [← heq_t] at h1
        have h2 := hl.2.2; rw [← heq_t] at h2
        rw [h1, h2]
      rw [hsym] at hgt
      obtain ⟨hq_lb, hf_ub⟩ := residual_and_logit_of_sym_loss_gt hε_pos hgt
      have hvb : (traj t).v_out ≤ 1 / (ε_goal * Δ_init) := by
        rw [le_div_iff₀ (mul_pos hε_pos hΔ_pos)]
        have := (lt_div_iff₀ hε_pos).mp (lt_of_le_of_lt hf_lb hf_ub); linarith
      refine ⟨hvb, ?_⟩
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_lb hη0.le) hΔ_pos.le
      linarith
  set τ := max τ_hit 2
  refine ⟨τ, (bareDeepStack_depth z_2 _ _).trans hkL, ?_, ?_, ?_⟩
  · have hloss_hit : bareMultilayerValleyLoss W z_2 μ_val (traj τ_hit) ≤ ε_goal := le_of_not_gt hhit
    have hmono_loss : ∀ a b : ℕ, a ≤ b →
        bareMultilayerValleyLoss W z_2 μ_val (traj b) ≤
          bareMultilayerValleyLoss W z_2 μ_val (traj a) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact (hstep_mono _).choose_spec.choose_spec.2.2.2.2.2.1.trans ih
    exact (hmono_loss τ_hit τ (le_max_left _ _)).trans hloss_hit
  · obtain ⟨α_2, hw2, hα2_gt, _⟩ := hstep2_strict
    have h2_le : 2 ≤ τ := le_max_right _ _
    have hα_grow : ∀ n : ℕ, 2 ≤ n → ∃ α_n : ℝ, (traj n).w₁ = α_n • μ_val ∧ α_2 ≤ α_n := by
      intro n hn; induction hn with
      | refl => exact ⟨α_2, hw2, le_rfl⟩
      | @step m _ ih =>
        obtain ⟨α_m, hwm, hle_m⟩ := ih
        obtain ⟨β, β', hβ, hβ', hβ_le, _⟩ := hstep_mono m
        have hEq : α_m = β := by
          have hd : (α_m • μ_val) ⬝ᵥ μ_val = (β • μ_val) ⬝ᵥ μ_val := by rw [← hwm, hβ]
          rw [smul_dot_self, smul_dot_self] at hd
          exact mul_right_cancel₀ hμ_pos.ne' hd
        exact ⟨β', hβ', hle_m.trans (hEq ▸ hβ_le)⟩
    obtain ⟨α_τ, hwτ, hατ_ge⟩ := hα_grow τ h2_le
    intro heq
    have hd : (α_τ • μ_val) ⬝ᵥ μ_val = (α_0 • μ_val) ⬝ᵥ μ_val := by
      rw [← hwτ, heq]; rfl
    rw [smul_dot_self, smul_dot_self] at hd
    have : α_τ = α_0 := mul_right_cancel₀ hμ_pos.ne' hd
    linarith
  · intro i
    obtain ⟨_, _, _, hw2_gt⟩ := hstep2_strict
    have h2_le : 2 ≤ τ := le_max_right _ _
    have hw_grow : ∀ n : ℕ, 2 ≤ n → (traj 2).w_rel i ≤ (traj n).w_rel i := by
      intro n hn; induction hn with
      | refl => exact le_rfl
      | @step m _ ih => exact ih.trans ((hstep_mono m).choose_spec.choose_spec.2.2.2.1 i)
    exact (hw2_gt i).trans_le (hw_grow τ h2_le)

end
end Paper.Chapters.Ch14_RatchetMetricFlow.Part2_ClosureAndArrival.AutonomousArrival.BareMultilayerBootstrapClosure
