module

public import Paper.Definition.VanillaModels.TwoLayerM2Model
public import Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze
public import Paper.Library.JetWaveletClosure.OrderKMotherWavelet
public import Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure

/-!
# `Paper.Library.AutonomousM2SGD.BareMultilayerBootstrap`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens) arbitrary-depth
(`L ≥ 1`) bare multilayer `(M2)` simultaneous all-layer Cross-Entropy SGD bootstrap
(`bare_multilayer_m2_antitrapped_cesgd_arrival`) from zero initial readout `v_out(0) = 0`.
-/

@[expose] public section
namespace Paper.Library.AutonomousM2SGD.BareMultilayerBootstrap

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze

noncomputable section
set_option autoImplicit false

/-! ## Section 4 — Arbitrary-Depth (`L ≥ 1`) Bare Multilayer `(M2)` Anti-Trapped CE-SGD -/

/-- First hidden weight matrix `2 × d` pairing `+w₁` and `-w₁`. -/
def bareFirstMat {d : ℕ} (w₁ : Fin d → ℝ) : Matrix (Fin 2) (Fin d) ℝ :=
  Matrix.of fun c l => if c = 0 then w₁ l else -w₁ l

/-- Cross-coupled antipodal `2 × 2` hidden relay matrix `![![w, -w], ![-w, w]]`. -/
def bareCrossMat (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun c c' => if c = c' then w else -w

/-- Inductive relay hidden stack of depth `k ≥ 1`. -/
def bareRelayChain (z_init : ℝ) : {k : ℕ} → (Fin k → ℝ) → AffineHiddenStack 2 2
  | 0, _ => .single (bareCrossMat 0) (fun _ => z_init)
  | 1, w_rel => .single (bareCrossMat (w_rel 0)) (fun _ => z_init)
  | _ + 2, w_rel =>
      .cons (bareCrossMat (w_rel 0)) (fun _ => z_init)
        (bareRelayChain z_init (fun i => w_rel i.succ))

/-- Full `(k + 1)`-hidden-layer `AffineHiddenStack d 2` evaluated via `evalM2MLP W.σ`. -/
def bareDeepStack {d : ℕ} (z_init : ℝ) (w₁ : Fin d → ℝ) :
    {k : ℕ} → (Fin k → ℝ) → AffineHiddenStack d 2
  | 0, _ => .single (bareFirstMat w₁) (fun _ => z_init)
  | _ + 1, w_rel => .cons (bareFirstMat w₁) (fun _ => z_init) (bareRelayChain z_init w_rel)

/-- Bare `(k + 1)`-hidden-layer `(M2)` forward logit via `evalM2MLP`. -/
def bareMultilayerLogit (W : OrderKJetMotherWavelet) {k d : ℕ} (z_init : ℝ)
    (θ : BareMultilayerParam k d) (x : Fin d → ℝ) : ℝ :=
  evalM2MLP W.σ (bareDeepStack z_init θ.w₁ θ.w_rel) ![θ.v_out, -θ.v_out] 0 x

/-- Two-valley Cross-Entropy loss of the `(k + 1)`-hidden-layer bare `(M2)` MLP. -/
def bareMultilayerValleyLoss (W : OrderKJetMotherWavelet) {k d : ℕ} (z_init : ℝ)
    (μ_val : Fin d → ℝ) (θ : BareMultilayerParam k d) : ℝ :=
  binaryLogisticLoss (bareMultilayerLogit W z_init θ μ_val) (bareMultilayerLogit W z_init θ (-μ_val))

def bareCrossEval (σ : ℝ → ℝ) (z_init w : ℝ) (h : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j => σ (((bareCrossMat w).mulVec h) j + z_init)

/-- Exact chain-rule forward + discrete-jet secant backprop sweep across `k` relay layers. -/
def bareRelayBackprop (W : OrderKJetMotherWavelet) (z_init : ℝ) :
    {k : ℕ} → (Fin k → ℝ) → (Fin 2 → ℝ) → ℝ × (Fin k → ℝ) × (Fin 2 → ℝ)
  | 0, _, h_in => (1, Fin.elim0, h_in)
  | _ + 1, w_rel, h_in =>
      let w0 := w_rel 0
      let Δ_in := h_in 0 - h_in 1
      let sec_sum := symSecant W.σ W.h (z_init + w0 * Δ_in) + symSecant W.σ W.h (z_init - w0 * Δ_in)
      let h_next := bareCrossEval W.σ z_init w0 h_in
      let rest := bareRelayBackprop W z_init (fun i => w_rel i.succ) h_next
      (rest.1 * w0 * sec_sum, Fin.cases (rest.1 * sec_sum * Δ_in) rest.2.1, rest.2.2)

/-- Simultaneous all-layer (`1 .. L + 1`) discrete-jet Cross-Entropy SGD step with uniform rate `η`. -/
def bareMultilayerStep (W : OrderKJetMotherWavelet) {k d : ℕ} (z_init : ℝ)
    (μ_val : Fin d → ℝ) (η : ℝ) (θ : BareMultilayerParam k d) : BareMultilayerParam k d :=
  let h_1 : Fin 2 → ℝ := fun j => W.σ (((bareFirstMat θ.w₁).mulVec μ_val) j + z_init)
  let bp := bareRelayBackprop W z_init θ.w_rel h_1
  let Δ_L := bp.2.2 0 - bp.2.2 1
  let q := logisticResidual (θ.v_out * Δ_L)
  let u_1 := θ.w₁ ⬝ᵥ μ_val
  let sec_1 := symSecant W.σ W.h (z_init + u_1) + symSecant W.σ W.h (z_init - u_1)
  { w₁ := fun l => θ.w₁ l + (η / 2) * q * θ.v_out * bp.1 * sec_1 * μ_val l
    w_rel := fun i => θ.w_rel i + (η / 2) * q * θ.v_out * bp.2.1 i
    v_out := θ.v_out + η * q * Δ_L }

/-- Concrete `Nat`-recursive simultaneous `(k + 1)`-hidden-layer `(M2)` CE-SGD trajectory. -/
def bareMultilayerTraj (W : OrderKJetMotherWavelet) {k d : ℕ} (z_init : ℝ)
    (μ_val : Fin d → ℝ) (η : ℝ) (θ_0 : BareMultilayerParam k d) : ℕ → BareMultilayerParam k d
  | 0 => θ_0
  | t + 1 => bareMultilayerStep W z_init μ_val η (bareMultilayerTraj W z_init μ_val η θ_0 t)

/-- Anti-trapped zero-readout initialization (`v_out = 0`) seeded at active scale `W.h`. -/
def bareMultilayerInit (W : OrderKJetMotherWavelet) {d : ℕ} (z_init : ℝ) (k : ℕ)
    (μ_val : Fin d → ℝ) : BareMultilayerParam k d where
  w₁ := (W.h / vecNormSq μ_val) • μ_val
  w_rel := fun _ => W.h / (W.σ (z_init + W.h) - W.σ (z_init - W.h))
  v_out := 0

private lemma bareRelayChain_depth (z_init : ℝ) :
    ∀ {k : ℕ} (w_rel : Fin (k + 1) → ℝ), (bareRelayChain z_init w_rel).stackDepth = k + 1
  | 0, _ => rfl
  | k + 1, w_rel => by
      simp [bareRelayChain, AffineHiddenStack.stackDepth,
        bareRelayChain_depth z_init (fun i : Fin (k + 1) => w_rel i.succ)]

lemma bareDeepStack_depth {d : ℕ} (z_init : ℝ) (w₁ : Fin d → ℝ) :
    ∀ {k : ℕ} (w_rel : Fin k → ℝ), (bareDeepStack z_init w₁ w_rel).stackDepth = k + 1
  | 0, _ => rfl
  | _ + 1, w_rel => by
      simp [bareDeepStack, AffineHiddenStack.stackDepth, bareRelayChain_depth]

lemma bareCrossEval_gap (W : OrderKJetMotherWavelet) (z_init w : ℝ) (h : Fin 2 → ℝ) :
    bareCrossEval W.σ z_init w h 0 = W.σ (z_init + w * (h 0 - h 1)) ∧
      bareCrossEval W.σ z_init w h 1 = W.σ (z_init - w * (h 0 - h 1)) := by
  unfold bareCrossEval bareCrossMat
  constructor <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf)

lemma bareRelayBackprop_eval_and_swap (W : OrderKJetMotherWavelet) (z_init : ℝ) :
    ∀ {k : ℕ} (w_rel : Fin k → ℝ) (h_in : Fin 2 → ℝ),
      (1 ≤ k → (bareRelayBackprop W z_init w_rel h_in).2.2 =
        evalM2Hidden W.σ (bareRelayChain z_init w_rel) h_in) ∧
      (bareRelayBackprop W z_init w_rel ![h_in 1, h_in 0]).2.2 =
        ![(bareRelayBackprop W z_init w_rel h_in).2.2 1,
          (bareRelayBackprop W z_init w_rel h_in).2.2 0]
  | 0, _, h_in => ⟨fun h => absurd h (by decide), by ext j; fin_cases j <;> rfl⟩
  | 1, w_rel, h_in => by
      refine ⟨fun _ => rfl, ?_⟩
      simp only [bareRelayBackprop]
      obtain ⟨h0, h1⟩ := bareCrossEval_gap W z_init (w_rel 0) h_in
      obtain ⟨s0, s1⟩ := bareCrossEval_gap W z_init (w_rel 0) ![h_in 1, h_in 0]
      ext j; fin_cases j <;> (simp [h0, h1, s0, s1]; ring_nf)
  | k + 2, w_rel, h_in => by
      have ih1 := bareRelayBackprop_eval_and_swap W z_init (fun i : Fin (k + 1) => w_rel i.succ)
        (bareCrossEval W.σ z_init (w_rel 0) h_in)
      have hswap_step : bareCrossEval W.σ z_init (w_rel 0) ![h_in 1, h_in 0] =
          ![(bareCrossEval W.σ z_init (w_rel 0) h_in) 1,
            (bareCrossEval W.σ z_init (w_rel 0) h_in) 0] := by
        obtain ⟨h0, h1⟩ := bareCrossEval_gap W z_init (w_rel 0) h_in
        obtain ⟨s0, s1⟩ := bareCrossEval_gap W z_init (w_rel 0) ![h_in 1, h_in 0]
        ext j; fin_cases j <;> (simp [h0, h1, s0, s1]; ring_nf)
      refine ⟨fun _ => ?_, ?_⟩
      · exact ih1.1 (Nat.succ_pos k)
      · simp only [bareRelayBackprop, hswap_step]; exact ih1.2

lemma smul_dot_self {d : ℕ} (α : ℝ) (μ_val : Fin d → ℝ) :
    (α • μ_val) ⬝ᵥ μ_val = α * vecNormSq μ_val := by
  unfold vecNormSq
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma bareDeepStack_eval_eq (W : OrderKJetMotherWavelet) (z_2 : ℝ) {d : ℕ}
    (w₁ x : Fin d → ℝ) :
    ∀ {k : ℕ} (w_rel : Fin k → ℝ),
      evalM2Hidden W.σ (bareDeepStack z_2 w₁ w_rel) x =
        (bareRelayBackprop W z_2 w_rel
          (fun j => W.σ (((bareFirstMat w₁).mulVec x) j + z_2))).2.2
  | 0, _ => rfl
  | k' + 1, w_rel => by
    simp only [bareDeepStack, evalM2Hidden]
    exact ((bareRelayBackprop_eval_and_swap W z_2 w_rel _).1 (Nat.succ_pos k')).symm


end
end Paper.Library.AutonomousM2SGD.BareMultilayerBootstrap
