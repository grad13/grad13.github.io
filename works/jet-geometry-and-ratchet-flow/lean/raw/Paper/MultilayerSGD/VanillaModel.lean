module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.MultilayerSGD.VanillaModel — Arbitrary-Depth Vanilla MLP & Mini-Batch First-Layer SGD

Pure definitions (0 lemmas) for an arbitrary-depth `L`-hidden-layer vanilla MLP with
arbitrary layer widths `widths : Fin (L + 2) → ℕ`, activation `σ ∈ {ReLU, tanh}`,
arbitrary biases, exact backpropagation sensitivities `δ_0, ..., δ_L`, and finite-step
mini-batch SGD updates on the first-layer weight matrix `W_0`.
-/

namespace Paper.MultilayerSGD.VanillaModel

open scoped BigOperators
open Paper.Shared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Supported activations: `ReLU` and `tanh`. -/
inductive Act where
  | relu
  | tanh
  deriving DecidableEq, Repr

/-- Pointwise activation evaluation. -/
def Act.eval : Act → ℝ → ℝ
  | .relu, z => Paper.Shared.relu z
  | .tanh, z => Real.tanh z

/-- Pointwise activation derivative (`ReLU'(0) = 0`, `tanh'(z) = 1 - tanh²(z)`). -/
def Act.deriv : Act → ℝ → ℝ
  | .relu, z => if 0 < z then 1 else 0
  | .tanh, z => tanhSlope z

/-- Architecture of an `L`-hidden-layer vanilla MLP (`depth = L`, `L + 1` weight layers). -/
structure MLPArch where
  depth : ℕ
  widths : Fin (depth + 2) → ℕ
  act : Act

/-- Parameters of one affine layer `k : Fin (depth + 1)` mapping `widths k.castSucc → widths k.succ`. -/
structure LayerParams (d_in d_out : ℕ) where
  W : Fin d_out → Fin d_in → ℝ
  b : Fin d_out → ℝ

/-- Full parameter tuple of an `L`-hidden-layer vanilla MLP. -/
abbrev MLPParams (arch : MLPArch) : Type :=
  (k : Fin (arch.depth + 1)) → LayerParams (arch.widths k.castSucc) (arch.widths k.succ)

/-- Forward activations `h_t(θ, x) : Fin (widths t) → ℝ` for `t : Fin (depth + 2)` by induction on `t`. -/
def forwardActs (arch : MLPArch) (θ : MLPParams arch) (x : Fin (arch.widths 0) → ℝ) :
    (t : Fin (arch.depth + 2)) → Fin (arch.widths t) → ℝ :=
  Fin.induction x (fun k h_k r =>
    let z_r := (∑ c : Fin (arch.widths k.castSucc), (θ k).W r c * h_k c) + (θ k).b r
    if k.val < arch.depth then arch.act.eval z_r else z_r)

/-- Pre-activation at weight layer `k : Fin (depth + 1)`. -/
def preAct (arch : MLPArch) (θ : MLPParams arch) (x : Fin (arch.widths 0) → ℝ)
    (k : Fin (arch.depth + 1)) (r : Fin (arch.widths k.succ)) : ℝ :=
  (∑ c : Fin (arch.widths k.castSucc), (θ k).W r c * forwardActs arch θ x k.castSucc c) + (θ k).b r

/-- Softmax cross-entropy output residual `δ_out(f, y)_c = p_c - 1_{c = y}`. -/
def ceLogitResidual {C : ℕ} (f : Fin C → ℝ) (y : Fin C) (c : Fin C) : ℝ :=
  Real.exp (f c) / (∑ o : Fin C, Real.exp (f o)) - if c = y then 1 else 0

/-- Backpropagated sensitivities `δ_k(θ, x, y) : Fin (widths k.succ) → ℝ` at every layer
`k : Fin (depth + 1)` by reverse induction from the output residual `ceLogitResidual`. -/
def backpropSens (arch : MLPArch) (θ : MLPParams arch) (x : Fin (arch.widths 0) → ℝ)
    (y : Fin (arch.widths (Fin.last (arch.depth + 1)))) :
    (k : Fin (arch.depth + 1)) → Fin (arch.widths k.succ) → ℝ :=
  Fin.reverseInduction
    (ceLogitResidual (forwardActs arch θ x (Fin.last (arch.depth + 1))) y)
    (fun k δ_next r =>
      arch.act.deriv (preAct arch θ x k.castSucc r) *
        ∑ o : Fin (arch.widths k.succ.succ), (θ k.succ).W o r * δ_next o)

/-- First-layer backpropagated sensitivity `δ_0(θ, x, y)` in Euclidean space `EuclideanSpace ℝ`. -/
def firstLayerSens (arch : MLPArch) (θ : MLPParams arch)
    (x : Fin (arch.widths 0) → ℝ)
    (y : Fin (arch.widths (Fin.last (arch.depth + 1)))) :
    EuclideanSpace ℝ (Fin (arch.widths 1)) :=
  WithLp.equiv 2 (Fin (arch.widths 1) → ℝ) |>.symm (backpropSens arch θ x y 0)

/-- One finite-step mini-batch CE-SGD update of the first-layer weight matrix `W_0`
for an arbitrary-depth `L`-layer vanilla MLP. -/
def firstLayerSGDStep (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (η : ℝ) (B : Fin m_b → Fin n) (θ : MLPParams arch) :
    Fin (arch.widths 1) → Fin (arch.widths 0) → ℝ :=
  fun r c => (θ 0).W r c -
    (η / (m_b : ℝ)) * ∑ slot : Fin m_b,
      backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r * X (B slot) c

/-- Matrix-vector action `(W_0^+ - W_0) e` of the first-layer update along any input direction `e`
as a vector in `EuclideanSpace ℝ (Fin (arch.widths 1))`. -/
def firstLayerStepAction (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (η : ℝ) (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (e : Fin (arch.widths 0) → ℝ) :
    EuclideanSpace ℝ (Fin (arch.widths 1)) :=
  WithLp.equiv 2 (Fin (arch.widths 1) → ℝ) |>.symm (fun r =>
    ∑ c : Fin (arch.widths 0),
      (firstLayerSGDStep arch X Y η B θ r c - (θ 0).W r c) * e c)

end
end
end Paper.MultilayerSGD.VanillaModel
