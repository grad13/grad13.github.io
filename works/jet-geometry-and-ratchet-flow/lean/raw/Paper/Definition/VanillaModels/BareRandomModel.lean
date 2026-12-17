module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

/-!
# `Paper.Definition.VanillaModels.BareRandomModel` — Unnormalized Bare `(L = k + 2)`-Layer MLP Setting

Concrete parameter structure (`BareMultilayerRandomParam`), full hidden-layer stack assembly
(`bareUpperHiddenStack`, `bareFullHiddenStack`), forward channel logit (`bareChannelLogit`),
and multi-valley Cross-Entropy loss (`bareMultiValleyCELoss`).
-/

@[expose] public section
namespace Paper.Definition.VanillaModels.BareRandomModel

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

noncomputable section
set_option autoImplicit false

/-- Trainable parameters of an unnormalized bare `(L = k + 2)`-hidden-layer MLP (`k + 1 ≥ 1`
genuine `m × m` square hidden weight matrices `W_hid`, zero BatchNorm/RMSNorm/skips). -/
structure BareMultilayerRandomParam (k m d r_task : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  b₁ : Fin m → ℝ
  W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ
  b_hid : Fin (k + 1) → Fin m → ℝ
  W_out : Matrix (Fin r_task) (Fin m) ℝ
  b_out : Fin r_task → ℝ

/-- Upper `(k + 1)`-layer square `AffineHiddenStack m m` assembled from `(W_hid, b_hid)`. -/
def bareUpperHiddenStack {m : ℕ} :
    {k : ℕ} → (Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) →
      (Fin (k + 1) → Fin m → ℝ) → AffineHiddenStack m m
  | 0, W_hid, b_hid => .single (W_hid 0) (b_hid 0)
  | _ + 1, W_hid, b_hid =>
      .cons (W_hid 0) (b_hid 0)
        (bareUpperHiddenStack (fun l => W_hid l.succ) (fun l => b_hid l.succ))

/-- Full `(k + 2)`-hidden-layer (`L ≥ 2`) `AffineHiddenStack d m` of `θ`. -/
def bareFullHiddenStack {k m d r_task : ℕ}
    (θ : BareMultilayerRandomParam k m d r_task) : AffineHiddenStack d m :=
  .cons θ.W₁ θ.b₁ (bareUpperHiddenStack θ.W_hid θ.b_hid)

lemma bareFullHiddenStack_depth {k m d r_task : ℕ}
    (θ : BareMultilayerRandomParam k m d r_task) :
    (bareFullHiddenStack θ).stackDepth = k + 2 := by
  have hup : ∀ {j : ℕ} (Wh : Fin (j + 1) → Matrix (Fin m) (Fin m) ℝ)
      (bh : Fin (j + 1) → Fin m → ℝ), (bareUpperHiddenStack Wh bh).stackDepth = j + 1 := by
    intro j; induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro _ _; simp [bareUpperHiddenStack, AffineHiddenStack.stackDepth, ih]
  simp [bareFullHiddenStack, AffineHiddenStack.stackDepth, hup]

/-- Valley channel `a` forward logit evaluated directly via `evalM2MLP W.σ`. -/
def bareChannelLogit (W : OrderKJetMotherWavelet) {k m d r_task : ℕ}
    (θ : BareMultilayerRandomParam k m d r_task) (a : Fin r_task) (x : Fin d → ℝ) : ℝ :=
  evalM2MLP W.σ (bareFullHiddenStack θ) (θ.W_out a) (θ.b_out a) x

/-- Multi-valley empirical Cross-Entropy loss across `r_task` bipolar valley pairs `(±μ_a, ±1)`. -/
def bareMultiValleyCELoss (W : OrderKJetMotherWavelet) {k m d r_task : ℕ}
    (μ : Fin r_task → Fin d → ℝ) (θ : BareMultilayerRandomParam k m d r_task) : ℝ :=
  (1 / (r_task : ℝ)) * ∑ a : Fin r_task,
    binaryLogisticLoss (bareChannelLogit W θ a (μ a)) (bareChannelLogit W θ a (-μ a))

end
end Paper.Definition.VanillaModels.BareRandomModel
