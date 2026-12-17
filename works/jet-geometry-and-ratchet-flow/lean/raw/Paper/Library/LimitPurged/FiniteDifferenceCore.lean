module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.FiniteDifferenceCore — Iterated Forward Differences & Two-Layer ReLU Copy

Reusable additive-group forward difference operators (`fwdDiff`, `iterDiff`), commutativity
identities, and the `k`-copy ReLU readout `twoLayerCopyRelu`.
-/

namespace Paper.Library.LimitPurged.FiniteDifferenceCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Forward finite difference `(δ_v h)(x) = h(x + v) - h(x)` on any additive commutative groups. -/
def fwdDiff {V W : Type*} [AddCommGroup V] [AddCommGroup W] (v : V) (h : V → W) (x : V) : W :=
  h (x + v) - h x

/-- Iterated forward finite difference along an arbitrary finite list of directions `vs`. -/
def iterDiff {V W : Type*} [AddCommGroup V] [AddCommGroup W] :
    List V → (V → W) → V → W
  | [], h, x => h x
  | v :: vs, h, x => fwdDiff v (iterDiff vs h) x

lemma iterDiff_zero_fun {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (vs : List V) (x : V) :
    iterDiff vs (fun _ : V => (0 : W)) x = 0 := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [iterDiff, fwdDiff, ih, sub_self]

lemma fwdDiff_comm {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (u v : V) (h : V → W) (x : V) :
    fwdDiff u (fwdDiff v h) x = fwdDiff v (fwdDiff u h) x := by
  simp only [fwdDiff]
  have hadd : x + u + v = x + v + u := add_right_comm x u v
  rw [hadd]
  abel

lemma iterDiff_fwdDiff_comm {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (vs : List V) (u : V) (h : V → W) (x : V) :
    iterDiff vs (fwdDiff u h) x = fwdDiff u (iterDiff vs h) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [iterDiff]
    have h1 : fwdDiff v (iterDiff vs (fwdDiff u h)) x =
        fwdDiff v (fwdDiff u (iterDiff vs h)) x := by
      simp only [fwdDiff, ih]
    rw [h1, fwdDiff_comm]

/-- Two-layer `k`-copy ReLU readout `F(v, z) = ∑ j, v j * relu z` with shared pre-activation `z`. -/
def twoLayerCopyRelu {k : ℕ} (v : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin k, v j * Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu z

end
end
end Paper.Library.LimitPurged.FiniteDifferenceCore
