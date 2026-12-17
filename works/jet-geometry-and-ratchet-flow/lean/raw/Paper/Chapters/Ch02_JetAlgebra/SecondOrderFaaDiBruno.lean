module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetAlgebra.DiscreteDifferences
public import Paper.Library.JetAlgebra.Jet2Monoid
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch02_JetAlgebra.SecondOrderFaaDiBruno — Discrete Faà di Bruno & Depth-`L` Collapse

Proves Theorems 2.1–2.2 of Chapter 2:
- `theorem_2_1_discrete_second_order_faa_di_bruno` (and `discrete_faa_di_bruno_of_delta2_inner_eq_zero`);
- `theorem_2_2_jet2_associativity_and_depth_L_collapse`.
-/

namespace Paper.Chapters.Ch02_JetAlgebra.SecondOrderFaaDiBruno

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.JetAlgebra.DiscreteDifferences
open Paper.Library.JetAlgebra.Jet2Monoid
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Discrete Second-Order Faà di Bruno Identity (Theorem 2.1) -/

/-- **Theorem 2.1 (Exact Discrete Second-Order Faà di Bruno Identity)**:
For arbitrary maps `g : U → V`, `f : V → W` (with zero smoothness assumptions) and any linear
secant map `S : V →ₗ[ℝ] W` satisfying `S (g(x+u+v) - ỹ₁₁) = f(g(x+u+v)) - f(ỹ₁₁)`:
`δ²_{u,v}(f ∘ g)(x) = δ²_{δ_u g(x), δ_v g(x)} f(g(x)) + S(δ²_{u,v} g(x))`. -/
theorem theorem_2_1_discrete_second_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v) - y11_tilde g u v x) =
      f (g (x + u + v)) - f (y11_tilde g u v x)) :
    delta2 (f ∘ g) u v x =
      delta2 f (delta1 g u x) (delta1 g v x) (g x) + S (delta2 g u v x) := by
  rw [← sub_y11_tilde_eq_delta2 g u v x, hS]
  unfold delta2 y11_tilde delta1
  simp only [Function.comp_apply]
  have h1 : g x + (g (x + u) - g x) = g (x + u) := by abel
  have h2 : g x + (g (x + v) - g x) = g (x + v) := by abel
  rw [h1, h2]
  abel

/-- When `g` is locally affine along `(u, v)` (`δ²_{u,v} g(x) = 0`), the discrete connection
term `S (δ²_{u,v} g(x))` vanishes identically and only the pullback `δ² f` remains. -/
lemma discrete_faa_di_bruno_of_delta2_inner_eq_zero
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v) - y11_tilde g u v x) =
      f (g (x + u + v)) - f (y11_tilde g u v x))
    (hg : delta2 g u v x = 0) :
    delta2 (f ∘ g) u v x = delta2 f (delta1 g u x) (delta1 g v x) (g x) := by
  rw [theorem_2_1_discrete_second_order_faa_di_bruno g f u v x S hS, hg, map_zero, add_zero]

/-! ## Section 2: 2-Jet Composition Monoid & Depth-`L` Channel Collapse (Theorem 2.2) -/

/-- **Theorem 2.2 (2-Jet Associativity, Depth-`L` Channel Collapse, and Isolation)**:
1. `compJet2` is strictly associative with two-sided identity `idJet2 V`.
2. For any depth-`L` chain, `(chainJet2 layers L).J = linSeg layers 0 L` and
   `(chainJet2 layers L).Q u v` collapses to the exact `L`-term sum of layerwise channels.
3. Orthogonal channel isolation:
   - if `u ∈ ker P_{l₀, 0}`, all channels `l ≥ l₀` vanish;
   - if `im Q_m ⊆ ker P_{L, m+1}` for all `m < l₀`, all channels `m < l₀` vanish;
   - if a single layer `l₀ < L` is active (`Q_m = 0` for `m ≠ l₀`), only channel `l₀` survives. -/
theorem theorem_2_2_jet2_associativity_and_depth_L_collapse
    {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (∀ c b a : Jet2 V V, compJet2 c (compJet2 b a) = compJet2 (compJet2 c b) a) ∧
    (∀ a : Jet2 V V, compJet2 (idJet2 V) a = a ∧ compJet2 a (idJet2 V) = a) ∧
    (∀ (layers : ℕ → Jet2 V V) (L : ℕ) (u v : V),
      (chainJet2 layers L).J = linSeg layers 0 L ∧
      (chainJet2 layers L).Q u v =
        ∑ l ∈ Finset.range L,
          linSeg layers (l + 1) (L - (l + 1))
            ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v))) ∧
    (∀ (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V),
      u ∈ LinearMap.ker (linSeg layers 0 l₀) →
      (chainJet2 layers L).Q u v =
        ∑ l ∈ Finset.range (min L l₀),
          linSeg layers (l + 1) (L - (l + 1))
            ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v))) ∧
    (∀ (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V),
      (∀ m < l₀, ∀ a b : V,
        (layers m).Q a b ∈ LinearMap.ker (linSeg layers (m + 1) (L - (m + 1)))) →
      (chainJet2 layers L).Q u v =
        ∑ l ∈ (Finset.range L).filter (fun l => l₀ ≤ l),
          linSeg layers (l + 1) (L - (l + 1))
            ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v))) ∧
    (∀ (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V),
      l₀ < L → (∀ m ∈ Finset.range L, m ≠ l₀ → (layers m).Q = 0) →
      (chainJet2 layers L).Q u v =
        linSeg layers (l₀ + 1) (L - (l₀ + 1))
          ((layers l₀).Q (linSeg layers 0 l₀ u) (linSeg layers 0 l₀ v))) := by
  refine ⟨compJet2_assoc, fun a => ⟨compJet2_id_left a, compJet2_id_right a⟩, ?_, ?_, ?_, ?_⟩
  · intro layers L u v
    exact ⟨chainJet2_J layers L, chainJet2_Q layers L u v⟩
  · intro layers L l₀ u v hker
    rw [chainJet2_Q]
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_left L l₀)) ?_
    intro l hl hnot
    have hl_lt : l < L := Finset.mem_range.mp hl
    have hge : l₀ ≤ l := by
      have : ¬ l < min L l₀ := fun hlt => hnot (Finset.mem_range.mpr hlt)
      omega
    rw [linSeg_eq_zero_of_le layers hge hker, map_zero, LinearMap.zero_apply, map_zero]
  · intro layers L l₀ u v hker
    rw [chainJet2_Q]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro m hm hnot
    have hm_lt : m < l₀ := by
      by_contra hge
      exact hnot (Finset.mem_filter.mpr ⟨hm, Nat.le_of_not_lt hge⟩)
    exact LinearMap.mem_ker.mp (hker m hm_lt _ _)
  · intro layers L l₀ u v hl₀ hzero
    rw [chainJet2_Q]
    refine Finset.sum_eq_single l₀ ?_ ?_
    · intro m hm hne
      rw [hzero m hm hne]
      simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr hl₀) hnot

end
end
end Paper.Chapters.Ch02_JetAlgebra.SecondOrderFaaDiBruno
