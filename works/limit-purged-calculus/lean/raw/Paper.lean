module

public import Paper.Shared
public import Paper.ContagionAndSeparation
public import Paper.HalfAdderHolonomy
public import Paper.EmergentPhenomena
public import Paper.StructuralResolutions

/-!
# Paper — Limit-Purged Calculus (Standalone Lean 4 Package)

Self-contained Lean 4 (`v4.35.0`) formalization depending solely on Mathlib `v4.35.0`
(`0` `sorry`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only):
- `Paper.Shared`: shared primitives (`relu`, `frobNormSq`).
- `Paper.ContagionAndSeparation`: The Three Laws of the Contagion of Infinity (signed-polarity
  swallowing, three-species cycle collapse explaining gradient-flow Carry death and NTK
  feature-learning death, dimensionless cut quarantine, 1-bit dyadic `2 ^ p` synthesis) and
  Single-Link Continuum Contamination (`ReLU` kink zero-radius collapse, cubic/exponential
  witness blowup, and closed discrete `O(1)` invariance).
- `Paper.HalfAdderHolonomy`: Smoothness-free discrete 2nd-order Faà di Bruno, `n = 2` depth-`L`
  collapse, `T⁽²⁾(V)` half-adder group law with Frobenius-orthogonal `Sym`/`Skew`-Carry
  (discrete batch holonomy), and the Part A / Part B Porteous stage ratchet.
- `Paper.EmergentPhenomena`: Strictly finite-only emergent products vanishing at `η → 0`:
  Discrete Lévy Area of epoch permutation holonomy and finite-step `ReLU` kink-crossing
  interior secant gate `(0, 1)` & hat switching Carry `max (δ - |z|) 0`.
- `Paper.StructuralResolutions`: Cut-and-Slack finite constant closure (Proposition 3.1),
  all-order Symmetry-Fiber Pruning for `n ≥ 3` (Proposition 5.1), and the end-to-end
  2-layer `k`-copy ReLU `O(1)` witness (Proposition 5.2).
-/

namespace Paper

/-- 1:1 alias matching paper numbering: Theorem 2.1. -/
public abbrev theorem_2_1 :=
  @Paper.ContagionAndSeparation.theorem_5_1_contagion_of_infinity_and_scaling_holonomy

/-- 1:1 alias matching paper numbering: Theorem 2.2. -/
public abbrev theorem_2_2 :=
  @Paper.ContagionAndSeparation.theorem_3_6_discrete_continuous_separation

/-- 1:1 alias matching paper numbering: Proposition 3.1. -/
public abbrev proposition_3_1 :=
  @Paper.StructuralResolutions.proposition_3_1_cut_and_slack_closure

/-- 1:1 alias matching paper numbering: Theorem 4.1 (part 1). -/
public abbrev theorem_4_1_fdb :=
  @Paper.HalfAdderHolonomy.theorem_2_1_discrete_second_order_faa_di_bruno

/-- 1:1 alias matching paper numbering: Theorem 4.1 (part 2). -/
public abbrev theorem_4_1_collapse :=
  @Paper.HalfAdderHolonomy.theorem_2_2_jet2_associativity_and_depth_L_collapse

/-- 1:1 alias matching paper numbering: Theorem 4.2 (parts 1-3). -/
public abbrev theorem_4_2_group :=
  @Paper.HalfAdderHolonomy.theorem_2_3_half_adder_group_and_carry_orthogonality

/-- 1:1 alias matching paper numbering: Theorem 4.2 (part 4). -/
public abbrev theorem_4_2_porteous :=
  @Paper.HalfAdderHolonomy.theorem_2_4_partA_partB_porteous_and_ratchet

/-- 1:1 alias matching paper numbering: Theorem 4.3. -/
public abbrev theorem_4_3 :=
  @Paper.EmergentPhenomena.theorem_5_3_discrete_levy_area_and_permutation_holonomy

/-- 1:1 alias matching paper numbering: Theorem 4.4. -/
public abbrev theorem_4_4 :=
  @Paper.EmergentPhenomena.theorem_5_4_relu_kink_crossing_secant_and_switching_carry

/-- 1:1 alias matching paper numbering: Proposition 5.1. -/
public abbrev proposition_5_1 :=
  @Paper.StructuralResolutions.proposition_5_1_symmetry_fiber_pruning

/-- 1:1 alias matching paper numbering: Proposition 5.2. -/
public abbrev proposition_5_2 :=
  @Paper.StructuralResolutions.proposition_5_2_end_to_end_two_layer_relu_witness

end Paper
