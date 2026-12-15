module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.HalfAdderHolonomy — Discrete Second-Jet Faà di Bruno, Half-Adder Group Law & Porteous Ratchet

Formalizes Section 4 (`Theorems 4.1–4.2`) of *Limit-Purged Calculus* (`0 sorry`, `0 admit`,
`0 native_decide`, Mathlib `v4.35.0`):
1. `theorem_2_1_discrete_second_order_faa_di_bruno` (aliased as `Paper.theorem_4_1_fdb`):
   Exact smoothness-free discrete second-order Faà di Bruno identity for arbitrary maps
   `g : U → V`, `f : V → W` and any exact secant linear map `S : V →ₗ[ℝ] W`.
2. `theorem_2_2_jet2_associativity_and_depth_L_collapse` (aliased as `Paper.theorem_4_1_collapse`):
   2-jet structure `Jet2 V W`, associative composition `compJet2` with identity `idJet2`,
   exact depth-`L` linear channel collapse formula, and orthogonal channel isolation.
3. `theorem_2_3_half_adder_group_and_carry_orthogonality` (aliased as `Paper.theorem_4_2_group`):
   Truncated step-2 tensor algebra `HalfAdder n`, non-abelian group laws, group commutator
   evaluating to purely antisymmetric discrete holonomy `2 • skewPart (vecMulVec a b)`,
   antisymmetric dipole rectification, and Frobenius orthogonality `symPart ⊥ skewPart`.
4. `theorem_2_4_partA_partB_porteous_and_ratchet` (aliased as `Paper.theorem_4_2_porteous`):
   Exact Part A + Part B Hessian factorization, Part A covariance & kernel vanishing,
   exact Part B non-tensorial remainder `Dl (DPhi (Qpsi u v))`, Porteous gauge invariance
   at `Dl ∘ DPhi = 0`, and the irreversible Half-Adder stage ratchet (ascent & metric lock).
-/

namespace Paper.HalfAdderHolonomy

open Matrix Paper.Shared
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Discrete Second-Order Faà di Bruno Identity (Theorem 4.1(1)) -/

/-- First-order discrete forward difference `δ_u g(x) = g(x + u) - g(x)`. -/
def delta1 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u x : U) : V :=
  g (x + u) - g x

/-- Second-order discrete mixed difference `δ²_{u,v} g(x) = g(x+u+v) - g(x+u) - g(x+v) + g(x)`. -/
def delta2 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) : V :=
  g (x + u + v) - g (x + u) - g (x + v) + g x

/-- Virtual affine parallelogram vertex `ỹ₁₁ = g(x) + δ_u g(x) + δ_v g(x)`. -/
def y11_tilde {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) : V :=
  g x + delta1 g u x + delta1 g v x

lemma sub_y11_tilde_eq_delta2 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) :
    g (x + u + v) - y11_tilde g u v x = delta2 g u v x := by
  unfold y11_tilde delta1 delta2
  abel

/-- **Theorem 4.1(1) (Exact Discrete Second-Order Faà di Bruno Identity)**:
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

/-! ## Section 2: 2-Jet Composition Monoid & Depth-`L` Channel Collapse (Theorem 4.1(2)) -/

/-- A 2-jet `(J, Q)` from `V` to `W` consisting of a linear first jet `J` and a bilinear
second jet `Q`. -/
structure Jet2 (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W] where
  J : V →ₗ[ℝ] W
  Q : V →ₗ[ℝ] V →ₗ[ℝ] W

lemma jet2_ext {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    {a b : Jet2 V W} (hJ : a.J = b.J) (hQ : a.Q = b.Q) : a = b := by
  cases a
  cases b
  cases hJ
  cases hQ
  rfl

/-- Identity 2-jet `(LinearMap.id, 0)` on `V`. -/
def idJet2 (V : Type*) [AddCommGroup V] [Module ℝ V] : Jet2 V V where
  J := LinearMap.id
  Q := 0

/-- Chain-rule 2-jet composition:
`(J₂, Q₂) ∘₂ (J₁, Q₁) = (J₂ ∘ J₁, (u, v) ↦ Q₂(J₁ u, J₁ v) + J₂(Q₁(u, v)))`. -/
def compJet2 {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (a : Jet2 V W) (b : Jet2 U V) : Jet2 U W where
  J := a.J.comp b.J
  Q :=
    { toFun := fun u =>
        { toFun := fun v => a.Q (b.J u) (b.J v) + a.J (b.Q u v)
          map_add' := fun v₁ v₂ => by
            simp only [map_add]
            abel
          map_smul' := fun c v => by
            simp only [map_smul, RingHom.id_apply, smul_add] }
      map_add' := fun u₁ u₂ => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        abel
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }

@[simp] lemma compJet2_J {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (a : Jet2 V W) (b : Jet2 U V) :
    (compJet2 a b).J = a.J.comp b.J := rfl

@[simp] lemma compJet2_Q {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (a : Jet2 V W) (b : Jet2 U V) (u v : U) :
    (compJet2 a b).Q u v = a.Q (b.J u) (b.J v) + a.J (b.Q u v) := rfl

lemma compJet2_assoc {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (c : Jet2 W Z) (b : Jet2 V W) (a : Jet2 U V) :
    compJet2 c (compJet2 b a) = compJet2 (compJet2 c b) a := by
  apply jet2_ext
  · ext u; rfl
  · ext u v
    simp only [compJet2_Q, compJet2_J, LinearMap.comp_apply, map_add]
    abel

lemma compJet2_id_left {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet2 U V) : compJet2 (idJet2 V) a = a := by
  apply jet2_ext
  · ext u; rfl
  · ext u v; simp [idJet2]

lemma compJet2_id_right {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet2 U V) : compJet2 a (idJet2 U) = a := by
  apply jet2_ext
  · ext u; rfl
  · ext u v; simp [idJet2]

/-- Composite 2-jet of the first `L` layers `layers 0, …, layers (L - 1)`. -/
def chainJet2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) : ℕ → Jet2 V V
  | 0 => idJet2 V
  | L + 1 => compJet2 (layers L) (chainJet2 layers L)

/-- Linear Jacobian segment `P_{a+k-1, a} = J_{a+k-1} ∘ ⋯ ∘ J_a` (`id` when `k = 0`). -/
def linSeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (a : ℕ) : ℕ → (V →ₗ[ℝ] V)
  | 0 => LinearMap.id
  | k + 1 => (layers (a + k)).J.comp (linSeg layers a k)

lemma chainJet2_J {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (L : ℕ) :
    (chainJet2 layers L).J = linSeg layers 0 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [chainJet2, compJet2_J, linSeg, zero_add, ih]

lemma chainJet2_Q {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (L : ℕ) (u v : V) :
    (chainJet2 layers L).Q u v =
      ∑ l ∈ Finset.range L,
        linSeg layers (l + 1) (L - (l + 1))
          ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v)) := by
  induction L with
  | zero => simp [chainJet2, idJet2]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    simp only [chainJet2, compJet2_Q, ih, chainJet2_J]
    rw [map_sum]
    have htail : linSeg layers (L + 1) (L + 1 - (L + 1))
        ((layers L).Q (linSeg layers 0 L u) (linSeg layers 0 L v)) =
        (layers L).Q (linSeg layers 0 L u) (linSeg layers 0 L v) := by
      simp [linSeg]
    rw [htail, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_lt : l < L := Finset.mem_range.mp hl
    have hsub : L + 1 - (l + 1) = (L - (l + 1)) + 1 := by omega
    have hadd : l + 1 + (L - (l + 1)) = L := by omega
    rw [hsub]
    simp only [linSeg, LinearMap.comp_apply, hadd]

lemma linSeg_eq_zero_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) {a l₀ l : ℕ} (hle : l₀ ≤ l) {u : V}
    (hker : u ∈ LinearMap.ker (linSeg layers a l₀)) :
    linSeg layers a l u = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using LinearMap.mem_ker.mp hker
  | succ d ih =>
    rw [← add_assoc]
    simp only [linSeg, LinearMap.comp_apply, ih (Nat.le_add_right l₀ d), map_zero]

/-- **Theorem 4.1(2) (2-Jet Associativity, Depth-`L` Channel Collapse, and Isolation)**:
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

/-! ## Section 3: Truncated Step-2 Tensor Algebra & Carry Orthogonality (Theorem 4.2(1–3)) -/

/-- Truncated step-2 tensor algebra element `(a, A) ∈ ℝⁿ × Mat_{n×n}(ℝ)`. -/
abbrev HalfAdder (n : ℕ) : Type := (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

/-- Half-Adder group multiplication `(a, A) ⋆ (b, B) = (a + b, A + B + a bᵀ)`. -/
def mulHA {n : ℕ} (x y : HalfAdder n) : HalfAdder n :=
  (x.1 + y.1, x.2 + y.2 + Matrix.vecMulVec x.1 y.1)

/-- Identity element `(0, 0)` in `HalfAdder n`. -/
def oneHA (n : ℕ) : HalfAdder n := (0, 0)

/-- Explicit group inverse `(-a, -A + a aᵀ)` in `HalfAdder n`. -/
def invHA {n : ℕ} (x : HalfAdder n) : HalfAdder n :=
  (-x.1, -x.2 + Matrix.vecMulVec x.1 x.1)

/-- Group commutator `[x, y]_⋆ = x ⋆ y ⋆ x⁻¹ ⋆ y⁻¹` in `HalfAdder n`. -/
def commHA {n : ℕ} (x y : HalfAdder n) : HalfAdder n :=
  mulHA (mulHA x y) (mulHA (invHA x) (invHA y))

/-- Symmetric part `Sym(M) = ½ (M + Mᵀ)`. -/
def symPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Skew-symmetric part `Skew(M) = ½ (M - Mᵀ)`. -/
def skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Matrix Frobenius inner product `⟨A, B⟩_F = ∑ i j, A i j * B i j`. -/
def frobInner {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, A i j * B i j

lemma symPart_add_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symPart M + skewPart M = M := by
  ext i j
  simp only [symPart, skewPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

lemma frobNormSq_add {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  have hpt : ∀ i : Fin p, ∀ j : Fin q,
      (A + B) i j ^ 2 = A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 := fun i j => by
    simp only [Matrix.add_apply]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma frobInner_symPart_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (symPart M) (skewPart M) = 0 := by
  unfold frobInner symPart skewPart
  have hpt : ∀ i j : Fin n,
      ((1 / 2 : ℝ) • (M + Mᵀ)) i j * ((1 / 2 : ℝ) • (M - Mᵀ)) i j =
        (1 / 4 : ℝ) * (M i j ^ 2 - M j i ^ 2) := fun i j => by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  simp_rw [hpt]
  have hpull : (∑ i : Fin n, ∑ j : Fin n, (1 / 4 : ℝ) * (M i j ^ 2 - M j i ^ 2)) =
      (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (M i j ^ 2 - M j i ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  simp_rw [Finset.sum_sub_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, M j i ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := Finset.sum_comm
  rw [hswap, sub_self, mul_zero]

/-- **Theorem 4.2(1–3) (Half-Adder Group Law, Discrete Holonomy Commutator & Carry Orthogonality)**:
1. `(HalfAdder n, mulHA)` is a non-abelian group with identity `(0, 0)` and explicit inverse
   `(-a, -A + vecMulVec a a)`.
2. The group commutator `[x, y]_⋆` kills the first-order slot and equals purely the
   antisymmetric discrete holonomy `(0, vecMulVec x.1 y.1 - vecMulVec y.1 x.1) = (0, 2 • skewPart (vecMulVec x.1 y.1))`.
3. Antisymmetric dipole pairs `(a, 0)` and `(-a, 0)` cancel in the first-order sum while
   rectifying constructively into the second-order Carry slot.
4. `Sym(M)` and `Skew(M)` are strictly Frobenius-orthogonal with exact Pythagorean norm split
   `‖M‖_F² = ‖Sym(M)‖_F² + ‖Skew(M)‖_F²`. -/
theorem theorem_2_3_half_adder_group_and_carry_orthogonality (n : ℕ) :
    (∀ x y z : HalfAdder n, mulHA (mulHA x y) z = mulHA x (mulHA y z)) ∧
    (∀ x : HalfAdder n, mulHA (oneHA n) x = x ∧ mulHA x (oneHA n) = x) ∧
    (∀ x : HalfAdder n, mulHA (invHA x) x = oneHA n ∧ mulHA x (invHA x) = oneHA n) ∧
    (∀ x y : HalfAdder n,
      commHA x y = (0, Matrix.vecMulVec x.1 y.1 - Matrix.vecMulVec y.1 x.1) ∧
      commHA x y = (0, (2 : ℝ) • skewPart (Matrix.vecMulVec x.1 y.1))) ∧
    (∀ a : Fin n → ℝ,
      mulHA (a, 0) (-a, 0) = (0, -Matrix.vecMulVec a a) ∧
      a + (-a) = 0 ∧
      Matrix.vecMulVec a a + Matrix.vecMulVec (-a) (-a) = (2 : ℝ) • Matrix.vecMulVec a a) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ,
      symPart M + skewPart M = M ∧
      frobInner (symPart M) (skewPart M) = 0 ∧
      frobNormSq M = frobNormSq (symPart M) + frobNormSq (skewPart M)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact Prod.ext (funext fun i => by simp [mulHA]; ring)
      (by ext i j; simp [mulHA, Matrix.vecMulVec_apply]; ring)
  · intro x
    constructor
    · exact Prod.ext (funext fun i => by simp [mulHA, oneHA])
        (by ext i j; simp [mulHA, oneHA])
    · exact Prod.ext (funext fun i => by simp [mulHA, oneHA])
        (by ext i j; simp [mulHA, oneHA])
  · intro x
    constructor
    · exact Prod.ext (funext fun i => by simp [mulHA, invHA, oneHA])
        (by ext i j; simp [mulHA, invHA, oneHA])
    · exact Prod.ext (funext fun i => by simp [mulHA, invHA, oneHA])
        (by ext i j; simp [mulHA, invHA, oneHA])
  · intro x y
    have h1 : commHA x y = (0, Matrix.vecMulVec x.1 y.1 - Matrix.vecMulVec y.1 x.1) :=
      Prod.ext (funext fun i => by simp [commHA, mulHA, invHA]; ring)
        (by ext i j; simp [commHA, mulHA, invHA, Matrix.vecMulVec_apply]; ring)
    refine ⟨h1, ?_⟩
    rw [h1]
    refine Prod.ext rfl ?_
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, skewPart, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  · intro a
    refine ⟨?_, add_neg_cancel a, ?_⟩
    · exact Prod.ext (funext fun i => by simp [mulHA])
        (by ext i j; simp [mulHA, Matrix.vecMulVec_apply])
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply,
        smul_eq_mul]
      ring
  · intro M
    refine ⟨symPart_add_skewPart M, frobInner_symPart_skewPart M, ?_⟩
    calc frobNormSq M
        = frobNormSq (symPart M + skewPart M) := by rw [symPart_add_skewPart M]
      _ = frobNormSq (symPart M) + 2 * frobInner (symPart M) (skewPart M) +
            frobNormSq (skewPart M) := frobNormSq_add (symPart M) (skewPart M)
      _ = frobNormSq (symPart M) + frobNormSq (skewPart M) := by
            rw [frobInner_symPart_skewPart M, mul_zero, add_zero]

/-! ## Section 4: Part A / Part B Factorization, Porteous Gauge & Ratchet (Theorem 4.2(4)) -/

/-- Part A covariant pullback metric `H_A(u, v) = D²ℓ(DΦ u, DΦ v)`. -/
def partA {P F : Type*} [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (DPhi : P →ₗ[ℝ] F) (u v : P) : ℝ :=
  D2l (DPhi u) (DPhi v)

/-- Part B singular carry `H_B(u, v) = Dℓ(D²Φ(u, v))`. -/
def partB {P F : Type*} [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (D2Phi : P →ₗ[ℝ] P →ₗ[ℝ] F) (u v : P) : ℝ :=
  Dl (D2Phi u v)

/-- Full second-order loss Hessian `H_L(u, v) = H_A(u, v) + H_B(u, v)`. -/
def totalHessian {P F : Type*} [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Φ : Jet2 P F) (u v : P) : ℝ :=
  partA D2l Φ.J u v + partB Dl Φ.Q u v

/-- For a linear model (`Φ.Q = 0`), Part B vanishes identically everywhere, so no rank-raising
stage ascent can occur from Part B. -/
lemma partB_eq_zero_of_linear_model {P F : Type*}
    [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (Φ : Jet2 P F) (hlin : Φ.Q = 0) (u v : P) :
    partB Dl Φ.Q u v = 0 := by
  unfold partB
  rw [hlin]
  simp

/-- **Theorem 4.2(4) (Part A Covariance, Part B Remainder, Porteous Gauge Invariance & Ratchet)**:
Under any nonlinear reparameterization `ψ : Jet2 P_tilde P` of `Φ : Jet2 P F`:
1. **Part A covariance & kernel vanishing**: `partA` transforms tensorially without `ψ.Q`
   and vanishes identically whenever `u ∈ ker Φ.J`.
2. **Part B transformation remainder**: `partB` picks up the exact distortion term
   `Dl (Φ.J (ψ.Q u_tilde v_tilde))`.
3. **Porteous gauge invariance**: at any in-stage stationary point (`Dl.comp Φ.J = 0`), the
   distortion term vanishes and both `partB` and `totalHessian` become exact `(0, 2)`-tensors.
4. **Irreversible stage ratchet**:
   - *Ascent*: on `u ∈ ker Φ.J`, `H_B(u, u) < 0` yields strict negative Hessian curvature
     `totalHessian(u, u) = H_B(u, u) < 0`;
   - *Lock*: once `u` has migrated into `im Φ.J` (`Φ.J u ≠ 0`) with absorbed Part B residual
     (`H_B(u, u) = 0`) and positive-definite `D²ℓ`, `totalHessian(u, u) = H_A(u, u) > 0`
     erects a positive-definite metric barrier. -/
theorem theorem_2_4_partA_partB_porteous_and_ratchet
    {P_tilde P F : Type*}
    [AddCommGroup P_tilde] [AddCommGroup P] [AddCommGroup F]
    [Module ℝ P_tilde] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (Φ : Jet2 P F) (ψ : Jet2 P_tilde P) :
    (∀ u_tilde v_tilde : P_tilde,
      partA D2l (compJet2 Φ ψ).J u_tilde v_tilde =
        partA D2l Φ.J (ψ.J u_tilde) (ψ.J v_tilde)) ∧
    (∀ u : P, u ∈ LinearMap.ker Φ.J → ∀ v : P, partA D2l Φ.J u v = 0) ∧
    (∀ u_tilde v_tilde : P_tilde,
      partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
        partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) + Dl (Φ.J (ψ.Q u_tilde v_tilde))) ∧
    (Dl.comp Φ.J = 0 →
      ∀ u_tilde v_tilde : P_tilde,
        partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
          partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) ∧
        totalHessian Dl D2l (compJet2 Φ ψ) u_tilde v_tilde =
          totalHessian Dl D2l Φ (ψ.J u_tilde) (ψ.J v_tilde)) ∧
    (∀ u : P, u ∈ LinearMap.ker Φ.J → partB Dl Φ.Q u u < 0 →
      totalHessian Dl D2l Φ u u = partB Dl Φ.Q u u ∧ totalHessian Dl D2l Φ u u < 0) ∧
    ((∀ y : F, y ≠ 0 → 0 < D2l y y) →
      ∀ u : P, Φ.J u ≠ 0 → partB Dl Φ.Q u u = 0 →
        totalHessian Dl D2l Φ u u = partA D2l Φ.J u u ∧ 0 < totalHessian Dl D2l Φ u u) := by
  have hA_cov : ∀ u_tilde v_tilde : P_tilde,
      partA D2l (compJet2 Φ ψ).J u_tilde v_tilde =
        partA D2l Φ.J (ψ.J u_tilde) (ψ.J v_tilde) := fun _ _ => rfl
  have hA_ker : ∀ u : P, u ∈ LinearMap.ker Φ.J → ∀ v : P, partA D2l Φ.J u v = 0 := by
    intro u hu v
    unfold partA
    rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
  have hB_rem : ∀ u_tilde v_tilde : P_tilde,
      partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
        partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) + Dl (Φ.J (ψ.Q u_tilde v_tilde)) := by
    intro u_tilde v_tilde
    unfold partB
    simp [compJet2_Q, map_add]
  refine ⟨hA_cov, hA_ker, hB_rem, ?_, ?_, ?_⟩
  · intro hstat u_tilde v_tilde
    have hkill : Dl (Φ.J (ψ.Q u_tilde v_tilde)) = 0 := by
      change (Dl.comp Φ.J) (ψ.Q u_tilde v_tilde) = 0
      rw [hstat, LinearMap.zero_apply]
    have hB : partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
        partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) := by
      rw [hB_rem, hkill, add_zero]
    refine ⟨hB, ?_⟩
    unfold totalHessian
    rw [hA_cov, hB]
  · intro u hu hneg
    have htot : totalHessian Dl D2l Φ u u = partB Dl Φ.Q u u := by
      unfold totalHessian
      rw [hA_ker u hu u, zero_add]
    exact ⟨htot, htot ▸ hneg⟩
  · intro hpos u hne hB0
    have htot : totalHessian Dl D2l Φ u u = partA D2l Φ.J u u := by
      unfold totalHessian
      rw [hB0, add_zero]
    refine ⟨htot, ?_⟩
    rw [htot]
    exact hpos (Φ.J u) hne

end
end
end Paper.HalfAdderHolonomy
