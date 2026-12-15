module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.ThirdJetCascade — Third-Jet Composition Monoid, Pure Cascade Selection & Discrete Faà di Bruno

Formalizes the third-order (`n = 3`) jet composition calculus and smoothness-free discrete
third-order Faà di Bruno theorem (Mathlib `v4.35.0`):
1. `theorem_3_3_third_jet_associativity_cascade_and_selection`:
   - 3-jet structure `Jet3 V W` with identity `idJet3` and canonical 5-term composition
     `compJet3` (`Q2 (Q1 u1 u2) (J1 u3) + Q2 (Q1 u1 u3) (J1 u2) + Q2 (Q1 u2 u3) (J1 u1)`).
   - Strict associativity, two-sided identity, exact `n = 3` Selection Rule (pure cascade isolation),
     pure quadratic `L = 2` cascade (`f.C = 0`, `g.C = 0`), and higher-order Porteous gauge
     invariance under fiber-aligned reparameterizations (`Φ.J (ψ.Q u1 u2) = 0`).
2. `theorem_3_4_discrete_third_order_faa_di_bruno`:
   - Third-order discrete difference `delta3`, virtual face vertices `y110`, `y101`, `y011`,
     virtual corners `y111_1`, `y111_2`, and quadratic-defect cross-interaction `Phi_def`.
   - Smoothness-free exact discrete third-order Faà di Bruno identity and discrete `n = 3`
     Selection Rule isolating `delta2 f (delta2 g u v x) (delta1 g w x) (g x)`.
-/

namespace Paper.ThirdJetCascade

open Paper.Shared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Third-Jet Composition Monoid, Selection Rule & Porteous Gauge (Theorem 3.3) -/

/-- A 3-jet `(J, Q, C)` from `V` to `W` consisting of a linear first jet `J`, a bilinear
second jet `Q`, and a trilinear third jet `C`. -/
structure Jet3 (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W] where
  J : V →ₗ[ℝ] W
  Q : V →ₗ[ℝ] V →ₗ[ℝ] W
  C : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W

lemma jet3_ext {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    {a b : Jet3 V W} (hJ : a.J = b.J) (hQ : a.Q = b.Q) (hC : a.C = b.C) : a = b := by
  cases a; cases b; cases hJ; cases hQ; cases hC; rfl

/-- Identity 3-jet `(LinearMap.id, 0, 0)` on `V`. -/
def idJet3 (V : Type*) [AddCommGroup V] [Module ℝ V] : Jet3 V V where
  J := LinearMap.id
  Q := 0
  C := 0

@[simp] lemma idJet3_J (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (idJet3 V).J = LinearMap.id := rfl

@[simp] lemma idJet3_Q (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (idJet3 V).Q = 0 := rfl

@[simp] lemma idJet3_C (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (idJet3 V).C = 0 := rfl

/-- Canonical 5-term 3-jet composition `(J2, Q2, C2) ∘₃ (J1, Q1, C1)` using the canonical
slot convention `Q2 (Q1 u1 u2) (J1 u3) + Q2 (Q1 u1 u3) (J1 u2) + Q2 (Q1 u2 u3) (J1 u1)`. -/
def compJet3 {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) : Jet3 U W where
  J := f.J.comp g.J
  Q :=
    { toFun := fun u1 =>
        { toFun := fun u2 => f.Q (g.J u1) (g.J u2) + f.J (g.Q u1 u2)
          map_add' := fun u2₁ u2₂ => by simp only [map_add]; abel
          map_smul' := fun c u2 => by simp only [map_smul, RingHom.id_apply, smul_add] }
      map_add' := fun u1₁ u1₂ => by
        ext u2; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
      map_smul' := fun c u1 => by
        ext u2
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }
  C :=
    { toFun := fun u1 =>
        { toFun := fun u2 =>
            { toFun := fun u3 =>
                f.C (g.J u1) (g.J u2) (g.J u3) +
                  f.Q (g.Q u1 u2) (g.J u3) +
                  f.Q (g.Q u1 u3) (g.J u2) +
                  f.Q (g.Q u2 u3) (g.J u1) +
                  f.J (g.C u1 u2 u3)
              map_add' := fun u3₁ u3₂ => by
                simp only [map_add, LinearMap.add_apply]; abel
              map_smul' := fun c u3 => by
                simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
          map_add' := fun u2₁ u2₂ => by
            ext u3; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
          map_smul' := fun c u2 => by
            ext u3
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              RingHom.id_apply, smul_add] }
      map_add' := fun u1₁ u1₂ => by
        ext u2 u3
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
      map_smul' := fun c u1 => by
        ext u2 u3
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }

@[simp] lemma compJet3_J {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) :
    (compJet3 f g).J = f.J.comp g.J := rfl

@[simp] lemma compJet3_Q {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 : U) :
    (compJet3 f g).Q u1 u2 = f.Q (g.J u1) (g.J u2) + f.J (g.Q u1 u2) := rfl

@[simp] lemma compJet3_C {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U) :
    (compJet3 f g).C u1 u2 u3 =
      f.C (g.J u1) (g.J u2) (g.J u3) +
        f.Q (g.Q u1 u2) (g.J u3) +
        f.Q (g.Q u1 u3) (g.J u2) +
        f.Q (g.Q u2 u3) (g.J u1) +
        f.J (g.C u1 u2 u3) := rfl

lemma compJet3_assoc {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (f : Jet3 W Z) (g : Jet3 V W) (h : Jet3 U V) :
    compJet3 (compJet3 f g) h = compJet3 f (compJet3 g h) := by
  apply jet3_ext
  · ext u; rfl
  · ext u1 u2
    simp only [compJet3_Q, compJet3_J, LinearMap.comp_apply, map_add]; abel
  · ext u1 u2 u3
    simp only [compJet3_C, compJet3_Q, compJet3_J, LinearMap.comp_apply, map_add,
      LinearMap.add_apply]; abel

lemma compJet3_id_left {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet3 U V) : compJet3 (idJet3 V) a = a := by
  apply jet3_ext
  · ext u; rfl
  · ext u1 u2; simp [idJet3]
  · ext u1 u2 u3; simp [idJet3]

lemma compJet3_id_right {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet3 U V) : compJet3 a (idJet3 U) = a := by
  apply jet3_ext
  · ext u; rfl
  · ext u1 u2; simp [idJet3]
  · ext u1 u2 u3; simp [idJet3]

lemma compJet3_selection_rule {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U)
    (h1 : g.J u1 = 0) (h2 : g.J u2 = 0) (hc : f.J (g.C u1 u2 u3) = 0) :
    (compJet3 f g).C u1 u2 u3 = f.Q (g.Q u1 u2) (g.J u3) := by
  rw [compJet3_C, h1, h2, hc]
  simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero]

lemma compJet3_pure_quadratic_cascade {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U)
    (hfC : f.C = 0) (hgC : g.C = 0) :
    (compJet3 f g).C u1 u2 u3 =
      f.Q (g.Q u1 u2) (g.J u3) + f.Q (g.Q u1 u3) (g.J u2) + f.Q (g.Q u2 u3) (g.J u1) := by
  rw [compJet3_C, hfC, hgC]
  simp only [LinearMap.zero_apply, map_zero, zero_add, add_zero]

lemma compJet3_porteous_remainder {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U) :
    l.Q ((compJet3 Φ ψ).Q u1 u2) ((compJet3 Φ ψ).J u3) =
      l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3)) +
        l.Q (Φ.J (ψ.Q u1 u2)) (Φ.J (ψ.J u3)) := by
  simp only [compJet3_Q, compJet3_J, LinearMap.comp_apply, map_add, LinearMap.add_apply]

lemma compJet3_porteous_fiber_aligned {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U)
    (halign : Φ.J (ψ.Q u1 u2) = 0) :
    l.Q ((compJet3 Φ ψ).Q u1 u2) ((compJet3 Φ ψ).J u3) =
      l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3)) := by
  rw [compJet3_porteous_remainder, halign, map_zero, LinearMap.zero_apply, add_zero]

lemma compJet3_porteous_isolated_cascade {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U)
    (h1 : (compJet3 Φ ψ).J u1 = 0) (h2 : (compJet3 Φ ψ).J u2 = 0)
    (hc : l.J ((compJet3 Φ ψ).C u1 u2 u3) = 0)
    (halign : Φ.J (ψ.Q u1 u2) = 0) :
    (compJet3 (compJet3 l Φ) ψ).C u1 u2 u3 =
      l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3)) := by
  rw [compJet3_assoc, compJet3_selection_rule l (compJet3 Φ ψ) u1 u2 u3 h1 h2 hc,
    compJet3_porteous_fiber_aligned l Φ ψ u1 u2 u3 halign]

/-- **Theorem 3.3 (Third-Jet Associativity, Pure Cascade Isolation, and Higher-Order Porteous Gauge)**:
1. `compJet3` is strictly associative with two-sided identity `idJet3`.
2. **Exact `n = 3` Selection Rule**: if `g.J u1 = 0`, `g.J u2 = 0`, and `f.J (g.C u1 u2 u3) = 0`,
   four of the five composition terms vanish, isolating `f.Q (g.Q u1 u2) (g.J u3)`.
3. **Pure Quadratic `L = 2` Cascade**: if `f.C = 0` and `g.C = 0`, `(compJet3 f g).C` equals the
   pure 3-term interlayer cascade.
4. **Higher-Order Porteous Gauge Transformation**: for `(l ∘₃ Φ) ∘₃ ψ`, under fiber-aligned
   reparameterization `Φ.J (ψ.Q u1 u2) = 0`, the isolated cascade is invariant under `ψ`. -/
theorem theorem_3_3_third_jet_associativity_cascade_and_selection
    {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z] :
    (∀ (f : Jet3 W Z) (g : Jet3 V W) (h : Jet3 U V),
      compJet3 (compJet3 f g) h = compJet3 f (compJet3 g h)) ∧
    (∀ a : Jet3 U V,
      compJet3 (idJet3 V) a = a ∧ compJet3 a (idJet3 U) = a) ∧
    (∀ (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U),
      g.J u1 = 0 → g.J u2 = 0 → f.J (g.C u1 u2 u3) = 0 →
      (compJet3 f g).C u1 u2 u3 = f.Q (g.Q u1 u2) (g.J u3)) ∧
    (∀ (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U),
      f.C = 0 → g.C = 0 →
      (compJet3 f g).C u1 u2 u3 =
        f.Q (g.Q u1 u2) (g.J u3) + f.Q (g.Q u1 u3) (g.J u2) + f.Q (g.Q u2 u3) (g.J u1)) ∧
    (∀ (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U),
      Φ.J (ψ.Q u1 u2) = 0 →
      l.Q ((compJet3 Φ ψ).Q u1 u2) ((compJet3 Φ ψ).J u3) =
        l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3))) ∧
    (∀ (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U),
      (compJet3 Φ ψ).J u1 = 0 → (compJet3 Φ ψ).J u2 = 0 →
      l.J ((compJet3 Φ ψ).C u1 u2 u3) = 0 → Φ.J (ψ.Q u1 u2) = 0 →
      (compJet3 (compJet3 l Φ) ψ).C u1 u2 u3 =
        l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3))) :=
  ⟨compJet3_assoc, fun a => ⟨compJet3_id_left a, compJet3_id_right a⟩,
    compJet3_selection_rule, compJet3_pure_quadratic_cascade,
    compJet3_porteous_fiber_aligned, compJet3_porteous_isolated_cascade⟩

/-! ## Section 2: Smoothness-Free Discrete Third-Order Faà di Bruno Identity (Theorem 3.4) -/

/-- Third-order discrete mixed difference `δ³_{u,v,w} h(x) = δ²_{u,v} h(x + w) - δ²_{u,v} h(x)`. -/
def delta3 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (h : U → V) (u v w x : U) : V :=
  delta2 h u v (x + w) - delta2 h u v x

lemma delta3_eq {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (h : U → V) (u v w x : U) :
    delta3 h u v w x =
      h (x + u + v + w) - h (x + u + v) - h (x + u + w) - h (x + v + w) +
        h (x + u) + h (x + v) + h (x + w) - h x := by
  unfold delta3 delta2
  have h1 : x + w + u + v = x + u + v + w := by abel
  have h2 : x + w + u = x + u + w := by abel
  have h3 : x + w + v = x + v + w := by abel
  rw [h1, h2, h3]; abel

lemma delta2_zero_left {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (b y : V) : delta2 f 0 b y = 0 := by
  unfold delta2; simp only [add_zero]; abel

lemma delta2_zero_right {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (a y : V) : delta2 f a 0 y = 0 := by
  unfold delta2; simp only [add_zero]; abel

lemma delta3_zero_left {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (b c y : V) : delta3 f 0 b c y = 0 := by
  rw [delta3_eq]; simp only [add_zero]; abel

/-- Virtual affine face vertex `ỹ₁₁₀ = g(x) + δ_u g(x) + δ_v g(x)`. -/
def y110 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) : V := y11_tilde g u v x

/-- Virtual affine face vertex `ỹ₁₀₁ = g(x) + δ_u g(x) + δ_w g(x)`. -/
def y101 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u w x : U) : V := y11_tilde g u w x

/-- Virtual affine face vertex `ỹ₀₁₁ = g(x) + δ_v g(x) + δ_w g(x)`. -/
def y011 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (v w x : U) : V := y11_tilde g v w x

/-- Virtual 1-jet (pure affine) corner `ỹ₁₁₁⁽¹⁾ = g(x) + δ_u g(x) + δ_v g(x) + δ_w g(x)`. -/
def y111_1 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v w x : U) : V :=
  g x + delta1 g u x + delta1 g v x + delta1 g w x

/-- Virtual 2-jet (quadratic-defect) corner
`ỹ₁₁₁⁽²⁾ = ỹ₁₁₁⁽¹⁾ + δ²_{u,v} g(x) + δ²_{u,w} g(x) + δ²_{v,w} g(x)`. -/
def y111_2 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v w x : U) : V :=
  y111_1 g u v w x + delta2 g u v x + delta2 g u w x + delta2 g v w x

lemma sub_y111_2_eq_delta3 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v w x : U) :
    g (x + u + v + w) - y111_2 g u v w x = delta3 g u v w x := by
  rw [delta3_eq]; unfold y111_2 y111_1 delta2 delta1; abel

/-- Finite-step quadratic-defect cross-interaction term `Φ_def`:
`δ²_{D_uv + D_uw, D_vw} f(ỹ₁₁₁⁽¹⁾) + δ²_{D_uv, D_uw} f(ỹ₁₁₁⁽¹⁾)`. -/
def Phi_def {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (g : U → V) (u v w x : U) : W :=
  delta2 f (delta2 g u v x + delta2 g u w x) (delta2 g v w x) (y111_1 g u v w x) +
    delta2 f (delta2 g u v x) (delta2 g u w x) (y111_1 g u v w x)

lemma Phi_def_eq_raw {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (g : U → V) (u v w x : U) :
    Phi_def f g u v w x =
      f (y111_2 g u v w x) - f (y111_1 g u v w x + delta2 g u v x) -
        f (y111_1 g u v w x + delta2 g u w x) - f (y111_1 g u v w x + delta2 g v w x) +
        (f (y111_1 g u v w x) + f (y111_1 g u v w x)) := by
  have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
  unfold Phi_def; rw [hd2, hd2]
  have h1 : y111_1 g u v w x + (delta2 g u v x + delta2 g u w x) + delta2 g v w x =
      y111_2 g u v w x := by unfold y111_2; abel
  have h2 : y111_1 g u v w x + (delta2 g u v x + delta2 g u w x) =
      y111_1 g u v w x + delta2 g u v x + delta2 g u w x := by abel
  rw [h1, h2]; abel

lemma Phi_def_eq_delta3 {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (g : U → V) (u v w x : U) :
    Phi_def f g u v w x =
      delta3 f (delta2 g u v x) (delta2 g u w x) (delta2 g v w x) (y111_1 g u v w x) +
        delta2 f (delta2 g u v x) (delta2 g u w x) (y111_1 g u v w x) +
        delta2 f (delta2 g u v x) (delta2 g v w x) (y111_1 g u v w x) +
        delta2 f (delta2 g u w x) (delta2 g v w x) (y111_1 g u v w x) := by
  rw [Phi_def_eq_raw, delta3_eq f]
  have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
  rw [hd2, hd2, hd2]
  have htop : y111_1 g u v w x + delta2 g u v x + delta2 g u w x + delta2 g v w x =
      y111_2 g u v w x := by unfold y111_2; abel
  rw [htop]; abel

lemma discrete_third_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v w x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v + w) - y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x)) :
    delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        S (delta3 g u v w x) +
        Phi_def f g u v w x := by
  rw [← sub_y111_2_eq_delta3 g u v w x, hS, Phi_def_eq_raw]
  rw [delta3_eq (f ∘ g), delta3_eq f]
  simp only [Function.comp_apply]
  have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
  rw [hd2 (delta2 g u v x), hd2 (delta2 g u w x), hd2 (delta2 g v w x)]
  have h1 : g x + delta1 g u x + delta1 g v x + delta1 g w x = y111_1 g u v w x := rfl
  have h2 : g x + delta1 g u x + delta1 g v x = y110 g u v x := rfl
  have h3 : g x + delta1 g u x + delta1 g w x = y101 g u w x := rfl
  have h4 : g x + delta1 g v x + delta1 g w x = y011 g v w x := rfl
  have hu : g x + delta1 g u x = g (x + u) := by unfold delta1; abel
  have hv : g x + delta1 g v x = g (x + v) := by unfold delta1; abel
  have hw : g x + delta1 g w x = g (x + w) := by unfold delta1; abel
  have ha1 : y110 g u v x + delta2 g u v x + delta1 g w x =
      y111_1 g u v w x + delta2 g u v x := by unfold y110 y11_tilde y111_1; abel
  have ha2 : y110 g u v x + delta2 g u v x = g (x + u + v) := by
    unfold y110 y11_tilde delta2 delta1; abel
  have ha3 : y110 g u v x + delta1 g w x = y111_1 g u v w x := by
    unfold y110 y11_tilde y111_1; abel
  have hb1 : y101 g u w x + delta2 g u w x + delta1 g v x =
      y111_1 g u v w x + delta2 g u w x := by unfold y101 y11_tilde y111_1; abel
  have hb2 : y101 g u w x + delta2 g u w x = g (x + u + w) := by
    unfold y101 y11_tilde delta2 delta1; abel
  have hb3 : y101 g u w x + delta1 g v x = y111_1 g u v w x := by
    unfold y101 y11_tilde y111_1; abel
  have hc1 : y011 g v w x + delta2 g v w x + delta1 g u x =
      y111_1 g u v w x + delta2 g v w x := by unfold y011 y11_tilde y111_1; abel
  have hc2 : y011 g v w x + delta2 g v w x = g (x + v + w) := by
    unfold y011 y11_tilde delta2 delta1; abel
  have hc3 : y011 g v w x + delta1 g u x = y111_1 g u v w x := by
    unfold y011 y11_tilde y111_1; abel
  rw [h1, h2, h3, h4, hu, hv, hw, ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hc3]
  abel

lemma discrete_third_order_selection_rule
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v w x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v + w) - y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x))
    (hu1 : delta1 g u x = 0) (hv1 : delta1 g v x = 0)
    (huw : delta2 g u w x = 0) (hvw : delta2 g v w x = 0)
    (hS0 : S (delta3 g u v w x) = 0) :
    delta3 (f ∘ g) u v w x = delta2 f (delta2 g u v x) (delta1 g w x) (g x) := by
  rw [discrete_third_order_faa_di_bruno g f u v w x S hS]
  have hy110 : y110 g u v x = g x := by
    unfold y110 y11_tilde; rw [hu1, hv1, add_zero, add_zero]
  have hphi : Phi_def f g u v w x = 0 := by
    unfold Phi_def; rw [huw, hvw, delta2_zero_right, delta2_zero_right, add_zero]
  rw [hu1, hv1, huw, hvw, hS0, hy110, hphi]
  rw [delta3_zero_left, delta2_zero_left, delta2_zero_left]
  simp only [zero_add, add_zero]

/-- **Theorem 3.4 (Smoothness-Free Discrete Third-Order Faà di Bruno Identity & Selection Rule)**:
For arbitrary maps `g : U → V`, `f : V → W` (with zero smoothness assumptions) and any exact
linear secant map `S : V →ₗ[ℝ] W` satisfying `S (g(x+u+v+w) - ỹ₁₁₁⁽²⁾) = f(g(x+u+v+w)) - f(ỹ₁₁₁⁽²⁾)`:
1. `δ³_{u,v,w}(f ∘ g)(x)` decomposes exactly into `δ³ f`, the three `δ² f` interlayer cascades
   evaluated at `(ỹ₁₁₀, ỹ₁₀₁, ỹ₀₁₁)`, `S(δ³ g)`, and the quadratic-defect interaction `Φ_def`.
2. **Discrete `n = 3` Selection Rule**: when `δ_u g(x) = 0`, `δ_v g(x) = 0`, `δ²_{u,w} g(x) = 0`,
   `δ²_{v,w} g(x) = 0`, and `S(δ³_{u,v,w} g(x)) = 0`, all other terms vanish identically,
   isolating `δ²_{δ²_{u,v} g(x), δ_w g(x)} f(g(x))`. -/
theorem theorem_3_4_discrete_third_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v w x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v + w) - y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x)) :
    (delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        S (delta3 g u v w x) +
        Phi_def f g u v w x) ∧
    (delta1 g u x = 0 → delta1 g v x = 0 →
      delta2 g u w x = 0 → delta2 g v w x = 0 → S (delta3 g u v w x) = 0 →
      delta3 (f ∘ g) u v w x = delta2 f (delta2 g u v x) (delta1 g w x) (g x)) :=
  ⟨discrete_third_order_faa_di_bruno g f u v w x S hS,
    discrete_third_order_selection_rule g f u v w x S hS⟩

/-- **Theorem 3.4b (Unconditional Additive-Group Discrete Third-Order Faà di Bruno)**:
On arbitrary additive commutative groups `U, V, W` (requiring no vector-space structure and no
auxiliary linear secant map `S`), for any maps `g : U → V`, `f : V → W`:
1. `δ³_{u,v,w}(f ∘ g)(x)` decomposes unconditionally into `δ³ f`, the three `δ² f` interlayer
   cascades, the intrinsic first-order difference `δ_{δ³ g} f(ỹ₁₁₁⁽²⁾)`, and `Φ_def`.
2. **Intrinsic discrete `n = 3` selection rule**: if `δ_u g(x) = 0`, `δ_v g(x) = 0`,
   `δ²_{u,w} g(x) = 0`, `δ²_{v,w} g(x) = 0`, and `δ³_{u,v,w} g(x) = 0`, then
   `δ³_{u,v,w}(f ∘ g)(x) = δ²_{δ²_{u,v} g(x), δ_w g(x)} f(g(x))`. -/
theorem theorem_3_4b_unconditional_discrete_third_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (g : U → V) (f : V → W) (u v w x : U) :
    (delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        delta1 f (delta3 g u v w x) (y111_2 g u v w x) +
        Phi_def f g u v w x) ∧
    (delta1 g u x = 0 → delta1 g v x = 0 →
      delta2 g u w x = 0 → delta2 g v w x = 0 → delta3 g u v w x = 0 →
      delta3 (f ∘ g) u v w x = delta2 f (delta2 g u v x) (delta1 g w x) (g x)) := by
  have hmain :
      delta3 (f ∘ g) u v w x =
        delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
          delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
          delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
          delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
          delta1 f (delta3 g u v w x) (y111_2 g u v w x) +
          Phi_def f g u v w x := by
    rw [delta3_eq, delta3_eq, Phi_def_eq_raw]
    have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
    rw [hd2 (delta2 g u v x), hd2 (delta2 g u w x), hd2 (delta2 g v w x)]
    have h1 : g x + delta1 g u x + delta1 g v x + delta1 g w x = y111_1 g u v w x := rfl
    have h2 : g x + delta1 g u x + delta1 g v x = y110 g u v x := rfl
    have h3 : g x + delta1 g u x + delta1 g w x = y101 g u w x := rfl
    have h4 : g x + delta1 g v x + delta1 g w x = y011 g v w x := rfl
    have hu : g x + delta1 g u x = g (x + u) := by unfold delta1; abel
    have hv : g x + delta1 g v x = g (x + v) := by unfold delta1; abel
    have hw : g x + delta1 g w x = g (x + w) := by unfold delta1; abel
    have huv : y110 g u v x + delta2 g u v x = g (x + u + v) := by
      unfold y110 y11_tilde delta2 delta1; abel
    have huw : y101 g u w x + delta2 g u w x = g (x + u + w) := by
      unfold y101 y11_tilde delta2 delta1; abel
    have hvw : y011 g v w x + delta2 g v w x = g (x + v + w) := by
      unfold y011 y11_tilde delta2 delta1; abel
    have huv_w : y110 g u v x + delta2 g u v x + delta1 g w x =
        y111_1 g u v w x + delta2 g u v x := by
      unfold y110 y111_1 y11_tilde; abel
    have huw_v : y101 g u w x + delta2 g u w x + delta1 g v x =
        y111_1 g u v w x + delta2 g u w x := by
      unfold y101 y111_1 y11_tilde; abel
    have hvw_u : y011 g v w x + delta2 g v w x + delta1 g u x =
        y111_1 g u v w x + delta2 g v w x := by
      unfold y011 y111_1 y11_tilde; abel
    have h110_w : y110 g u v x + delta1 g w x = y111_1 g u v w x := by
      unfold y110 y111_1 y11_tilde; abel
    have h101_v : y101 g u w x + delta1 g v x = y111_1 g u v w x := by
      unfold y101 y111_1 y11_tilde; abel
    have h011_u : y011 g v w x + delta1 g u x = y111_1 g u v w x := by
      unfold y011 y111_1 y11_tilde; abel
    have hd1_top : delta1 f (delta3 g u v w x) (y111_2 g u v w x) =
        f (g (x + u + v + w)) - f (y111_2 g u v w x) := by
      unfold delta1
      have htop : y111_2 g u v w x + delta3 g u v w x = g (x + u + v + w) := by
        rw [← sub_y111_2_eq_delta3]; abel
      rw [htop]
    rw [hd1_top, h1, h2, h3, h4, hu, hv, hw, huv_w, huw_v, hvw_u, huv, huw, hvw,
      h110_w, h101_v, h011_u]
    simp only [Function.comp_apply]
    abel
  refine ⟨hmain, ?_⟩
  intro hu1 hv1 huw hvw hd3
  rw [hmain]
  have hy110 : y110 g u v x = g x := by
    unfold y110 y11_tilde; rw [hu1, hv1, add_zero, add_zero]
  have hphi : Phi_def f g u v w x = 0 := by
    unfold Phi_def; rw [huw, hvw, delta2_zero_right, delta2_zero_right, add_zero]
  have hd1_0 : delta1 f (0 : V) (y111_2 g u v w x) = 0 := by
    unfold delta1; simp only [add_zero, sub_self]
  rw [hu1, hv1, huw, hvw, hd3, hd1_0, hy110, hphi]
  rw [delta3_zero_left, delta2_zero_left, delta2_zero_left]
  simp only [zero_add, add_zero]

end
end
end Paper.ThirdJetCascade
