module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetAlgebra.Jet2Monoid
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch02_JetAlgebra.HalfAdderStageRatchet — Half-Adder Group & Porteous Stage Ratchet

Proves Theorems 2.3–2.4 of Chapter 2:
- `theorem_2_3_half_adder_group_and_carry_orthogonality`: non-abelian step-2 Half-Adder group laws,
  discrete holonomy commutator, antisymmetric dipole rectification, and `Sym ⊥ Skew` orthogonality;
- `theorem_2_4_partA_partB_porteous_and_ratchet`: Part A covariance, Part B remainder, Porteous
  gauge invariance at `Dl ∘ DPhi = 0`, and the irreversible stage ratchet (ascent & metric lock).
-/

namespace Paper.Chapters.Ch02_JetAlgebra.HalfAdderStageRatchet

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.JetAlgebra.Jet2Monoid
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Half-Adder Group Law & Carry Orthogonality (Theorem 2.3) -/

/-- **Theorem 2.3 (Half-Adder Group Law, Discrete Holonomy Commutator & Carry Orthogonality)**:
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

/-! ## Section 2: Part A / Part B Factorization, Porteous Gauge & Ratchet (Theorem 2.4) -/

/-- **Theorem 2.4 (Part A Covariance, Part B Remainder, Porteous Gauge Invariance & Ratchet)**:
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
end Paper.Chapters.Ch02_JetAlgebra.HalfAdderStageRatchet
