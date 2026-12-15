module

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Basic

/-!
# Paper.JetRelativity.DiscreteRicciWeyl — Curvature Space, Kulkarni–Nomizu, Orthogonal Ricci–Weyl Split, Thresholds, & Holonomy Bianchi Defect

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization at **full finite generality**
(`0` `sorry`, `0` `admit`, `0` MVT / `0` P10, standard 3 axioms only):
1. `sym2Bivector_orthogonal_bianchi`: `Sym²(Λ² ℝⁿ) = 𝒞(ℝⁿ) ⊕⊥ Λ⁴(ℝⁿ)`.
2. `ricci_kulkarniNomizu_and_adjoint`: `Ric(A ⧓ B)` and `⟨T, A ⧓ I⟩ = 4 ⟨Ric(T), A⟩`.
3. `ricci_weyl_orthogonal_pythagoras`: `𝒞(ℝⁿ) = 𝒰 ⊕⊥ 𝒵 ⊕⊥ 𝒲` and Pythagoras (`n ≥ 3`).
4. `algCurv_pure_scalar_of_n_eq_2` & `weylPart_eq_zero_of_n_eq_3`: `n = 2` scalar collapse, `n = 3` `W ≡ 0`.
5. `gramBivector_eq_half_kulkarniNomizu` & `weyl_nonzero_witness_n4`: `ℛ^∧(H) = ½(G ⧓ G)` and `n = 4` `W4`.
6. `holonomy_bianchi_defect_eq_four_thirds_wedge`: `𝔟(T^hol) = (4/3)(K^skew ∧ K^skew)`.
-/

namespace Paper.JetRelativity.DiscreteRicciWeyl

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

@[ext] structure SymMat (n : ℕ) where
  val : Fin n → Fin n → ℝ
  symm : ∀ i j, val i j = val j i

@[ext] structure Sym2Bivector (n : ℕ) where
  val : Fin n → Fin n → Fin n → Fin n → ℝ
  skew1 : ∀ i j k l, val i j k l = -val j i k l
  skew2 : ∀ i j k l, val i j k l = -val i j l k
  pair_symm : ∀ i j k l, val i j k l = val k l i j

@[ext] structure AlgCurvTensor (n : ℕ) extends Sym2Bivector n where
  bianchi : ∀ i j k l, val i j k l + val i k l j + val i l j k = 0

def SymMat.id (n : ℕ) : SymMat n :=
  ⟨fun i j => if i = j then 1 else 0, fun i j => by by_cases h : i = j <;> simp [h, eq_comm]⟩

def smulSymMat {n : ℕ} (c : ℝ) (A : SymMat n) : SymMat n :=
  ⟨fun i j => c * A.val i j, fun i j => by rw [A.symm]⟩

def subSymMat {n : ℕ} (A B : SymMat n) : SymMat n :=
  ⟨fun i j => A.val i j - B.val i j, fun i j => by rw [A.symm, B.symm]⟩

def smulCurv {n : ℕ} (c : ℝ) (R : AlgCurvTensor n) : AlgCurvTensor n where
  val i j k l := c * R.val i j k l
  skew1 i j k l := by rw [R.skew1 i j k l]; ring
  skew2 i j k l := by rw [R.skew2 i j k l]; ring
  pair_symm i j k l := by rw [R.pair_symm i j k l]
  bianchi i j k l := by linear_combination c * R.bianchi i j k l

def addCurv {n : ℕ} (R S : AlgCurvTensor n) : AlgCurvTensor n where
  val i j k l := R.val i j k l + S.val i j k l
  skew1 i j k l := by rw [R.skew1 i j k l, S.skew1 i j k l]; ring
  skew2 i j k l := by rw [R.skew2 i j k l, S.skew2 i j k l]; ring
  pair_symm i j k l := by rw [R.pair_symm i j k l, S.pair_symm i j k l]
  bianchi i j k l := by linarith [R.bianchi i j k l, S.bianchi i j k l]

def subCurv {n : ℕ} (R S : AlgCurvTensor n) : AlgCurvTensor n where
  val i j k l := R.val i j k l - S.val i j k l
  skew1 i j k l := by rw [R.skew1 i j k l, S.skew1 i j k l]; ring
  skew2 i j k l := by rw [R.skew2 i j k l, S.skew2 i j k l]; ring
  pair_symm i j k l := by rw [R.pair_symm i j k l, S.pair_symm i j k l]
  bianchi i j k l := by linarith [R.bianchi i j k l, S.bianchi i j k l]

def matFrobInner {n : ℕ} (A B : SymMat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, A.val i j * B.val i j
def matFrobNormSq {n : ℕ} (A : SymMat n) : ℝ := matFrobInner A A
def matTrace {n : ℕ} (A : SymMat n) : ℝ := ∑ i : Fin n, A.val i i

def bivFrobInner {n : ℕ} (T S : Sym2Bivector n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T.val i j k l * S.val i j k l

def bivFrobNormSq {n : ℕ} (T : Sym2Bivector n) : ℝ := bivFrobInner T T

def bianchiDefect {n : ℕ} (T : Sym2Bivector n) : Sym2Bivector n where
  val i j k l := (T.val i j k l + T.val i k l j + T.val i l j k) / 3
  skew1 i j k l := by
    linarith [T.skew1 i j k l, T.pair_symm j k l i, T.skew1 l i j k, T.pair_symm j l i k, T.skew2 i k j l]
  skew2 i j k l := by linarith [T.skew2 i j k l, T.skew2 i l k j, T.skew2 i k j l]
  pair_symm i j k l := by
    linarith [T.pair_symm k l i j, T.skew1 k i j l, T.skew2 i k j l, T.pair_symm k j l i,
      T.skew1 l i k j, T.skew2 i l k j]

def projCurv {n : ℕ} (T : Sym2Bivector n) : AlgCurvTensor n where
  val i j k l := T.val i j k l - (bianchiDefect T).val i j k l
  skew1 i j k l := by rw [T.skew1 i j k l, (bianchiDefect T).skew1 i j k l]; ring
  skew2 i j k l := by rw [T.skew2 i j k l, (bianchiDefect T).skew2 i j k l]; ring
  pair_symm i j k l := by rw [T.pair_symm i j k l, (bianchiDefect T).pair_symm i j k l]
  bianchi i j k l := by dsimp [bianchiDefect]; ring

def kulkarniNomizu {n : ℕ} (A B : SymMat n) : AlgCurvTensor n where
  val i j k l :=
    A.val i k * B.val j l + A.val j l * B.val i k - A.val i l * B.val j k - A.val j k * B.val i l
  skew1 i j k l := by ring
  skew2 i j k l := by ring
  pair_symm i j k l := by
    rw [A.symm k i, B.symm l j, A.symm l j, B.symm k i, A.symm k j, B.symm l i, A.symm l i, B.symm k j]
    ring
  bianchi i j k l := by rw [B.symm l j, B.symm j k, B.symm k l, A.symm l j, A.symm j k, A.symm k l]; ring

def ricci {n : ℕ} (R : Sym2Bivector n) : SymMat n where
  val j l := ∑ i : Fin n, R.val i j i l
  symm j l := Finset.sum_congr rfl fun i _ => R.pair_symm i j i l

def scalarCurv {n : ℕ} (R : Sym2Bivector n) : ℝ := matTrace (ricci R)
def tracelessMat {n : ℕ} (A : SymMat n) : SymMat n :=
  subSymMat A (smulSymMat (matTrace A / (n : ℝ)) (SymMat.id n))

def scalarPart {n : ℕ} (R : AlgCurvTensor n) : AlgCurvTensor n :=
  smulCurv (scalarCurv R.toSym2Bivector / (2 * (n : ℝ) * ((n : ℝ) - 1)))
    (kulkarniNomizu (SymMat.id n) (SymMat.id n))

def tracelessRicciPart {n : ℕ} (R : AlgCurvTensor n) : AlgCurvTensor n :=
  smulCurv (1 / ((n : ℝ) - 2)) (kulkarniNomizu (tracelessMat (ricci R.toSym2Bivector)) (SymMat.id n))

def weylPart {n : ℕ} (R : AlgCurvTensor n) : AlgCurvTensor n :=
  subCurv (subCurv R (scalarPart R)) (tracelessRicciPart R)

lemma bivFrobInner_comm {n : ℕ} (T S : Sym2Bivector n) : bivFrobInner T S = bivFrobInner S T := by
  dsimp [bivFrobInner]; simp_rw [mul_comm (T.val _ _ _ _)]

lemma bivFrobInner_add_left {n : ℕ} (R₁ R₂ S : AlgCurvTensor n) :
    bivFrobInner (addCurv R₁ R₂).toSym2Bivector S.toSym2Bivector =
      bivFrobInner R₁.toSym2Bivector S.toSym2Bivector + bivFrobInner R₂.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, addCurv]; simp_rw [add_mul, Finset.sum_add_distrib]

lemma bivFrobInner_add_right {n : ℕ} (R S₁ S₂ : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (addCurv S₁ S₂).toSym2Bivector =
      bivFrobInner R.toSym2Bivector S₁.toSym2Bivector + bivFrobInner R.toSym2Bivector S₂.toSym2Bivector := by
  rw [bivFrobInner_comm, bivFrobInner_add_left, bivFrobInner_comm, bivFrobInner_comm S₂.toSym2Bivector]

lemma bivFrobInner_sub_right {n : ℕ} (R S₁ S₂ : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (subCurv S₁ S₂).toSym2Bivector =
      bivFrobInner R.toSym2Bivector S₁.toSym2Bivector - bivFrobInner R.toSym2Bivector S₂.toSym2Bivector := by
  dsimp [bivFrobInner, subCurv]; simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma bivFrobNormSq_add {n : ℕ} (R S : AlgCurvTensor n) :
    bivFrobNormSq (addCurv R S).toSym2Bivector = bivFrobNormSq R.toSym2Bivector +
      2 * bivFrobInner R.toSym2Bivector S.toSym2Bivector + bivFrobNormSq S.toSym2Bivector := by
  dsimp [bivFrobNormSq]
  rw [bivFrobInner_add_left, bivFrobInner_add_right, bivFrobInner_add_right, bivFrobInner_comm S.toSym2Bivector]
  ring

lemma matTrace_id (n : ℕ) : matTrace (SymMat.id n) = (n : ℝ) := by simp [matTrace, SymMat.id]

lemma matTrace_tracelessMat {n : ℕ} (hn : 0 < n) (A : SymMat n) : matTrace (tracelessMat A) = 0 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [matTrace, tracelessMat, subSymMat, smulSymMat]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change matTrace A - (matTrace A / (n : ℝ)) * matTrace (SymMat.id n) = 0
  rw [matTrace_id]; field_simp; ring

lemma matFrobInner_id_left {n : ℕ} (A : SymMat n) : matFrobInner (SymMat.id n) A = matTrace A := by
  dsimp [matFrobInner, SymMat.id, matTrace]; simp [ite_mul]

lemma matFrobInner_id_right {n : ℕ} (A : SymMat n) : matFrobInner A (SymMat.id n) = matTrace A := by
  dsimp [matFrobInner, SymMat.id, matTrace]; simp [mul_ite]

lemma ricci_add {n : ℕ} (R S : AlgCurvTensor n) (j l : Fin n) : (ricci (addCurv R S).toSym2Bivector).val j l =
    (ricci R.toSym2Bivector).val j l + (ricci S.toSym2Bivector).val j l := by
  dsimp [ricci, addCurv]; rw [Finset.sum_add_distrib]

lemma ricci_sub {n : ℕ} (R S : AlgCurvTensor n) (j l : Fin n) : (ricci (subCurv R S).toSym2Bivector).val j l =
    (ricci R.toSym2Bivector).val j l - (ricci S.toSym2Bivector).val j l := by
  dsimp [ricci, subCurv]; rw [Finset.sum_sub_distrib]

lemma ricci_smul {n : ℕ} (c : ℝ) (R : AlgCurvTensor n) (j l : Fin n) : (ricci (smulCurv c R).toSym2Bivector).val j l =
    c * (ricci R.toSym2Bivector).val j l := by
  dsimp [ricci, smulCurv]; rw [← Finset.mul_sum]

/-- **Thm 1**: Orthogonal Curvature–Bianchi Decomposition `Sym²(Λ² ℝⁿ) = 𝒞(ℝⁿ) ⊕⊥ Λ⁴(ℝⁿ)`. -/
theorem sym2Bivector_orthogonal_bianchi {n : ℕ} (T : Sym2Bivector n) :
    (∀ i j k l, (bianchiDefect T).val i j k l = -(bianchiDefect T).val j i k l ∧
                (bianchiDefect T).val i j k l = -(bianchiDefect T).val i k j l ∧
                (bianchiDefect T).val i j k l = -(bianchiDefect T).val i j l k) ∧
    bivFrobInner (projCurv T).toSym2Bivector (bianchiDefect T) = 0 ∧
    bivFrobNormSq T = bivFrobNormSq (projCurv T).toSym2Bivector + bivFrobNormSq (bianchiDefect T) := by
  let b := bianchiDefect T
  have hskew : ∀ i j k l, b.val i j k l = -b.val j i k l ∧
      b.val i j k l = -b.val i k j l ∧ b.val i j k l = -b.val i j l k := fun i j k l =>
    ⟨b.skew1 i j k l, by dsimp [b, bianchiDefect]; linarith [T.skew2 i k j l, T.skew2 i j l k, T.skew2 i l k j],
      b.skew2 i j k l⟩
  have hcyc : ∀ i j k l : Fin n, b.val i k l j = b.val i j k l := fun _ _ _ _ => by dsimp [b, bianchiDefect]; ring
  have hinner_self : bivFrobInner b b = bivFrobInner T b := by
    have h2 : ∀ i : Fin n, ∑ j, ∑ k, ∑ l, T.val i k l j * b.val i j k l =
        ∑ j, ∑ k, ∑ l, T.val i j k l * b.val i j k l := by
      intro i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [hcyc i k l j, hcyc i j k l]
    have h3 : ∀ i : Fin n, ∑ j, ∑ k, ∑ l, T.val i l j k * b.val i j k l =
        ∑ j, ∑ k, ∑ l, T.val i j k l * b.val i j k l := by
      intro i
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [hcyc i j k l]
    dsimp [bivFrobInner]; refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : ∑ j, ∑ k, ∑ l, b.val i j k l * b.val i j k l = (1 / 3 : ℝ) *
        ((∑ j, ∑ k, ∑ l, T.val i j k l * b.val i j k l) + (∑ j, ∑ k, ∑ l, T.val i k l j * b.val i j k l) +
         (∑ j, ∑ k, ∑ l, T.val i l j k * b.val i j k l)) := by
      simp_rw [b, bianchiDefect, div_eq_mul_inv, mul_comm _ (3 : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum,
        add_mul, Finset.sum_add_distrib]; ring
    rw [hexp, h2 i, h3 i]; ring
  have horth : bivFrobInner (projCurv T).toSym2Bivector b = 0 := by
    rw [show bivFrobInner (projCurv T).toSym2Bivector b = bivFrobInner T b - bivFrobInner b b from by
      dsimp [bivFrobInner, projCurv]; simp_rw [sub_mul, Finset.sum_sub_distrib]; rfl, hinner_self, sub_self]
  have hpyth : bivFrobNormSq T = bivFrobNormSq (projCurv T).toSym2Bivector + bivFrobNormSq b := by
    have hring : ∀ i j k l, T.val i j k l * T.val i j k l = (projCurv T).val i j k l * (projCurv T).val i j k l +
        2 * ((projCurv T).val i j k l * b.val i j k l) + b.val i j k l * b.val i j k l :=
      fun _ _ _ _ => by dsimp [projCurv, b]; ring
    dsimp [bivFrobNormSq, bivFrobInner]; simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i, ∑ j, ∑ k, ∑ l, (projCurv T).val i j k l * b.val i j k l) = 0 from horth, mul_zero, add_zero]
  exact ⟨hskew, horth, hpyth⟩

lemma bivFrobInner_kulkarni {n : ℕ} (T : Sym2Bivector n) (A B : SymMat n) :
    bivFrobInner T (kulkarniNomizu A B).toSym2Bivector =
      4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T.val i j k l * A.val i k * B.val j l := by
  have ht2 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val j l * B.val i k)) =
      ∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [T.skew1 j i l k, T.skew2 i j l k, neg_neg]; ring
  have ht3 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val i l * B.val j k)) =
      -(∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [T.skew2 i j l k]; ring
  have ht4 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val j k * B.val i l)) =
      -(∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [T.skew1 j i k l]; ring
  dsimp [bivFrobInner, kulkarniNomizu]; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht2, ht3, ht4]; simp_rw [mul_assoc]; ring

/-- **Thm 2**: Exact Ricci Contraction of `A ⧓ B` & Frobenius Adjoint Identity. -/
theorem ricci_kulkarniNomizu_and_adjoint {n : ℕ} (A B : SymMat n) (T : Sym2Bivector n) :
    (∀ j l, (ricci (kulkarniNomizu A B).toSym2Bivector).val j l =
      matTrace A * B.val j l + matTrace B * A.val j l -
      ∑ i : Fin n, (A.val j i * B.val i l + B.val j i * A.val i l)) ∧
    bivFrobInner T (kulkarniNomizu A (SymMat.id n)).toSym2Bivector = 4 * matFrobInner (ricci T) A := by
  constructor
  · intro j l; dsimp [ricci, kulkarniNomizu, matTrace]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [bivFrobInner_kulkarni]
    have hid : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * (SymMat.id n).val j l) =
        matFrobInner (ricci T) A := by
      dsimp [SymMat.id, matFrobInner, ricci]
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by
        rw [T.skew1 j i k i, T.skew2 i j k i, neg_neg]
    rw [hid]

lemma bivFrobInner_smul_kulkarni_id_left {n : ℕ} (c : ℝ) (A : SymMat n) (R : AlgCurvTensor n) :
    bivFrobInner (smulCurv c (kulkarniNomizu A (SymMat.id n))).toSym2Bivector R.toSym2Bivector =
      4 * c * matFrobInner (ricci R.toSym2Bivector) A := by
  dsimp [bivFrobInner, smulCurv]; simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ i, ∑ j, ∑ k, ∑ l, (kulkarniNomizu A (SymMat.id n)).val i j k l * R.val i j k l) =
      bivFrobInner R.toSym2Bivector (kulkarniNomizu A (SymMat.id n)).toSym2Bivector from
    bivFrobInner_comm _ _, (ricci_kulkarniNomizu_and_adjoint A (SymMat.id n) R.toSym2Bivector).2]; ring

lemma ricci_kulkarni_id_right {n : ℕ} (A : SymMat n) (j l : Fin n) :
    (ricci (kulkarniNomizu A (SymMat.id n)).toSym2Bivector).val j l =
      ((n : ℝ) - 2) * A.val j l + matTrace A * (SymMat.id n).val j l := by
  rw [(ricci_kulkarniNomizu_and_adjoint A (SymMat.id n) (kulkarniNomizu A (SymMat.id n)).toSym2Bivector).1 j l,
    matTrace_id]
  have hid : (∑ i : Fin n, (A.val j i * (SymMat.id n).val i l + (SymMat.id n).val j i * A.val i l)) =
      2 * A.val j l := by
    dsimp [SymMat.id]; simp_rw [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_add_distrib]; simp; ring
  rw [hid]; ring

/-- **Thm 3**: Exact Orthogonal Ricci–Weyl Decomposition & Frobenius Pythagoras (`n ≥ 3`). -/
theorem ricci_weyl_orthogonal_pythagoras {n : ℕ} (hn : 3 ≤ n) (R : AlgCurvTensor n) :
    (R.val = fun i j k l =>
      (scalarPart R).val i j k l + (tracelessRicciPart R).val i j k l + (weylPart R).val i j k l) ∧
    (∀ j l, (ricci (weylPart R).toSym2Bivector).val j l = 0) ∧
    bivFrobInner (scalarPart R).toSym2Bivector (tracelessRicciPart R).toSym2Bivector = 0 ∧
    bivFrobInner (scalarPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 ∧
    bivFrobInner (tracelessRicciPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 ∧
    bivFrobNormSq R.toSym2Bivector =
      2 * (scalarCurv R.toSym2Bivector) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) +
      4 * matFrobNormSq (tracelessMat (ricci R.toSym2Bivector)) / ((n : ℝ) - 2) +
      bivFrobNormSq (weylPart R).toSym2Bivector := by
  have hn_pos : 0 < n := by omega
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  let s := scalarCurv R.toSym2Bivector; let Ric₀ := tracelessMat (ricci R.toSym2Bivector)
  have hdecomp : R.val = fun i j k l =>
      (scalarPart R).val i j k l + (tracelessRicciPart R).val i j k l + (weylPart R).val i j k l := by
    funext i j k l; dsimp [weylPart, subCurv]; ring
  have hRicW : ∀ j l, (ricci (weylPart R).toSym2Bivector).val j l = 0 := by
    intro j l; dsimp [weylPart, scalarPart, tracelessRicciPart]
    rw [ricci_sub, ricci_sub, ricci_smul, ricci_smul, ricci_kulkarni_id_right (SymMat.id n),
      ricci_kulkarni_id_right Ric₀, matTrace_id, matTrace_tracelessMat hn_pos]
    dsimp [Ric₀, tracelessMat, subSymMat, smulSymMat, scalarCurv]; field_simp; ring
  have hRicI : ∀ j l, (ricci (kulkarniNomizu (SymMat.id n) (SymMat.id n)).toSym2Bivector).val j l =
      2 * ((n : ℝ) - 1) * (SymMat.id n).val j l := fun j l => by
    rw [ricci_kulkarni_id_right, matTrace_id]; ring
  have hUZ : bivFrobInner (scalarPart R).toSym2Bivector (tracelessRicciPart R).toSym2Bivector = 0 := by
    rw [bivFrobInner_comm]; dsimp [tracelessRicciPart, scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have htr : matFrobInner (ricci (smulCurv (s / (2 * (n : ℝ) * ((n : ℝ) - 1)))
        (kulkarniNomizu (SymMat.id n) (SymMat.id n))).toSym2Bivector) Ric₀ = 0 := by
      dsimp [matFrobInner]; simp_rw [ricci_smul, hRicI, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ i, ∑ j, (SymMat.id n).val i j * Ric₀.val i j) = matFrobInner (SymMat.id n) Ric₀ from rfl,
        matFrobInner_id_left, matTrace_tracelessMat hn_pos]; ring
    rw [htr, mul_zero]
  have hUW : bivFrobInner (scalarPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 := by
    dsimp [scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]; simp [matFrobInner, hRicW]
  have hZW : bivFrobInner (tracelessRicciPart R).toSym2Bivector (weylPart R).toSym2Bivector = 0 := by
    dsimp [tracelessRicciPart]; rw [bivFrobInner_smul_kulkarni_id_left]; simp [matFrobInner, hRicW]
  have hnormU : bivFrobNormSq (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [bivFrobNormSq, scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have hric : matFrobInner (ricci (smulCurv (s / (2 * (n : ℝ) * ((n : ℝ) - 1)))
        (kulkarniNomizu (SymMat.id n) (SymMat.id n))).toSym2Bivector) (SymMat.id n) = s := by
      rw [matFrobInner_id_right]; dsimp [matTrace]; simp_rw [ricci_smul, hRicI, ← Finset.mul_sum]
      change _ * (2 * ((n : ℝ) - 1) * matTrace (SymMat.id n)) = _; rw [matTrace_id]; field_simp
    rw [hric]; field_simp; ring
  have hnormZ : bivFrobNormSq (tracelessRicciPart R).toSym2Bivector = 4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [bivFrobNormSq, tracelessRicciPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have hric : matFrobInner (ricci (smulCurv (1 / ((n : ℝ) - 2))
        (kulkarniNomizu Ric₀ (SymMat.id n))).toSym2Bivector) Ric₀ = matFrobNormSq Ric₀ := by
      dsimp [matFrobInner, matFrobNormSq]
      simp_rw [ricci_smul, ricci_kulkarni_id_right Ric₀]; rw [matTrace_tracelessMat hn_pos]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp; ring
    rw [hric]; field_simp
  have hsplit : R = addCurv (addCurv (scalarPart R) (tracelessRicciPart R)) (weylPart R) := by
    ext i j k l; dsimp [addCurv, weylPart, subCurv]; ring
  refine ⟨hdecomp, hRicW, hUZ, hUW, hZW, ?_⟩
  conv_lhs => rw [hsplit]
  rw [bivFrobNormSq_add, bivFrobInner_add_left, hUW, hZW, zero_add, bivFrobNormSq_add, hUZ, hnormU, hnormZ]; ring

/-- **Thm 4**: Exact `n = 2` Pure Scalar Curvature Collapse (`Z ≡ 0, W ≡ 0`). -/
theorem algCurv_pure_scalar_of_n_eq_2 (R : AlgCurvTensor 2) :
    (∀ j l, (tracelessMat (ricci R.toSym2Bivector)).val j l = 0) ∧
    (∀ i j k l, R.val i j k l = (scalarPart R).val i j k l) ∧
    bivFrobNormSq R.toSym2Bivector = 4 * (R.val 0 1 0 1) ^ 2 := by
  have h11 : ∀ a k l, R.val a a k l = 0 := fun a k l => by linarith [R.skew1 a a k l]
  have h22 : ∀ i j b, R.val i j b b = 0 := fun i j b => by linarith [R.skew2 i j b b]
  have h1001 : R.val 1 0 0 1 = -R.val 0 1 0 1 := R.skew1 1 0 0 1
  have h0110 : R.val 0 1 1 0 = -R.val 0 1 0 1 := R.skew2 0 1 1 0
  have h1010 : R.val 1 0 1 0 = R.val 0 1 0 1 := by rw [R.skew1 1 0 1 0, h0110, neg_neg]
  have hric00 : (ricci R.toSym2Bivector).val 0 0 = R.val 0 1 0 1 := by dsimp [ricci]; rw [Fin.sum_univ_two, h11 0 0 0, zero_add, h1010]
  have hric11 : (ricci R.toSym2Bivector).val 1 1 = R.val 0 1 0 1 := by dsimp [ricci]; rw [Fin.sum_univ_two, h11 1 1 1, add_zero]
  have hric01 : (ricci R.toSym2Bivector).val 0 1 = 0 := by dsimp [ricci]; rw [Fin.sum_univ_two, h11 0 0 1, h22 1 0 1, add_zero]
  have hric10 : (ricci R.toSym2Bivector).val 1 0 = 0 := by rw [(ricci R.toSym2Bivector).symm 1 0, hric01]
  have hscal : scalarCurv R.toSym2Bivector = 2 * R.val 0 1 0 1 := by dsimp [scalarCurv, matTrace]; rw [Fin.sum_univ_two, hric00, hric11]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro j l; dsimp [tracelessMat, subSymMat, smulSymMat, SymMat.id]
    change (ricci R.toSym2Bivector).val j l -
      (scalarCurv R.toSym2Bivector / ((2 : ℕ) : ℝ)) * (if j = l then 1 else 0) = 0
    rw [hscal]; fin_cases j <;> fin_cases l <;> simp [hric00, hric01, hric10, hric11]
  · intro i j k l; dsimp [scalarPart, smulCurv, kulkarniNomizu, SymMat.id]; rw [hscal]
    fin_cases i <;> fin_cases j
    all_goals fin_cases k <;> fin_cases l
    all_goals simp [h11, h22, h1001, h0110, h1010]
    all_goals ring
  · dsimp [bivFrobNormSq, bivFrobInner]; simp only [Fin.sum_univ_two, h11, h22, h1001, h0110, h1010]; ring

/-- **Thm 5**: Exact `n = 3` Vanishing of the Weyl Tensor (`W ≡ 0`). -/
theorem weylPart_eq_zero_of_n_eq_3 (R : AlgCurvTensor 3) :
    ∀ i j k l, (weylPart R).val i j k l = 0 := by
  let W := (weylPart R).toSym2Bivector
  have hRic : ∀ j l, (ricci W).val j l = 0 :=
    (ricci_weyl_orthogonal_pythagoras (by omega : 3 ≤ 3) R).2.1
  have h11 : ∀ a k l, W.val a a k l = 0 := fun a k l => by linarith [W.skew1 a a k l]
  have h22 : ∀ i j b, W.val i j b b = 0 := fun i j b => by linarith [W.skew2 i j b b]
  have h2021 : W.val 2 0 2 1 = 0 := by have h := hRic 0 1; dsimp [ricci] at h; rw [Fin.sum_univ_three, h11 0 0 1, h22 1 0 1] at h; linarith
  have h1012 : W.val 1 0 1 2 = 0 := by have h := hRic 0 2; dsimp [ricci] at h; rw [Fin.sum_univ_three, h11 0 0 2, h22 2 0 2] at h; linarith
  have h0102 : W.val 0 1 0 2 = 0 := by have h := hRic 1 2; dsimp [ricci] at h; rw [Fin.sum_univ_three, h11 1 1 2, h22 2 1 2] at h; linarith
  have hdiag0 : W.val 0 1 0 1 + W.val 0 2 0 2 = 0 := by
    have ha := hRic 0 0; dsimp [ricci] at ha; rw [Fin.sum_univ_three, h11 0 0 0] at ha
    rw [W.skew1 1 0 1 0, W.skew2 0 1 1 0, W.skew1 2 0 2 0, W.skew2 0 2 2 0] at ha; linarith
  have hdiag1 : W.val 0 1 0 1 + W.val 1 2 1 2 = 0 := by
    have hb := hRic 1 1; dsimp [ricci] at hb; rw [Fin.sum_univ_three, h11 1 1 1] at hb
    rw [W.skew1 2 1 2 1, W.skew2 1 2 2 1] at hb; linarith
  have hdiag2 : W.val 0 2 0 2 + W.val 1 2 1 2 = 0 := by
    have hc := hRic 2 2; dsimp [ricci] at hc; rw [Fin.sum_univ_three, h11 2 2 2] at hc; linarith
  have h0101 : W.val 0 1 0 1 = 0 := by linarith
  have h0202 : W.val 0 2 0 2 = 0 := by linarith
  have h1212 : W.val 1 2 1 2 = 0 := by linarith
  have htriple : ∀ a b c : Fin 3, W.val a b a c = 0 := fun a b c => by
    fin_cases a <;> fin_cases b
    all_goals fin_cases c
    all_goals first
      | exact h11 _ _ _ | exact h22 _ _ _ | exact h0101 | exact h0202 | exact h1212
      | exact h0102 | exact h1012 | exact h2021
      | (rw [W.pair_symm]; first | exact h0102 | exact h1012 | exact h2021)
      | (rw [W.skew1, W.skew2, neg_neg]; first | exact h0101 | exact h0202 | exact h1212)
  intro i j k l
  have hdisj : i = j ∨ k = l ∨ i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h11 _ _ _
  · exact h22 _ _ _
  · exact htriple i j l
  · rw [W.skew2 i j k i, htriple i j k, neg_zero]
  · rw [W.skew1 i j j l, htriple j i l, neg_zero]
  · rw [W.skew1 i j k j, W.skew2 j i k j, htriple j i k, neg_neg]

/-- **Thm 6**: Bivector-Gram Realization `ℛ^∧(H) = (1/2) (G ⧓ G)` for Arbitrary Width `m` & Dim `n`. -/
theorem gramBivector_eq_half_kulkarniNomizu {m n : ℕ} (H : Fin m → Fin n → ℝ) :
    let G : SymMat n := ⟨fun i j => ∑ u : Fin m, H u i * H u j,
      fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
    ∀ i j k l, (G.val i k * G.val j l - G.val i l * G.val j k) =
      (1 / 2 : ℝ) * (kulkarniNomizu G G).val i j k l := by
  intro G i j k l; dsimp [kulkarniNomizu]; ring

def coordProj {n : ℕ} (a : Fin n) : SymMat n :=
  ⟨fun i j => if i = a ∧ j = a then 1 else 0, fun i j => by
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]⟩

/-- **Thm 7**: Constructive `n = 4` Non-Vanishing Pure-Weyl Witness (`Ric(W4) = 0`, `‖W4‖_F² = 16`). -/
theorem weyl_nonzero_witness_n4 :
    ∃ W4 : AlgCurvTensor 4,
      (∀ j l, (ricci W4.toSym2Bivector).val j l = 0) ∧
      (∀ i j k l, (weylPart W4).val i j k l = W4.val i j k l) ∧
      bivFrobNormSq W4.toSym2Bivector = 16 := by
  let E : Fin 4 → SymMat 4 := coordProj
  let K01 := kulkarniNomizu (E 0) (E 1); let K23 := kulkarniNomizu (E 2) (E 3)
  let K02 := kulkarniNomizu (E 0) (E 2); let K13 := kulkarniNomizu (E 1) (E 3)
  let W4 := subCurv (subCurv (addCurv K01 K23) K02) K13
  have hRic_coord : ∀ a b : Fin 4, a ≠ b → ∀ j l,
      (ricci (kulkarniNomizu (E a) (E b)).toSym2Bivector).val j l = (E a).val j l + (E b).val j l := by
    intro a b hab j l
    rw [(ricci_kulkarniNomizu_and_adjoint (E a) (E b) (kulkarniNomizu (E a) (E b)).toSym2Bivector).1 j l]
    have htr : ∀ c : Fin 4, matTrace (E c) = 1 := fun c => by simp [E, coordProj, matTrace]
    have hmul : ∑ i : Fin 4, ((E a).val j i * (E b).val i l + (E b).val j i * (E a).val i l) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_; dsimp [E, coordProj]
      by_cases hi : i = a
      · simp [hi, hab]
      · simp [hi]
    rw [htr a, htr b, hmul]; ring
  have hRicW : ∀ j l, (ricci W4.toSym2Bivector).val j l = 0 := by
    intro j l; dsimp [W4]
    rw [ricci_sub, ricci_sub, ricci_add, hRic_coord 0 1 (by decide) j l,
      hRic_coord 2 3 (by decide) j l, hRic_coord 0 2 (by decide) j l,
      hRic_coord 1 3 (by decide) j l]; ring
  have hWeyl : ∀ i j k l, (weylPart W4).val i j k l = W4.val i j k l := by
    intro i j k l
    have hs : scalarCurv W4.toSym2Bivector = 0 := by dsimp [scalarCurv, matTrace]; simp [hRicW]
    have hRic0 : ∀ a b, (tracelessMat (ricci W4.toSym2Bivector)).val a b = 0 := fun a b => by
      dsimp [tracelessMat, subSymMat, smulSymMat]
      rw [hRicW a b, show matTrace (ricci W4.toSym2Bivector) = 0 from hs]; ring
    dsimp [weylPart, subCurv, scalarPart, tracelessRicciPart, smulCurv, kulkarniNomizu]
    rw [hs, hRic0 i k, hRic0 j l, hRic0 i l, hRic0 j k]; ring
  have hproj : ∀ (T : Sym2Bivector 4) (a b : Fin 4),
      bivFrobInner T (kulkarniNomizu (E a) (E b)).toSym2Bivector = 4 * T.val a b a b := by
    intro T a b; rw [bivFrobInner_kulkarni]
    have ht : ∀ i j k l, T.val i j k l * (E a).val i k * (E b).val j l =
        if i = a then if j = b then if k = a then if l = b then T.val i j k l else 0 else 0 else 0 else 0 := by
      intro i j k l; dsimp [E, coordProj]
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]
      by_cases hk : k = a <;> by_cases hl : l = b <;> simp [hk, hl]
    simp_rw [ht]; simp [Finset.sum_ite_eq']
  have hnorm : bivFrobNormSq W4.toSym2Bivector = 16 := by
    dsimp [bivFrobNormSq]
    nth_rw 2 [show W4 = subCurv (subCurv (addCurv K01 K23) K02) K13 from rfl]
    rw [bivFrobInner_sub_right, bivFrobInner_sub_right, bivFrobInner_add_right,
      hproj _ 0 1, hproj _ 2 3, hproj _ 0 2, hproj _ 1 3]
    simp [W4, K01, K23, K02, K13, E, coordProj, kulkarniNomizu, subCurv, addCurv]; norm_num
  exact ⟨W4, hRicW, hWeyl, hnorm⟩

def holonomySkewVal {m n : ℕ} (H Δ : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) (a b : Fin m) : ℝ :=
  (1 / 2 : ℝ) * ((Δ a i * H b j - Δ a j * H b i) - (Δ b i * H a j - Δ b j * H a i))

def holonomyBivector {m n : ℕ} (H Δ : Matrix (Fin m) (Fin n) ℝ) : Sym2Bivector n where
  val i j k l := 2 * ∑ a : Fin m, ∑ b : Fin m, holonomySkewVal H Δ i j a b * holonomySkewVal H Δ k l a b
  skew1 i j k l := by
    have h : ∀ a b, holonomySkewVal H Δ j i a b = -holonomySkewVal H Δ i j a b :=
      fun _ _ => by dsimp [holonomySkewVal]; ring
    simp_rw [h, neg_mul, Finset.sum_neg_distrib, mul_neg]; ring
  skew2 i j k l := by
    have h : ∀ a b, holonomySkewVal H Δ l k a b = -holonomySkewVal H Δ k l a b :=
      fun _ _ => by dsimp [holonomySkewVal]; ring
    simp_rw [h, mul_neg, Finset.sum_neg_distrib]; ring
  pair_symm i j k l :=
    congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- **Thm 10 (`S3-GR-4` added — GR-4 Thm 4.2)**: Skew Half-Adder Holonomy Bianchi Defect `(4/3) (K ∧ K)`. -/
theorem holonomy_bianchi_defect_eq_four_thirds_wedge {m n : ℕ} (H Δ : Matrix (Fin m) (Fin n) ℝ) :
    let F := Δᵀ * H; let K := (1 / 2 : ℝ) • (F - Fᵀ); let T_hol : Sym2Bivector n := holonomyBivector H Δ
    ∀ i j k l : Fin n, (bianchiDefect T_hol).val i j k l =
      (4 / 3 : ℝ) * (K i j * K k l - K i k * K j l + K i l * K j k) := by
  intro F K T_hol i j k l
  let d : Fin m → Fin n → ℝ := fun a x => Δ a x; let h : Fin m → Fin n → ℝ := fun a x => H a x
  let A : Fin n → Fin n → Fin m → Fin m → ℝ := fun p q a b => d a p * h b q - d a q * h b p
  have hskew_eq : ∀ p q a b, holonomySkewVal H Δ p q a b = (1 / 2 : ℝ) * (A p q a b - A p q b a) :=
    fun _ _ _ _ => rfl
  have hhol_exp : ∀ p q u v : Fin n, T_hol.val p q u v =
      (∑ a, ∑ b, A p q a b * A u v a b) - (∑ a, ∑ b, A p q a b * A u v b a) := by
    intro p q u v
    have hterm : ∀ a b : Fin m,
        ((1 / 2 : ℝ) * (A p q a b - A p q b a)) * ((1 / 2 : ℝ) * (A u v a b - A u v b a)) =
        (1 / 4 : ℝ) * ((A p q a b * A u v a b + A p q b a * A u v b a) -
          (A p q a b * A u v b a + A p q b a * A u v a b)) := fun _ _ => by ring
    dsimp [T_hol, holonomyBivector]
    simp_rw [hskew_eq, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => A p q b a * A u v b a),
      Finset.sum_comm (f := fun a b => A p q b a * A u v a b)]; ring
  have hAA : ∀ p q u v : Fin n, (∑ a, ∑ b, A p q a b * A u v a b) =
      (∑ a, d a p * d a u) * (∑ b, h b q * h b v) + (∑ a, d a q * d a v) * (∑ b, h b p * h b u) -
      (∑ a, d a p * d a v) * (∑ b, h b q * h b u) - (∑ a, d a q * d a u) * (∑ b, h b p * h b v) := by
    intro p q u v; dsimp [A]
    have hexp : ∀ a b : Fin m, (d a p * h b q - d a q * h b p) * (d a u * h b v - d a v * h b u) =
        (d a p * d a u) * (h b q * h b v) + (d a q * d a v) * (h b p * h b u) -
        (d a p * d a v) * (h b q * h b u) - (d a q * d a u) * (h b p * h b v) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hF_apply : ∀ p q : Fin n, F p q = ∑ a : Fin m, d a p * h a q := fun p q => by
    dsimp [F]; rw [Matrix.mul_apply]; rfl
  have hAAT : ∀ p q u v : Fin n, (∑ a, ∑ b, A p q a b * A u v b a) =
      F u q * F p v + F v p * F q u - F u p * F q v - F v q * F p u := by
    intro p q u v; dsimp [A]
    have hexp : ∀ a b : Fin m, (d a p * h b q - d a q * h b p) * (d b u * h a v - d b v * h a u) =
        (d a p * h a v) * (d b u * h b q) + (d a q * h a u) * (d b v * h b p) -
        (d a q * h a v) * (d b u * h b p) - (d a p * h a u) * (d b v * h b q) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← hF_apply]; ring
  have hK_apply : ∀ p q : Fin n, K p q = (1 / 2 : ℝ) * (F p q - F q p) := fun _ _ => by simp [K]
  have hcomm : ∀ (f : Fin m → Fin n → ℝ) (x y : Fin n),
      (∑ a : Fin m, f a x * f a y) = ∑ a : Fin m, f a y * f a x := fun _ _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  dsimp [bianchiDefect]
  rw [hhol_exp i j k l, hhol_exp i k l j, hhol_exp i l j k, hAA i j k l, hAA i k l j, hAA i l j k,
    hAAT i j k l, hAAT i k l j, hAAT i l j k, hK_apply i j, hK_apply k l, hK_apply i k,
    hK_apply j l, hK_apply i l, hK_apply j k, hcomm h l j, hcomm h k j, hcomm h l k,
    hcomm d l j, hcomm d k j, hcomm d l k]
  ring

end
end
end Paper.JetRelativity.DiscreteRicciWeyl
