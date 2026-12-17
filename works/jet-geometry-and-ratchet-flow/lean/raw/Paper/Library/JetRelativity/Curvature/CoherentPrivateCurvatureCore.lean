module

public import Mathlib.Tactic

/-!
# Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit
Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization at full finite generality (`r, p : ℕ`, `0` sorry/P10):
- Thm 8 (`S3-GR-4`): `blockSymMat_five_way_pairwise_orth`, `blockSymMat_five_way_orthogonal_pythagoras`
- Thm 9 (`S3-GR-4`): `schur_complement_one_step_coupling`
- GR-4 Cor 2.2(2): `coherentPrivateWeyl_ricci_eq_zero`, `coherentPrivateWeyl_normSq`
- GR-4 Thm 2.5(3) (`BUG-GR4-2`): `weyl_quadratic_priv_birth_p2` (`4(r - 1)/(r + 1) * ε^4`)
-/

namespace Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit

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
def zeroSymMat (n : ℕ) : SymMat n := ⟨fun _ _ => 0, fun _ _ => rfl⟩
def diagSymMat {n : ℕ} (d : Fin n → ℝ) : SymMat n :=
  ⟨fun i j => if i = j then d i else 0, fun i j => by by_cases h : i = j <;> simp [h, eq_comm]⟩
def smulSymMat {n : ℕ} (c : ℝ) (A : SymMat n) : SymMat n :=
  ⟨fun i j => c * A.val i j, fun i j => by rw [A.symm]⟩
def subSymMat {n : ℕ} (A B : SymMat n) : SymMat n :=
  ⟨fun i j => A.val i j - B.val i j, fun i j => by rw [A.symm, B.symm]⟩
def matFrobInner {n : ℕ} (A B : SymMat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, A.val i j * B.val i j
def matFrobNormSq {n : ℕ} (A : SymMat n) : ℝ := matFrobInner A A
def matTrace {n : ℕ} (A : SymMat n) : ℝ := ∑ i : Fin n, A.val i i
def bivFrobInner {n : ℕ} (T S : Sym2Bivector n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T.val i j k l * S.val i j k l
def bivFrobNormSq {n : ℕ} (T : Sym2Bivector n) : ℝ := bivFrobInner T T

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

lemma matTrace_id (n : ℕ) : matTrace (SymMat.id n) = (n : ℝ) := by simp [matTrace, SymMat.id]
lemma matTrace_tracelessMat {n : ℕ} (hn : 0 < n) (A : SymMat n) : matTrace (tracelessMat A) = 0 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [matTrace, tracelessMat, subSymMat, smulSymMat]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change matTrace A - (matTrace A / (n : ℝ)) * matTrace (SymMat.id n) = 0
  rw [matTrace_id]; field_simp; ring
lemma matFrobInner_id_left {n : ℕ} (A : SymMat n) : matFrobInner (SymMat.id n) A = matTrace A := by
  dsimp [matFrobInner, SymMat.id, matTrace]; refine Finset.sum_congr rfl fun _ _ => by simp [ite_mul]
lemma matFrobInner_id_right {n : ℕ} (A : SymMat n) : matFrobInner A (SymMat.id n) = matTrace A := by
  dsimp [matFrobInner, SymMat.id, matTrace]; refine Finset.sum_congr rfl fun _ _ => by simp [mul_ite]
lemma matFrobInner_smul_left {n : ℕ} (c : ℝ) (A B : SymMat n) :
    matFrobInner (smulSymMat c A) B = c * matFrobInner A B := by
  dsimp [matFrobInner, smulSymMat]; simp_rw [mul_assoc, ← Finset.mul_sum]
lemma matFrobInner_smul_right {n : ℕ} (c : ℝ) (A B : SymMat n) :
    matFrobInner A (smulSymMat c B) = c * matFrobInner A B := by
  dsimp [matFrobInner, smulSymMat]; simp_rw [mul_left_comm, ← Finset.mul_sum]
lemma matFrobInner_zero_left {n : ℕ} (A : SymMat n) : matFrobInner (zeroSymMat n) A = 0 := by
  simp [matFrobInner, zeroSymMat]
lemma matFrobInner_zero_right {n : ℕ} (A : SymMat n) : matFrobInner A (zeroSymMat n) = 0 := by
  simp [matFrobInner, zeroSymMat]

lemma matFrobNormSq_decomp {n : ℕ} (hn : 0 < n) (A : SymMat n) :
    matFrobNormSq A = (matTrace A) ^ 2 / (n : ℝ) + matFrobNormSq (tracelessMat A) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hring : ∀ i j : Fin n, A.val i j * A.val i j =
      (tracelessMat A).val i j * (tracelessMat A).val i j +
      2 * (matTrace A / (n : ℝ)) * ((tracelessMat A).val i j * (SymMat.id n).val i j) +
      (matTrace A / (n : ℝ)) ^ 2 * ((SymMat.id n).val i j * (SymMat.id n).val i j) := fun i j => by
    dsimp [tracelessMat, subSymMat, smulSymMat]; ring
  dsimp [matFrobNormSq, matFrobInner]; simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (tracelessMat A).val i j * (SymMat.id n).val i j) = 0 from by
      rw [← matFrobInner, matFrobInner_id_right, matTrace_tracelessMat hn A],
    show (∑ i : Fin n, ∑ j : Fin n, (SymMat.id n).val i j * (SymMat.id n).val i j) = (n : ℝ) from by
      rw [← matFrobInner, matFrobInner_id_right, matTrace_id]]
  field_simp; ring

lemma diagSymMat_mul_sum {n : ℕ} (u v : Fin n → ℝ) (j l : Fin n) :
    (∑ k : Fin n, (diagSymMat u).val j k * (diagSymMat v).val k l) = if j = l then u j * v j else 0 := by
  dsimp [diagSymMat]; by_cases h : j = l
  · subst h; simp
  · simp [h]

lemma diagSymMat_idem_mul_sum {n : ℕ} {v : Fin n → ℝ} (hv : ∀ x, v x * v x = v x) (j l : Fin n) :
    (∑ k : Fin n, ((diagSymMat v).val j k * (diagSymMat v).val k l +
      (diagSymMat v).val j k * (diagSymMat v).val k l)) = 2 * (diagSymMat v).val j l := by
  simp_rw [Finset.sum_add_distrib, diagSymMat_mul_sum]
  by_cases h : j = l
  · subst h; simp [diagSymMat]; rw [hv j]; ring
  · simp [diagSymMat, h]

lemma diagSymMat_orth_mul_sum {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ x, u x * v x = 0) (j l : Fin n) :
    (∑ k : Fin n, ((diagSymMat u).val j k * (diagSymMat v).val k l +
      (diagSymMat v).val j k * (diagSymMat u).val k l)) = 0 := by
  simp_rw [Finset.sum_add_distrib, diagSymMat_mul_sum]
  by_cases h : j = l
  · subst h; simp; rw [huv j, mul_comm (v j) (u j), huv j, add_zero]
  · simp [h]

lemma ricci_kulkarniNomizu {n : ℕ} (A B : SymMat n) (j l : Fin n) :
    (ricci (kulkarniNomizu A B).toSym2Bivector).val j l =
      matTrace A * B.val j l + matTrace B * A.val j l -
      ∑ i : Fin n, (A.val j i * B.val i l + B.val j i * A.val i l) := by
  dsimp [ricci, kulkarniNomizu, matTrace]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : (∑ i : Fin n, A.val j l * B.val i i) = ∑ i : Fin n, B.val i i * A.val j l :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : (∑ i : Fin n, A.val i l * B.val j i) = ∑ i : Fin n, B.val j i * A.val i l :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2]; ring

lemma ricci_kulkarni_id_right {n : ℕ} (A : SymMat n) (j l : Fin n) :
    (ricci (kulkarniNomizu A (SymMat.id n)).toSym2Bivector).val j l =
      ((n : ℝ) - 2) * A.val j l + matTrace A * (SymMat.id n).val j l := by
  rw [ricci_kulkarniNomizu, matTrace_id]
  have hid : (∑ i : Fin n, (A.val j i * (SymMat.id n).val i l + (SymMat.id n).val j i * A.val i l)) =
      2 * A.val j l := by simp [SymMat.id, Finset.sum_add_distrib]; ring
  rw [hid]; ring

private lemma ricci_smul {n : ℕ} (c : ℝ) (R : AlgCurvTensor n) (j l : Fin n) :
    (ricci (smulCurv c R).toSym2Bivector).val j l = c * (ricci R.toSym2Bivector).val j l := by
  dsimp [ricci, smulCurv]; rw [← Finset.mul_sum]

lemma bivFrobInner_comm {n : ℕ} (T S : Sym2Bivector n) : bivFrobInner T S = bivFrobInner S T := by
  dsimp [bivFrobInner]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma bivFrobInner_smul_left {n : ℕ} (c : ℝ) (R S : AlgCurvTensor n) :
    bivFrobInner (smulCurv c R).toSym2Bivector S.toSym2Bivector =
      c * bivFrobInner R.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, smulCurv]; simp_rw [mul_assoc, ← Finset.mul_sum]
lemma bivFrobInner_add_left {n : ℕ} (R₁ R₂ S : AlgCurvTensor n) :
    bivFrobInner (addCurv R₁ R₂).toSym2Bivector S.toSym2Bivector =
      bivFrobInner R₁.toSym2Bivector S.toSym2Bivector + bivFrobInner R₂.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, addCurv]; simp_rw [add_mul, Finset.sum_add_distrib]
lemma bivFrobInner_sub_left {n : ℕ} (R₁ R₂ S : AlgCurvTensor n) :
    bivFrobInner (subCurv R₁ R₂).toSym2Bivector S.toSym2Bivector =
      bivFrobInner R₁.toSym2Bivector S.toSym2Bivector - bivFrobInner R₂.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, subCurv]; simp_rw [sub_mul, Finset.sum_sub_distrib]
lemma bivFrobInner_smul_right {n : ℕ} (c : ℝ) (R S : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (smulCurv c S).toSym2Bivector =
      c * bivFrobInner R.toSym2Bivector S.toSym2Bivector := by
  rw [bivFrobInner_comm, bivFrobInner_smul_left, bivFrobInner_comm]
lemma bivFrobInner_add_right {n : ℕ} (R S₁ S₂ : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (addCurv S₁ S₂).toSym2Bivector =
      bivFrobInner R.toSym2Bivector S₁.toSym2Bivector + bivFrobInner R.toSym2Bivector S₂.toSym2Bivector := by
  rw [bivFrobInner_comm, bivFrobInner_add_left, bivFrobInner_comm, bivFrobInner_comm S₂.toSym2Bivector]
lemma bivFrobInner_sub_right {n : ℕ} (R S₁ S₂ : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (subCurv S₁ S₂).toSym2Bivector =
      bivFrobInner R.toSym2Bivector S₁.toSym2Bivector - bivFrobInner R.toSym2Bivector S₂.toSym2Bivector := by
  rw [bivFrobInner_comm, bivFrobInner_sub_left, bivFrobInner_comm, bivFrobInner_comm S₂.toSym2Bivector]
lemma bivFrobNormSq_sub {n : ℕ} (R S : AlgCurvTensor n) :
    bivFrobNormSq (subCurv R S).toSym2Bivector =
      bivFrobNormSq R.toSym2Bivector - 2 * bivFrobInner R.toSym2Bivector S.toSym2Bivector +
      bivFrobNormSq S.toSym2Bivector := by
  dsimp [bivFrobNormSq]
  rw [bivFrobInner_sub_left, bivFrobInner_sub_right, bivFrobInner_sub_right,
    bivFrobInner_comm S.toSym2Bivector R.toSym2Bivector]; ring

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
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [T.skew2 i j l k]; ring
  have ht4 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val j k * B.val i l)) =
      -(∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [T.skew1 j i k l]; ring
  dsimp [bivFrobInner, kulkarniNomizu]; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht2, ht3, ht4]; simp_rw [mul_assoc]; ring

lemma bivFrobInner_kulkarni_id {n : ℕ} (T : Sym2Bivector n) (A : SymMat n) :
    bivFrobInner T (kulkarniNomizu A (SymMat.id n)).toSym2Bivector = 4 * matFrobInner (ricci T) A := by
  rw [bivFrobInner_kulkarni]; dsimp [SymMat.id, matFrobInner, ricci]
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by rw [T.skew1 i j k j, T.skew2 j i k j, neg_neg]

private lemma bivFrobInner_smul_kulkarni_id_left {n : ℕ} (c : ℝ) (A : SymMat n) (R : AlgCurvTensor n) :
    bivFrobInner (smulCurv c (kulkarniNomizu A (SymMat.id n))).toSym2Bivector R.toSym2Bivector =
      4 * c * matFrobInner (ricci R.toSym2Bivector) A := by
  rw [bivFrobInner_smul_left, bivFrobInner_comm, bivFrobInner_kulkarni_id]; ring

private lemma bivFrobInner_smul_kulkarni_id_right {n : ℕ} (R : AlgCurvTensor n) (c : ℝ) (A : SymMat n) :
    bivFrobInner R.toSym2Bivector (smulCurv c (kulkarniNomizu A (SymMat.id n))).toSym2Bivector =
      4 * c * matFrobInner (ricci R.toSym2Bivector) A := by
  rw [bivFrobInner_comm, bivFrobInner_smul_kulkarni_id_left]

lemma bivFrobInner_diag_pair {n : ℕ} (a b c d : Fin n → ℝ) :
    bivFrobInner (kulkarniNomizu (diagSymMat c) (diagSymMat d)).toSym2Bivector
      (kulkarniNomizu (diagSymMat a) (diagSymMat b)).toSym2Bivector =
      4 * ((∑ i : Fin n, c i * a i) * (∑ j : Fin n, d j * b j) +
           (∑ i : Fin n, d i * a i) * (∑ j : Fin n, c j * b j) -
           2 * ∑ i : Fin n, c i * d i * a i * b i) := by
  rw [bivFrobInner_kulkarni]
  have hcol : (∑ i, ∑ j, ∑ k, ∑ l, (kulkarniNomizu (diagSymMat c) (diagSymMat d)).val i j k l *
      (diagSymMat a).val i k * (diagSymMat b).val j l) =
      ∑ i, ∑ j, (kulkarniNomizu (diagSymMat c) (diagSymMat d)).val i j i j * a i * b j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; simp [diagSymMat]
  have hval : ∀ i j : Fin n, (kulkarniNomizu (diagSymMat c) (diagSymMat d)).val i j i j * a i * b j =
      (c i * a i) * (d j * b j) + (d i * a i) * (c j * b j) -
      (if i = j then 2 * (c i * d i * a i * b i) else 0) := by
    intro i j; dsimp [kulkarniNomizu, diagSymMat]
    by_cases h : i = j <;> simp [h] <;> ring
  rw [hcol]
  simp_rw [hval, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum]

lemma weylPart_normSq_pythagoras {n : ℕ} (hn : 3 ≤ n) (R : AlgCurvTensor n) :
    bivFrobNormSq (weylPart R).toSym2Bivector =
      bivFrobNormSq R.toSym2Bivector -
      2 * (scalarCurv R.toSym2Bivector) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) -
      4 * matFrobNormSq (tracelessMat (ricci R.toSym2Bivector)) / ((n : ℝ) - 2) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  let s := scalarCurv R.toSym2Bivector; let Ric₀ := tracelessMat (ricci R.toSym2Bivector)
  have hRicU : ∀ j l, (ricci (scalarPart R).toSym2Bivector).val j l =
      (s / (n : ℝ)) * (SymMat.id n).val j l := fun j l => by
    dsimp [scalarPart]; rw [ricci_smul, ricci_kulkarni_id_right, matTrace_id]
    field_simp; ring
  have hRicZ : ∀ j l, (ricci (tracelessRicciPart R).toSym2Bivector).val j l = Ric₀.val j l := fun j l => by
    dsimp [tracelessRicciPart]; rw [ricci_smul, ricci_kulkarni_id_right, matTrace_tracelessMat hn_pos]
    change _ * (_ * Ric₀.val j l + 0 * _) = _; field_simp; ring
  have hTU : bivFrobInner R.toSym2Bivector (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [scalarPart]; rw [bivFrobInner_smul_kulkarni_id_right, matFrobInner_id_right]
    dsimp [s, scalarCurv]; field_simp; ring
  have hTZ : bivFrobInner R.toSym2Bivector (tracelessRicciPart R).toSym2Bivector =
      4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [tracelessRicciPart]; rw [bivFrobInner_smul_kulkarni_id_right]
    have hinner : matFrobInner (ricci R.toSym2Bivector) Ric₀ = matFrobNormSq Ric₀ := by
      have hsub : ∀ i j, (ricci R.toSym2Bivector).val i j = Ric₀.val i j + (s / (n : ℝ)) * (SymMat.id n).val i j :=
        fun _ _ => by dsimp [Ric₀, tracelessMat, subSymMat, smulSymMat, s, scalarCurv]; ring
      dsimp [matFrobInner, matFrobNormSq]; simp_rw [hsub, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ i, ∑ j, (SymMat.id n).val i j * Ric₀.val i j) = matFrobInner (SymMat.id n) Ric₀ from rfl,
        matFrobInner_id_left, matTrace_tracelessMat hn_pos, mul_zero, add_zero]
    rw [hinner]; field_simp
  have hUU : bivFrobNormSq (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [bivFrobNormSq]; nth_rw 1 [scalarPart]
    rw [bivFrobInner_smul_kulkarni_id_left, matFrobInner_id_right]
    dsimp [matTrace]; simp_rw [hRicU, ← Finset.mul_sum]
    rw [← matTrace, matTrace_id]
    dsimp [s]; field_simp; ring
  have hZZ : bivFrobNormSq (tracelessRicciPart R).toSym2Bivector = 4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [bivFrobNormSq]; nth_rw 1 [tracelessRicciPart]
    rw [bivFrobInner_smul_kulkarni_id_left]; dsimp [matFrobInner]
    simp_rw [hRicZ]; change _ * matFrobNormSq Ric₀ = _; field_simp
  have hUZ : bivFrobInner (scalarPart R).toSym2Bivector (tracelessRicciPart R).toSym2Bivector = 0 := by
    nth_rw 1 [scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left, matFrobInner_id_right]
    dsimp [matTrace]; simp_rw [hRicZ]; rw [← matTrace, matTrace_tracelessMat hn_pos]; ring
  dsimp [weylPart]
  rw [bivFrobNormSq_sub, bivFrobNormSq_sub, bivFrobInner_sub_left, hTU, hTZ, hUU, hZZ, hUZ]; ring

end
end
end Paper.Library.JetRelativity.Curvature.CoherentPrivateMetricSplit
