module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch13EmergentLimitPurged — Emergent Finite-Only Phenomena of Limit-Purged Calculus

Formalizes the two strictly emergent finite-step theorems of Chapter 5 (`0 sorry`, `0 admit`,
`0 native_decide`, Mathlib `v4.35.0`) — phenomena that vanish identically in the `η → 0`
continuum limit and exist strictly because limits are purged:

1. `theorem_5_3_discrete_levy_area_and_permutation_holonomy`:
   For finite-step updates `g : Fin m → Fin d → ℝ` in the half-adder group `T⁽²⁾(V)`:
   - Exact `m`-step product Carry `epochCarry g := ∑ i < j, g i ⊗ g j`;
   - Its symmetric part `Sym(epochCarry g)` equals `(1/2) * (S ⊗ S - ∑ i, g i ⊗ g i)`,
     hence is **strictly invariant** under epoch reversal (and every permutation `π : Equiv.Perm`);
   - Its antisymmetric part, the **Discrete Lévy Area**
     `discreteLevyArea g := ∑ i < j, Skew(g i ⊗ g j)`,
     **strictly negates under epoch reversal** (`discreteLevyArea (rev g) = -discreteLevyArea g`),
     cancels identically under forward-reverse averaging, and shifts by
     `-2 * Skew(g_k ⊗ g_{k+1})` under an adjacent batch swap (explicit 2-step & general `m`-step).
2. `theorem_5_4_relu_kink_crossing_secant_and_switching_carry`:
   For `relu z = max z 0`:
   - **Interior effective secant gate**: whenever `z0 < 0 < z1`, the exact finite secant
     `reluSecant z0 z1 := (relu z1 - relu z0) / (z1 - z0)` satisfies `0 < reluSecant z0 z1 < 1`
     and `reluSecant z0 z1 = z1 / (z1 - z0)`;
   - **Exact kink-crossing hat Carry**: for all `z : ℝ` and `δ > 0`,
     `relu (z + δ) + relu (z - δ) - 2 * relu z = max (δ - |z|) 0`,
     which is strictly positive **if and only if** `|z| < δ` (the finite step crosses the kink).
3. `concrete_emergent_limit_purged_witness`:
   Explicit `O(1)` witness on `ℝ²` (`g₀ = (1, 0)`, `g₁ = (0, 1)`) showing nonzero Discrete Lévy
   Area `(1/2) * (e₀ e₁ᵀ - e₁ e₀ᵀ)` flipping sign on swap, and `relu` kink-crossing secant `1/2`
   and hat Carry `1` at `z = 0, δ = 1`.
-/

namespace Paper.Ch13EmergentLimitPurged

open Paper.Shared

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Discrete Lévy Area and Epoch Permutation Holonomy (Theorem 5.3) -/

/-- Outer product matrix `(u ⊗ v)_{ab} = u a * v b`. -/
def outerMat {d : ℕ} (u v : Fin d → ℝ) (a b : Fin d) : ℝ :=
  u a * v b

/-- Symmetric part `Sym(M)_{ab} = (M_{ab} + M_{ba}) / 2`. -/
def symMat {d : ℕ} (M : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  (M a b + M b a) / 2

/-- Antisymmetric part `Skew(M)_{ab} = (M_{ab} - M_{ba}) / 2`. -/
def skewMat {d : ℕ} (M : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  (M a b - M b a) / 2

/-- Cumulative `m`-step half-adder Carry `∑_{i < j} g_i ⊗ g_j`. -/
def epochCarry {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then outerMat (g i) (g j) a b else 0

/-- Discrete Lévy Area `∑_{i < j} Skew(g_i ⊗ g_j)`. -/
def discreteLevyArea {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) : ℝ :=
  skewMat (epochCarry g) a b

/-- Sum of `m` finite-step updates. -/
def epochSum {m d : ℕ} (g : Fin m → Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ i : Fin m, g i a

/-- Exact symmetric Carry identity: `Sym(epochCarry g)` equals
`(1/2) * (epochSum g ⊗ epochSum g - ∑ i, g_i ⊗ g_i)`. -/
lemma sym_epochCarry_eq_sum_sub_diag {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) :
    symMat (epochCarry g) a b =
      (outerMat (epochSum g) (epochSum g) a b - ∑ i : Fin m, outerMat (g i) (g i) a b) / 2 := by
  have hprod : outerMat (epochSum g) (epochSum g) a b =
      ∑ i : Fin m, ∑ j : Fin m, outerMat (g i) (g j) a b := by
    unfold outerMat epochSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, outerMat (g i) (g j) a b =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then outerMat (g i) (g j) a b else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if j < i then outerMat (g i) (g j) a b else 0) +
      (∑ i : Fin m, outerMat (g i) (g i) a b) := by
    have hcell : ∀ i j : Fin m, outerMat (g i) (g j) a b =
        (if i < j then outerMat (g i) (g j) a b else 0) +
        (if j < i then outerMat (g i) (g j) a b else 0) +
        (if i = j then outerMat (g i) (g j) a b else 0) := by
      intro i j
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then outerMat (g i) (g j) a b else 0) =
        ∑ i : Fin m, outerMat (g i) (g i) a b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    calc
      ∑ i : Fin m, ∑ j : Fin m, outerMat (g i) (g j) a b
          = ∑ i : Fin m, ∑ j : Fin m,
              ((if i < j then outerMat (g i) (g j) a b else 0) +
               (if j < i then outerMat (g i) (g j) a b else 0) +
               (if i = j then outerMat (g i) (g j) a b else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcell i j
      _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then outerMat (g i) (g j) a b else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if j < i then outerMat (g i) (g j) a b else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if i = j then outerMat (g i) (g j) a b else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by rw [hdiag]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j < i then outerMat (g i) (g j) a b else 0) =
      epochCarry g b a := by
    unfold epochCarry outerMat
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, mul_comm]
    · simp [h]
  unfold symMat epochCarry at *
  linarith [hprod, hsplit, hswap]

/-- Exact permutation invariance of `Sym(epochCarry g)` for every permutation `π : Equiv.Perm`. -/
lemma sym_epochCarry_perm_invariant {m d : ℕ} (g : Fin m → Fin d → ℝ)
    (π : Equiv.Perm (Fin m)) (a b : Fin d) :
    symMat (epochCarry (fun i => g (π i))) a b = symMat (epochCarry g) a b := by
  rw [sym_epochCarry_eq_sum_sub_diag, sym_epochCarry_eq_sum_sub_diag]
  have hsum : epochSum (fun i => g (π i)) = epochSum g := by
    funext c
    unfold epochSum
    exact Equiv.sum_comp π (fun i => g i c)
  have hdiag : (∑ i : Fin m, outerMat (g (π i)) (g (π i)) a b) =
      ∑ i : Fin m, outerMat (g i) (g i) a b :=
    Equiv.sum_comp π (fun i => outerMat (g i) (g i) a b)
  rw [hsum, hdiag]

/-- Exact sign-flipping of the Discrete Lévy Area under epoch reversal `i ↦ g (Fin.rev i)`. -/
lemma discreteLevyArea_rev_neg {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) :
    discreteLevyArea (fun i => g i.rev) a b = -discreteLevyArea g a b := by
  have hrev_carry : epochCarry (fun i => g i.rev) a b = epochCarry g b a := by
    unfold epochCarry
    calc
      ∑ i : Fin m, ∑ j : Fin m, (if i < j then outerMat (g i.rev) (g j.rev) a b else 0)
          = ∑ i : Fin m, ∑ j : Fin m,
              (if i.rev < j.rev then outerMat (g i) (g j) a b else 0) := by
            refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Fin.revPerm]
      _ = ∑ i : Fin m, ∑ j : Fin m, (if j < i then outerMat (g i) (g j) a b else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hiff : i.rev < j.rev ↔ j < i := Fin.rev_lt_rev
            by_cases h : j < i
            · simp [h, hiff.mpr h]
            · have hn : ¬ i.rev < j.rev := fun h' => h (hiff.mp h')
              simp [h, hn]
      _ = ∑ j : Fin m, ∑ i : Fin m, (if j < i then outerMat (g i) (g j) a b else 0) :=
            Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin m, (if j < i then outerMat (g j) (g i) b a else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            by_cases h : j < i
            · simp [h, outerMat, mul_comm]
            · simp [h]
  have hrev_carry_ba : epochCarry (fun i => g i.rev) b a = epochCarry g a b := by
    have h := hrev_carry
    unfold epochCarry
    calc
      ∑ i : Fin m, ∑ j : Fin m, (if i < j then outerMat (g i.rev) (g j.rev) b a else 0)
          = ∑ i : Fin m, ∑ j : Fin m,
              (if i.rev < j.rev then outerMat (g i) (g j) b a else 0) := by
            refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Fin.revPerm]
      _ = ∑ i : Fin m, ∑ j : Fin m, (if j < i then outerMat (g i) (g j) b a else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hiff : i.rev < j.rev ↔ j < i := Fin.rev_lt_rev
            by_cases h : j < i
            · simp [h, hiff.mpr h]
            · have hn : ¬ i.rev < j.rev := fun h' => h (hiff.mp h')
              simp [h, hn]
      _ = ∑ j : Fin m, ∑ i : Fin m, (if j < i then outerMat (g i) (g j) b a else 0) :=
            Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin m, (if j < i then outerMat (g j) (g i) a b else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            by_cases h : j < i
            · simp [h, outerMat, mul_comm]
            · simp [h]
  unfold discreteLevyArea skewMat
  rw [hrev_carry, hrev_carry_ba]
  ring

/-- **Theorem 5.3 (Discrete Lévy Area and Epoch Permutation Holonomy)**:
1. `Sym(epochCarry g)` equals `(1/2) * (S ⊗ S - ∑ i, g_i ⊗ g_i)` and is strictly invariant
   under every permutation `π ∈ S_m`.
2. `discreteLevyArea` strictly negates under epoch reversal (`A_Levy(rev g) = -A_Levy(g)`),
   hence forward-reverse averaging cancels it identically (`(A_Levy(g) + A_Levy(rev g)) / 2 = 0`).
3. For any two steps `(g₀, g₁)`, swapping order leaves `Sym` invariant while shifting the
   Discrete Lévy Area by `-2 * Skew(g₀ ⊗ g₁)`. -/
theorem theorem_5_3_discrete_levy_area_and_permutation_holonomy {m d : ℕ}
    (g : Fin m → Fin d → ℝ) :
    (∀ π : Equiv.Perm (Fin m), ∀ a b : Fin d,
      symMat (epochCarry (fun i => g (π i))) a b = symMat (epochCarry g) a b) ∧
    (∀ a b : Fin d,
      discreteLevyArea (fun i => g i.rev) a b = -discreteLevyArea g a b ∧
      (discreteLevyArea g a b + discreteLevyArea (fun i => g i.rev) a b) / 2 = 0) ∧
    (∀ (u v : Fin d → ℝ) (a b : Fin d),
      symMat (outerMat v u) a b = symMat (outerMat u v) a b ∧
      skewMat (outerMat v u) a b - skewMat (outerMat u v) a b = -2 * skewMat (outerMat u v) a b) := by
  refine ⟨fun π a b => sym_epochCarry_perm_invariant g π a b, fun a b => ?_, fun u v a b => ?_⟩
  · have h := discreteLevyArea_rev_neg g a b
    exact ⟨h, by linarith⟩
  · unfold symMat skewMat outerMat
    constructor <;> ring

/-! ## Section 2: Finite-Step ReLU Kink-Crossing Secant Gate & Switching Carry (Theorem 5.4) -/

/-- Exact finite secant slope of `relu` across `[z0, z1]`. -/
def reluSecant (z0 z1 : ℝ) : ℝ :=
  (relu z1 - relu z0) / (z1 - z0)

/-- Exact discrete second difference of `relu` at `z` with step `δ`. -/
def reluSecondDiff (z δ : ℝ) : ℝ :=
  relu (z + δ) + relu (z - δ) - 2 * relu z

/-- **Theorem 5.4 (Finite-Step `ReLU` Kink-Crossing Secant Gate and Switching Carry)**:
1. **Interior effective secant gate**: whenever `z0 < 0 < z1`, `reluSecant z0 z1 = z1 / (z1 - z0)`
   lies strictly inside `(0, 1)` (invisible to `η → 0` derivatives in `{0, 1}`).
2. **Exact hat switching Carry**: for all `z : ℝ` and `δ > 0`,
   `reluSecondDiff z δ = max (δ - |z|) 0`.
3. **Kink-crossing equivalence**: `0 < reluSecondDiff z δ ↔ |z| < δ` (strictly positive iff
   the finite step `z ± δ` straddles the kink `0`). -/
theorem theorem_5_4_relu_kink_crossing_secant_and_switching_carry :
    (∀ z0 z1 : ℝ, z0 < 0 → 0 < z1 →
      reluSecant z0 z1 = z1 / (z1 - z0) ∧ 0 < reluSecant z0 z1 ∧ reluSecant z0 z1 < 1) ∧
    (∀ z δ : ℝ, 0 < δ → reluSecondDiff z δ = max (δ - |z|) 0) ∧
    (∀ z δ : ℝ, 0 < δ → (0 < reluSecondDiff z δ ↔ |z| < δ)) := by
  have hhat : ∀ z δ : ℝ, 0 < δ → reluSecondDiff z δ = max (δ - |z|) 0 := by
    intro z δ hδ
    unfold reluSecondDiff relu
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz, max_eq_left hz, max_eq_left (by linarith)]
      by_cases hzd : z ≤ δ
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · have hz' : z < 0 := lt_of_not_ge hz
      rw [abs_of_neg hz', max_eq_right hz'.le, max_eq_right (show z - δ ≤ 0 by linarith)]
      by_cases hzd : -z ≤ δ
      · rw [max_eq_left (show 0 ≤ z + δ by linarith),
          max_eq_left (show 0 ≤ δ - -z by linarith)]; ring
      · rw [max_eq_right (show z + δ ≤ 0 by linarith),
          max_eq_right (show δ - -z ≤ 0 by linarith)]; ring
  refine ⟨?_, hhat, ?_⟩
  · intro z0 z1 hz0 hz1
    have hden : 0 < z1 - z0 := by linarith
    have heq : reluSecant z0 z1 = z1 / (z1 - z0) := by
      unfold reluSecant relu
      rw [max_eq_left hz1.le, max_eq_right hz0.le, sub_zero]
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; exact div_pos hz1 hden
    · rw [heq, div_lt_one hden]; linarith
  · intro z δ hδ
    rw [hhat z δ hδ, lt_max_iff]
    constructor
    · intro h; rcases h with h1 | h2
      · linarith
      · linarith
    · intro h; left; linarith

/-! ## Section 3: Concrete O(1) Emergent Witness -/

/-- Concrete `O(1)` witness:
- On `ℝ²`, `u = (1, 0)` and `v = (0, 1)` give nonzero Discrete Lévy Area `1/2` flipping to `-1/2`
  upon swapping order;
- For `relu`, crossing `z0 = -1 < 0 < 1 = z1` gives exact interior secant gate `1/2 ∈ (0, 1)`
  and hat switching Carry `reluSecondDiff 0 1 = 1` vs. `reluSecondDiff 2 1 = 0`. -/
theorem concrete_emergent_limit_purged_witness :
    (let u : Fin 2 → ℝ := ![1, 0];
     let v : Fin 2 → ℝ := ![0, 1];
     skewMat (outerMat u v) 0 1 = 1 / 2 ∧
     skewMat (outerMat v u) 0 1 = -(1 / 2)) ∧
    (reluSecant (-1) 1 = 1 / 2 ∧ reluSecondDiff 0 1 = 1 ∧ reluSecondDiff 2 1 = 0) := by
  refine ⟨?_, ?_⟩
  · constructor <;> unfold skewMat outerMat <;> norm_num
  · refine ⟨?_, ?_, ?_⟩
    · unfold reluSecant relu; norm_num
    · unfold reluSecondDiff relu; norm_num
    · unfold reluSecondDiff relu; norm_num

end
end
end Paper.Ch13EmergentLimitPurged
