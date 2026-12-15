module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.Ch10DataDAGBundling — Tree-like Data DAGs, Continuous Laplacian Representation, and Near-Leaf Label Bundling

Formalizes Theorems 10.4–10.6 of Chapter 9b (`ch09b_data_and_scaling.tex`) plus a concrete
4-leaf binary-tree non-vacuity witness on `EuclideanSpace ℝ (Fin 4)` (`0 sorry`, `0 admit`,
`0 native_decide`, Mathlib `v4.35.0`):

1. `theorem_10_4_tree_like_dag_spectral_gap_and_collapse`:
   Two-sided Rayleigh bracket on tree detail shells, sub-gap confluence preservation
   (`ε < lam r_next - lam r → lam r + ε < lam r_next`), and non-tree-like collapse converse.
2. `theorem_10_5_label_bundling_quotient_dirichlet_and_cutoff`:
   Conductance monotonicity, conductance-to-infinity quotient characterization
   (`(∃ B, ∀ γ ≥ 0, E_gamma γ u ≤ B) ↔ u ∈ V_y`), coherent bundling cutoff (`V_y ≤ V r0`),
   and cross-branch / random bundling converse.
3. `theorem_10_6_ssl_vs_supervised_ratchet_transfer_and_aug_commutation`:
   Supervised sub-branch freeze (`r_m ⊥ (V r0)ᗮ` and higher detail shells), SSL vs. supervised
   linear-probe transfer error (`0` vs. exact tail energy `> 0 ↔ y' ∉ V r0`), and horizontal
   augmentation vs. vertical label bundling commutation (`V_y ≤ V_G → Q_y ∘ P_G = P_G ∘ Q_y = Q_y`).
4. `concrete_4leaf_tree_bundling_witness`:
   Explicit 2-level binary tree on `EuclideanSpace ℝ (Fin 4)` contrasting a coherent depth-1
   label `(1, 1, -1, -1) ∈ V_1` (zero depth-2 energy) with a cross-branch XOR label
   `(1, -1, -1, 1) ∉ V_1` (depth-2 energy `4`, `treeDirichlet = 8`, transfer error `4`).
-/

namespace Paper.Ch10DataDAGBundling

open Paper.Shared
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 0: Hierarchical Tree Dirichlet Form, Penalized Quotient Form, and Band Helpers -/

/-- Hierarchical tree Dirichlet form `E_tree(u) = ∑ r, lam r * ‖bandProj V r u‖ ^ 2`. -/
def treeDirichlet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H)
    (lam : Fin (R + 1) → ℝ) (u : H) : ℝ :=
  ∑ r : Fin (R + 1), lam r * ‖bandProj V r u‖ ^ 2

/-- Conductance-penalized label-bundling Dirichlet form
`E_gamma(u) = E_dag(u) + γ * ‖u - Q_y u‖ ^ 2`. -/
def E_gamma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (V_y : Submodule ℝ H) (E_dag : H → ℝ) (γ : ℝ) (u : H) : ℝ :=
  E_dag u + γ * ‖u - (V_y.starProjection u : H)‖ ^ 2

private lemma starProjection_eq_self_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : Submodule ℝ H) [M.HasOrthogonalProjection]
    {v : H} (hv : v ∈ M) : (M.starProjection v : H) = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

private lemma starProjection_eq_of_mem_of_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (U : Submodule ℝ H) {v w : H}
    (hw : w ∈ U) (hinner : ∀ u ∈ U, inner ℝ (v - w) u = 0) :
    (U.starProjection v : H) = w := by
  have h1 : inner ℝ (v - (U.starProjection v : H)) (w - (U.starProjection v : H)) = 0 :=
    U.starProjection_inner_eq_zero v _ (U.sub_mem hw (U.starProjection_apply_mem v))
  have h2 : inner ℝ (v - w) (w - (U.starProjection v : H)) = 0 :=
    hinner _ (U.sub_mem hw (U.starProjection_apply_mem v))
  have hself : inner ℝ (w - (U.starProjection v : H)) (w - (U.starProjection v : H)) = 0 := by
    have heq : w - (U.starProjection v : H) = (v - (U.starProjection v : H)) - (v - w) := by abel
    calc inner ℝ (w - (U.starProjection v : H)) (w - (U.starProjection v : H))
        = inner ℝ ((v - (U.starProjection v : H)) - (v - w)) (w - (U.starProjection v : H)) := by
            rw [heq]
      _ = 0 := by rw [inner_sub_left, h1, h2, sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm

private lemma bandProj_eq_zero_of_mem_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    {r0 r : Fin (R + 1)} (hlt : r0 < r) {y : H} (hy : y ∈ V r0) :
    bandProj V r y = 0 := by
  cases r using Fin.cases with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ j =>
    have hlt_val : r0.val < (j.succ).val := hlt
    have hsucc_val : (j.succ).val = j.val + 1 := rfl
    have hy_cast : y ∈ V j.castSucc := hV_mono (by change r0.val ≤ j.val; omega) hy
    have hy_succ : y ∈ V j.succ := hV_mono (by change j.val ≤ j.val + 1; omega) hy_cast
    change ((V j.succ).starProjection y : H) - ((V j.castSucc).starProjection y : H) = 0
    rw [starProjection_eq_self_of_mem (V j.succ) hy_succ,
      starProjection_eq_self_of_mem (V j.castSucc) hy_cast, sub_self]

private lemma bandProj_eq_zero_of_bandProj_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V) (hV_top : V (Fin.last R) = ⊤)
    {r : Fin (R + 1)} {u : H} (hu : bandProj V r u = u) :
    ∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0 := by
  have hpars := bandProj_parseval V hV_mono u
  rw [starProjection_eq_self_of_mem (V (Fin.last R)) (hV_top ▸ Submodule.mem_top),
    ← Finset.add_sum_erase Finset.univ (fun s => ‖bandProj V s u‖ ^ 2) (Finset.mem_univ r),
    hu] at hpars
  have herase : ∑ s ∈ Finset.univ.erase r, ‖bandProj V s u‖ ^ 2 = 0 := by linarith
  intro r' hne
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp herase r'
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r'⟩)))

private lemma sum_bandProj_le_eq_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (r0 : Fin (R + 1)) (y : H) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ r0), bandProj V r y =
      ((V r0).starProjection y : H) := by
  induction r0 using Fin.induction with
  | zero =>
    have hfilt : Finset.univ.filter (fun r : Fin (R + 1) => r ≤ 0) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hr => Fin.ext (Nat.eq_zero_of_le_zero hr), fun hr => hr ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]; rfl
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun r : Fin (R + 1) => r ≤ j.succ) =
        insert j.succ (Finset.univ.filter (fun r : Fin (R + 1) => r ≤ j.castSucc)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hr => (eq_or_lt_of_le hr).elim Or.inl fun h => Or.inr (Nat.le_of_lt_succ h),
        fun h => h.elim (fun hr => hr ▸ le_rfl) fun hr =>
          le_trans hr (by change j.val ≤ j.val + 1; omega)⟩
    have hnot : j.succ ∉ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ j.castSucc) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      change j.val < j.val + 1; omega
    rw [hfilt, Finset.sum_insert hnot, ih]
    change (((V j.succ).starProjection y : H) - ((V j.castSucc).starProjection y : H)) +
      ((V j.castSucc).starProjection y : H) = ((V j.succ).starProjection y : H)
    abel

private lemma sum_bandProj_le_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    (r0 : Fin (R + 1)) (y : H) :
    ‖((V r0).starProjection y : H)‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ r0), ‖bandProj V r y‖ ^ 2 := by
  rw [← sum_bandProj_le_eq_starProjection V r0 y, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [inner_sum, Finset.sum_eq_single r]
  · exact real_inner_self_eq_norm_sq (bandProj V r y)
  · intro r' _ hne; exact bandProj_orthogonal V hV_mono hne.symm y y
  · intro hnot; exact absurd hr hnot

private lemma norm_sq_sub_starProjection_eq_tail_of_mem_last {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    (r0 : Fin (R + 1)) {y : H} (hy_last : y ∈ V (Fin.last R)) :
    ‖y - ((V r0).starProjection y : H)‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r0 < r), ‖bandProj V r y‖ ^ 2 := by
  set p0 : H := ((V r0).starProjection y : H)
  have horth : inner ℝ (y - p0) p0 = 0 :=
    (V r0).starProjection_inner_eq_zero y p0 ((V r0).starProjection_apply_mem y)
  have horth' : inner ℝ p0 (y - p0) = 0 := by rw [real_inner_comm]; exact horth
  have hpyth : ‖y‖ ^ 2 = ‖p0‖ ^ 2 + ‖y - p0‖ ^ 2 := by
    conv_lhs => rw [show y = p0 + (y - p0) by dsimp [p0]; abel]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hpars := bandProj_parseval V hV_mono y
  rw [starProjection_eq_self_of_mem (V (Fin.last R)) hy_last] at hpars
  have hfilt_eq : Finset.univ.filter (fun r : Fin (R + 1) => ¬ r ≤ r0) =
      Finset.univ.filter (fun r : Fin (R + 1) => r0 < r) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin (R + 1) => r ≤ r0) (fun r => ‖bandProj V r y‖ ^ 2)).symm
  rw [hfilt_eq] at hsplit
  rw [hpars, hsplit, ← sum_bandProj_le_norm_sq V hV_mono r0 y] at hpyth
  linarith

/-! ## Section 1: Tree-like DAG Spectral-Gap Preservation & Collapse Converse (Theorem 10.4) -/

/-- **Theorem 10.4 (Tree-like DAG Spectral-Gap Preservation & Collapse Converse)**:
For a nested filtration `V : Fin (R + 1) → Submodule ℝ H` (`Monotone V`, `V (Fin.last R) = ⊤`),
strictly increasing eigenvalues `lam` (`lam 0 = 0`), and a confluence Dirichlet form `E_conf`
satisfying `0 ≤ E_conf u ≤ ε * ‖u‖ ^ 2`:
1. **(a) Two-sided Rayleigh bracket** on every shell `bandProj V r u = u`.
2. **(b) Spectral-gap preservation**: `ε < lam r_next - lam r → lam r + ε < lam r_next`.
3. **(c) Non-tree-like collapse converse**: when `r < r_next` and `lam r_next - lam r ≤ ε`,
   `E_col v := ε * ‖v‖ ^ 2` satisfies `0 ≤ E_col v ≤ ε * ‖v‖ ^ 2` and pushes shell-`r` energy
   above `lam r_next * ‖u‖ ^ 2`. -/
theorem theorem_10_4_tree_like_dag_spectral_gap_and_collapse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H)
    (hV_mono : Monotone V) (hV_top : V (Fin.last R) = ⊤)
    (lam : Fin (R + 1) → ℝ) (hlam0 : lam 0 = 0) (hlam_strict : StrictMono lam)
    (E_conf : H → ℝ) (ε : ℝ)
    (hconf : ∀ u : H, 0 ≤ E_conf u ∧ E_conf u ≤ ε * ‖u‖ ^ 2) :
    (∀ (r : Fin (R + 1)) (u : H), bandProj V r u = u →
      (∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0) ∧
      0 ≤ treeDirichlet V lam u ∧ treeDirichlet V lam u = lam r * ‖u‖ ^ 2 ∧
      lam r * ‖u‖ ^ 2 ≤ treeDirichlet V lam u + E_conf u ∧
      treeDirichlet V lam u + E_conf u ≤ (lam r + ε) * ‖u‖ ^ 2) ∧
    (∀ (r r_next : Fin (R + 1)), ε < lam r_next - lam r → lam r + ε < lam r_next) ∧
    (∀ (r r_next : Fin (R + 1)), r < r_next → lam r_next - lam r ≤ ε →
      let E_col : H → ℝ := fun v => ε * ‖v‖ ^ 2
      (∀ v : H, 0 ≤ E_col v ∧ E_col v ≤ ε * ‖v‖ ^ 2) ∧
      ∀ u : H, bandProj V r u = u → lam r_next * ‖u‖ ^ 2 ≤ treeDirichlet V lam u + E_col u) := by
  have hlam_nn : ∀ s : Fin (R + 1), 0 ≤ lam s := fun s =>
    hlam0 ▸ hlam_strict.monotone (by change (0 : Fin (R + 1)).val ≤ s.val; exact Nat.zero_le _)
  have htree_eq : ∀ (r : Fin (R + 1)) (u : H), bandProj V r u = u →
      (∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0) ∧
      treeDirichlet V lam u = lam r * ‖u‖ ^ 2 := by
    intro r u hu
    have hvan := bandProj_eq_zero_of_bandProj_eq_self V hV_mono hV_top hu
    refine ⟨hvan, ?_⟩
    unfold treeDirichlet
    rw [Finset.sum_eq_single r]
    · rw [hu]
    · intro s _ hne; rw [hvan s hne, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  refine ⟨fun r u hu => ?_, fun _ _ h => by linarith, fun r r_next hlt hcol => ?_⟩
  · obtain ⟨hvan, hdir⟩ := htree_eq r u hu
    have hnn : 0 ≤ treeDirichlet V lam u :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hlam_nn s) (sq_nonneg _)
    obtain ⟨hconf_lo, hconf_hi⟩ := hconf u
    exact ⟨hvan, hnn, hdir, by linarith, by rw [hdir]; linarith⟩
  · have hlam_lt : lam r < lam r_next := hlam_strict hlt
    have hε_nn : 0 ≤ ε := by linarith
    refine ⟨fun v => ⟨mul_nonneg hε_nn (sq_nonneg _), le_rfl⟩, fun u hu => ?_⟩
    rw [(htree_eq r u hu).2]
    have hle : lam r_next ≤ lam r + ε := by linarith
    nlinarith [sq_nonneg ‖u‖]

/-! ## Section 2: Near-Leaf Label Bundling as Quotient Dirichlet Form (Theorem 10.5) -/

/-- **Theorem 10.5 (Near-Leaf Label Bundling as Quotient Dirichlet Form & Cut-Depth Energy Law)**:
1. **(a) Conductance monotonicity**: `γ₁ ≤ γ₂ → E_gamma V_y E_dag γ₁ u ≤ E_gamma V_y E_dag γ₂ u`.
2. **(b) Conductance-to-infinity quotient**: `(∃ B, ∀ γ ≥ 0, E_gamma V_y E_dag γ u ≤ B) ↔ u ∈ V_y`.
3. **(c) Coherent bundling cutoff**: if `V_y ≤ V r0` and `y ∈ V_y`, then `bandProj V r y = 0` for
   `r0 < r` and `treeDirichlet V lam y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2`.
4. **(d) Cross-branch / random bundling converse**: `r0 < r1` and `0 < δ ≤ ‖bandProj V r1 y‖ ^ 2`
   implies `lam r1 * δ ≤ treeDirichlet V lam y` and `lam r0 * δ < lam r1 * δ`. -/
theorem theorem_10_5_label_bundling_quotient_dirichlet_and_cutoff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    (lam : Fin (R + 1) → ℝ) (hlam0 : lam 0 = 0) (hlam_strict : StrictMono lam)
    (V_y : Submodule ℝ H) (E_dag : H → ℝ) :
    (∀ (γ₁ γ₂ : ℝ) (u : H), γ₁ ≤ γ₂ →
      E_gamma V_y E_dag γ₁ u ≤ E_gamma V_y E_dag γ₂ u) ∧
    (∀ u : H,
      ((∃ B : ℝ, ∀ γ : ℝ, 0 ≤ γ → E_gamma V_y E_dag γ u ≤ B) ↔ u ∈ V_y) ∧
      (u ∈ V_y → ∀ γ : ℝ, E_gamma V_y E_dag γ u = E_dag u)) ∧
    (∀ (r0 : Fin (R + 1)), V_y ≤ V r0 → ∀ y ∈ V_y,
      (∀ r : Fin (R + 1), r0 < r → bandProj V r y = 0) ∧
      treeDirichlet V lam y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2) ∧
    (∀ (r0 r1 : Fin (R + 1)) (y : H) (δ : ℝ),
      r0 < r1 → 0 < δ → δ ≤ ‖bandProj V r1 y‖ ^ 2 →
      lam r1 * δ ≤ treeDirichlet V lam y ∧ lam r0 * δ < lam r1 * δ) := by
  have hlam_nn : ∀ r : Fin (R + 1), 0 ≤ lam r := fun r =>
    hlam0 ▸ hlam_strict.monotone (by change (0 : Fin (R + 1)).val ≤ r.val; exact Nat.zero_le _)
  refine ⟨fun γ₁ γ₂ u hγ => by
      unfold E_gamma
      have hmul := mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖u - (V_y.starProjection u : H)‖)
      linarith,
    fun u => ?_, fun r0 hVy y hy => ?_, fun r0 r1 y δ hlt hδ_pos hδ_le => ?_⟩
  · have hmem_eq : u ∈ V_y → ∀ γ : ℝ, E_gamma V_y E_dag γ u = E_dag u := fun hu γ => by
      unfold E_gamma
      rw [starProjection_eq_self_of_mem V_y hu, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero]
    refine ⟨⟨?_, fun hu => ⟨E_dag u, fun γ _ => by rw [hmem_eq hu γ]⟩⟩, hmem_eq⟩
    rintro ⟨B, hB⟩; by_contra hnot
    have hne : u - (V_y.starProjection u : H) ≠ 0 :=
      fun heq => hnot ((sub_eq_zero.mp heq) ▸ V_y.starProjection_apply_mem u)
    set d : ℝ := ‖u - (V_y.starProjection u : H)‖ ^ 2
    have hd_pos : 0 < d := sq_pos_of_pos (norm_pos_iff.mpr hne)
    set γ : ℝ := max 0 ((B - E_dag u + 1) / d)
    have hmul : B - E_dag u + 1 ≤ γ * d := (div_le_iff₀ hd_pos).mp (le_max_right _ _)
    have hbound := hB γ (le_max_left _ _)
    unfold E_gamma at hbound; linarith
  · have hy_r0 : y ∈ V r0 := hVy hy
    have hvan : ∀ r : Fin (R + 1), r0 < r → bandProj V r y = 0 :=
      fun r hr => bandProj_eq_zero_of_mem_lt V hV_mono hr hy_r0
    refine ⟨hvan, ?_⟩
    have hy_last : y ∈ V (Fin.last R) := hV_mono (by change r0.val ≤ R; omega) hy_r0
    have htail := norm_sq_sub_starProjection_eq_tail_of_mem_last V hV_mono 0 hy_last
    have hfilt_not : Finset.univ.filter (fun r : Fin (R + 1) => ¬ (0 : Fin (R + 1)) < r) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton]
      exact ⟨fun hr => Fin.ext (Nat.eq_zero_of_le_zero hr), fun hr => hr ▸ le_rfl⟩
    have hsplit : treeDirichlet V lam y =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => (0 : Fin (R + 1)) < r),
          lam r * ‖bandProj V r y‖ ^ 2 := by
      unfold treeDirichlet
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin (R + 1) => (0 : Fin (R + 1)) < r) (fun r => lam r * ‖bandProj V r y‖ ^ 2),
        hfilt_not, Finset.sum_singleton, hlam0, zero_mul, add_zero]
    rw [hsplit, show ‖y - bandProj V 0 y‖ ^ 2 = _ from htail, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hle : r ≤ r0
    · exact mul_le_mul_of_nonneg_right (hlam_strict.monotone hle) (sq_nonneg _)
    · rw [hvan r (lt_of_not_ge hle), norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
  · have hsingle : lam r1 * ‖bandProj V r1 y‖ ^ 2 ≤ treeDirichlet V lam y := by
      unfold treeDirichlet
      exact Finset.single_le_sum (f := fun r => lam r * ‖bandProj V r y‖ ^ 2)
        (fun r _ => mul_nonneg (hlam_nn r) (sq_nonneg _)) (Finset.mem_univ r1)
    exact ⟨le_trans (mul_le_mul_of_nonneg_left hδ_le (hlam_nn r1)) hsingle,
      mul_lt_mul_of_pos_right (hlam_strict hlt) hδ_pos⟩

/-! ## Section 3: SSL vs. Supervised Ratchet, Transfer Asymmetry, and Augmentation Commutation (Theorem 10.6) -/

/-- **Theorem 10.6 (SSL vs. Supervised Ratchet Bifurcation, Linear Transfer, and Augmentation Commutation)**:
1. **(a) Supervised sub-branch freeze**: `r_m ∈ V r0` is orthogonal to `(V r0)ᗮ` and to every
   higher detail shell `bandProj V r q = q` (`r0 < r`).
2. **(b) SSL vs. supervised linear-probe transfer error**: `‖y' - P_R y'‖ ^ 2 = 0`, whereas
   `‖y' - P_{r0} y'‖ ^ 2 = ∑_{r > r0} ‖bandProj V r y'‖ ^ 2`, strictly positive iff `y' ∉ V r0`.
3. **(c) Horizontal augmentation vs. vertical label bundling commutation**: if `V_y ≤ V_G`, then
   `Q_y ∘ P_G = Q_y` and `P_G ∘ Q_y = Q_y`. -/
theorem theorem_10_6_ssl_vs_supervised_ratchet_transfer_and_aug_commutation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H)
    (hV_mono : Monotone V) (hV_top : V (Fin.last R) = ⊤) :
    (∀ (r0 : Fin (R + 1)),
      (∀ r_m ∈ V r0, ∀ q ∈ (V r0)ᗮ, inner ℝ r_m q = 0) ∧
      (∀ r_m ∈ V r0, ∀ (r : Fin (R + 1)), r0 < r →
        ∀ q : H, bandProj V r q = q → q ∈ (V r0)ᗮ ∧ inner ℝ r_m q = 0)) ∧
    (∀ (r0 : Fin (R + 1)) (y' : H),
      ‖y' - ((V (Fin.last R)).starProjection y' : H)‖ ^ 2 = 0 ∧
      ‖y' - ((V r0).starProjection y' : H)‖ ^ 2 =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r0 < r), ‖bandProj V r y'‖ ^ 2 ∧
      (0 < ‖y' - ((V r0).starProjection y' : H)‖ ^ 2 ↔ y' ∉ V r0)) ∧
    (∀ (V_y V_G : Submodule ℝ H), V_y ≤ V_G →
      (V_y.starProjection.comp V_G.starProjection = V_y.starProjection ∧
        V_G.starProjection.comp V_y.starProjection = V_y.starProjection) ∧
      (V_y.starProjection.toLinearMap ∘ₗ V_G.starProjection.toLinearMap = V_y.starProjection.toLinearMap ∧
        V_G.starProjection.toLinearMap ∘ₗ V_y.starProjection.toLinearMap = V_y.starProjection.toLinearMap)) := by
  refine ⟨fun r0 => ⟨fun r_m hr_m q hq => (Submodule.mem_orthogonal (V r0) q).mp hq r_m hr_m,
    fun r_m hr_m r hr_gt q hq_band => ?_⟩, fun r0 y' => ?_, fun V_y V_G hVG => ?_⟩
  · have hq_orth : q ∈ (V r0)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      cases r using Fin.cases with
      | zero => exact absurd hr_gt (Nat.not_lt_zero _)
      | succ j =>
        have hlt_val : r0.val < (j.succ).val := hr_gt
        have hsucc_val : (j.succ).val = j.val + 1 := rfl
        rw [← hq_band]
        exact bandProj_succ_orth_of_mem V hV_mono j u q
          (hV_mono (by change r0.val ≤ j.val; omega) hu)
    exact ⟨hq_orth, (Submodule.mem_orthogonal (V r0) q).mp hq_orth r_m hr_m⟩
  · have hy_top : y' ∈ V (Fin.last R) := hV_top ▸ Submodule.mem_top
    have hssl : ‖y' - ((V (Fin.last R)).starProjection y' : H)‖ ^ 2 = 0 := by
      rw [starProjection_eq_self_of_mem (V (Fin.last R)) hy_top, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
    have hpos_iff : 0 < ‖y' - ((V r0).starProjection y' : H)‖ ^ 2 ↔ y' ∉ V r0 := by
      rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero, ne_comm, not_iff_not,
        Submodule.starProjection_eq_self_iff]
    exact ⟨hssl, norm_sq_sub_starProjection_eq_tail_of_mem_last V hV_mono r0 hy_top, hpos_iff⟩
  · have h1 : ∀ u : H, (V_y.starProjection (V_G.starProjection u : H) : H) =
        (V_y.starProjection u : H) := fun u => starProjection_of_le hVG u
    have h2 : ∀ u : H, (V_G.starProjection (V_y.starProjection u : H) : H) =
        (V_y.starProjection u : H) := fun u =>
      starProjection_eq_self_of_mem V_G (hVG (V_y.starProjection_apply_mem u))
    exact ⟨⟨ContinuousLinearMap.ext h1, ContinuousLinearMap.ext h2⟩,
      ⟨LinearMap.ext h1, LinearMap.ext h2⟩⟩

/-! ## Section 4: Concrete 4-Leaf Binary Tree Witness (`EuclideanSpace ℝ (Fin 4)`) -/

/-- Embed `Fin 4 → ℝ` into `EuclideanSpace ℝ (Fin 4)`. -/
def toEuclid4 (v : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 v

/-- Depth-0 constant subspace `V₀ ⊂ ℝ⁴`. -/
def constSubspace4 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {v | v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' ha hb := ⟨by simp only [PiLp.add_apply, ha.1, hb.1],
    by simp only [PiLp.add_apply, ha.2.1, hb.2.1], by simp only [PiLp.add_apply, ha.2.2, hb.2.2]⟩
  smul_mem' _ _ ha := ⟨by simp only [PiLp.smul_apply, smul_eq_mul, ha.1],
    by simp only [PiLp.smul_apply, smul_eq_mul, ha.2.1],
    by simp only [PiLp.smul_apply, smul_eq_mul, ha.2.2]⟩

/-- Depth-1 left/right pair-bundle subspace `V₁ ⊂ ℝ⁴` (`v₀ = v₁` and `v₂ = v₃`). -/
def pairSubspace4 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {v | v 0 = v 1 ∧ v 2 = v 3}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb :=
    ⟨by simp only [PiLp.add_apply, ha.1, hb.1], by simp only [PiLp.add_apply, ha.2, hb.2]⟩
  smul_mem' _ _ ha :=
    ⟨by simp only [PiLp.smul_apply, smul_eq_mul, ha.1],
     by simp only [PiLp.smul_apply, smul_eq_mul, ha.2]⟩

/-- Explicit 2-level binary-tree filtration on 4 leaves: `V₀`, `V₁`, and `V₂ = ⊤`. -/
def fourLeafFiltration (r : Fin 3) : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  if r.val = 0 then constSubspace4 else if r.val = 1 then pairSubspace4 else ⊤

/-- Explicit strictly increasing tree eigenvalues `λ₀ = 0, λ₁ = 1, λ₂ = 2`. -/
def fourLeafLam (r : Fin 3) : ℝ := (r.val : ℝ)

/-- Coherent depth-1 label `(1, 1, -1, -1) ∈ V₁`. -/
def coherentLabel4 : EuclideanSpace ℝ (Fin 4) := toEuclid4 ![1, 1, -1, -1]

/-- Cross-branch / XOR label `(1, -1, -1, 1) ∉ V₁`. -/
def crossBranchXOR4 : EuclideanSpace ℝ (Fin 4) := toEuclid4 ![1, -1, -1, 1]

private lemma constSubspace4_starProjection (v : EuclideanSpace ℝ (Fin 4)) :
    (constSubspace4.starProjection v : EuclideanSpace ℝ (Fin 4)) =
      toEuclid4 (fun _ => (v 0 + v 1 + v 2 + v 3) / 4) := by
  refine starProjection_eq_of_mem_of_inner_zero constSubspace4 ⟨rfl, rfl, rfl⟩ fun u hu => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, toEuclid4]
  rw [← hu.1, ← hu.2.1, ← hu.2.2]; ring

private lemma pairSubspace4_starProjection (v : EuclideanSpace ℝ (Fin 4)) :
    (pairSubspace4.starProjection v : EuclideanSpace ℝ (Fin 4)) =
      toEuclid4 ![(v 0 + v 1) / 2, (v 0 + v 1) / 2, (v 2 + v 3) / 2, (v 2 + v 3) / 2] := by
  refine starProjection_eq_of_mem_of_inner_zero pairSubspace4 ⟨rfl, rfl⟩ fun u hu => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, toEuclid4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← hu.1, ← hu.2]; ring

private lemma norm_sq_euclid4 (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **Concrete 4-Leaf Binary Tree Witness (`EuclideanSpace ℝ (Fin 4)`)**:
Demonstrates non-vacuity of Theorems 10.4–10.6 on the 4-leaf binary tree:
`coherentLabel4 ∈ V₁` has zero depth-2 energy and `treeDirichlet = 4`, whereas
`crossBranchXOR4 ∉ V₁` concentrates in shell `2` (`‖bandProj ... 2‖^2 = 4`,
`treeDirichlet = 8 > 4`, depth-1 transfer error `4`, SSL transfer error `0`). -/
theorem concrete_4leaf_tree_bundling_witness :
    Monotone fourLeafFiltration ∧ fourLeafFiltration (Fin.last 2) = ⊤ ∧
    fourLeafLam 0 = 0 ∧ StrictMono fourLeafLam ∧
    coherentLabel4 ∈ fourLeafFiltration 1 ∧
    bandProj fourLeafFiltration 2 coherentLabel4 = 0 ∧
    ‖bandProj fourLeafFiltration 2 coherentLabel4‖ ^ 2 = 0 ∧
    treeDirichlet fourLeafFiltration fourLeafLam coherentLabel4 = 4 ∧
    treeDirichlet fourLeafFiltration fourLeafLam coherentLabel4 ≤
      fourLeafLam 1 * ‖coherentLabel4 - bandProj fourLeafFiltration 0 coherentLabel4‖ ^ 2 ∧
    crossBranchXOR4 ∉ fourLeafFiltration 1 ∧
    bandProj fourLeafFiltration 2 crossBranchXOR4 = crossBranchXOR4 ∧
    ‖bandProj fourLeafFiltration 2 crossBranchXOR4‖ ^ 2 = 4 ∧
    treeDirichlet fourLeafFiltration fourLeafLam crossBranchXOR4 = 8 ∧
    4 < treeDirichlet fourLeafFiltration fourLeafLam crossBranchXOR4 ∧
    ‖crossBranchXOR4 - ((fourLeafFiltration 2).starProjection crossBranchXOR4 :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 0 ∧
    ‖crossBranchXOR4 - ((fourLeafFiltration 1).starProjection crossBranchXOR4 :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 4 := by
  have hmono : Monotone fourLeafFiltration := fun a b hab v hv => by
    fin_cases a <;> fin_cases b <;> simp [fourLeafFiltration] at hv ⊢ <;>
      try (first | exact hv | exact absurd hab (by decide) |
        exact ⟨hv.1, hv.2.1.symm.trans hv.2.2⟩)
  have htop : fourLeafFiltration (Fin.last 2) = ⊤ := rfl
  have hcoh_mem : coherentLabel4 ∈ fourLeafFiltration 1 := ⟨rfl, rfl⟩
  have hcoh_b0 : bandProj fourLeafFiltration 0 coherentLabel4 = 0 := by
    change (constSubspace4.starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [constSubspace4_starProjection]; ext i
    simp only [toEuclid4, coherentLabel4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.zero_apply]
    norm_num
  have hcoh_b1 : bandProj fourLeafFiltration 1 coherentLabel4 = coherentLabel4 := by
    change ((fourLeafFiltration 1).starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) -
      ((fourLeafFiltration 0).starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) =
        coherentLabel4
    rw [starProjection_eq_self_of_mem (fourLeafFiltration 1) hcoh_mem,
      show ((fourLeafFiltration 0).starProjection coherentLabel4 : EuclideanSpace ℝ (Fin 4)) = 0
        from hcoh_b0, sub_zero]
  have hcoh_b2 : bandProj fourLeafFiltration 2 coherentLabel4 = 0 :=
    bandProj_eq_zero_of_mem_lt fourLeafFiltration hmono (by decide : (1 : Fin 3) < 2) hcoh_mem
  have hcoh_norm : ‖coherentLabel4‖ ^ 2 = 4 := by
    rw [norm_sq_euclid4]
    simp only [coherentLabel4, toEuclid4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hcoh_dir : treeDirichlet fourLeafFiltration fourLeafLam coherentLabel4 = 4 := by
    unfold treeDirichlet; rw [Fin.sum_univ_three, hcoh_b0, hcoh_b1, hcoh_b2]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, hcoh_norm,
      fourLeafLam]
    norm_num
  have hxor_p0 : ((fourLeafFiltration 0).starProjection crossBranchXOR4 :
      EuclideanSpace ℝ (Fin 4)) = 0 := by
    change (constSubspace4.starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [constSubspace4_starProjection]; ext i
    simp only [toEuclid4, crossBranchXOR4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.zero_apply]
    norm_num
  have hxor_p1 : ((fourLeafFiltration 1).starProjection crossBranchXOR4 :
      EuclideanSpace ℝ (Fin 4)) = 0 := by
    change (pairSubspace4.starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [pairSubspace4_starProjection]; ext i
    fin_cases i <;>
      simp only [toEuclid4, crossBranchXOR4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.zero_apply] <;>
      norm_num
  have hxor_b1 : bandProj fourLeafFiltration 1 crossBranchXOR4 = 0 := by
    change ((fourLeafFiltration 1).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) -
      ((fourLeafFiltration 0).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) = 0
    rw [hxor_p1, hxor_p0, sub_self]
  have hxor_b2 : bandProj fourLeafFiltration 2 crossBranchXOR4 = crossBranchXOR4 := by
    change ((fourLeafFiltration 2).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) -
      ((fourLeafFiltration 1).starProjection crossBranchXOR4 : EuclideanSpace ℝ (Fin 4)) =
        crossBranchXOR4
    rw [starProjection_eq_self_of_mem (fourLeafFiltration 2) (htop ▸ Submodule.mem_top),
      hxor_p1, sub_zero]
  have hxor_norm : ‖crossBranchXOR4‖ ^ 2 = 4 := by
    rw [norm_sq_euclid4]
    simp only [crossBranchXOR4, toEuclid4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hxor_dir : treeDirichlet fourLeafFiltration fourLeafLam crossBranchXOR4 = 8 := by
    unfold treeDirichlet; rw [Fin.sum_univ_three, show bandProj fourLeafFiltration 0
      crossBranchXOR4 = 0 from hxor_p0, hxor_b1, hxor_b2]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, hxor_norm,
      fourLeafLam]
    norm_num
  refine ⟨hmono, htop, by norm_num [fourLeafLam], fun _ _ h => Nat.cast_lt.mpr h, hcoh_mem,
    hcoh_b2, by rw [hcoh_b2, norm_zero, zero_pow (by norm_num : 2 ≠ 0)], hcoh_dir,
    by rw [hcoh_dir, hcoh_b0, sub_zero, hcoh_norm]; norm_num [fourLeafLam],
    fun h => by have h01 : crossBranchXOR4 0 = crossBranchXOR4 1 := h.1
                simp only [crossBranchXOR4, toEuclid4, WithLp.ofLp_toLp,
                  Matrix.cons_val_zero, Matrix.cons_val_one] at h01
                norm_num at h01,
    hxor_b2, by rw [hxor_b2, hxor_norm], hxor_dir, by linarith,
    by rw [starProjection_eq_self_of_mem (fourLeafFiltration 2) (htop ▸ Submodule.mem_top),
         sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)],
    by rw [hxor_p1, sub_zero, hxor_norm]⟩

end
end
end Paper.Ch10DataDAGBundling
