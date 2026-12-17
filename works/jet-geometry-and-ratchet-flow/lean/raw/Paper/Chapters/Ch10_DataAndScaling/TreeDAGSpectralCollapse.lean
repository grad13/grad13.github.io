module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicFrames.PacketsAndDAG.TreeDAGFiltration
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch10_DataAndScaling.TreeDAGSpectralCollapse

Chapter 10 proofs of Tree-Like DAG Spectral Gap & Collapse (`theorem_10_4_tree_like_dag_spectral_gap_and_collapse`), Label-Bundling Quotient Dirichlet & Cutoff (`theorem_10_5_label_bundling_quotient_dirichlet_and_cutoff`), and SSL vs. Supervised Ratchet Transfer (`theorem_10_6_ssl_vs_supervised_ratchet_transfer_and_aug_commutation`).
-/

namespace Paper.Chapters.Ch10_DataAndScaling.TreeDAGSpectralCollapse
open Paper.Definition.TrainingAxioms.T1_DataLaplacian

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicFrames.PacketsAndDAG.TreeDAGFiltration
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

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

end
end
end Paper.Chapters.Ch10_DataAndScaling.TreeDAGSpectralCollapse
