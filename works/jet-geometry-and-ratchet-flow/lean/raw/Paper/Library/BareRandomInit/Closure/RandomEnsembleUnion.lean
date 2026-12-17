module

public import Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze

/-!
# `Paper.Library.BareRandomInit.Closure.RandomEnsembleUnion` — Union Bound & Layer-1 Frobenius Movement

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus/limits/`MeasureTheory`,
`0` concrete activation tokens) closure helpers for `BareMultilayerTrajectoryClosure`:
1. Layerwise union bound for `bareRandomGoodEvent` (`bareRandomGoodEvent_prob`).
2. Extensive non-NTK Layer-1 Frobenius movement lower bound from peeled Layer-1 contrast
   (`bare_layer1_frob_movement_ge`).
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Closure.RandomEnsembleUnion
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Library.BareRandomInit.SquareOperatorNorm
open Paper.Library.BareRandomInit.LargeStepCatapultShear
open Paper.Library.BareRandomInit.Trajectory.BareRandomModel
open Paper.Library.BareRandomInit.Trajectory.BareLowRankRMS
open Paper.Library.BareRandomInit.Trajectory.BarePeelingTriggers
open Paper.Library.BareRandomInit.Trajectory.BareStepCoordinates
open Paper.Library.BareRandomInit.Trajectory.BarePeelingState
open Paper.Library.BareRandomInit.Trajectory.BarePeelingFreeze

noncomputable section
set_option autoImplicit false

private lemma unifProb_equiv_fst {Ω Α Β : Type*} [Fintype Ω] [Fintype Α] [Fintype Β]
    [Nonempty Α] [Nonempty Β] (eqv : Ω ≃ Α × Β) (P : Α → Prop) :
    unifProb (fun ω : Ω => P (eqv ω).1) = unifProb P := by
  classical
  rw [unifProb_eq_card_filter, unifProb_eq_card_filter]
  have hbij : (Finset.univ.filter (fun ω : Ω => P (eqv ω).1)).card =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset Β)).card :=
    Finset.card_bij (fun ω _ => eqv ω)
      (fun ω hω => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eqv.injective h)
      (fun ab hab => ⟨eqv.symm ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2⟩, eqv.apply_symm_apply ab⟩)
  have hcΩ : (Fintype.card Ω : ℝ) = (Fintype.card Α : ℝ) * (Fintype.card Β : ℝ) := by
    exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod Α Β)
  have hB_pos : (0 : ℝ) < (Fintype.card Β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hbij, Finset.card_product, Finset.card_univ, Nat.cast_mul, hcΩ, mul_div_mul_right _ _ hB_pos.ne']

/-- Union bound over all `k + 1` square hidden Rademacher matrices for `bareRandomGoodEvent`. -/
theorem bareRandomGoodEvent_prob {k m d r_task : ℕ} (hm_pos_nat : 0 < m)
    {σ_hid δ : ℝ} (hσ_hid : 0 < σ_hid) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_ge_log : Real.log (2 * ((k : ℝ) + 1) / δ) ≤ (m : ℝ)) :
    1 - δ ≤ unifProb (bareRandomGoodEvent (k := k) (m := m) (d := d) (r_task := r_task) σ_hid) := by
  classical
  let P : (Fin m → RadVec m) → Prop := fun w =>
    ¬ ((∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ_hid w *ᵥ u) ≤ 10 * σ_hid * vecNorm u) ∧
       (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ_hid w)ᵀ *ᵥ v) ≤ 10 * σ_hid * vecNorm v))
  let BadL : Fin (k + 1) → BareRandomEnsemble k m d r_task → Prop := fun l ω => P (ω.2.1 l)
  have hbad_l : ∀ l : Fin (k + 1), unifProb (BadL l) ≤ 2 * Real.exp (-(m : ℝ)) := fun l => by
    let eqv : BareRandomEnsemble k m d r_task ≃
        (Fin m → RadVec m) × (({ j : Fin (k + 1) // j ≠ l } → Fin m → RadVec m) ×
          (Fin m → RadVec d) × (Fin r_task → RadVec m)) :=
      { toFun := fun ω => (ω.2.1 l, (fun j => ω.2.1 j.1, ω.1, ω.2.2))
        invFun := fun p => (p.2.2.1, (fun j => if h : j = l then p.1 else p.2.1 ⟨j, h⟩, p.2.2.2))
        left_inv := fun ω => by
          refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
          by_cases h : j = l <;> simp [h]
        right_inv := fun ⟨w, rest, w1, wo⟩ => by
          refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) rfl)
          simp [j.2] }
    have heq : unifProb (BadL l) = unifProb P := unifProb_equiv_fst eqv P
    exact heq.le.trans (radMatrix_opNorm_le_ten_prob hm_pos_nat hσ_hid hδ0 hδ1).1
  have hcov : ∀ ω : BareRandomEnsemble k m d r_task,
      ¬ bareRandomGoodEvent σ_hid ω → ∃ l : Fin (k + 1), BadL l ω := by
    intro ω h; unfold bareRandomGoodEvent at h; exact not_forall.mp h
  have hunion : unifProb (fun ω => ¬ bareRandomGoodEvent (k := k) (m := m) (d := d) (r_task := r_task) σ_hid ω) ≤
      2 * ((k : ℝ) + 1) * Real.exp (-(m : ℝ)) := by
    refine (unifProb_mono hcov).trans ((unifProb_exists_fin_le BadL).trans ?_)
    calc ∑ l : Fin (k + 1), unifProb (BadL l)
        ≤ ∑ _l : Fin (k + 1), (2 * Real.exp (-(m : ℝ))) := Finset.sum_le_sum fun l _ => hbad_l l
      _ = 2 * ((k : ℝ) + 1) * Real.exp (-(m : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hexp_δ : 2 * ((k : ℝ) + 1) * Real.exp (-(m : ℝ)) ≤ δ := by
    have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have h1 : Real.exp (-(m : ℝ)) ≤ δ / (2 * ((k : ℝ) + 1)) :=
      (Real.exp_le_exp.mpr (neg_le_neg hm_ge_log)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos hk1 hδ0), inv_div])
    exact (mul_le_mul_of_nonneg_left h1 hk1.le).trans_eq (mul_div_cancel₀ δ hk1.ne')
  have hnot := hunion.trans hexp_δ; rw [unifProb_compl] at hnot; linarith

/-- Extensive non-NTK Layer-1 Frobenius movement lower bound implied by `(3 / 4) Δ_*` peeling. -/
theorem bare_layer1_frob_movement_ge
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d r_task K_coh : ℕ} (hd : 0 < d) (hr_task : 1 ≤ r_task) (hK_ge1 : 1 ≤ K_coh)
    (hKm : r_task * (K_coh * 2) ≤ m) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ}
    (hR_mu : 0 < R_mu)
    (hμ_orth : ∀ a b : Fin r_task, μ a ⬝ᵥ μ b = if a = b then R_mu ^ 2 else 0)
    (hσ_1 : 0 < σ_1)
    (hσ_1_small : W.L_σ * σ_1 * R_mu ≤ W.κ_wave / (2 : ℝ) ^ (W.k_star + 1))
    (hρ0 : 0 < ρ_out)
    (hK_gt : ρ_out * (m : ℝ) / (4 * (r_task : ℝ)) / 2 ≤ (K_coh : ℝ))
    (ω : BareRandomEnsemble k m d r_task)
    {θ : BareMultilayerRandomParam k m d r_task} {b : Bool}
    {α : Fin r_task → ℝ} {γ : Fin (k + 1) → Fin r_task → ℝ} {v : Fin r_task → ℝ}
    (hrep : θ = bareBuildParam W (m2ActiveCenter W hz_star) hKm μ
      (barePureRandomInit W (m2ActiveCenter W hz_star) σ_1 σ_hid σ_out ω) b α γ v)
    (hα_nn : ∀ a : Fin r_task, 0 ≤ α a)
    (hpeel0 : ∀ a : Fin r_task,
      (3 / 4) * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)) ≤
        bareCProjOf W hKm (barePureRandomInit W (m2ActiveCenter W hz_star) σ_1 σ_hid σ_out ω) μ θ 0 a) :
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let Δ_macro : ℝ := Δ_star / (2 * W.L_σ * R_mu)
    (ρ_out / 4) * (m : ℝ) * Δ_macro ^ 2 ≤
      frobSq (θ.W₁ - (barePureRandomInit W (m2ActiveCenter W hz_star) σ_1 σ_hid σ_out ω).W₁) := by
  classical
  intro Δ_star Δ_macro
  set z_2 : ℝ := m2ActiveCenter W hz_star
  set θ_0 := barePureRandomInit W z_2 σ_1 σ_hid σ_out ω
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have h2K_pos : (0 : ℝ) < 2 * (K_coh : ℝ) := by
    have : (0 : ℝ) < (K_coh : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK_ge1); linarith
  have hα_lb : ∀ a : Fin r_task, Δ_star / (2 * W.L_σ * R_mu ^ 2) ≤ α a := fun a => by
    have hc_τ : (3 / 4) * Δ_star ≤ bareCProjOf W hKm θ_0 μ θ 0 a := hpeel0 a
    have hc_ub0 : bareCProjOf W hKm θ_0 μ θ 0 a ≤ W.L_σ * (α a * R_mu ^ 2 + σ_1 * R_mu) := by
      unfold bareCProjOf bareAntipodalFAFrame; rw [antipodalCohortVec_sum_mul]
      have hpt : ∀ i : Fin m,
          |(bareHiddenTrace W θ (μ a) 0 i - bareHiddenTrace W θ (-μ a) 0 i) / 2| ≤
            W.L_σ * (α a * R_mu ^ 2 + σ_1 * R_mu) := fun i => by
        simp only [bareHiddenTrace_zero]
        have hl := W.hσ_lip ((θ.W₁ *ᵥ μ a) i + θ.b₁ i) ((θ.W₁ *ᵥ (-μ a)) i + θ.b₁ i)
        rw [show ((θ.W₁ *ᵥ μ a) i + θ.b₁ i) - ((θ.W₁ *ᵥ (-μ a)) i + θ.b₁ i) =
          2 * (θ.W₁ *ᵥ μ a) i by simp [Matrix.mulVec_neg]; ring, abs_mul, abs_two] at hl
        have hexp : (θ.W₁ *ᵥ μ a) i =
            (θ_0.W₁ *ᵥ μ a) i + α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i := by
          rw [hrep]; dsimp [bareBuildParam]; rw [Matrix.add_mulVec, Pi.add_apply]; congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
            Matrix.of_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
          have horr : ∀ a' : Fin r_task,
              ∑ j : Fin d, α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j) * μ a j =
                if a' = a then α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i else 0 := fun a' => by
            have hd1 : ∑ j : Fin d, α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j) * μ a j =
                α a' * bareAntipodalFAFrame hKm θ_0 0 a' i * (μ a' ⬝ᵥ μ a) := by
              simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hd1, hμ_orth a' a]; split_ifs with h <;> [ (subst h; ring); ring ]
          simp [horr]
        have hmv_ub : |(θ.W₁ *ᵥ μ a) i| ≤ α a * R_mu ^ 2 + σ_1 * R_mu := by
          rw [hexp]
          have ht2 : |α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i| ≤ α a * R_mu ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hα_nn a), abs_of_pos (sq_pos_of_pos hR_mu)]
            calc α a * R_mu ^ 2 * |bareAntipodalFAFrame hKm θ_0 0 a i|
                ≤ α a * R_mu ^ 2 * 1 := mul_le_mul_of_nonneg_left
                    (bareAntipodalFAFrame_abs_le_one hKm θ_0 0 a i)
                    (mul_nonneg (hα_nn a) (sq_nonneg R_mu))
              _ = α a * R_mu ^ 2 := mul_one _
          have hdot0 : |(θ_0.W₁ *ᵥ μ a) i| ≤ σ_1 * R_mu :=
            barePureRandomInit_W1_dot_le W z_2 hd μ (σ_hid := σ_hid) (σ_out := σ_out)
              hR_mu hσ_1 hμ_orth ω i a
          linarith [abs_add_le ((θ_0.W₁ *ᵥ μ a) i) (α a * R_mu ^ 2 * bareAntipodalFAFrame hKm θ_0 0 a i),
            hdot0]
        rw [abs_div, abs_two, div_le_iff₀ zero_lt_two]
        exact hl.trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmv_ub zero_le_two) W.hL_pos.le).trans_eq (by ring))
      have hpair : ∀ q_blk : Fin K_coh,
          bareRandomPairSign hKm θ_0 0 a q_blk *
            (((bareHiddenTrace W θ (μ a) 0 (cohortEmb hKm (a, q_blk, true)) -
               bareHiddenTrace W θ (-μ a) 0 (cohortEmb hKm (a, q_blk, true))) / 2) -
             ((bareHiddenTrace W θ (μ a) 0 (cohortEmb hKm (a, q_blk, false)) -
               bareHiddenTrace W θ (-μ a) 0 (cohortEmb hKm (a, q_blk, false))) / 2)) ≤
            2 * (W.L_σ * (α a * R_mu ^ 2 + σ_1 * R_mu)) := fun q_blk => by
        have hs1 : |bareRandomPairSign hKm θ_0 0 a q_blk| = 1 := by
          rcases sq_eq_one_iff.mp (bareRandomPairSign_sq hKm θ_0 0 a q_blk) with h | h <;> simp [h]
        refine (le_abs_self _).trans ?_; rw [abs_mul, hs1, one_mul]
        have h1 := hpt (cohortEmb hKm (a, q_blk, true))
        have h2 := hpt (cohortEmb hKm (a, q_blk, false))
        exact (abs_sub _ _).trans (by linarith)
      have hsum := Finset.sum_le_sum fun q_blk (_ : q_blk ∈ Finset.univ) => hpair q_blk
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [h2K_pos.ne'])
    have hΔ4 : W.κ_wave / (2 : ℝ) ^ (W.k_star + 1) = Δ_star / 4 := by
      dsimp [Δ_star]; have hk1 : W.k_star + 1 = (W.k_star - 1) + 2 := by have := W.hk_ge_two; omega
      rw [hk1, pow_add]; norm_num; ring
    have hσ_1_q : W.L_σ * σ_1 * R_mu ≤ Δ_star / 4 := hσ_1_small.trans_eq hΔ4
    rw [div_le_iff₀ (by have := W.hL_pos; positivity)]
    have h_lin : W.L_σ * (α a * R_mu ^ 2 + σ_1 * R_mu) =
        (α a * (2 * W.L_σ * R_mu ^ 2)) / 2 + W.L_σ * σ_1 * R_mu := by ring
    linarith
  have hfrob_eq : frobSq (θ.W₁ - θ_0.W₁) =
      ∑ a : Fin r_task, (α a) ^ 2 * (2 * (K_coh : ℝ)) * R_mu ^ 2 := by
    have hdiff : θ.W₁ - θ_0.W₁ = ∑ a : Fin r_task,
        α a • Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a i * μ a j) := by
      rw [hrep]; dsimp [bareBuildParam]; exact add_sub_cancel_left _ _
    rw [hdiff]; unfold frobSq
    have hrow_orth : ∀ (i : Fin m) (a a' : Fin r_task), a ≠ a' →
        bareAntipodalFAFrame hKm θ_0 0 a i * bareAntipodalFAFrame hKm θ_0 0 a' i = 0 := fun i a a' hne => by
      by_cases hm_c : i ∈ cohortFinset hKm
      · obtain ⟨⟨a₀, q₀, b₀⟩, _, rfl⟩ := Finset.mem_map.mp hm_c
        unfold bareAntipodalFAFrame; rw [antipodalCohortVec_apply_emb, antipodalCohortVec_apply_emb]
        by_cases h1 : a₀ = a <;> [ (subst h1; simp [hne]); simp [h1] ]
      · unfold bareAntipodalFAFrame; rw [antipodalCohortVec_eq_zero_of_not_mem hKm _ a hm_c, zero_mul]
    have hpt_sq : ∀ (i : Fin m) (j : Fin d),
        ((∑ a : Fin r_task, α a • Matrix.of (fun i' j' => bareAntipodalFAFrame hKm θ_0 0 a i' * μ a j')) i j) ^ 2 =
        ∑ a : Fin r_task, (α a) ^ 2 * (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2 * (μ a j) ^ 2 := fun i j => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single a]
      · ring
      · intro a' _ hne
        calc (α a * (bareAntipodalFAFrame hKm θ_0 0 a i * μ a j)) *
                (α a' * (bareAntipodalFAFrame hKm θ_0 0 a' i * μ a' j))
            = (bareAntipodalFAFrame hKm θ_0 0 a i * bareAntipodalFAFrame hKm θ_0 0 a' i) *
                (α a * α a' * μ a j * μ a' j) := by ring
          _ = 0 := by rw [hrow_orth i a a' hne.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hpt_sq]; simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin d))]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ i : Fin m, ∑ j : Fin d, (α a) ^ 2 * (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2 * (μ a j) ^ 2 =
        (α a) ^ 2 * (∑ i : Fin m, (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2) * vecNormSq (μ a) := by
      unfold vecNormSq
      calc ∑ i : Fin m, ∑ j : Fin d, (α a) ^ 2 * (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2 * (μ a j) ^ 2
          = ∑ i : Fin m, ((α a) ^ 2 * (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2) * ∑ j : Fin d, (μ a j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
        _ = (∑ i : Fin m, (α a) ^ 2 * (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2) * ∑ j : Fin d, (μ a j) ^ 2 := by
              rw [Finset.sum_mul]
        _ = (α a) ^ 2 * (∑ i : Fin m, (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2) * ∑ j : Fin d, (μ a j) ^ 2 := by
              congr 1; rw [Finset.mul_sum]
    rw [h1, show vecNormSq (μ a) = R_mu ^ 2 by simpa [vecNormSq, dotProduct, sq] using hμ_orth a a]
    have hdot : ∑ i : Fin m, (bareAntipodalFAFrame hKm θ_0 0 a i) ^ 2 = 2 * (K_coh : ℝ) := by
      unfold bareAntipodalFAFrame
      simpa [dotProduct, sq] using
        antipodalCohortVec_dot hKm _ (bareRandomPairSign_sq hKm θ_0 0) a a
    rw [hdot]
  rw [hfrob_eq]
  have hsum_lb : ∑ _a : Fin r_task, (2 * (K_coh : ℝ)) * Δ_macro ^ 2 ≤
      ∑ a : Fin r_task, (α a) ^ 2 * (2 * (K_coh : ℝ)) * R_mu ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hm1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by have := W.hL_pos; have := W.hκ_pos; positivity) (hα_lb a) 2)
      (mul_nonneg h2K_pos.le (sq_nonneg R_mu))
    calc (2 * (K_coh : ℝ)) * Δ_macro ^ 2
        = (Δ_star / (2 * W.L_σ * R_mu ^ 2)) ^ 2 * ((2 * (K_coh : ℝ)) * R_mu ^ 2) := by
            dsimp [Δ_macro]; field_simp [W.hL_pos.ne', hR_mu.ne']
      _ ≤ (α a) ^ 2 * ((2 * (K_coh : ℝ)) * R_mu ^ 2) := hm1
      _ = (α a) ^ 2 * (2 * (K_coh : ℝ)) * R_mu ^ 2 := by ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lb
  rw [← mul_assoc] at hsum_lb
  have h2rK_ge : (ρ_out / 4) * (m : ℝ) ≤ (r_task : ℝ) * (2 * (K_coh : ℝ)) := by
    have _ := hρ0
    calc (ρ_out / 4) * (m : ℝ)
        = (2 * (r_task : ℝ)) * (ρ_out * (m : ℝ) / (4 * (r_task : ℝ)) / 2) := by field_simp [hr_pos.ne']
      _ ≤ (2 * (r_task : ℝ)) * (K_coh : ℝ) :=
          mul_le_mul_of_nonneg_left hK_gt (by positivity : 0 ≤ 2 * (r_task : ℝ))
      _ = (r_task : ℝ) * (2 * (K_coh : ℝ)) := by ring
  exact (mul_le_mul_of_nonneg_right h2rK_ge (sq_nonneg Δ_macro)).trans hsum_lb

end
end Paper.Library.BareRandomInit.Closure.RandomEnsembleUnion
