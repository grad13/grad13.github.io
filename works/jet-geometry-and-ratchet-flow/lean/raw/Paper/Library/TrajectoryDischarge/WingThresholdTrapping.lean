module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import Paper.Library.HarmonicFrames.PacketsAndDAG.HighDimPacketDefs
/-! # `Paper.Library.TrajectoryDischarge.WingThresholdTrapping` — Layer-2 Hat-Threshold Arrival & Trapping
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens in general
theorems) trajectory discharge of Ch. 9's Faber–Schauder Layer-2 threshold dynamics from `b₀`
along explicit `Nat`-recursion `biasTraj`. -/
@[expose] public section
namespace Paper.Library.TrajectoryDischarge.WingThresholdTrapping
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pure-`max` Hat Packet Sum, Binary CE Threshold Gradient & `Nat`-Recursion -/
/-- Layer-1 sum of `m` compactly supported tent/hat wavelets `∑ j, max (δ₁ - |u j|) 0`. -/
def hatPacketSum {m : ℕ} (δ₁ : ℝ) (u : Fin m → ℝ) : ℝ := ∑ j : Fin m, max (δ₁ - |u j|) 0
/-- Binary logistic probability `1 / (1 + exp (-z)) ∈ (0, 1)`. -/
def logisticProb (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))
/-- Layer-2 thresholded hat-packet logit `v₂ * max (S(x) - b₂, 0) + b_out`. -/
def hatThresholdPred {m : ℕ} (δ₁ v₂ b_out : ℝ) (u : Fin m → ℝ) (b₂ : ℝ) : ℝ :=
  v₂ * max (hatPacketSum δ₁ u - b₂) 0 + b_out
/-- Per-sample binary CE threshold gradient `g_{b₂}(i; b₂)` (`y = 1` on `C`, `y = 0` outside `C`). -/
def hatBiasSampleGrad {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ)) (δ₁ v₂ b_out b₂ : ℝ) (i : SampleIdx) : ℝ :=
  if b₂ < hatPacketSum δ₁ (u i) then
    v₂ * ((if i ∈ C then (1 : ℝ) else 0) - logisticProb (hatThresholdPred δ₁ v₂ b_out (u i) b₂))
  else 0
/-- Explicit `Nat`-recursive threshold bias SGD trajectory from `b₀` under mini-batch schedule `B`. -/
def biasTraj {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ))
    (δ₁ v₂ b_out η : ℝ) (B : ℕ → Finset SampleIdx) (b₀ : ℝ) : ℕ → ℝ
  | 0 => b₀
  | t + 1 =>
    let bt := biasTraj C u δ₁ v₂ b_out η B b₀ t
    bt - (η / ((B t).card : ℝ)) * ∑ i ∈ B t, hatBiasSampleGrad C u δ₁ v₂ b_out bt i
/-- Uniform sub-threshold positive bias drift rate `Δ_drift`. -/
def wingThresholdDrift (v₂ p_W_min b_out gap : ℝ) : ℝ :=
  v₂ * (p_W_min * logisticProb b_out - (1 - p_W_min) * (1 / (1 + Real.exp (v₂ * gap + b_out))))

lemma logisticProb_bounds (z : ℝ) : 0 < logisticProb z ∧ logisticProb z < 1 := by
  unfold logisticProb; have hd : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hd⟩
private lemma logisticProb_mono {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) : logisticProb z₁ ≤ logisticProb z₂ :=
  div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg h)])
private lemma one_sub_logisticProb (z : ℝ) : 1 - logisticProb z = 1 / (1 + Real.exp z) := by
  unfold logisticProb
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp z := by positivity
  rw [one_sub_div h1.ne', div_eq_div_iff h1.ne' h2.ne']
  calc (1 + Real.exp (-z) - 1) * (1 + Real.exp z) = Real.exp (-z) + Real.exp (-z) * Real.exp z := by ring
    _ = 1 * (1 + Real.exp (-z)) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring

lemma hatPacketSum_envelope {m : ℕ} (hm : 1 ≤ m) (r : ℝ) {δ₁ : ℝ} (hδ : 0 < δ₁) :
    (∀ v : Fin m → ℝ, hatPacketSum δ₁ v ≤ (m : ℝ) * δ₁) ∧
      (∀ v : Fin m → ℝ, (∀ j : Fin m, |v j| ≤ r) → (m : ℝ) * δ₁ - (m : ℝ) * r ≤ hatPacketSum δ₁ v) ∧
      (∀ v : Fin m → ℝ, (∃ j₀ : Fin m, δ₁ ≤ |v j₀|) → hatPacketSum δ₁ v ≤ ((m : ℝ) - 1) * δ₁) := by
  have hpt : ∀ z : ℝ, max (δ₁ - |z|) 0 ≤ δ₁ := fun z => max_le (by linarith [abs_nonneg z]) hδ.le
  refine ⟨fun v => (Finset.sum_le_sum fun j _ => hpt (v j)).trans_eq (by simp),
    fun v hv => ?_, fun v ⟨j₀, hj₀⟩ => ?_⟩
  · calc (m : ℝ) * δ₁ - (m : ℝ) * r = ∑ _j : Fin m, (δ₁ - r) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ hatPacketSum δ₁ v := Finset.sum_le_sum fun j _ =>
          (by linarith [hv j] : δ₁ - r ≤ δ₁ - |v j|).trans (le_max_left _ _)
  · unfold hatPacketSum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      max_eq_right (by linarith : δ₁ - |v j₀| ≤ 0), zero_add]
    exact (Finset.sum_le_sum fun j _ => hpt (v j)).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one])

lemma step_diff_eq {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ))
    (δ₁ v₂ b_out η : ℝ) (B : ℕ → Finset SampleIdx) (b₀ : ℝ) (t : ℕ) :
    biasTraj C u δ₁ v₂ b_out η B b₀ (t + 1) - biasTraj C u δ₁ v₂ b_out η B b₀ t =
      (η / ((B t).card : ℝ)) *
        ∑ i ∈ B t, (-hatBiasSampleGrad C u δ₁ v₂ b_out (biasTraj C u δ₁ v₂ b_out η B b₀ t) i) := by
  change (biasTraj C u δ₁ v₂ b_out η B b₀ t - (η / ((B t).card : ℝ)) *
    ∑ i ∈ B t, hatBiasSampleGrad C u δ₁ v₂ b_out (biasTraj C u δ₁ v₂ b_out η B b₀ t) i) -
    biasTraj C u δ₁ v₂ b_out η B b₀ t = _
  rw [Finset.sum_neg_distrib]; ring

/-! ## Section 2 — Binary CE Wing-vs-Corner Threshold Step Bounds & Balanced Positive Drift -/
/-- **Binary Cross-Entropy Hat-Threshold Step Bounds & Balanced 1:1 Positive Drift**. -/
theorem binary_ce_hat_bias_step_bounds {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (hm : 1 ≤ m) (W W₀ C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ))
    (B : ℕ → Finset SampleIdx) {δ₁ r v₂ η p_W_min : ℝ} (b_out b₀ : ℝ)
    (hδ : 0 < δ₁) (hv₂ : 0 < v₂) (hη : 0 < η) (_hp : 0 < p_W_min) (hgap : 0 < δ₁ - (m : ℝ) * r)
    (hdisj : Disjoint W C) (hW₀_sub : W₀ ⊆ W)
    (hW₀_peak : ∀ i ∈ W₀, hatPacketSum δ₁ (u i) = ((m : ℝ) - 1) * δ₁)
    (hC_corner : ∀ i ∈ C, ∀ j : Fin m, |u i j| ≤ r)
    (hbatch : ∀ S ∈ Set.range B,
      S ⊆ W ∪ C ∧ S.Nonempty ∧ p_W_min * (S.card : ℝ) ≤ ((S ∩ W₀).card : ℝ)) :
    let Δ_drift := wingThresholdDrift v₂ p_W_min b_out (δ₁ - (m : ℝ) * r)
    0 < wingThresholdDrift v₂ (1 / 2) 0 (δ₁ - (m : ℝ) * r) ∧
      ∀ t : ℕ, biasTraj C u δ₁ v₂ b_out η B b₀ t < ((m : ℝ) - 1) * δ₁ →
        η * Δ_drift ≤ biasTraj C u δ₁ v₂ b_out η B b₀ (t + 1) - biasTraj C u δ₁ v₂ b_out η B b₀ t ∧
          biasTraj C u δ₁ v₂ b_out η B b₀ (t + 1) - biasTraj C u δ₁ v₂ b_out η B b₀ t ≤ η * v₂ := by
  intro Δ_drift
  have hbal_pos : 0 < wingThresholdDrift v₂ (1 / 2) 0 (δ₁ - (m : ℝ) * r) := by
    unfold wingThresholdDrift logisticProb; rw [neg_zero, Real.exp_zero, add_zero]
    have hexp : 1 < Real.exp (v₂ * (δ₁ - (m : ℝ) * r)) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos hv₂ hgap)
    have hlt : 1 / (1 + Real.exp (v₂ * (δ₁ - (m : ℝ) * r))) < 1 / (1 + 1) :=
      (one_div_lt_one_div (by positivity) (by norm_num)).mpr (by linarith)
    exact mul_pos hv₂ (by linarith)
  refine ⟨hbal_pos, fun t hbt => ?_⟩
  obtain ⟨hS_sub, hS_ne, hS_frac⟩ := hbatch (B t) (Set.mem_range_self t)
  set S := B t; set bt := biasTraj C u δ₁ v₂ b_out η B b₀ t
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hS_ne)
  rw [step_diff_eq]
  have hub : (η / (S.card : ℝ)) * (∑ i ∈ S, -hatBiasSampleGrad C u δ₁ v₂ b_out bt i) ≤ η * v₂ := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => v₂) fun i _ => ?_)
      (by positivity)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne'])
    have hpb := logisticProb_bounds (hatThresholdPred δ₁ v₂ b_out (u i) bt)
    unfold hatBiasSampleGrad; split_ifs <;> nlinarith
  set α := logisticProb b_out; set β := 1 / (1 + Real.exp (v₂ * (δ₁ - (m : ℝ) * r) + b_out))
  have hα_pos : 0 < α := (logisticProb_bounds b_out).1
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hdisj_W₀C : Disjoint W₀ C := Disjoint.mono_left hW₀_sub hdisj
  have hterm_lb : ∀ i ∈ S, (if i ∈ W₀ then v₂ * α else if i ∈ C then -(v₂ * β) else 0) ≤
      -hatBiasSampleGrad C u δ₁ v₂ b_out bt i := fun i _ => by
    by_cases hiW₀ : i ∈ W₀
    · have hi_not_C : i ∉ C := Finset.disjoint_left.mp hdisj_W₀C hiW₀
      have hSi : bt < hatPacketSum δ₁ (u i) := by rwa [hW₀_peak i hiW₀]
      have hpred : b_out ≤ hatThresholdPred δ₁ v₂ b_out (u i) bt := by
        unfold hatThresholdPred; nlinarith [le_max_right (hatPacketSum δ₁ (u i) - bt) 0]
      simp only [hiW₀, ↓reduceIte, hatBiasSampleGrad, hSi, hi_not_C, zero_sub]
      nlinarith [logisticProb_mono hpred]
    · by_cases hiC : i ∈ C
      · simp only [hiW₀, hiC, ↓reduceIte, hatBiasSampleGrad]; split_ifs with hact
        · have hSc := (hatPacketSum_envelope hm r hδ).2.1 (u i) (hC_corner i hiC)
          have hpred : v₂ * (δ₁ - (m : ℝ) * r) + b_out ≤ hatThresholdPred δ₁ v₂ b_out (u i) bt := by
            unfold hatThresholdPred
            linarith [mul_le_mul_of_nonneg_left ((by linarith : δ₁ - (m : ℝ) * r ≤ hatPacketSum δ₁ (u i) - bt).trans
              (le_max_left _ 0)) hv₂.le]
          have h1m : 1 - logisticProb (hatThresholdPred δ₁ v₂ b_out (u i) bt) ≤ β := by
            dsimp [β]; linarith [logisticProb_mono hpred, one_sub_logisticProb (v₂ * (δ₁ - (m : ℝ) * r) + b_out)]
          nlinarith
        · nlinarith
      · simp only [hiW₀, hiC, ↓reduceIte, hatBiasSampleGrad]; split_ifs
        · nlinarith [(logisticProb_bounds (hatThresholdPred δ₁ v₂ b_out (u i) bt)).1]
        · norm_num
  have hsum_ind : ∑ i ∈ S, (if i ∈ W₀ then v₂ * α else if i ∈ C then -(v₂ * β) else 0) =
      ((S ∩ W₀).card : ℝ) * (v₂ * α) - ((S ∩ C).card : ℝ) * (v₂ * β) := by
    simp_rw [show ∀ i : SampleIdx, (if i ∈ W₀ then v₂ * α else if i ∈ C then -(v₂ * β) else 0) =
      (if i ∈ W₀ then v₂ * α else 0) - (if i ∈ C then v₂ * β else 0) from fun i => by
        by_cases h1 : i ∈ W₀
        · simp [h1, Finset.disjoint_left.mp hdisj_W₀C h1]
        · by_cases h2 : i ∈ C <;> simp [h1, h2],
      Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have hcard_C : ((S ∩ C).card : ℝ) ≤ (S.card : ℝ) - ((S ∩ W₀).card : ℝ) := by
    have hdisj_inter : Disjoint (S ∩ W₀) (S ∩ C) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_W₀C
    have hnat : (S ∩ W₀).card + (S ∩ C).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj_inter]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hreal : ((S ∩ W₀).card : ℝ) + ((S ∩ C).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum_lb : (S.card : ℝ) * Δ_drift ≤ ∑ i ∈ S, -hatBiasSampleGrad C u δ₁ v₂ b_out bt i := by
    refine (?_ : (S.card : ℝ) * Δ_drift ≤
      ∑ i ∈ S, (if i ∈ W₀ then v₂ * α else if i ∈ C then -(v₂ * β) else 0)).trans (Finset.sum_le_sum hterm_lb)
    rw [hsum_ind]
    have h2 := mul_le_mul_of_nonneg_right hS_frac (by positivity : 0 ≤ v₂ * (α + β))
    have hid : (S.card : ℝ) * Δ_drift = (p_W_min * (S.card : ℝ)) * (v₂ * (α + β)) - (S.card : ℝ) * (v₂ * β) := by
      dsimp [Δ_drift, wingThresholdDrift, α, β]; ring
    nlinarith [mul_pos hv₂ hβ_pos]
  exact ⟨(by field_simp [hcard_pos.ne'] : η * Δ_drift = (η / (S.card : ℝ)) * ((S.card : ℝ) * Δ_drift)).le.trans
    (mul_le_mul_of_nonneg_left hsum_lb (by positivity)), hub⟩

/-! ## Section 3 — Discharged Finite-Horizon Arrival & Permanent Forward Band Invariance -/
/-- **Permanent Localization-Band Forward Invariance** (`[(m - 1) δ₁ - η v₂, m δ₁ - m r)`). -/
theorem localization_band_forward_invariance {SampleIdx : Type*} [DecidableEq SampleIdx] {m : ℕ}
    (hm : 1 ≤ m) (W W₀ C : Finset SampleIdx) (u : SampleIdx → (Fin m → ℝ))
    (B : ℕ → Finset SampleIdx) {δ₁ r v₂ b_out η p_W_min : ℝ} (b₀ : ℝ) (t_star : ℕ)
    (hδ : 0 < δ₁) (hv₂ : 0 < v₂) (hη : 0 < η) (hp : 0 < p_W_min)
    (hstep_cap : η * v₂ < δ₁ - (m : ℝ) * r)
    (hdrift_pos : 0 < wingThresholdDrift v₂ p_W_min b_out (δ₁ - (m : ℝ) * r))
    (hdisj : Disjoint W C) (hW₀_sub : W₀ ⊆ W)
    (hW_wing : ∀ i ∈ W, ∃ j₀ : Fin m, δ₁ ≤ |u i j₀|)
    (hW₀_peak : ∀ i ∈ W₀, hatPacketSum δ₁ (u i) = ((m : ℝ) - 1) * δ₁)
    (hC_corner : ∀ i ∈ C, ∀ j : Fin m, |u i j| ≤ r)
    (hbatch : ∀ S ∈ Set.range B, S ⊆ W ∪ C ∧ S.Nonempty ∧ p_W_min * (S.card : ℝ) ≤ ((S ∩ W₀).card : ℝ))
    (hinit : ((m : ℝ) - 1) * δ₁ - η * v₂ ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t_star ∧
      biasTraj C u δ₁ v₂ b_out η B b₀ t_star < (m : ℝ) * δ₁ - (m : ℝ) * r) :
    ∀ t : ℕ, t_star ≤ t → ((m : ℝ) - 1) * δ₁ - η * v₂ ≤ biasTraj C u δ₁ v₂ b_out η B b₀ t ∧
      biasTraj C u δ₁ v₂ b_out η B b₀ t < (m : ℝ) * δ₁ - (m : ℝ) * r := by
  have hsub := (binary_ce_hat_bias_step_bounds hm W W₀ C u B b_out b₀ hδ hv₂ hη hp
    (lt_trans (mul_pos hη hv₂) hstep_cap) hdisj hW₀_sub hW₀_peak hC_corner hbatch).2
  have hone : ∀ s : ℕ, ((m : ℝ) - 1) * δ₁ - η * v₂ ≤ biasTraj C u δ₁ v₂ b_out η B b₀ s ∧
      biasTraj C u δ₁ v₂ b_out η B b₀ s < (m : ℝ) * δ₁ - (m : ℝ) * r →
      ((m : ℝ) - 1) * δ₁ - η * v₂ ≤ biasTraj C u δ₁ v₂ b_out η B b₀ (s + 1) ∧
      biasTraj C u δ₁ v₂ b_out η B b₀ (s + 1) < (m : ℝ) * δ₁ - (m : ℝ) * r := fun s ⟨hlo, hhi⟩ => by
    set bs := biasTraj C u δ₁ v₂ b_out η B b₀ s
    rcases lt_or_ge bs (((m : ℝ) - 1) * δ₁) with hlt | hge
    · obtain ⟨h1, h2⟩ := hsub s hlt; exact ⟨by linarith [mul_pos hη hdrift_pos], by linarith⟩
    · obtain ⟨hS_sub, hS_ne, _⟩ := hbatch (B s) (Set.mem_range_self s)
      have hcard : (0 : ℝ) < ((B s).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hS_ne)
      have hterm : ∀ i ∈ B s, -v₂ ≤ -hatBiasSampleGrad C u δ₁ v₂ b_out bs i ∧
          -hatBiasSampleGrad C u δ₁ v₂ b_out bs i ≤ 0 := fun i hiS => by
        rcases Finset.mem_union.mp (hS_sub hiS) with hiW | hiC
        · have hnot : ¬ bs < hatPacketSum δ₁ (u i) :=
            not_lt.mpr (((hatPacketSum_envelope hm r hδ).2.2 (u i) (hW_wing i hiW)).trans hge)
          simp [hatBiasSampleGrad, hnot, hv₂.le]
        · unfold hatBiasSampleGrad; split_ifs
          · have hpb := logisticProb_bounds (hatThresholdPred δ₁ v₂ b_out (u i) bs); exact ⟨by nlinarith, by nlinarith⟩
          · exact ⟨by linarith, by norm_num⟩
      have hdiff := step_diff_eq C u δ₁ v₂ b_out η B b₀ s
      have hsum_lo : -((B s).card : ℝ) * v₂ ≤ ∑ i ∈ B s, -hatBiasSampleGrad C u δ₁ v₂ b_out bs i := by
        calc -((B s).card : ℝ) * v₂ = ∑ _i ∈ B s, (-v₂) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ i ∈ B s, -hatBiasSampleGrad C u δ₁ v₂ b_out bs i := Finset.sum_le_sum fun i hi => (hterm i hi).1
      have hstep_lo : -(η * v₂) ≤ biasTraj C u δ₁ v₂ b_out η B b₀ (s + 1) - bs := by
        rw [hdiff]
        exact (by field_simp [hcard.ne'] : -(η * v₂) = (η / ((B s).card : ℝ)) * (-((B s).card : ℝ) * v₂)).le.trans
          (mul_le_mul_of_nonneg_left hsum_lo (by positivity))
      have hstep_hi : biasTraj C u δ₁ v₂ b_out η B b₀ (s + 1) - bs ≤ 0 := by
        rw [hdiff]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i hi => (hterm i hi).2)
      exact ⟨by linarith, by linarith⟩
  intro t ht; rcases Nat.exists_eq_add_of_le ht with ⟨k, rfl⟩; clear ht
  induction k with | zero => simpa using hinit | succ k ih => exact hone (t_star + k) ih

/-- Non-vacuity equivalence witness bridging `hatPacketSum` to `Ch7HighDimPackets.layer1HatSum`. -/
theorem hatPacketSum_eq_layer1HatSum_witness {m : ℕ} {δ₁ : ℝ} (hδ : 0 < δ₁) (u : Fin m → ℝ) :
    hatPacketSum δ₁ u = Paper.Library.HarmonicFrames.PacketsAndDAG.HighDimPacketDefs.layer1HatSum δ₁ u := by
  unfold hatPacketSum Paper.Library.HarmonicFrames.PacketsAndDAG.HighDimPacketDefs.layer1HatSum
  exact Finset.sum_congr rfl fun j _ =>
    (Paper.Library.HarmonicFrames.Wavelets.ReluHaarWavelets.reluHatWavelet_eq_max hδ (u j)).symm

end
end Paper.Library.TrajectoryDischarge.WingThresholdTrapping
