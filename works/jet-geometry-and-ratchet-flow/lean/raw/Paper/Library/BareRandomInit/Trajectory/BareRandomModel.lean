module

public import Paper.Definition.VanillaModels.BareRandomModel
public import Paper.Library.BareRandomInit.BottomUpFAPeeling
public import Paper.Library.BareRandomInit.LargeStepCatapultShear
public import Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze

/-!
# `Paper.Library.BareRandomInit.Trajectory.BareRandomModel` — Bare Multilayer Random-Init Model & Budgets

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0` concrete activation tokens) definition of the
unnormalized bare `(L = k + 2)`-hidden-layer (`k + 1 ≥ 1` square `m × m` matrices) random-init
ensemble, simultaneous all-layer FA Cross-Entropy SGD trajectory, and `(T, η, N, ε_goal)`-free
critical width and hidden-scale budgets.
-/

@[expose] public section
namespace Paper.Library.BareRandomInit.Trajectory.BareRandomModel

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual binaryLogisticLoss)
open Paper.Library.BareRandomInit.RandomJetFrame
open Paper.Definition.VanillaModels.BareRandomModel
open Paper.Library.BareRandomInit.LargeStepCatapultShear

noncomputable section
set_option autoImplicit false

/-- Canonical active shift index `r ≤ W.k_star - 2` derived purely from `hz_star : z_star ∈ W.S_active`. -/
def m2ActiveShiftIdx (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) : ℕ :=
  (W.derived_active_ball_secant_floor hz_star).2.2.choose

/-- Canonical active wavelet center `z_2 = z_star + (r + 1) W.h` derived from `hz_star`. -/
def m2ActiveCenter (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) : ℝ :=
  z_star + ((m2ActiveShiftIdx W hz_star : ℝ) + 1) * W.h

lemma m2ActiveCenter_spec (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) :
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let z_2 : ℝ := m2ActiveCenter W hz_star
    0 < Δ_star ∧ 0 < w_min ∧ 0 < r_act ∧
    m2ActiveShiftIdx W hz_star ≤ W.k_star - 2 ∧
    Δ_star ≤ (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2 ∧
    w_min ≤ symSecant W.σ W.h z_2 ∧
    (∀ z : ℝ, |z - z_2| ≤ r_act → w_min ≤ symSecant W.σ W.h z) := by
  have hfull := W.derived_active_ball_secant_floor hz_star
  obtain ⟨hr_le, hgap, hsec_z2, hball⟩ := hfull.2.2.choose_spec
  have hΔ_pos : 0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 1) := by have := W.hκ_pos; positivity
  have hpow : W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) = 2 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)) := by
    have hk1 : W.k_star - 1 = (W.k_star - 2) + 1 := by have := W.hk_ge_two; omega
    rw [hk1, pow_succ]; field_simp
  exact ⟨hΔ_pos, hfull.1, hfull.2.1, hr_le,
    by unfold m2ActiveCenter m2ActiveShiftIdx; linarith,
    by unfold m2ActiveCenter m2ActiveShiftIdx; linarith [hfull.1, hsec_z2], hball⟩

/-- Finite product probability space of all i.i.d. Rademacher initial weights across `L + 1` layers. -/
abbrev BareRandomEnsemble (k m d r_task : ℕ) : Type :=
  (Fin m → RadVec d) × (Fin (k + 1) → Fin m → RadVec m) × (Fin r_task → RadVec m)

/-- **Pure Data-Blind i.i.d. Centered Rademacher Initialization (`0` manual cone-seeding)**. -/
def barePureRandomInit (W : OrderKJetMotherWavelet) (z_2 σ_1 σ_hid σ_out : ℝ)
    {k m d r_task : ℕ} (ω : BareRandomEnsemble k m d r_task) :
    BareMultilayerRandomParam k m d r_task :=
  let W₁_0 := radMatrix m d σ_1 ω.1
  let Wh_0 := fun l : Fin (k + 1) => radMatrix m m σ_hid (ω.2.1 l)
  let Wo_0 := radMatrix r_task m σ_out ω.2.2
  { W₁ := W₁_0, b₁ := fun _ => z_2, W_hid := Wh_0
    b_hid := fun l i => z_2 - ∑ j : Fin m, Wh_0 l i j * W.σ z_2
    W_out := Wo_0, b_out := fun a => -∑ j : Fin m, Wo_0 a j * W.σ z_2 }

/-- Layer-by-layer forward hidden trace `h_0, ..., h_{k+1}` along `bareFullHiddenStack θ`. -/
def bareUpperTrace (W : OrderKJetMotherWavelet) {m : ℕ} :
    {k : ℕ} → (Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) →
      (Fin (k + 1) → Fin m → ℝ) → (Fin m → ℝ) → Fin (k + 2) → (Fin m → ℝ)
  | 0, W_hid, b_hid, h₁ =>
      Fin.cases h₁ (fun _ i => W.σ ((W_hid 0 *ᵥ h₁) i + b_hid 0 i))
  | _ + 1, W_hid, b_hid, h₁ =>
      Fin.cases h₁ (bareUpperTrace W (fun l => W_hid l.succ) (fun l => b_hid l.succ)
        (fun i => W.σ ((W_hid 0 *ᵥ h₁) i + b_hid 0 i)))

lemma bareUpperTrace_last_eq_evalM2Hidden (W : OrderKJetMotherWavelet) {m : ℕ} :
    ∀ {k : ℕ} (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ)
      (b_hid : Fin (k + 1) → Fin m → ℝ) (h₁ : Fin m → ℝ),
      bareUpperTrace W W_hid b_hid h₁ (Fin.last (k + 1)) =
        evalM2Hidden W.σ (bareUpperHiddenStack W_hid b_hid) h₁
  | 0, _, _, _ => rfl
  | _ + 1, W_hid, b_hid, h₁ =>
      bareUpperTrace_last_eq_evalM2Hidden W (fun l => W_hid l.succ) (fun l => b_hid l.succ)
        (fun i => W.σ ((W_hid 0 *ᵥ h₁) i + b_hid 0 i))

private lemma bareUpperTrace_zero (W : OrderKJetMotherWavelet) {m : ℕ} :
    ∀ {k : ℕ} (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ)
      (b_hid : Fin (k + 1) → Fin m → ℝ) (h₁ : Fin m → ℝ),
      bareUpperTrace W W_hid b_hid h₁ 0 = h₁
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

private lemma bareUpperTrace_step (W : OrderKJetMotherWavelet) {m k : ℕ}
    (W_hid : Fin (k + 2) → Matrix (Fin m) (Fin m) ℝ)
    (b_hid : Fin (k + 2) → Fin m → ℝ) (h₁ : Fin m → ℝ) (i : Fin (k + 2)) :
    bareUpperTrace W W_hid b_hid h₁ i.succ =
      bareUpperTrace W (fun l => W_hid l.succ) (fun l => b_hid l.succ)
        (fun j => W.σ ((W_hid 0 *ᵥ h₁) j + b_hid 0 j)) i := by
  simp only [bareUpperTrace, Fin.cases_succ]

lemma bareUpperTrace_succ (W : OrderKJetMotherWavelet) {m : ℕ} :
    ∀ {k : ℕ} (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ)
      (b_hid : Fin (k + 1) → Fin m → ℝ) (h₁ : Fin m → ℝ) (l : Fin (k + 1)),
      bareUpperTrace W W_hid b_hid h₁ l.succ = fun i =>
        W.σ ((W_hid l *ᵥ bareUpperTrace W W_hid b_hid h₁ l.castSucc) i + b_hid l i)
  | 0, _, _, _, l => by fin_cases l; rfl
  | _ + 1, W_hid, b_hid, h₁, l => by
      induction l using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, bareUpperTrace_zero, bareUpperTrace_step, bareUpperTrace_zero]
      | succ j =>
        rw [Fin.castSucc_succ, bareUpperTrace_step, bareUpperTrace_step]
        exact bareUpperTrace_succ W (fun r => W_hid r.succ) (fun r => b_hid r.succ)
          (fun i => W.σ ((W_hid 0 *ᵥ h₁) i + b_hid 0 i)) j

/-- Forward hidden trace of `θ` at input `x`. -/
def bareHiddenTrace (W : OrderKJetMotherWavelet) {k m d r_task : ℕ}
    (θ : BareMultilayerRandomParam k m d r_task) (x : Fin d → ℝ) :
    Fin (k + 2) → (Fin m → ℝ) :=
  bareUpperTrace W θ.W_hid θ.b_hid (fun i => W.σ ((θ.W₁ *ᵥ x) i + θ.b₁ i))

lemma bareHiddenTrace_zero (W : OrderKJetMotherWavelet) {k m d r_task : ℕ}
    (θ : BareMultilayerRandomParam k m d r_task) (x : Fin d → ℝ) :
    bareHiddenTrace W θ x 0 = fun i => W.σ ((θ.W₁ *ᵥ x) i + θ.b₁ i) :=
  bareUpperTrace_zero W θ.W_hid θ.b_hid _

/-- Nonzero sign `+1` (`0 ≤ x`) or `-1` (`x < 0`). -/
def signOfReal (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Random antipodal pair sign extracted purely from `θ_0`'s initial random weights. -/
def bareRandomPairSign {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (l : Fin (k + 2)) (a : Fin r_task) (q_blk : Fin K) : ℝ :=
  let idx := cohortEmb hKm (a, q_blk, true)
  if hlt : l.val < k + 1 then signOfReal (θ_0.W_hid ⟨l.val, hlt⟩ idx idx)
  else signOfReal (θ_0.W_out a idx)

lemma bareRandomPairSign_sq {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (l : Fin (k + 2)) (a : Fin r_task) (q_blk : Fin K) :
    (bareRandomPairSign hKm θ_0 l a q_blk) ^ 2 = 1 := by
  unfold bareRandomPairSign signOfReal; dsimp only; split_ifs <;> norm_num

/-- Antipodal-folded Rademacher feedback frame `s_{l, a} ∈ {-1, 0, +1}^m` extracted from `θ_0`. -/
def bareAntipodalFAFrame {k m d r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (l : Fin (k + 2)) (a : Fin r_task) (i : Fin m) : ℝ :=
  antipodalCohortVec hKm (bareRandomPairSign hKm θ_0 l) a i

/-- Projected odd forward wavelet contrast `c_proj(θ, l, a)`. -/
def bareCProjOf (W : OrderKJetMotherWavelet) {k m d r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m)
    (θ_0 : BareMultilayerRandomParam k m d r_task)
    (μ : Fin r_task → Fin d → ℝ)
    (θ : BareMultilayerRandomParam k m d r_task)
    (l : Fin (k + 2)) (a : Fin r_task) : ℝ :=
  (1 / (2 * (K : ℝ))) * ∑ i : Fin m, bareAntipodalFAFrame hKm θ_0 l a i *
    ((bareHiddenTrace W θ (μ a) l i - bareHiddenTrace W θ (-μ a) l i) / 2)

/-- Mean bipolar logistic Cross-Entropy residual `q(θ, a) ∈ (0, 1)`. -/
def bareQOf (W : OrderKJetMotherWavelet) {k m d r_task : ℕ}
    (μ : Fin r_task → Fin d → ℝ)
    (θ : BareMultilayerRandomParam k m d r_task) (a : Fin r_task) : ℝ :=
  (logisticResidual (bareChannelLogit W θ a (μ a)) +
   logisticResidual (-bareChannelLogit W θ a (-μ a))) / 2

/-- Valley-cohort indicator `(1` on `S_a`, `0` elsewhere`)`. -/
def cohortValleyInd {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (a : Fin r_task) (i : Fin m) : ℝ :=
  (antipodalCohortVec hKm (fun _ _ => (1 : ℝ)) a i) ^ 2

/-- Row-wise reference activation (`W.σ z_2` on bulk, `(h_pos a + h_neg a) / 2` on `S_a`). -/
def cohortRefVec (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m) (h_pos h_neg : Fin r_task → Fin m → ℝ)
    (i j : Fin m) : ℝ :=
  (1 - ∑ a : Fin r_task, cohortValleyInd hKm a i) * W.σ z_2 +
    ∑ a : Fin r_task, cohortValleyInd hKm a i * ((h_pos a j + h_neg a j) / 2)

/-- Forward-propagated hidden centering biases preserving bulk `W.σ z_2` and cohort midpoints. -/
def recenterUpperBiases (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m) :
    {k : ℕ} → (Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) →
      (Fin r_task → Fin m → ℝ) → (Fin r_task → Fin m → ℝ) → (Fin (k + 1) → Fin m → ℝ)
  | 0, W_hid, h_pos, h_neg =>
      fun _ i => z_2 - ∑ j : Fin m, W_hid 0 i j * cohortRefVec W z_2 hKm h_pos h_neg i j
  | _ + 1, W_hid, h_pos, h_neg =>
      let b0 : Fin m → ℝ := fun i =>
        z_2 - ∑ j : Fin m, W_hid 0 i j * cohortRefVec W z_2 hKm h_pos h_neg i j
      let h_pos' : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W_hid 0 *ᵥ h_pos a) i + b0 i)
      let h_neg' : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W_hid 0 *ᵥ h_neg a) i + b0 i)
      Fin.cases b0 (recenterUpperBiases W z_2 hKm (fun l => W_hid l.succ) h_pos' h_neg')

lemma recenterUpperBiases_eq (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m) :
    ∀ {k : ℕ} (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ)
      (h_pos h_neg : Fin r_task → Fin m → ℝ) (l : Fin (k + 1)) (i : Fin m),
      let b_hid := recenterUpperBiases W z_2 hKm W_hid h_pos h_neg
      b_hid l i = z_2 - ∑ j : Fin m, W_hid l i j *
        cohortRefVec W z_2 hKm
          (fun a => bareUpperTrace W W_hid b_hid (h_pos a) l.castSucc)
          (fun a => bareUpperTrace W W_hid b_hid (h_neg a) l.castSucc) i j
  | 0, _, _, _, l, _ => by fin_cases l; rfl
  | _ + 1, W_hid, h_pos, h_neg, l, i =>
      Fin.cases rfl (fun j => recenterUpperBiases_eq W z_2 hKm
        (fun r => W_hid r.succ)
        (fun a n => W.σ ((W_hid 0 *ᵥ h_pos a) n + _))
        (fun a n => W.σ ((W_hid 0 *ᵥ h_neg a) n + _)) j i) l

lemma cohortRefVec_cases (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m) (h_pos h_neg : Fin r_task → Fin m → ℝ) :
    (∀ {i : Fin m}, i ∉ cohortFinset hKm →
      ∀ j : Fin m, cohortRefVec W z_2 hKm h_pos h_neg i j = W.σ z_2) ∧
    (∀ (a : Fin r_task) (q_blk : Fin K) (b : Bool) (j : Fin m),
      cohortRefVec W z_2 hKm h_pos h_neg (cohortEmb hKm (a, q_blk, b)) j =
        (h_pos a j + h_neg a j) / 2) := by
  refine ⟨fun {i} hi j => ?_, fun a q_blk b j => ?_⟩
  · have h0 : ∀ a : Fin r_task, cohortValleyInd hKm a i = 0 := fun a => by
      unfold cohortValleyInd; rw [antipodalCohortVec_eq_zero_of_not_mem hKm _ a hi]; norm_num
    simp [cohortRefVec, h0]
  · have hind : ∀ a' : Fin r_task,
        cohortValleyInd hKm a' (cohortEmb hKm (a, q_blk, b)) = if a = a' then 1 else 0 :=
      fun a' => by
        unfold cohortValleyInd; rw [antipodalCohortVec_apply_emb]
        by_cases h : a = a' <;> [ (subst h; cases b <;> norm_num); simp [h] ]
    simp [cohortRefVec, hind]

/-- Simultaneous all-layer (`1 .. L + 1`) Feedback-Aligned discrete-jet Cross-Entropy SGD step. -/
def bareRandomFACESGDStep (W : OrderKJetMotherWavelet) (z_2 ε_goal : ℝ) {k m d r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m) (μ : Fin r_task → Fin d → ℝ) (η : ℝ)
    (θ_0 θ : BareMultilayerRandomParam k m d r_task) :
    BareMultilayerRandomParam k m d r_task :=
  let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
  let c_proj := bareCProjOf W hKm θ_0 μ θ
  let q := bareQOf W μ θ
  let W₁' : Matrix (Fin m) (Fin d) ℝ :=
    θ.W₁ + ∑ a : Fin r_task,
      (if c_proj 0 a < (3 / 4) * Δ_star then η * q a * symSecant W.σ W.h z_2 else 0) •
        Matrix.of (fun i j => bareAntipodalFAFrame hKm θ_0 0 a i * μ a j)
  let W_hid' : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ := fun l =>
    θ.W_hid l + ∑ a : Fin r_task,
      (if (∀ j : Fin (k + 2), j ≤ l.castSucc → (3 / 4) * Δ_star ≤ c_proj j a) ∧
          c_proj l.succ a < (3 / 4) * Δ_star then
        (η / (2 * (K : ℝ))) * q a * symSecant W.σ W.h z_2 * c_proj l.castSucc a
       else 0) •
        Matrix.of (fun i j =>
          bareAntipodalFAFrame hKm θ_0 l.succ a i * bareAntipodalFAFrame hKm θ_0 l.castSucc a j)
  let h1_pos' : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W₁' *ᵥ μ a) i + z_2)
  let h1_neg' : Fin r_task → Fin m → ℝ := fun a i => W.σ ((W₁' *ᵥ (-μ a)) i + z_2)
  let b_hid' := recenterUpperBiases W z_2 hKm W_hid' h1_pos' h1_neg'
  let top := Fin.last (k + 1)
  let W_out' : Matrix (Fin r_task) (Fin m) ℝ := Matrix.of fun a j =>
    θ.W_out a j +
      (if (∀ j' : Fin (k + 2), (3 / 4) * Δ_star ≤ c_proj j' a) ∧
          ε_goal / 2 < binaryLogisticLoss (bareChannelLogit W θ a (μ a))
            (bareChannelLogit W θ a (-μ a)) then
        (η / (2 * (K : ℝ))) * q a * c_proj top a * bareAntipodalFAFrame hKm θ_0 top a j
       else 0)
  let θ_mid : BareMultilayerRandomParam k m d r_task :=
    { W₁ := W₁', b₁ := fun _ => z_2, W_hid := W_hid', b_hid := b_hid', W_out := W_out', b_out := 0 }
  let b_out' : Fin r_task → ℝ := fun a =>
    -(1 / 2) * ∑ j : Fin m, W_out' a j *
      (bareHiddenTrace W θ_mid (μ a) top j + bareHiddenTrace W θ_mid (-μ a) top j)
  { θ_mid with b_out := b_out' }

/-- Concrete `Nat`-recursive simultaneous all-layer Cross-Entropy SGD trajectory from `θ_0`. -/
def bareRandomFACESGDTraj (W : OrderKJetMotherWavelet) (z_2 ε_goal : ℝ) {k m d r_task K : ℕ}
    (hKm : r_task * (K * 2) ≤ m) (μ : Fin r_task → Fin d → ℝ) (η : ℝ)
    (θ_0 : BareMultilayerRandomParam k m d r_task) :
    ℕ → BareMultilayerRandomParam k m d r_task
  | 0 => θ_0
  | t + 1 =>
      bareRandomFACESGDStep W z_2 ε_goal hKm μ η θ_0
        (bareRandomFACESGDTraj W z_2 ε_goal hKm μ η θ_0 t)

/-- Moderate polynomial/logarithmic width threshold `O(r_task / ρ_out + log((k + 1) / δ))`. -/
def bareCriticalWidth (k r_task : ℕ) (ρ_out δ : ℝ) : ℕ :=
  max (Nat.ceil (8 * (r_task : ℝ) / ρ_out))
      (Nat.ceil (Real.log (2 * ((k : ℝ) + 1) / δ))) + 1

/-- Layerwise `(T, m, N, δ, ε_goal)`-free hidden RMS deviation budget. -/
def bareLayerRMSBound (W : OrderKJetMotherWavelet) (r_task : ℕ)
    (R_mu σ_1 ρ_out c_lr : ℝ) : ℕ → ℝ
  | 0 => W.L_σ * ((W.h / R_mu ^ 2 + c_lr * W.L_σ) * R_mu ^ 2 + σ_1 * R_mu)
  | n + 1 =>
      let B := bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
      let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
      let C_p := 2 * Real.sqrt ((r_task : ℝ) / ρ_out) * B
      let γ_c := 4 * W.h / (3 * Δ_star) + c_lr * W.L_σ * C_p
      W.L_σ * (Real.sqrt (1 + 4 * (r_task : ℝ)) * B + 2 * γ_c * C_p)

/-- `(T, m, N, δ, ε_goal)`-free hidden-layer scale ceiling. -/
def bareHiddenScaleCap (W : OrderKJetMotherWavelet) (k r_task : ℕ)
    (R_mu σ_1 ρ_out c_lr : ℝ) : ℝ :=
  let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
  let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  let B_tot := ∑ n ∈ Finset.range (k + 2), bareLayerRMSBound W r_task R_mu σ_1 ρ_out c_lr n
  min (1 / 10)
    (min (Δ_star / (80 * W.L_σ * B_tot * Real.sqrt ((r_task : ℝ) / ρ_out)))
         (r_act * Real.sqrt (ρ_out / 2) / (10 * B_tot)))

/-- High-probability initial random-matrix event `Ω_good` on `BareRandomEnsemble`. -/
def bareRandomGoodEvent {k m d r_task : ℕ} (σ_hid : ℝ)
    (ω : BareRandomEnsemble k m d r_task) : Prop :=
  ∀ l : Fin (k + 1),
    (∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ_hid (ω.2.1 l) *ᵥ u) ≤ 10 * σ_hid * vecNorm u) ∧
    (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ_hid (ω.2.1 l))ᵀ *ᵥ v) ≤ 10 * σ_hid * vecNorm v)

end
end Paper.Library.BareRandomInit.Trajectory.BareRandomModel
