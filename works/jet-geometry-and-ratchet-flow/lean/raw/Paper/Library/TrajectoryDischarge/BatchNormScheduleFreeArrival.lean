module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic
public import Paper.Library.MultilayerSGD.BatchNormGaugePinning
public import Paper.Library.UnifiedClosure.JetBaseSimplicityClosure
public import Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
/-! # `Paper.Library.TrajectoryDischarge.BatchNormScheduleFreeArrival` — Schedule-Free BatchNorm Primitives
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens, `0` free sequence
premises) reusable trajectory, Euler radial-orthogonality, active-shell spherical gradient floor,
two-sided `Θ(T^{-1/2})` cooling bracket, and post-cooling telescoping lemmas for `bnTraj`. -/
@[expose] public section
namespace Paper.Library.TrajectoryDischarge.BatchNormScheduleFreeArrival
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Matrix
open scoped BigOperators Matrix
open Paper.Library.MultilayerSGD.MultilayerJetBundle
open Paper.Library.MultilayerSGD.BatchNormGaugePinning
open Paper.Library.UnifiedClosure.JetBaseSimplicityClosure
open Paper.Library.SelfAlignmentClosure.ActiveLaplacianSchurCoercivity
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Explicit `Nat`-Recursive Trajectory & `0`-Homogeneous Euler Orthogonality -/
/-- Explicit `Nat`-recursive BatchNorm SGD trajectory from `w₀` at fixed learning rate `η`. -/
def bnTraj {d : ℕ} (η : ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) (w₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => w₀
  | t + 1 => fun j => bnTraj η grad w₀ t j - η * grad (bnTraj η grad w₀ t) j
/-- Unit-sphere radial projection `w / √(‖w‖₂²)`. -/
def sphUnit {d : ℕ} (w : Fin d → ℝ) : Fin d → ℝ := fun j => (Real.sqrt (vecSqNorm w))⁻¹ * w j
/-- Base-space Cross-Entropy parameter gradient `J_w^* R(Φ(w), y)`. -/
def bnCEGrad {d b C : ℕ} (Φ : (Fin d → ℝ) → LogitSpace b C)
    (Jstar : (Fin d → ℝ) → (LogitSpace b C →ₗ[ℝ] (Fin d → ℝ)))
    (y : Fin b → Fin C) (w : Fin d → ℝ) : Fin d → ℝ :=
  Jstar w (baseResidual (logitProb (Φ w)) y)

/-- **`0`-Homogeneous Euler Radial Orthogonality & Spherical Gradient Identity**. -/
theorem euler_radial_orthogonality_and_spherical_grad {d b C : ℕ}
    (J J_sph : (Fin d → ℝ) → ((Fin d → ℝ) →ₗ[ℝ] LogitSpace b C))
    (Jstar Jstar_sph : (Fin d → ℝ) → (LogitSpace b C →ₗ[ℝ] (Fin d → ℝ)))
    (w : Fin d → ℝ) (R : LogitSpace b C) (hw_pos : 0 < vecSqNorm w) (hJ_rad : J w w = 0)
    (hJ_hom : ∀ v : Fin d → ℝ, J w v = (Real.sqrt (vecSqNorm w))⁻¹ • J_sph (sphUnit w) v)
    (hadj : ∀ (v : Fin d → ℝ) (W : LogitSpace b C), baseInner (J w v) W = vecDot v (Jstar w W))
    (hadj_sph : ∀ (v : Fin d → ℝ) (W : LogitSpace b C),
      baseInner (J_sph (sphUnit w) v) W = vecDot v (Jstar_sph (sphUnit w) W)) :
    let g := Jstar w R; let g_tilde := Jstar_sph (sphUnit w) R
    vecDot w g = 0 ∧ g = (fun j => (Real.sqrt (vecSqNorm w))⁻¹ * g_tilde j) ∧
      vecSqNorm w * vecSqNorm g = vecSqNorm g_tilde := by
  intro g g_tilde
  have horth : vecDot w g = 0 := by rw [← hadj w R, hJ_rad]; simp [baseInner]
  have hdot : ∀ v : Fin d → ℝ, vecDot v g = vecDot v (fun j => (Real.sqrt (vecSqNorm w))⁻¹ * g_tilde j) :=
    fun v => by rw [← hadj v R, hJ_hom v, baseInner_comm, baseInner_smul_right, baseInner_comm,
      hadj_sph v R, vecDot_smul_right]
  have hg_eq : g = fun j => (Real.sqrt (vecSqNorm w))⁻¹ * g_tilde j := by
    set dv : Fin d → ℝ := fun j => g j - (Real.sqrt (vecSqNorm w))⁻¹ * g_tilde j
    have hd0 : vecSqNorm dv = 0 := by
      have hself : vecSqNorm dv = vecDot dv dv := by unfold vecSqNorm vecDot; simp_rw [sq]
      have hsub : vecDot dv dv = vecDot dv g - vecDot dv (fun j => (Real.sqrt (vecSqNorm w))⁻¹ * g_tilde j) := by
        unfold vecDot dv; simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith [hself, hsub, hdot dv]
    ext j
    have hdj := sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun i _ => sq_nonneg (dv i)) (Finset.mem_univ j)).trans hd0.le) (sq_nonneg _))
    dsimp [dv] at hdj; linarith
  exact ⟨horth, hg_eq, by rw [hg_eq, vecSqNorm_smul, inv_pow, Real.sq_sqrt hw_pos.le]; field_simp [hw_pos.ne']⟩

/-! ## Section 2 — Active-Shell Cross-Entropy Spherical Gradient Floor & Ceiling -/
/-- Discharged spherical gradient squared floor on an `r_task`-dimensional active Laplacian shell. -/
def activeSphericalGradFloorSq (b C : ℕ) (μ_act θ_leak ε_tail ε_goal : ℝ) : ℝ :=
  (1 - θ_leak) ^ 2 * μ_act *
    (((C : ℝ) / ((b : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2 - ε_tail)

/-- **Active-Shell Cross-Entropy Spherical Gradient Floor & Ceiling Discharge**. -/
theorem active_shell_ce_spherical_grad_floor {d b m r_task C : ℕ}
    (hb : 1 ≤ b) (hC : 2 ≤ C) (Φ : (Fin d → ℝ) → LogitSpace b C)
    (J_sph : (Fin d → ℝ) → ((Fin d → ℝ) →ₗ[ℝ] LogitSpace b C))
    (Jstar_sph : (Fin d → ℝ) → (LogitSpace b C →ₗ[ℝ] (Fin d → ℝ)))
    (U : Matrix (Fin b) (Fin r_task) ℝ) (H : Matrix (Fin b) (Fin m) ℝ)
    (y : Fin b → Fin C) (w : Fin d → ℝ) {ε_goal μ_act ε_tail δ_leak θ_leak Λ₁_tilde : ℝ}
    (hε : 0 < ε_goal) (hloss : ε_goal ≤ empiricalCELoss (Φ w) y)
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1) (hΛ1 : 0 ≤ Λ₁_tilde)
    (hadj_sph : ∀ (v : Fin d → ℝ) (W : LogitSpace b C),
      baseInner (J_sph (sphUnit w) v) W = vecDot v (Jstar_sph (sphUnit w) W))
    (hop_sph : ∀ v : Fin d → ℝ, baseNormSq (J_sph (sphUnit w) v) ≤ Λ₁_tilde * vecSqNorm v)
    (hCoerc : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v))
    (hLeak : ∀ Z : Matrix (Fin b) (Fin C) ℝ, frobSq ((H - U * (Uᵀ * H))ᵀ * Z) ≤ δ_leak ^ 2 * frobSq Z)
    (hTail : frobSq (Matrix.of (baseResidual (logitProb (Φ w)) y) -
      U * (Uᵀ * Matrix.of (baseResidual (logitProb (Φ w)) y))) ≤ ε_tail)
    (hGap : ε_tail < ((C : ℝ) / ((b : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2)
    (hLeakCap : δ_leak ^ 2 * ε_tail ≤ θ_leak ^ 2 * (μ_act *
      (((C : ℝ) / ((b : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2 - ε_tail)))
    (hDom : frobSq (Hᵀ * Matrix.of (baseResidual (logitProb (Φ w)) y)) ≤
      vecSqNorm (Jstar_sph (sphUnit w) (baseResidual (logitProb (Φ w)) y))) :
    let g_tilde := Jstar_sph (sphUnit w) (baseResidual (logitProb (Φ w)) y)
    let g_min_sq := activeSphericalGradFloorSq b C μ_act θ_leak ε_tail ε_goal
    0 < g_min_sq ∧ g_min_sq ≤ vecSqNorm g_tilde ∧ vecSqNorm g_tilde ≤ (2 * Λ₁_tilde) / (b : ℝ) := by
  intro g_tilde g_min_sq; set R := baseResidual (logitProb (Φ w)) y
  obtain ⟨_, _, hR_lo, hR_hi⟩ := base_residual_frobenius_floor_of_loss_gt hb hC
    (logitProb (Φ w)) y (logitProb_pos (by omega) (Φ w)) (logitProb_sum_one (by omega) (Φ w)) hε hloss
  have hfloor : g_min_sq ≤ frobSq (Hᵀ * Matrix.of R) :=
    (active_shell_coercivity_gradient_floor U H (Matrix.of R) hU hμ.le hCoerc
      (by simpa [frobSq, baseNormSq] using hR_lo) hTail).2.2.2 hθ0 hθ1.le hLeak hLeakCap
  have hub : vecSqNorm g_tilde ≤ (2 * Λ₁_tilde) / (b : ℝ) := by
    rcases eq_or_lt_of_le (vecSqNorm_nonneg g_tilde) with h0 | hpos
    · rw [← h0]; positivity
    · have hpair : vecSqNorm g_tilde = baseInner (J_sph (sphUnit w) g_tilde) R := by
        rw [hadj_sph]; unfold vecSqNorm vecDot; simp_rw [sq]; rfl
      have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_baseInner_le (J_sph (sphUnit w) g_tilde) R) 2
      rw [← hpair, sq_abs, mul_pow, sq_baseNorm, sq_baseNorm] at hcs
      have hsq : vecSqNorm g_tilde * vecSqNorm g_tilde ≤ ((2 * Λ₁_tilde) / (b : ℝ)) * vecSqNorm g_tilde :=
        ((sq (vecSqNorm g_tilde)).symm.le.trans hcs).trans
          ((mul_le_mul (hop_sph g_tilde) hR_hi (baseNormSq_nonneg R) (mul_nonneg hΛ1 hpos.le)).trans_eq (by ring))
      exact le_of_mul_le_mul_right hsq hpos
  exact ⟨mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) hμ) (sub_pos.mpr hGap), hfloor.trans hDom, hub⟩

/-! ## Section 3 — Two-Sided `Θ(T^{-1/2})` Active-Window Cooling Bracket -/
/-- Upper quartic-norm increment rate `C_up = 2 η² g̃_max² + η⁴ g̃_max⁴ / u₀²`. -/
def bnCoolingCup (η g_max_sq u₀ : ℝ) : ℝ := 2 * η ^ 2 * g_max_sq + (η ^ 4 * g_max_sq ^ 2) / u₀ ^ 2

lemma bnTraj_norm_mono_and_upper {d : ℕ} (η : ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ))
    (w₀ : Fin d → ℝ) {g_max_sq : ℝ} (hu₀ : 0 < vecSqNorm w₀) (_hg_max : 0 ≤ g_max_sq)
    (horth : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecDot w (grad w) = 0)
    (hceil : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm w * vecSqNorm (grad w) ≤ g_max_sq) :
    ∀ t : ℕ, vecSqNorm w₀ ≤ vecSqNorm (bnTraj η grad w₀ t) ∧
      (vecSqNorm (bnTraj η grad w₀ t)) ^ 2 ≤
        (vecSqNorm w₀) ^ 2 + (t : ℝ) * bnCoolingCup η g_max_sq (vecSqNorm w₀) := fun t => by
  induction t with
  | zero => simp [bnTraj]
  | succ t ih =>
    set wt := bnTraj η grad w₀ t; set u₀ := vecSqNorm w₀; set ut := vecSqNorm wt
    have hut : 0 < ut := lt_of_lt_of_le hu₀ ih.1
    have hstep : vecSqNorm (bnTraj η grad w₀ (t + 1)) = ut + η ^ 2 * vecSqNorm (grad wt) := by
      simpa [bnTraj, wt, ut] using vecSqNorm_orth_comb wt (grad wt) 1 η (horth wt hut)
    have hgt_le : vecSqNorm (grad wt) ≤ g_max_sq / u₀ :=
      ((le_div_iff₀ hut).mpr (by rw [mul_comm]; exact hceil wt hut)).trans
        (div_le_div_of_nonneg_left (le_trans (mul_nonneg hut.le (vecSqNorm_nonneg _)) (hceil wt hut)) hu₀ ih.1)
    have hgt_sq : (vecSqNorm (grad wt)) ^ 2 ≤ g_max_sq ^ 2 / u₀ ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (vecSqNorm_nonneg _) hgt_le 2
    refine ⟨by rw [hstep]; linarith [ih.1, mul_nonneg (sq_nonneg η) (vecSqNorm_nonneg (grad wt))], ?_⟩
    have ht1 := mul_le_mul_of_nonneg_left (hceil wt hut) (by positivity : 0 ≤ 2 * η ^ 2)
    have ht2 : η ^ 4 * (vecSqNorm (grad wt)) ^ 2 ≤ (η ^ 4 * g_max_sq ^ 2) / u₀ ^ 2 := by
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hgt_sq (by positivity : 0 ≤ η ^ 4)
    rw [hstep, show (ut + η ^ 2 * vecSqNorm (grad wt)) ^ 2 =
      ut ^ 2 + 2 * η ^ 2 * (ut * vecSqNorm (grad wt)) + η ^ 4 * (vecSqNorm (grad wt)) ^ 2 by ring,
      show ((t + 1 : ℕ) : ℝ) * bnCoolingCup η g_max_sq u₀ =
        (t : ℝ) * bnCoolingCup η g_max_sq u₀ + bnCoolingCup η g_max_sq u₀ by push_cast; ring]
    dsimp [bnCoolingCup] at *; linarith [ih.2]

/-- **Two-Sided `Θ(T^{-1/2})` Active-Window Cooling Dichotomy**. -/
theorem batchnorm_active_window_two_sided_cooling_dichotomy {d : ℕ}
    (loss : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) (w₀ : Fin d → ℝ)
    (T : ℕ) {η ε_goal g_min_sq g_max_sq : ℝ}
    (hu₀ : 0 < vecSqNorm w₀) (_hη : 0 < η) (_hg_min : 0 < g_min_sq) (hg_max : 0 ≤ g_max_sq)
    (horth : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecDot w (grad w) = 0)
    (hceil : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm w * vecSqNorm (grad w) ≤ g_max_sq)
    (hfloor : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → ε_goal < loss w →
      g_min_sq ≤ vecSqNorm w * vecSqNorm (grad w)) :
    let u₀ := vecSqNorm w₀; let C_up := bnCoolingCup η g_max_sq u₀
    (∃ t ≤ T, loss (bnTraj η grad w₀ t) ≤ ε_goal) ∨
      ((∀ t < T, ε_goal < loss (bnTraj η grad w₀ t)) ∧
        Real.sqrt (u₀ ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_min_sq) ≤ vecSqNorm (bnTraj η grad w₀ T) ∧
        vecSqNorm (bnTraj η grad w₀ T) ≤ Real.sqrt (u₀ ^ 2 + (T : ℝ) * C_up)) := by
  intro u₀ C_up; by_cases hex : ∃ t ≤ T, loss (bnTraj η grad w₀ t) ≤ ε_goal
  · exact Or.inl hex
  · right; push Not at hex
    have hall := bnTraj_norm_mono_and_upper η grad w₀ hu₀ hg_max horth hceil
    have hlb_sq := trajectory_spherical_norm_sq_growth T (bnTraj η grad w₀)
      (fun t => grad (bnTraj η grad w₀ t)) (fun _ _ _ => rfl)
      (fun t _ => horth _ (lt_of_lt_of_le hu₀ (hall t).1))
      (fun t ht => hfloor _ (lt_of_lt_of_le hu₀ (hall t).1) (hex t ht.le))
    exact ⟨fun t ht => hex t ht.le,
      (Real.sqrt_le_sqrt hlb_sq).trans_eq (Real.sqrt_sq (vecSqNorm_nonneg _)),
      by rw [← Real.sqrt_sq (vecSqNorm_nonneg (bnTraj η grad w₀ T))]; exact Real.sqrt_le_sqrt (hall T).2⟩

/-! ## Section 4 — Telescoping Horizon & One-Step CE Descent Helpers -/
/-- Limit-free rational square-root telescoping bound `(2 / C_up) * (√(a + C_up) - √a) ≤ 1 / √a`. -/
theorem inv_sqrt_ge_two_div_mul_sqrt_diff {a C_up : ℝ} (ha : 0 < a) (hC : 0 < C_up) :
    (2 / C_up) * (Real.sqrt (a + C_up) - Real.sqrt a) ≤ 1 / Real.sqrt a := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hle : Real.sqrt a ≤ Real.sqrt (a + C_up) := Real.sqrt_le_sqrt (by linarith)
  have hsum : 0 < Real.sqrt (a + C_up) + Real.sqrt a := by linarith
  rw [sqrt_sub_sqrt_eq_div (by linarith) ha.le hsum, add_sub_cancel_left]
  calc (2 / C_up) * (C_up / (Real.sqrt (a + C_up) + Real.sqrt a))
      = 2 / (Real.sqrt (a + C_up) + Real.sqrt a) := by field_simp [hC.ne', hsum.ne']
    _ ≤ 2 / (2 * Real.sqrt a) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    _ = 1 / Real.sqrt a := by field_simp [hsa.ne']

/-- Number of post-cooling active steps needed to arrive at `ε_goal`. -/
def bnPostCoolingSteps (η u₀ g_min_sq g_max_sq L_cool ε_goal : ℝ) (T_cool : ℕ) : ℕ :=
  let C_up := bnCoolingCup η g_max_sq u₀
  let a_cool := u₀ ^ 2 + (T_cool : ℝ) * C_up
  Nat.ceil (((Real.sqrt a_cool + (C_up / (η * g_min_sq)) * max (L_cool - ε_goal) 0) ^ 2 - a_cool) / C_up) + 1

/-- Explicit finite arrival horizon `T_*(ε_goal)` after cooling step `T_cool`. -/
def bnArrivalHorizon (η u₀ g_min_sq g_max_sq L_cool ε_goal : ℝ) (T_cool : ℕ) : ℕ :=
  T_cool + bnPostCoolingSteps η u₀ g_min_sq g_max_sq L_cool ε_goal T_cool

lemma euclid_one_step_ce_descent {d b C : ℕ} (hb : 1 ≤ b) (hC : 2 ≤ C)
    (Φ : (Fin d → ℝ) → LogitSpace b C) (J : (Fin d → ℝ) → ((Fin d → ℝ) →ₗ[ℝ] LogitSpace b C))
    (Jstar : (Fin d → ℝ) → (LogitSpace b C →ₗ[ℝ] (Fin d → ℝ))) (y : Fin b → Fin C) (w : Fin d → ℝ)
    {η Λ₁ K₂ : ℝ} (hη : 0 < η) (hΛ1 : 0 ≤ Λ₁) (hK2 : 0 ≤ K₂)
    (hadj : ∀ (v : Fin d → ℝ) (W : LogitSpace b C), baseInner (J w v) W = vecDot v (Jstar w W))
    (hop : ∀ u : Fin d → ℝ, baseNormSq (J w u) ≤ Λ₁ * vecSqNorm u)
    (hstep_lin : η * Λ₁ ≤ (b : ℝ) / 8) (hstep_curv : η * K₂ * Real.sqrt (2 / (b : ℝ)) ≤ 1 / 2)
    (hdef : baseNorm (Φ (fun j => w j - η * bnCEGrad Φ Jstar y w j) - Φ w -
      η • J w (-(bnCEGrad Φ Jstar y w))) ≤ (1 / 2) * K₂ * η ^ 2 * vecSqNorm (bnCEGrad Φ Jstar y w)) :
    empiricalCELoss (Φ (fun j => w j - η * bnCEGrad Φ Jstar y w j)) y - empiricalCELoss (Φ w) y ≤
      -(η / 2) * vecSqNorm (bnCEGrad Φ Jstar y w) := by
  let eqv : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := WithLp.ofLp, invFun := WithLp.toLp 2,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hnsq : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = vecSqNorm (eqv x) := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]; rfl
  have hinn : ∀ x z : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x z = vecDot (eqv x) (eqv z) := fun x z => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let ΦE : EuclideanSpace ℝ (Fin d) → LogitSpace b C := fun x => Φ (eqv x)
  let JE : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] LogitSpace b C) :=
    fun x => (J (eqv x)).comp eqv.toLinearMap
  let JstarE : EuclideanSpace ℝ (Fin d) → (LogitSpace b C →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x => eqv.symm.toLinearMap.comp (Jstar (eqv x))
  let θ : EuclideanSpace ℝ (Fin d) := eqv.symm w; have hθ : eqv θ = w := rfl
  have hadjE : IsJetAdjoint JE JstarE θ := fun v W => by
    dsimp [JE, JstarE]; rw [hinn, hθ, eqv.apply_symm_apply, hadj (eqv v) W]
  have hopE : ∀ u : EuclideanSpace ℝ (Fin d), baseNormSq (JE θ u) ≤ Λ₁ * ‖u‖ ^ 2 := fun u => by
    rw [hnsq]; dsimp [JE]; rw [hθ]; exact hop (eqv u)
  have hv_eq : eqv (θ + η • (-(JstarE θ (baseResidual (logitProb (ΦE θ)) y)))) =
      fun j => w j - η * bnCEGrad Φ Jstar y w j := by
    ext j; simp [ΦE, JstarE, hθ, bnCEGrad, map_add, map_smul, map_neg, sub_eq_add_neg]
  have hv_norm : ‖-(JstarE θ (baseResidual (logitProb (ΦE θ)) y))‖ ^ 2 = vecSqNorm (bnCEGrad Φ Jstar y w) := by
    rw [norm_neg, hnsq]; simp [JstarE, ΦE, hθ, bnCEGrad]
  have hdefE : baseNorm (discreteTwoJetDefect ΦE JE θ η (-(JstarE θ (baseResidual (logitProb (ΦE θ)) y)))) ≤
      (1 / 2) * K₂ * η ^ 2 * ‖-(JstarE θ (baseResidual (logitProb (ΦE θ)) y))‖ ^ 2 := by
    rw [hv_norm]; convert hdef using 2
    have hneg_eq : eqv (-(JstarE θ (baseResidual (logitProb (ΦE θ)) y))) = -bnCEGrad Φ Jstar y w := by
      ext j; simp [JstarE, ΦE, hθ, bnCEGrad, map_neg]
    change Φ (eqv (θ + η • (-(JstarE θ (baseResidual (logitProb (ΦE θ)) y))))) - Φ (eqv θ) -
      η • J (eqv θ) (eqv (-(JstarE θ (baseResidual (logitProb (ΦE θ)) y)))) = _
    rw [hv_eq, hθ, hneg_eq]
  have hdesc := base_space_one_step_descent hb hC ΦE JE JstarE y θ hη hΛ1 hK2 hadjE hopE hstep_lin hstep_curv hdefE
  dsimp only at hdesc; rw [jetMetric1_quad_eq_norm_sq hadjE, ← norm_neg, hv_norm] at hdesc
  have hfn : ΦE (θ + η • -(JstarE θ (baseResidual (logitProb (ΦE θ)) y))) =
      Φ (fun j => w j - η * bnCEGrad Φ Jstar y w j) := congrArg Φ hv_eq
  have hfc : ΦE θ = Φ w := congrArg Φ hθ
  rwa [hfn, hfc] at hdesc

lemma post_cooling_telescoping_contradiction {d : ℕ}
    (loss : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) (w₀ : Fin d → ℝ) (T_cool : ℕ)
    {η g_min_sq g_max_sq L_cool ε_lb u_cool : ℝ}
    (hu₀ : 0 < vecSqNorm w₀) (hη : 0 < η) (hg_min : 0 < g_min_sq) (hg_le : g_min_sq ≤ g_max_sq)
    (hu_cool_nn : 0 ≤ u_cool)
    (horth : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecDot w (grad w) = 0)
    (hceil : ∀ w : Fin d → ℝ, 0 < vecSqNorm w → vecSqNorm w * vecSqNorm (grad w) ≤ g_max_sq)
    (hcool_step : u_cool ^ 2 ≤ (vecSqNorm w₀) ^ 2 + 2 * (T_cool : ℝ) * η ^ 2 * g_min_sq)
    (hL_cool : loss (bnTraj η grad w₀ T_cool) ≤ L_cool)
    (hact_floor : ∀ t ≤ bnArrivalHorizon η (vecSqNorm w₀) g_min_sq g_max_sq L_cool ε_lb T_cool,
      g_min_sq ≤ vecSqNorm (bnTraj η grad w₀ t) * vecSqNorm (grad (bnTraj η grad w₀ t)))
    (hloss_lb : ε_lb < loss (bnTraj η grad w₀
      (bnArrivalHorizon η (vecSqNorm w₀) g_min_sq g_max_sq L_cool ε_lb T_cool)))
    (hdesc : ∀ t : ℕ, T_cool ≤ t →
      t < bnArrivalHorizon η (vecSqNorm w₀) g_min_sq g_max_sq L_cool ε_lb T_cool →
      u_cool ≤ vecSqNorm (bnTraj η grad w₀ t) →
      loss (bnTraj η grad w₀ (t + 1)) - loss (bnTraj η grad w₀ t) ≤
        -(η / 2) * vecSqNorm (grad (bnTraj η grad w₀ t))) : False := by
  set u₀ := vecSqNorm w₀; set C_up := bnCoolingCup η g_max_sq u₀
  set K_steps := bnPostCoolingSteps η u₀ g_min_sq g_max_sq L_cool ε_lb T_cool
  set T_star := bnArrivalHorizon η u₀ g_min_sq g_max_sq L_cool ε_lb T_cool
  have hTK : T_cool + K_steps = T_star := rfl
  have hC_pos : 0 < C_up := by have := lt_of_lt_of_le hg_min hg_le; dsimp [C_up, bnCoolingCup]; positivity
  have hall := bnTraj_norm_mono_and_upper η grad w₀ hu₀ (lt_of_lt_of_le hg_min hg_le).le horth hceil
  let a : ℕ → ℝ := fun t => u₀ ^ 2 + (t : ℝ) * C_up
  have hstep_drop : ∀ k < K_steps,
      ((η * g_min_sq) / C_up) * (Real.sqrt (a (T_cool + (k + 1))) - Real.sqrt (a (T_cool + k))) ≤
        loss (bnTraj η grad w₀ (T_cool + k)) - loss (bnTraj η grad w₀ (T_cool + (k + 1))) := fun k hk => by
    set t := T_cool + k
    have ht_lt : t < T_star := by rw [← hTK]; exact Nat.add_lt_add_left hk T_cool
    have hlb_sq := trajectory_spherical_norm_sq_growth t (bnTraj η grad w₀)
      (fun s => grad (bnTraj η grad w₀ s)) (fun _ _ _ => rfl)
      (fun s _ => horth _ (lt_of_lt_of_le hu₀ (hall s).1)) (fun s hs => hact_floor s (hs.trans ht_lt).le)
    simp only [bnTraj] at hlb_sq
    have hcool_t : u_cool ≤ vecSqNorm (bnTraj η grad w₀ t) := by
      have hle_t : (T_cool : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.le_add_right T_cool k)
      have h2nn : 0 ≤ 2 * η ^ 2 * g_min_sq := by positivity
      have hsq : u_cool ^ 2 ≤ vecSqNorm (bnTraj η grad w₀ t) ^ 2 := by
        have hm : 2 * (T_cool : ℝ) * η ^ 2 * g_min_sq ≤ 2 * (t : ℝ) * η ^ 2 * g_min_sq := by nlinarith
        dsimp [u₀] at hcool_step; linarith
      exact (Real.sqrt_sq hu_cool_nn).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecSqNorm_nonneg _)))
    have hut_pos : 0 < vecSqNorm (bnTraj η grad w₀ t) := lt_of_lt_of_le hu₀ (hall t).1
    have hut_ub : vecSqNorm (bnTraj η grad w₀ t) ≤ Real.sqrt (a t) := by
      rw [← Real.sqrt_sq hut_pos.le]; exact Real.sqrt_le_sqrt (hall t).2
    have hg_lb : g_min_sq / Real.sqrt (a t) ≤ vecSqNorm (grad (bnTraj η grad w₀ t)) :=
      (div_le_div_of_nonneg_left hg_min.le hut_pos hut_ub).trans
        ((div_le_iff₀ hut_pos).mpr (by rw [mul_comm]; exact hact_floor t ht_lt.le))
    have hrat := inv_sqrt_ge_two_div_mul_sqrt_diff (by dsimp [a]; positivity : 0 < a t) hC_pos
    rw [← show a (t + 1) = a t + C_up by dsimp [a]; push_cast; ring] at hrat
    have hm1 := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ (η * g_min_sq) / 2)
    have hm2 := mul_le_mul_of_nonneg_left hg_lb (by positivity : 0 ≤ η / 2)
    rw [show ((η * g_min_sq) / 2) * ((2 / C_up) * (Real.sqrt (a (t + 1)) - Real.sqrt (a t))) =
      ((η * g_min_sq) / C_up) * (Real.sqrt (a (t + 1)) - Real.sqrt (a t)) by field_simp [hC_pos.ne'],
      show ((η * g_min_sq) / 2) * (1 / Real.sqrt (a t)) = (η / 2) * (g_min_sq / Real.sqrt (a t)) by ring] at hm1
    have hd := hdesc t (Nat.le_add_right T_cool k) ht_lt hcool_t
    rw [show T_cool + (k + 1) = t + 1 by dsimp [t]; omega]
    linarith
  have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range K_steps) => hstep_drop k (Finset.mem_range.mp hk)
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => Real.sqrt (a (T_cool + k))) K_steps,
    (Finset.sum_congr rfl fun _ _ => by ring :
      ∑ k ∈ Finset.range K_steps,
        (loss (bnTraj η grad w₀ (T_cool + k)) - loss (bnTraj η grad w₀ (T_cool + (k + 1)))) =
      ∑ k ∈ Finset.range K_steps,
        (-loss (bnTraj η grad w₀ (T_cool + (k + 1))) - -loss (bnTraj η grad w₀ (T_cool + k)))),
    Finset.sum_range_sub (fun k => -loss (bnTraj η grad w₀ (T_cool + k))) K_steps, add_zero, hTK] at hsum
  set target_sqrt := Real.sqrt (a T_cool) + (C_up / (η * g_min_sq)) * max (L_cool - ε_lb) 0
  have hK_gt : (target_sqrt ^ 2 - a T_cool) / C_up < (K_steps : ℝ) := by
    have hK_def : K_steps = Nat.ceil ((target_sqrt ^ 2 - a T_cool) / C_up) + 1 := rfl
    rw [hK_def]; push_cast; linarith [Nat.le_ceil ((target_sqrt ^ 2 - a T_cool) / C_up)]
  have ha_star_gt : target_sqrt ^ 2 < a T_star := by
    linarith [(div_lt_iff₀ hC_pos).mp hK_gt,
      show a T_star = a T_cool + (K_steps : ℝ) * C_up by rw [← hTK]; dsimp [a]; push_cast; ring]
  have hsqrt_gt : target_sqrt < Real.sqrt (a T_star) := by
    rw [← Real.sqrt_sq (by dsimp [target_sqrt]; positivity : 0 ≤ target_sqrt)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) ha_star_gt
  have hm := mul_lt_mul_of_pos_left
    (by dsimp [target_sqrt] at hsqrt_gt; linarith :
      (C_up / (η * g_min_sq)) * max (L_cool - ε_lb) 0 < Real.sqrt (a T_star) - Real.sqrt (a T_cool))
    (div_pos (mul_pos hη hg_min) hC_pos)
  rw [show ((η * g_min_sq) / C_up) * ((C_up / (η * g_min_sq)) * max (L_cool - ε_lb) 0) =
    max (L_cool - ε_lb) 0 by field_simp [hC_pos.ne', (mul_pos hη hg_min).ne']] at hm
  linarith [le_max_left (L_cool - ε_lb) 0]

end
end Paper.Library.TrajectoryDischarge.BatchNormScheduleFreeArrival
