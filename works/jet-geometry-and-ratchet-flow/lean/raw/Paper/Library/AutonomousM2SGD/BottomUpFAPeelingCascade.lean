module

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.JetWaveletClosure.OrderKMotherWavelet

/-!
# `Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, `0` calculus/limits) reusable primitives
and non-vacuity witness for bottom-up Feedback Alignment peeling & fine-tuning:
1. Per-layer FA SNR (`faLayerSNR`).
2. Flat-plateau `(M2)` non-vacuity witness (`flatPlateauOrder2_m2_witness`) exhibiting exact zero
   forward micro-contrast on `|u| ≤ h/2` alongside unit scale-`h` backward secant.
3. Arbitrary-depth FA peeling trajectory (`faPeelingContrast`, `faPeelingStep`, `faPeelingTraj`,
   `faPeelingZeroHiddenInit`) and monotonicity lemmas, plus fine-tuning / MSE scalar trajectories.
(Assembled into the Ch13 theorems in
`Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.BottomUpFAPeelingCascade`.)
-/

@[expose] public section
namespace Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Input-Laplacian Retention, FA SNR Depth Ceiling & Peeling Restoration -/

/-- Per-layer Feedback Alignment signal-to-noise ratio `B_batch * p_fa / ρ_dist`. -/
def faLayerSNR (B_batch p_fa ρ_dist : ℝ) : ℝ := B_batch * p_fa / ρ_dist

/-! ## Section 2 — Flat-Plateau `(M2)` Non-Vacuity Witness (`k_star = 2`, `h = 1`) -/

/-- Odd piecewise-linear ramp-plateau: flat `0` on `[-1/2, 1/2]`, slope `2` on `[1/2, 1]` and
`[-1, -1/2]`, and saturated at `±1` on `(-∞, -1]` and `[1, ∞)`. -/
def flatPlateauRamp (z : ℝ) : ℝ :=
  if z ≤ -1 then -1
  else if z ≤ -1 / 2 then 2 * z + 1
  else if z ≤ 1 / 2 then 0
  else if z ≤ 1 then 2 * z - 1
  else 1

/-- Explicit `(M2)` mother-wavelet witness (`k_star = 2`, `h = 1`, `L_σ = 2`, `κ_wave = 1`,
`Z_tail = 3`, `φ_tail ≡ 0`) exhibiting a dead micro-plateau on `[-1/2, 1/2]`. -/
def flatPlateauOrder2Witness : OrderKJetMotherWavelet where
  σ := flatPlateauRamp; k_star := 2; hk_ge_two := le_rfl; h := 1; hh_pos := zero_lt_one
  L_σ := 2; hL_pos := zero_lt_two; κ_wave := 1; hκ_pos := zero_lt_one
  Z_tail := 3; hZ_tail_nonneg := (by norm_num); S_active := {1 / 2}; φ_tail := fun _ => 0
  hφ_nonneg := fun _ => le_rfl; hφ_anti := fun _ _ _ _ => le_rfl
  hσ_mono := fun _ _ _ => by unfold flatPlateauRamp; split_ifs <;> linarith
  hσ_lip := fun u v => by
    have hsub : ∀ {a b : ℝ}, a ≤ b → flatPlateauRamp b - flatPlateauRamp a ≤ 2 * (b - a) :=
      fun _ => by unfold flatPlateauRamp; split_ifs <;> linarith
    have hmono : ∀ {a b : ℝ}, a ≤ b → flatPlateauRamp a ≤ flatPlateauRamp b :=
      fun _ => by unfold flatPlateauRamp; split_ifs <;> linarith
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr (hmono huv)),
        abs_of_nonneg (sub_nonneg.mpr huv)]; exact hsub huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hsub hvu
  hactive_floor := fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]; simp only [jetK, flatPlateauRamp]
    split_ifs <;> first | linarith | norm_num
  htail_localized := fun z hz => by
    have hp : ∀ {w : ℝ}, 1 < w → flatPlateauRamp w = 1 := fun _ => by
      unfold flatPlateauRamp; split_ifs <;> linarith
    have hn : ∀ {w : ℝ}, w ≤ -1 → flatPlateauRamp w = -1 := fun hw => by
      unfold flatPlateauRamp; rw [ite_eq_left (hc := hw)]
    have h0 : jetK flatPlateauRamp 1 2 z = 0 := by
      rcases le_abs.mp hz with _ | _ <;> simp only [jetK]
      · rw [hp (by linarith), hp (by linarith), hp (by linarith)]; ring
      · rw [hn (by linarith), hn (by linarith), hn (by linarith)]; ring
    rw [h0, abs_zero]

/-- **Theorem 2 (`flatPlateauOrder2_m2_witness`)**:
Inside `(M2)`, `flatPlateauOrder2Witness` transmits exact zero forward contrast across `|u| ≤ 1/2`
while retaining unit backward scale-`h` secant `symSecant ... 0 = 1`. -/
theorem flatPlateauOrder2_m2_witness :
    (∀ u : ℝ, |u| ≤ 1 / 2 → flatPlateauOrder2Witness.σ u - flatPlateauOrder2Witness.σ (-u) = 0) ∧
      symSecant flatPlateauOrder2Witness.σ flatPlateauOrder2Witness.h 0 = 1 := by
  refine ⟨fun u hu => ?_, ?_⟩
  · have h0 : ∀ {w : ℝ}, |w| ≤ 1 / 2 → flatPlateauRamp w = 0 := fun hw => by
      obtain ⟨_, _⟩ := abs_le.mp hw; unfold flatPlateauRamp; split_ifs <;> linarith
    dsimp [flatPlateauOrder2Witness]; rw [h0 hu, h0 (by simpa using hu), sub_zero]
  · simp only [flatPlateauOrder2Witness, symSecant, flatPlateauRamp]; norm_num

/-! ## Section 3 — Arbitrary-Depth Bottom-Up FA Peeling Cascade on `(M2)` -/

/-- Forward hidden valley contrast `Δh_l(g)` capped inside `[z_2 - W.h, z_2 + W.h]`. -/
def faPeelingContrast (W : OrderKJetMotherWavelet) (z_2 : ℝ) {L : ℕ}
    (g : Fin (L + 1) → ℝ) (l : Fin L) : ℝ :=
  (W.σ (z_2 + min (g l.castSucc) W.h) - W.σ (z_2 - min (g l.castSucc) W.h)) / 2

/-- One bottom-up Feedback Alignment peeling update on layerwise pre-activation gaps `g`. -/
def faPeelingStep (W : OrderKJetMotherWavelet) (z_2 η c_fa : ℝ) {L : ℕ}
    (g : Fin (L + 1) → ℝ) : Fin (L + 1) → ℝ :=
  Fin.cases (g 0) (fun l : Fin L =>
    g l.succ + η * c_fa * symSecant W.σ W.h z_2 * faPeelingContrast W z_2 g l)

/-- Concrete `Nat`-recursive bottom-up FA peeling trajectory across `t` discrete updates. -/
def faPeelingTraj (W : OrderKJetMotherWavelet) (z_2 η c_fa : ℝ) {L : ℕ}
    (g_0 : Fin (L + 1) → ℝ) : ℕ → (Fin (L + 1) → ℝ)
  | 0 => g_0
  | t + 1 => faPeelingStep W z_2 η c_fa (faPeelingTraj W z_2 η c_fa g_0 t)

/-- Zero-hidden-contrast initialization: raw input gap `g_in` at layer `0`, `0` on hidden layers `1..L`. -/
def faPeelingZeroHiddenInit (L : ℕ) (g_in : ℝ) : Fin (L + 1) → ℝ :=
  Fin.cases g_in (fun _ : Fin L => 0)

lemma faPeelingContrast_nonneg (W : OrderKJetMotherWavelet) (z_2 : ℝ) {L : ℕ}
    (g : Fin (L + 1) → ℝ) (l : Fin L) (hg : 0 ≤ g l.castSucc) :
    0 ≤ faPeelingContrast W z_2 g l := by
  have hmin : 0 ≤ min (g l.castSucc) W.h := le_min hg W.hh_pos.le
  unfold faPeelingContrast; exact div_nonneg (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))) (by norm_num)

lemma faPeelingTraj_nonneg_and_mono (W : OrderKJetMotherWavelet) (z_2 η c_fa : ℝ)
    (hη : 0 ≤ η) (hc_fa : 0 ≤ c_fa) {L : ℕ} (g_0 : Fin (L + 1) → ℝ)
    (hg0 : ∀ k : Fin (L + 1), 0 ≤ g_0 k) :
    (∀ (t : ℕ) (k : Fin (L + 1)), 0 ≤ faPeelingTraj W z_2 η c_fa g_0 t k) ∧
      (∀ (t : ℕ) (k : Fin (L + 1)),
        faPeelingTraj W z_2 η c_fa g_0 t k ≤ faPeelingTraj W z_2 η c_fa g_0 (t + 1) k) := by
  have hsec := (W.symSecant_regularity z_2 z_2).1.1
  have hstep : ∀ g : Fin (L + 1) → ℝ, (∀ k, 0 ≤ g k) →
      ∀ k : Fin (L + 1), g k ≤ faPeelingStep W z_2 η c_fa g k := fun g hg k => by
    refine Fin.cases (by simp [faPeelingStep]) (fun l => ?_) k
    simp only [faPeelingStep, Fin.cases_succ]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg hη hc_fa) hsec)
      (faPeelingContrast_nonneg W z_2 g l (hg l.castSucc)))
  have hnn : ∀ (t : ℕ) (k : Fin (L + 1)), 0 ≤ faPeelingTraj W z_2 η c_fa g_0 t k := by
    intro t; induction t with
    | zero => exact hg0
    | succ t ih => exact fun k => (ih k).trans (hstep _ ih k)
  exact ⟨hnn, fun t k => hstep _ (hnn t) k⟩

/-! ## Section 4 — Fine-Tuning Alignment & Scalar MSE Trajectory Primitives -/

/-- Recursive upper-row fine-tuning trajectory `w_{t+1} = w_t + (η * α) • Δh` from `u_B`. -/
def faFinetuneTraj {m : ℕ} (u_B Δh : Fin m → ℝ) (η α : ℝ) : ℕ → (Fin m → ℝ)
  | 0 => u_B
  | t + 1 => faFinetuneTraj u_B Δh η α t + (η * α) • Δh

/-- Squared cosine alignment defect `1 - (w ⬝ᵥ Δh)² / ((w ⬝ᵥ w) * (Δh ⬝ᵥ Δh))`. -/
def faAlignDefect {m : ℕ} (w Δh : Fin m → ℝ) : ℝ :=
  1 - (w ⬝ᵥ Δh) ^ 2 / ((w ⬝ᵥ w) * (Δh ⬝ᵥ Δh))

/-- One 1D squared-loss GD step on `(1/2) (w * x - y)²` with step size `η`. -/
def mseScalarStep (x y η w : ℝ) : ℝ := w - η * ((w * x - y) * x)

/-- Concrete `Nat`-recursive 1D squared-loss GD trajectory from `w_0`. -/
def mseScalarTraj (x y η w_0 : ℝ) : ℕ → ℝ
  | 0 => w_0
  | t + 1 => mseScalarStep x y η (mseScalarTraj x y η w_0 t)

lemma faFinetuneTraj_closed_form {m : ℕ} (u_B Δh : Fin m → ℝ) (η α : ℝ) :
    ∀ t : ℕ, faFinetuneTraj u_B Δh η α t = u_B + ((t : ℝ) * (η * α)) • Δh
  | 0 => by simp [faFinetuneTraj]
  | t + 1 => by
      rw [faFinetuneTraj, faFinetuneTraj_closed_form u_B Δh η α t]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Exact closed-form MSE catapult blowup when `η x² > 2`. -/
lemma mseScalarTraj_catapult_blowup {x y η w_0 : ℝ} (hx : x ≠ 0) (hcat : 2 < η * x ^ 2)
    (he0 : 0 < |w_0 * x - y|) (t : ℕ) (ht : 1 ≤ t) :
    |w_0 * x - y| < |mseScalarTraj x y η w_0 t * x - y| := by
  have hclosed : ∀ n : ℕ, mseScalarTraj x y η w_0 n * x - y =
      (1 - η * x ^ 2) ^ n * (w_0 * x - y) := fun n => by
    induction n with
    | zero => simp [mseScalarTraj]
    | succ n ih => simp only [mseScalarTraj, mseScalarStep]; linear_combination (1 - η * x ^ 2) * ih
  rw [hclosed t, abs_mul, abs_pow, abs_of_neg (by linarith : 1 - η * x ^ 2 < 0)]
  have h1 : (1 : ℝ) < -(1 - η * x ^ 2) := by linarith
  have hpow : (1 : ℝ) < (-(1 - η * x ^ 2)) ^ t := one_lt_pow₀ h1 (by omega)
  have _ := hx
  nlinarith

end
end Paper.Library.AutonomousM2SGD.BottomUpFAPeelingCascade
