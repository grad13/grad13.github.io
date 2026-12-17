module

public import Mathlib.Tactic
public import Paper.Library.MultilayerSGD.MultilayerJetBundle

/-!
# Paper.Library.MultilayerSGD.BatchNormGaugePinning — Dynamic/Static BatchNorm Primitives & Lemmas

Reusable definitions and algebraic lemmas for two-stage BatchNorm
(`bnFull ε γ β z = γ * bnDynamic ε z + β`) on the jet-bundle / Dinh-gauge framework:
- Batch statistics (`batchMean`, `batchVar`, `batchInner`, `batchSqNorm`), `bnDynamic`, `bnFull`,
  and backward double-orthogonal projection `bnDualOrthProj`.
- Affine invariance, 1-sample perturbation identities, rational square-root difference,
  ratio perturbation bound, and `T`-step orthogonal-gradient / `(-1)`-homogeneous spherical
  weight-norm growth.
-/

namespace Paper.Library.MultilayerSGD.BatchNormGaugePinning

open scoped BigOperators
open Paper.Library.MultilayerSGD.MultilayerJetBundle

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Batch arithmetic mean `(∑ i, z i) / b`. -/
def batchMean {b : ℕ} (z : Fin b → ℝ) : ℝ :=
  (∑ i : Fin b, z i) / (b : ℝ)

/-- Batch variance `(∑ i, (z i - mean z)²) / b`. -/
def batchVar {b : ℕ} (z : Fin b → ℝ) : ℝ :=
  (∑ i : Fin b, (z i - batchMean z) ^ 2) / (b : ℝ)

/-- Batch empirical inner product `(∑ i, u i * v i) / b`. -/
def batchInner {b : ℕ} (u v : Fin b → ℝ) : ℝ :=
  (∑ i : Fin b, u i * v i) / (b : ℝ)

/-- Batch empirical mean square `(∑ i, (u i)²) / b`. -/
def batchSqNorm {b : ℕ} (u : Fin b → ℝ) : ℝ :=
  (∑ i : Fin b, (u i) ^ 2) / (b : ℝ)

/-- Stage 1 (Dynamic): batch standardization `ẑ_i = (z_i - μ_B) / √(Var_B + ε)`. -/
def bnDynamic {b : ℕ} (ε : ℝ) (z : Fin b → ℝ) : Fin b → ℝ :=
  fun i => (z i - batchMean z) / Real.sqrt (batchVar z + ε)

/-- Stage 2 (Static affine over Dynamic): `y_i = γ * ẑ_i + β`. -/
def bnFull {b : ℕ} (ε γ β : ℝ) (z : Fin b → ℝ) : Fin b → ℝ :=
  fun i => γ * bnDynamic ε z i + β

/-- Dynamic BN backward double-orthogonal projection onto `{1, ẑ}⊥`. -/
def bnDualOrthProj {b : ℕ} (zhat v : Fin b → ℝ) : Fin b → ℝ :=
  fun i => v i - batchMean v - batchInner zhat v * zhat i

lemma batchVar_nonneg {b : ℕ} (z : Fin b → ℝ) : 0 ≤ batchVar z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg b)

lemma batchMean_affine {b : ℕ} (hb : 0 < b) (lam s : ℝ) (z : Fin b → ℝ) :
    batchMean (fun i => lam * z i + s) = lam * batchMean z + s := by
  have hb' : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold batchMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hb']

lemma batchVar_affine {b : ℕ} (hb : 0 < b) (lam s : ℝ) (z : Fin b → ℝ) :
    batchVar (fun i => lam * z i + s) = lam ^ 2 * batchVar z := by
  unfold batchVar
  rw [batchMean_affine hb lam s z]
  have hpt : ∀ i : Fin b, (lam * z i + s - (lam * batchMean z + s)) ^ 2 =
      lam ^ 2 * (z i - batchMean z) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, mul_div_assoc]

lemma sum_sub_batchMean {b : ℕ} (hb : 0 < b) (z : Fin b → ℝ) :
    ∑ i : Fin b, (z i - batchMean z) = 0 := by
  have hb' : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold batchMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hb']; ring

lemma vecSqNorm_orth_comb {d : ℕ} (w g : Fin d → ℝ) (a b : ℝ) (horth : vecDot w g = 0) :
    vecSqNorm (fun j => a * w j - b * g j) = a ^ 2 * vecSqNorm w + b ^ 2 * vecSqNorm g := by
  have hpt : ∀ j : Fin d, (a * w j - b * g j) ^ 2 =
      a ^ 2 * (w j) ^ 2 - (2 * a * b) * (w j * g j) + b ^ 2 * (g j) ^ 2 := fun j => by ring
  calc vecSqNorm (fun j => a * w j - b * g j)
      = ∑ j : Fin d, (a ^ 2 * (w j) ^ 2 - (2 * a * b) * (w j * g j) + b ^ 2 * (g j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => hpt j
    _ = a ^ 2 * vecSqNorm w - (2 * a * b) * vecDot w g + b ^ 2 * vecSqNorm g := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]; rfl
    _ = a ^ 2 * vecSqNorm w + b ^ 2 * vecSqNorm g := by rw [horth]; ring

/-- Exact rational square-root difference identity `√a - √c = (a - c) / (√a + √c)` (zero MVT). -/
lemma sqrt_sub_sqrt_eq_div {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hsum : 0 < Real.sqrt a + Real.sqrt c) :
    Real.sqrt a - Real.sqrt c = (a - c) / (Real.sqrt a + Real.sqrt c) := by
  rw [eq_div_iff hsum.ne']
  have hsq : (Real.sqrt a - Real.sqrt c) * (Real.sqrt a + Real.sqrt c) =
      (Real.sqrt a) ^ 2 - (Real.sqrt c) ^ 2 := by ring
  rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hc]

/-- Standardized-ratio perturbation bound under lower-bounded denominators `σ, σ' ≥ σ₀`. -/
lemma bn_frac_perturbation_bound {M σ₀ x μ μ' σ σ' : ℝ}
    (hM_nn : 0 ≤ M) (hσ₀_pos : 0 < σ₀) (h1 : σ₀ ≤ σ) (h2 : σ₀ ≤ σ') (hxM : |x - μ| ≤ M) :
    |(x - μ') / σ' - (x - μ) / σ| ≤ |μ' - μ| / σ₀ + M * |σ' - σ| / σ₀ ^ 2 := by
  have hσ1 : 0 < σ := lt_of_lt_of_le hσ₀_pos h1
  have hσ2 : 0 < σ' := lt_of_lt_of_le hσ₀_pos h2
  have hsplit : (x - μ') / σ' - (x - μ) / σ =
      (μ - μ') / σ' + (x - μ) * (σ - σ') / (σ * σ') := by
    field_simp [hσ1.ne', hσ2.ne']
    ring
  rw [hsplit]
  have htri := abs_add_le ((μ - μ') / σ') ((x - μ) * (σ - σ') / (σ * σ'))
  have ht1 : |(μ - μ') / σ'| ≤ |μ' - μ| / σ₀ := by
    rw [abs_div, abs_of_pos hσ2, abs_sub_comm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hσ₀_pos h2
  have ht2 : |(x - μ) * (σ - σ') / (σ * σ')| ≤ M * |σ' - σ| / σ₀ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hσ1 hσ2), abs_sub_comm σ σ']
    have hnum : |x - μ| * |σ' - σ| ≤ M * |σ' - σ| :=
      mul_le_mul_of_nonneg_right hxM (abs_nonneg _)
    have hden : σ₀ ^ 2 ≤ σ * σ' := by nlinarith
    exact le_trans (div_le_div_of_nonneg_right hnum (mul_pos hσ1 hσ2).le)
      (div_le_div_of_nonneg_left (mul_nonneg hM_nn (abs_nonneg _)) (sq_pos_of_pos hσ₀_pos) hden)
  linarith

/-- Exact 1-sample mean and variance perturbation identities when `z'` differs from `z` only at
slot `i_star`. -/
lemma batch_one_sample_mean_var_diff {b : ℕ} (hb : 0 < b) (z z' : Fin b → ℝ) (i_star : Fin b)
    (hother : ∀ i : Fin b, i ≠ i_star → z' i = z i) :
    let δ : ℝ := z' i_star - z i_star
    batchMean z' - batchMean z = δ / (b : ℝ) ∧
    batchVar z' - batchVar z =
      (δ / (b : ℝ)) * (2 * (z i_star - batchMean z) + (1 - 1 / (b : ℝ)) * δ) := by
  intro δ
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hsum_diff : ∑ i : Fin b, (z' i - z i) = δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)]
    have hrest : ∑ i ∈ Finset.univ.erase i_star, (z' i - z i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hother i (Finset.ne_of_mem_erase hi), sub_self]
    rw [hrest, add_zero]
  have hmean : batchMean z' - batchMean z = δ / (b : ℝ) := by
    unfold batchMean
    rw [← sub_div, ← Finset.sum_sub_distrib, hsum_diff]
  refine ⟨hmean, ?_⟩
  have hmean' : batchMean z' = batchMean z + δ / (b : ℝ) := by linarith
  have hvar_diff :
      ∑ i : Fin b, ((z' i - batchMean z') ^ 2 - (z i - batchMean z) ^ 2) =
        δ * (2 * (z i_star - batchMean z) + (1 - 1 / (b : ℝ)) * δ) := by
    have hpt_other : ∀ i : Fin b, i ≠ i_star →
        (z' i - batchMean z') ^ 2 - (z i - batchMean z) ^ 2 =
          -(2 * (δ / (b : ℝ))) * (z i - batchMean z) + (δ / (b : ℝ)) ^ 2 := by
      intro i hi
      rw [hother i hi, hmean']
      ring
    have hpt_star :
        (z' i_star - batchMean z') ^ 2 - (z i_star - batchMean z) ^ 2 =
          (-(2 * (δ / (b : ℝ))) * (z i_star - batchMean z) + (δ / (b : ℝ)) ^ 2) +
          (2 * δ * (z i_star - batchMean z) + δ ^ 2 - 2 * δ * (δ / (b : ℝ))) := by
      have hz' : z' i_star = z i_star + δ := by dsimp [δ]; ring
      rw [hz', hmean']
      ring
    have hdecomp :
        ∑ i : Fin b, ((z' i - batchMean z') ^ 2 - (z i - batchMean z) ^ 2) =
          (∑ i : Fin b, (-(2 * (δ / (b : ℝ))) * (z i - batchMean z) + (δ / (b : ℝ)) ^ 2)) +
          (2 * δ * (z i_star - batchMean z) + δ ^ 2 - 2 * δ * (δ / (b : ℝ))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star),
        ← Finset.add_sum_erase _ (fun i => -(2 * (δ / (b : ℝ))) * (z i - batchMean z) + (δ / (b : ℝ)) ^ 2)
          (Finset.mem_univ i_star), hpt_star]
      have hrest :
          ∑ i ∈ Finset.univ.erase i_star,
            ((z' i - batchMean z') ^ 2 - (z i - batchMean z) ^ 2) =
          ∑ i ∈ Finset.univ.erase i_star,
            (-(2 * (δ / (b : ℝ))) * (z i - batchMean z) + (δ / (b : ℝ)) ^ 2) :=
        Finset.sum_congr rfl fun i hi => hpt_other i (Finset.ne_of_mem_erase hi)
      rw [hrest]
      ring
    rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_batchMean hb z, mul_zero,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hb_ne]
    ring
  unfold batchVar
  rw [← sub_div, ← Finset.sum_sub_distrib, hvar_diff]
  field_simp [hb_ne]

/-- Exact `T`-step Pythagorean weight-norm telescoping under orthogonal gradients. -/
lemma trajectory_pythagorean_norm_growth {d : ℕ} (T : ℕ) (w g : ℕ → Fin d → ℝ) (η : ℝ)
    (hstep : ∀ t, t < T → ∀ j, w (t + 1) j = w t j - η * g t j)
    (horth : ∀ t, t < T → vecDot (w t) (g t) = 0) :
    vecSqNorm (w T) = vecSqNorm (w 0) + η ^ 2 * ∑ t ∈ Finset.range T, vecSqNorm (g t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hprev := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
      (fun t ht => horth t (Nat.lt_succ_of_lt ht))
    have hw : w (T + 1) = fun j => 1 * w T j - η * g T j := by
      ext j; simp [hstep T (Nat.lt_succ_self T) j]
    have hlast : vecSqNorm (w (T + 1)) = vecSqNorm (w T) + η ^ 2 * vecSqNorm (g T) := by
      rw [hw, vecSqNorm_orth_comb (w T) (g T) 1 η (horth T (Nat.lt_succ_self T))]; ring
    rw [hlast, hprev, Finset.sum_range_succ, mul_add]; ring

/-- `T`-step `(-1)`-homogeneous spherical norm-quartic growth under `g_sph_min_sq ≤ ‖w t‖² * ‖g t‖²`. -/
lemma trajectory_spherical_norm_sq_growth {d : ℕ} (T : ℕ) (w g : ℕ → Fin d → ℝ)
    {η g_sph_min_sq : ℝ}
    (hstep : ∀ t, t < T → ∀ j, w (t + 1) j = w t j - η * g t j)
    (horth : ∀ t, t < T → vecDot (w t) (g t) = 0)
    (hg_sph : ∀ t, t < T → g_sph_min_sq ≤ vecSqNorm (w t) * vecSqNorm (g t)) :
    (vecSqNorm (w 0)) ^ 2 + 2 * (T : ℝ) * η ^ 2 * g_sph_min_sq ≤ (vecSqNorm (w T)) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hprev := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
      (fun t ht => horth t (Nat.lt_succ_of_lt ht)) (fun t ht => hg_sph t (Nat.lt_succ_of_lt ht))
    have hw : w (T + 1) = fun j => 1 * w T j - η * g T j := by
      ext j; simp [hstep T (Nat.lt_succ_self T) j]
    have hlast : vecSqNorm (w (T + 1)) = vecSqNorm (w T) + η ^ 2 * vecSqNorm (g T) := by
      rw [hw, vecSqNorm_orth_comb (w T) (g T) 1 η (horth T (Nat.lt_succ_self T))]; ring
    have hsq : (vecSqNorm (w (T + 1))) ^ 2 = (vecSqNorm (w T)) ^ 2 +
        2 * η ^ 2 * (vecSqNorm (w T) * vecSqNorm (g T)) + η ^ 4 * (vecSqNorm (g T)) ^ 2 := by
      rw [hlast]; ring
    have hsph_step : 2 * η ^ 2 * g_sph_min_sq ≤ 2 * η ^ 2 * (vecSqNorm (w T) * vecSqNorm (g T)) :=
      mul_le_mul_of_nonneg_left (hg_sph T (Nat.lt_succ_self T)) (by positivity)
    have hquart : 0 ≤ η ^ 4 * (vecSqNorm (g T)) ^ 2 := by positivity
    have hcast : 2 * ((T + 1 : ℕ) : ℝ) * η ^ 2 * g_sph_min_sq =
        2 * (T : ℝ) * η ^ 2 * g_sph_min_sq + 2 * η ^ 2 * g_sph_min_sq := by push_cast; ring
    linarith

end
end
end Paper.Library.MultilayerSGD.BatchNormGaugePinning
