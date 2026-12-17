module

public import Paper.Definition.VanillaModels.TwoLayerM2Model
public import Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze
public import Paper.Library.JetWaveletClosure.OrderKMotherWavelet
public import Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure

/-!
# `Paper.Library.AutonomousM2SGD.OverlappingTwoLayerArrival`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens) overlapping-neuron
two-layer simultaneous `(M2)` Cross-Entropy SGD trajectory arrival
(`overlapping_init_two_layer_m2_cesgd_arrival`) with arbitrary overlapping transverse rows `W_perp`.
-/

@[expose] public section
namespace Paper.Library.AutonomousM2SGD.OverlappingTwoLayerArrival

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.JetWaveletClosure.OrderKMotherWavelet
open Paper.Library.JetWaveletClosure.HorizonFreeDeepClosure
open Paper.Library.SelfAlignmentClosure.RMSNormWaveletSpikeImmunity
open Paper.Library.AutonomousM2SGD.LazyNTKParityFreeze

noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Non-NTK Overlapping-Neuron Two-Layer Simultaneous `(M2)` CE-SGD -/

/-- Standard 2-layer `(M2)` forward logit `(∑_j w₂_j W.σ((W₁ x)_j + b₁_j)) + b₂`. -/
def twoLayerLogit (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (θ : TwoLayerFullParam m d) (x : Fin d → ℝ) : ℝ :=
  (∑ j : Fin m, θ.w₂ j * W.σ ((θ.W₁ *ᵥ x) j + b₁ j)) + θ.b₂

/-- Two-valley binary Cross-Entropy loss on opposite valley centers `(+μ_val, -μ_val)`. -/
def twoValleyCELoss (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (μ_val : Fin d → ℝ) (θ : TwoLayerFullParam m d) : ℝ :=
  binaryLogisticLoss (twoLayerLogit W b₁ θ μ_val) (twoLayerLogit W b₁ θ (-μ_val))

/-- Exact simultaneous Layer-1 + Layer-2 discrete-jet Cross-Entropy SGD step with uniform rate `η`. -/
def twoLayerValleyStep (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (μ_val : Fin d → ℝ) (η : ℝ)
    (θ : TwoLayerFullParam m d) : TwoLayerFullParam m d :=
  let f_pos := twoLayerLogit W b₁ θ μ_val
  let f_neg := twoLayerLogit W b₁ θ (-μ_val)
  let q_pos := logisticResidual f_pos
  let q_neg := logisticResidual (-f_neg)
  { W₁ := Matrix.of fun j l => θ.W₁ j l + (η / 2) * θ.w₂ j *
      (q_pos * symSecant W.σ W.h ((θ.W₁ *ᵥ μ_val) j + b₁ j) * μ_val l -
       q_neg * symSecant W.σ W.h ((θ.W₁ *ᵥ (-μ_val)) j + b₁ j) * (-μ_val) l)
    w₂ := fun j => θ.w₂ j + (η / 2) *
      (q_pos * W.σ ((θ.W₁ *ᵥ μ_val) j + b₁ j) -
       q_neg * W.σ ((θ.W₁ *ᵥ (-μ_val)) j + b₁ j))
    b₂ := θ.b₂ + (η / 2) * (q_pos - q_neg) }

/-- Concrete `Nat`-recursive simultaneous 2-layer `(M2)` CE-SGD trajectory from `θ_0`. -/
def twoLayerValleyTraj (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (μ_val : Fin d → ℝ) (η : ℝ)
    (θ_0 : TwoLayerFullParam m d) : ℕ → TwoLayerFullParam m d
  | 0 => θ_0
  | t + 1 => twoLayerValleyStep W b₁ μ_val η (twoLayerValleyTraj W b₁ μ_val η θ_0 t)

/-- Hidden bias seeding `(j_pos, j_neg)` at `z_2` with arbitrary background biases `b_bg` elsewhere. -/
def overlappingBias {m : ℕ} (b_bg : Fin m → ℝ) (j_pos j_neg : Fin m) (z_2 : ℝ) : Fin m → ℝ :=
  fun j => if j = j_pos ∨ j = j_neg then z_2 else b_bg j

def antipodalTwoLayerState {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (j_pos j_neg : Fin m) (α v : ℝ) : TwoLayerFullParam m d where
  W₁ := Matrix.of fun j l =>
    W_perp j l + (if j = j_pos then α else if j = j_neg then -α else 0) * μ_val l
  w₂ := fun j => if j = j_pos then v else if j = j_neg then -v else 0
  b₂ := 0

/-- Overlapping-neuron 2-layer initialization with arbitrary overlapping transverse rows `W_perp`. -/
def overlappingTwoLayerInit {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ) (μ_val : Fin d → ℝ)
    (j_pos j_neg : Fin m) (δ_0 : ℝ) : TwoLayerFullParam m d :=
  antipodalTwoLayerState W_perp μ_val j_pos j_neg δ_0 δ_0

private lemma antipodal_mulVec_mu {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0)
    (j_pos j_neg : Fin m) (α v c : ℝ) (j : Fin m) :
    ((antipodalTwoLayerState W_perp μ_val j_pos j_neg α v).W₁ *ᵥ (c • μ_val)) j =
      c * (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := by
  have h1 : ∑ l : Fin d, W_perp j l * (c * μ_val l) = c * (W_perp *ᵥ μ_val) j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ l : Fin d, (if j = j_pos then α else if j = j_neg then -α else 0) * μ_val l * (c * μ_val l) =
      c * (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := by
    unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [antipodalTwoLayerState, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [h1, h2, hperp j, mul_zero, zero_add]

lemma sum_pair_two {m : ℕ} {j_pos j_neg : Fin m} (hne : j_pos ≠ j_neg)
    (g : Fin m → ℝ) (hzero : ∀ j : Fin m, j ≠ j_pos → j ≠ j_neg → g j = 0) :
    ∑ j : Fin m, g j = g j_pos + g j_neg := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j_pos),
    ← Finset.add_sum_erase (Finset.univ.erase j_pos) g
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j_neg⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j_pos).erase j_neg, g j = 0 :=
    Finset.sum_eq_zero fun j hj =>
      hzero j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [hrest, add_zero]

lemma antipodal_logits_and_step (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b_bg : Fin m → ℝ) (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (μ_val : Fin d → ℝ) (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0) (z_2 η α v : ℝ) :
    let b₁ := overlappingBias b_bg j_pos j_neg z_2
    let θ := antipodalTwoLayerState W_perp μ_val j_pos j_neg α v
    let u := α * vecNormSq μ_val
    let f_pos := v * (W.σ (z_2 + u) - W.σ (z_2 - u))
    let q := logisticResidual f_pos
    let α' := α + (η / 2) * q * v * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u))
    let v' := v + (η / 2) * q * (W.σ (z_2 + u) - W.σ (z_2 - u))
    twoLayerLogit W b₁ θ μ_val = f_pos ∧ twoLayerLogit W b₁ θ (-μ_val) = -f_pos ∧
      twoLayerValleyStep W b₁ μ_val η θ = antipodalTwoLayerState W_perp μ_val j_pos j_neg α' v' := by
  intro b₁ θ u f_pos q α' v'
  have hpos_mv : ∀ j : Fin m, (θ.W₁ *ᵥ μ_val) j =
      (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := fun j => by
    have h := antipodal_mulVec_mu W_perp μ_val hperp j_pos j_neg α v 1 j
    rw [one_smul] at h; rw [h, one_mul]
  have hneg_mv : ∀ j : Fin m, (θ.W₁ *ᵥ (-μ_val)) j =
      -((if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val) := fun j => by
    have h := antipodal_mulVec_mu W_perp μ_val hperp j_pos j_neg α v (-1) j
    rw [neg_one_smul] at h; rw [h]; ring
  have hf_pos : twoLayerLogit W b₁ θ μ_val = f_pos := by
    unfold twoLayerLogit
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, antipodalTwoLayerState, h1, h2])]
    rw [hpos_mv j_pos, hpos_mv j_neg]
    simp [θ, antipodalTwoLayerState, b₁, overlappingBias, hne, hne.symm, f_pos, u]; ring_nf
  have hf_neg : twoLayerLogit W b₁ θ (-μ_val) = -f_pos := by
    unfold twoLayerLogit
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, antipodalTwoLayerState, h1, h2])]
    rw [hneg_mv j_pos, hneg_mv j_neg]
    simp [θ, antipodalTwoLayerState, b₁, overlappingBias, hne, hne.symm, f_pos, u]; ring_nf
  refine ⟨hf_pos, hf_neg, ?_⟩
  unfold twoLayerValleyStep; simp only [hf_pos, hf_neg, neg_neg]
  congr 1
  · ext j l
    by_cases h1 : j = j_pos
    · subst h1; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, α', q, u]; ring_nf
    · by_cases h2 : j = j_neg
      · subst h2; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, h1, α', q, u]; ring_nf
      · simp [θ, antipodalTwoLayerState, h1, h2]
  · ext j
    by_cases h1 : j = j_pos
    · subst h1; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, v', q, u]; ring_nf
    · by_cases h2 : j = j_neg
      · subst h2; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, h1, v', q, u]; ring_nf
      · simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, h1, h2]
  · simp [θ, antipodalTwoLayerState]

end
end Paper.Library.AutonomousM2SGD.OverlappingTwoLayerArrival
