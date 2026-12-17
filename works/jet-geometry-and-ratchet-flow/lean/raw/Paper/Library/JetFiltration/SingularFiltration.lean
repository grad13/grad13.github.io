module

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.JetFiltration.SingularFiltration — Porteous Kernels & Singular Filtration Primitives

Reusable definitions and helper lemmas for the intrinsic singular jet filtration:
- `porteousKernel` (`K₂`) and `strongPorteousKernel` (`K₂_str`);
- `strongPorteousKernel_le_porteousKernel`, `porteousKernel_le_ker`;
- `disjoint_of_coercive_ker` for direct-sum decomposition `W₀ ⊓ V₂ = ⊥`.

The numbered monograph theorems are proved in `Paper.Chapters.Ch03_SingularFiltration.IntrinsicFiltration`
and `Paper.Chapters.Ch04_ThirdJetCascades.MultidimRankBirth`.
-/

namespace Paper.Library.JetFiltration.SingularFiltration

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Porteous weak kernel `K₂ := {v ∈ ker DPhi0 | ∀ u ∈ ker DPhi0, D2Phi0 u v ∈ im DPhi0}`. -/
def porteousKernel {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F) : Submodule ℝ E where
  carrier := {v | v ∈ LinearMap.ker DPhi0 ∧
    ∀ u ∈ LinearMap.ker DPhi0, D2Phi0 u v ∈ LinearMap.range DPhi0}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun u _ => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨Submodule.add_mem _ hx1 hy1, fun u hu => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (hx2 u hu) (hy2 u hu)
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨Submodule.smul_mem _ c hx1, fun u hu => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ c (hx2 u hu)

/-- Strong Porteous kernel `K₂_str := {v ∈ ker DPhi0 | ∀ w : E, D2Phi0 w v ∈ im DPhi0}`
(where `D2Phi0` is assumed symmetric in its two arguments in applications). -/
def strongPorteousKernel {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F) : Submodule ℝ E where
  carrier := {v | v ∈ LinearMap.ker DPhi0 ∧ ∀ w : E, D2Phi0 w v ∈ LinearMap.range DPhi0}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun w => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨Submodule.add_mem _ hx1 hy1, fun w => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (hx2 w) (hy2 w)
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨Submodule.smul_mem _ c hx1, fun w => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ c (hx2 w)

lemma strongPorteousKernel_le_porteousKernel
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    strongPorteousKernel DPhi0 D2Phi0 ≤ porteousKernel DPhi0 D2Phi0 :=
  fun _ ⟨hv1, hv2⟩ => ⟨hv1, fun u _ => hv2 u⟩

lemma porteousKernel_le_ker
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    porteousKernel DPhi0 D2Phi0 ≤ LinearMap.ker DPhi0 :=
  fun _ ⟨hv1, _⟩ => hv1

/-- Any subspace `W0` on which `DPhi0` is coercive is disjoint from any subspace `V2 ≤ ker DPhi0`. -/
lemma disjoint_of_coercive_ker
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (W0 V2 : Submodule ℝ E) {c0 : ℝ} (hc0 : 0 < c0)
    (hV2_ker : V2 ≤ LinearMap.ker DPhi0)
    (hW0_coerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖DPhi0 w‖) :
    W0 ⊓ V2 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxW, hxV⟩
  have h0 : DPhi0 x = 0 := LinearMap.mem_ker.mp (hV2_ker hxV)
  have hle : c0 * ‖x‖ ≤ 0 := by simpa [h0] using hW0_coerc x hxW
  have hnorm : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
  exact norm_eq_zero.mp hnorm

end
end
end Paper.Library.JetFiltration.SingularFiltration
