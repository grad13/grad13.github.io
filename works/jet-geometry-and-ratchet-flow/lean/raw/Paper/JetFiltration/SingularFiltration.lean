module

public import Paper.Shared
import Mathlib.Tactic

/-!
# Paper.JetFiltration.SingularFiltration — Intrinsic Singular Jet Filtration & Multi-Dimensional Metric Birth

Formalizes the core pure-geometry backbone of **Series Paper 11 (`11-jet`)**:
1. **Intrinsic Singular Jet Filtration & Gauge Invariance (`theorem_2_1_intrinsic_filtration_gauge_invariance`)**:
   For a parameter-to-function map `Φ : E → F` with differentials `(DPhi0, D2Phi0, D3Phi0)` at `θ₀`:
   - `K₁ := ker DPhi0`, `I₁ := im DPhi0`, `C₁ := F ⧸ I₁`;
   - Porteous intrinsic second fundamental form `II_sing : K₁ × K₁ → C₁`;
   - Porteous kernel `K₂ := {v ∈ K₁ | ∀ u ∈ K₁, D2Phi0 u v ∈ I₁}` and strong Porteous kernel
     `K₂_str := {v ∈ K₁ | ∀ w ∈ E, D2Phi0 w v ∈ I₁}`;
   - Under any coordinate diffeomorphism 3-jet `(J_psi : E ≃ₗ[ℝ] E, Q_psi, C_psi)`, `I₁` is
     preserved, `K₁, K₂, K₂_str` pull back strictly via `J_psi⁻¹`, `II_sing` is completely
     independent of `Q_psi`, the directional cokernel image `im(II_u)` is strictly invariant, and
     `III_sing` on `K₂_str` is completely independent of both `Q_psi` and `C_psi`.
2. **Multi-Dimensional Finite-Neighborhood Metric Rank Birth (`theorem_3_1_multidim_finite_t_rank_birth`)**:
   Given a `r₂(u)`-dimensional birth subspace `V₂ ⊆ K₁` on which `P_perp ∘ D2Phi0 u` is coercive
   and a regular complement `W₀` on which `DPhi0` is coercive, `W₀ ⊓ V₂ = ⊥` and for every
   `0 < |t| < t_birth` (explicit finite radius), `DPhi_t t` is strictly injective on `W₀ ⊔ V₂`,
   making the pullback metric `g_A(θ₀ + t u)` strictly positive definite on the entire
   `(dim W₀ + dim V₂)`-dimensional subspace `W₀ ⊔ V₂`.
3. **Saddle-Birth Duality & Automatic Inertness of `K₂` (`theorem_3_1_saddle_birth_and_K2_inert`)**:
   At any stationary point `D_θ L(θ₀) = 0`:
   - every negative-curvature singular direction `v ∈ K₁` (`H_B(v,v) < 0`) satisfies
     `II_sing(v,v) ≠ 0 ∈ C₁` (forcing quadratic Metric Birth `r₂(v) ≥ 1`);
   - `K₂` lies automatically in the `K₁`-kernel of `H_L`, and `K₂_str` lies in the global kernel
     `ker H_L` across all of `E`.
-/

namespace Paper.JetFiltration.SingularFiltration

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

/-- **Theorem 2.1 (Intrinsic Singular Jet Filtration & Diffeomorphism Gauge Invariance)**:
Let `(DPhi0, D2Phi0, D3Phi0)` be the 3-jet of `Φ : E → F` at `θ₀` (with `D2Phi0` symmetric), and
let `(J_psi : E ≃ₗ[ℝ] E, Q_psi, C_psi)` be any invertible parameter-space coordinate change 3-jet.
Define the pulled-back 3-jet `(DPhi', D2Phi', D3Phi')` of `Φ ∘ ψ`. Then:
1. **Filtration inclusion**: `K₂_str ≤ K₂ ≤ K₁`.
2. **Range & `K₁` invariance**: `im DPhi' = im DPhi0` and `u ∈ ker DPhi' ↔ J_psi u ∈ ker DPhi0`.
3. **Gauge invariance of `II_sing` (`Q_psi`-independence)**: for all `u, v : E`,
   `mkQ (im DPhi0) (D2Phi' u v) = mkQ (im DPhi0) (D2Phi0 (J_psi u) (J_psi v))`.
4. **Invariance of `K₂`, `K₂_str`, and directional cokernel birth image `im(II_u)`**:
   - `v ∈ porteousKernel DPhi' D2Phi' ↔ J_psi v ∈ porteousKernel DPhi0 D2Phi0`,
   - `v ∈ strongPorteousKernel DPhi' D2Phi' ↔ J_psi v ∈ strongPorteousKernel DPhi0 D2Phi0`,
   - for every `u : E`, the cokernel image `{mkQ (im DPhi0) (D2Phi' u v) | v ∈ ker DPhi'}`
     equals `{mkQ (im DPhi0) (D2Phi0 (J_psi u) w) | w ∈ ker DPhi0}` (so `r₂(u)` is gauge-invariant).
5. **Gauge invariance of `III_sing` on `K₂_str` (`Q_psi`- and `C_psi`-independence)**:
   for all `u, v, w ∈ strongPorteousKernel DPhi' D2Phi'`,
   `mkQ (im DPhi0) (D3Phi' u v w) = mkQ (im DPhi0) (D3Phi0 (J_psi u) (J_psi v) (J_psi w))`.
6. **Full left–right (`𝒜`-equivalence) invariance on `E × K₁` (`Q_chi`- and `Q_psi`-independence)**:
   for any target diffeomorphism 2-jet `(J_chi : F ≃ₗ[ℝ] F, Q_chi : F →ₗ[ℝ] F →ₗ[ℝ] F)` and any
   `u, v : E` with `u ∈ ker DPhi'` or `v ∈ ker DPhi'`, the pulled-back and pushed-forward second jet
   `J_chi (D2Phi' u v) + Q_chi (DPhi' u) (DPhi' v)` agrees modulo `im (J_chi ∘ DPhi0)` with
   `J_chi (D2Phi0 (J_psi u) (J_psi v))`, completely independent of both `Q_psi` and `Q_chi`. -/
theorem theorem_2_1_intrinsic_filtration_gauge_invariance
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (D3Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hD2_symm : ∀ x y : E, D2Phi0 x y = D2Phi0 y x)
    (J_psi : E ≃ₗ[ℝ] E) (Q_psi : E →ₗ[ℝ] E →ₗ[ℝ] E) (C_psi : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) :
    let I1 := LinearMap.range DPhi0
    let q := Submodule.mkQ I1
    let DPhi' : E →ₗ[ℝ] F := DPhi0.comp J_psi.toLinearMap
    let D2Phi' : E →ₗ[ℝ] E →ₗ[ℝ] F :=
      LinearMap.mk₂ ℝ (fun u v => D2Phi0 (J_psi u) (J_psi v) + DPhi0 (Q_psi u v))
        (fun u₁ u₂ v => by simp [map_add]; abel)
        (fun c u v => by simp [map_smul, smul_add])
        (fun u v₁ v₂ => by simp [map_add]; abel)
        (fun c u v => by simp [map_smul, smul_add])
    let D3Phi' : E → E → E → F := fun u v w =>
      D3Phi0 (J_psi u) (J_psi v) (J_psi w) +
      D2Phi0 (Q_psi u v) (J_psi w) +
      D2Phi0 (Q_psi u w) (J_psi v) +
      D2Phi0 (Q_psi v w) (J_psi u) +
      DPhi0 (C_psi u v w)
    (strongPorteousKernel DPhi0 D2Phi0 ≤ porteousKernel DPhi0 D2Phi0 ∧
      porteousKernel DPhi0 D2Phi0 ≤ LinearMap.ker DPhi0) ∧
    (LinearMap.range DPhi' = I1 ∧
      ∀ u : E, u ∈ LinearMap.ker DPhi' ↔ J_psi u ∈ LinearMap.ker DPhi0) ∧
    (∀ u v : E, q (D2Phi' u v) = q (D2Phi0 (J_psi u) (J_psi v))) ∧
    ((∀ v : E, v ∈ porteousKernel DPhi' D2Phi' ↔ J_psi v ∈ porteousKernel DPhi0 D2Phi0) ∧
     (∀ v : E, v ∈ strongPorteousKernel DPhi' D2Phi' ↔
        J_psi v ∈ strongPorteousKernel DPhi0 D2Phi0) ∧
     (∀ u : E, {y : F ⧸ I1 | ∃ v ∈ LinearMap.ker DPhi', q (D2Phi' u v) = y} =
       {y : F ⧸ I1 | ∃ w ∈ LinearMap.ker DPhi0, q (D2Phi0 (J_psi u) w) = y})) ∧
    (∀ u v w : E,
      u ∈ strongPorteousKernel DPhi' D2Phi' →
      v ∈ strongPorteousKernel DPhi' D2Phi' →
      w ∈ strongPorteousKernel DPhi' D2Phi' →
      q (D3Phi' u v w) = q (D3Phi0 (J_psi u) (J_psi v) (J_psi w))) ∧
    (∀ (J_chi : F ≃ₗ[ℝ] F) (Q_chi : F →ₗ[ℝ] F →ₗ[ℝ] F) (u v : E),
      (u ∈ LinearMap.ker DPhi' ∨ v ∈ LinearMap.ker DPhi') →
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D2Phi' u v) + Q_chi (DPhi' u) (DPhi' v)) =
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D2Phi0 (J_psi u) (J_psi v)))) ∧
    (∀ (J_chi : F ≃ₗ[ℝ] F) (Q_chi : F →ₗ[ℝ] F →ₗ[ℝ] F) (C_chi : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] F)
      (u v w : E),
      u ∈ strongPorteousKernel DPhi' D2Phi' →
      v ∈ strongPorteousKernel DPhi' D2Phi' →
      w ∈ strongPorteousKernel DPhi' D2Phi' →
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D3Phi' u v w) + Q_chi (D2Phi' u v) (DPhi' w) +
         Q_chi (D2Phi' u w) (DPhi' v) + Q_chi (D2Phi' v w) (DPhi' u) +
         C_chi (DPhi' u) (DPhi' v) (DPhi' w)) =
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D3Phi0 (J_psi u) (J_psi v) (J_psi w)))) := by
  intro I1 q DPhi' D2Phi' D3Phi'
  have hI1 : LinearMap.range DPhi' = I1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨J_psi x, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨J_psi.symm z, by simp [DPhi']⟩
  have hK1 : ∀ u : E, u ∈ LinearMap.ker DPhi' ↔ J_psi u ∈ LinearMap.ker DPhi0 := by
    intro u
    simp [LinearMap.mem_ker, DPhi']
  have hQ_zero : ∀ z : E, q (DPhi0 z) = 0 := by
    intro z
    exact (Submodule.Quotient.mk_eq_zero I1).mpr ⟨z, rfl⟩
  have hII : ∀ u v : E, q (D2Phi' u v) = q (D2Phi0 (J_psi u) (J_psi v)) := by
    intro u v
    show q (D2Phi0 (J_psi u) (J_psi v) + DPhi0 (Q_psi u v)) = _
    rw [map_add, hQ_zero, add_zero]
  have hK2_iff : ∀ v : E, v ∈ porteousKernel DPhi' D2Phi' ↔ J_psi v ∈ porteousKernel DPhi0 D2Phi0 := by
    intro v
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mp hv1, fun z hz => ?_⟩
      have hpre : J_psi.symm z ∈ LinearMap.ker DPhi' := by
        rw [hK1, J_psi.apply_symm_apply]; exact hz
      have hmem : D2Phi' (J_psi.symm z) v ∈ I1 := by
        rw [← hI1]; exact hv2 (J_psi.symm z) hpre
      have hq0 : q (D2Phi' (J_psi.symm z) v) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [hII, J_psi.apply_symm_apply] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mpr hv1, fun u hu => ?_⟩
      rw [hI1]
      have hmem : D2Phi0 (J_psi u) (J_psi v) ∈ I1 := hv2 (J_psi u) ((hK1 u).mp hu)
      have hq0 : q (D2Phi0 (J_psi u) (J_psi v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [← hII u v] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
  have hK2str_iff : ∀ v : E,
      v ∈ strongPorteousKernel DPhi' D2Phi' ↔ J_psi v ∈ strongPorteousKernel DPhi0 D2Phi0 := by
    intro v
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mp hv1, fun z => ?_⟩
      have hmem : D2Phi' (J_psi.symm z) v ∈ I1 := by
        rw [← hI1]; exact hv2 (J_psi.symm z)
      have hq0 : q (D2Phi' (J_psi.symm z) v) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [hII, J_psi.apply_symm_apply] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mpr hv1, fun u => ?_⟩
      rw [hI1]
      have hmem : D2Phi0 (J_psi u) (J_psi v) ∈ I1 := hv2 (J_psi u)
      have hq0 : q (D2Phi0 (J_psi u) (J_psi v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [← hII u v] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
  have _ := hD2_symm
  refine ⟨⟨fun v ⟨hv1, hv2⟩ => ⟨hv1, fun u _ => hv2 u⟩, fun v ⟨hv1, _⟩ => hv1⟩,
    ⟨hI1, hK1⟩, hII, ⟨hK2_iff, hK2str_iff, ?_⟩, ?_, ?_, ?_⟩
  · intro u
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨J_psi v, (hK1 v).mp hv, (hII u v).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨J_psi.symm w, (hK1 _).mpr (by simpa using hw), ?_⟩
      rw [hII, J_psi.apply_symm_apply]
  · intro u v w hu hv hw
    have hu' := ((hK2str_iff u).mp hu).2
    have hv' := ((hK2str_iff v).mp hv).2
    have hw' := ((hK2str_iff w).mp hw).2
    have h1 : q (D2Phi0 (Q_psi u v) (J_psi w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I1).mpr (hw' (Q_psi u v))
    have h2 : q (D2Phi0 (Q_psi u w) (J_psi v)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I1).mpr (hv' (Q_psi u w))
    have h3 : q (D2Phi0 (Q_psi v w) (J_psi u)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I1).mpr (hu' (Q_psi v w))
    have h4 : q (DPhi0 (C_psi u v w)) = 0 := hQ_zero (C_psi u v w)
    show q (D3Phi0 (J_psi u) (J_psi v) (J_psi w) +
      D2Phi0 (Q_psi u v) (J_psi w) + D2Phi0 (Q_psi u w) (J_psi v) +
      D2Phi0 (Q_psi v w) (J_psi u) + DPhi0 (C_psi u v w)) = _
    simp only [map_add, h1, h2, h3, h4, add_zero]
  · intro J_chi Q_chi u v huv
    have hQchi : Q_chi (DPhi' u) (DPhi' v) = 0 := by
      rcases huv with hu | hv
      · rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker.mp hv, map_zero]
    rw [hQchi, add_zero]
    show Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
      (J_chi (D2Phi0 (J_psi u) (J_psi v) + DPhi0 (Q_psi u v))) = _
    rw [map_add, map_add]
    have hmem : Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (DPhi0 (Q_psi u v))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨Q_psi u v, rfl⟩
    rw [hmem, add_zero]
  · intro J_chi Q_chi C_chi u v w hu hv hw
    have hu0 : DPhi' u = 0 := LinearMap.mem_ker.mp hu.1
    have hv0 : DPhi' v = 0 := LinearMap.mem_ker.mp hv.1
    have hw0 : DPhi' w = 0 := LinearMap.mem_ker.mp hw.1
    rw [hu0, hv0, hw0]
    simp only [map_zero, add_zero]
    have hu' := ((hK2str_iff u).mp hu).2
    have hv' := ((hK2str_iff v).mp hv).2
    have hw' := ((hK2str_iff w).mp hw).2
    have hkill : ∀ y ∈ I1, Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi y) = 0 := by
      rintro y ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have h1 := hkill _ (hw' (Q_psi u v))
    have h2 := hkill _ (hv' (Q_psi u w))
    have h3 := hkill _ (hu' (Q_psi v w))
    have h4 := hkill _ ⟨C_psi u v w, rfl⟩
    show Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
      (J_chi (D3Phi0 (J_psi u) (J_psi v) (J_psi w) +
        D2Phi0 (Q_psi u v) (J_psi w) + D2Phi0 (Q_psi u w) (J_psi v) +
        D2Phi0 (Q_psi v w) (J_psi u) + DPhi0 (C_psi u v w))) = _
    simp only [map_add, h1, h2, h3, h4, add_zero]

/-- **Theorem 3.1 (Multi-Dimensional Finite-Neighborhood Metric Rank Birth)**:
Let `W₀ ≤ E` be a regular complement on which `DPhi0` is coercive (`c₀ ‖w‖ ≤ ‖DPhi0 w‖`), and
let `V₂ ≤ ker DPhi0` be an `r₂(u)`-dimensional birth subspace on which the cokernel projection
`P_perp ∘ D2Phi0 u` is coercive (`c₂ ‖v‖ ≤ ‖P_perp (D2Phi0 u v)‖`, with `P_perp (DPhi0 w) = 0`
and `‖P_perp y‖ ≤ ‖y‖`). Under the explicit remainder bound
`‖DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 u v)‖ ≤ M₁ |t| ‖w‖ + M₂ t² ‖v‖`:
1. **Direct sum**: `W₀ ⊓ V₂ = ⊥` (so `dim(W₀ ⊔ V₂) = dim W₀ + dim V₂`).
2. **Explicit finite radius `t_birth > 0`**: for every `t` with `0 < |t| < t_birth` and every
   nonzero vector `z = w + v` (`w ∈ W₀`, `v ∈ V₂`, `w + v ≠ 0`),
   `DPhi_t t (w + v) ≠ 0`, and hence for any positive-definite outer loss Hessian `D2l`,
   `g_A(t)(w + v, w + v) = D2l (DPhi_t t (w + v)) (DPhi_t t (w + v)) > 0`.
   Thus `g_A(θ₀ + t u)` is strictly positive definite on the entire `(dim W₀ + r₂(u))`-dimensional
   subspace `W₀ ⊔ V₂`, establishing `rank g_A(θ₀ + t u) ≥ rank g_A(θ₀) + r₂(u)` at finite `t`. -/
theorem theorem_3_1_multidim_finite_t_rank_birth
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (DPhi_t : ℝ → E →ₗ[ℝ] F) (D2l : F → F → ℝ)
    (P_perp : F →ₗ[ℝ] F)
    (W0 V2 : Submodule ℝ E) (u : E)
    (c0 c2 L2 M1 M2 : ℝ)
    (hc0 : 0 < c0) (hc2 : 0 < c2) (hL2 : 0 ≤ L2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hV2_ker : V2 ≤ LinearMap.ker DPhi0)
    (hW0_coerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖DPhi0 w‖)
    (hP_ker : ∀ w ∈ W0, P_perp (DPhi0 w) = 0)
    (hP_le : ∀ y : F, ‖P_perp y‖ ≤ ‖y‖)
    (hV2_coerc : ∀ v ∈ V2, c2 * ‖v‖ ≤ ‖P_perp (D2Phi0 u v)‖)
    (hV2_lip : ∀ v ∈ V2, ‖D2Phi0 u v‖ ≤ L2 * ‖v‖)
    (hrem : ∀ (t : ℝ), ∀ w ∈ W0, ∀ v ∈ V2,
      ‖DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 u v)‖ ≤ M1 * |t| * ‖w‖ + M2 * t ^ 2 * ‖v‖)
    (hD2l_pos : ∀ y : F, y ≠ 0 → 0 < D2l y y) :
    W0 ⊓ V2 = ⊥ ∧
    ∃ t_birth : ℝ, 0 < t_birth ∧
      ∀ (t : ℝ), 0 < |t| → |t| < t_birth →
        ∀ w ∈ W0, ∀ v ∈ V2, w + v ≠ 0 →
          DPhi_t t (w + v) ≠ 0 ∧ 0 < D2l (DPhi_t t (w + v)) (DPhi_t t (w + v)) := by
  have hdisj : W0 ⊓ V2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW, hxV⟩
    have h0 : DPhi0 x = 0 := LinearMap.mem_ker.mp (hV2_ker hxV)
    have hle : c0 * ‖x‖ ≤ 0 := by
      simpa [h0] using hW0_coerc x hxW
    have hnorm : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hnorm
  refine ⟨hdisj, ?_⟩
  let A : ℝ := L2 + M2 + 1
  have hA : 0 < A := by dsimp [A]; linarith
  let t1 : ℝ := min 1 (min (c0 / (2 * (M1 + 1))) (c2 / (2 * (M2 + 1))))
  let t2 : ℝ := c0 * c2 / (4 * (4 * M1 * A + 1))
  let t_birth : ℝ := min t1 t2
  have ht1_pos : 0 < t1 := by
    dsimp [t1]
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact div_pos hc0 (by linarith)
    · exact div_pos hc2 (by linarith)
  have ht2_pos : 0 < t2 := by
    dsimp [t2]
    exact div_pos (mul_pos hc0 hc2) (by nlinarith)
  refine ⟨t_birth, lt_min ht1_pos ht2_pos, ?_⟩
  intro t ht_pos ht_lt w hw v hv hwv
  have ht_lt_t1 : |t| < t1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_lt_t2 : |t| < t2 := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have ht_le_1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht_lt_t1 (min_le_left _ _))
  have ht_lt_c0 : |t| < c0 / (2 * (M1 + 1)) :=
    lt_of_lt_of_le ht_lt_t1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_lt_c2 : |t| < c2 / (2 * (M2 + 1)) :=
    lt_of_lt_of_le ht_lt_t1 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hM1t : M1 * |t| ≤ c0 / 2 := by
    have h1 : |t| * (2 * (M1 + 1)) < c0 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M1 + 1))).mp ht_lt_c0
    nlinarith [abs_nonneg t]
  have hM2t : M2 * |t| ≤ c2 / 2 := by
    have h1 : |t| * (2 * (M2 + 1)) < c2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M2 + 1))).mp ht_lt_c2
    nlinarith [abs_nonneg t]
  have hrem_wv := hrem t w hw v hv
  set r := DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 u v) with hr_def
  -- Estimate 1 (cokernel projection): ‖DPhi_t t (w+v)‖ ≥ (c2/2) * |t| * ‖v‖ - M1 * |t| * ‖w‖
  have hest1 : (c2 / 2) * |t| * ‖v‖ - M1 * |t| * ‖w‖ ≤ ‖DPhi_t t (w + v)‖ := by
    have hP_eq : P_perp (DPhi_t t (w + v)) = t • P_perp (D2Phi0 u v) + P_perp r := by
      have hsum : DPhi_t t (w + v) = DPhi0 w + t • D2Phi0 u v + r := by
        rw [hr_def]; abel
      rw [hsum, map_add, map_add, hP_ker w hw, zero_add, map_smul]
    have htri : ‖t • P_perp (D2Phi0 u v)‖ - ‖P_perp r‖ ≤ ‖P_perp (DPhi_t t (w + v))‖ := by
      have := norm_sub_le (P_perp (DPhi_t t (w + v))) (P_perp r)
      have hsub : P_perp (DPhi_t t (w + v)) - P_perp r = t • P_perp (D2Phi0 u v) := by
        rw [hP_eq]; abel
      rw [hsub] at this
      linarith
    have hsmul : ‖t • P_perp (D2Phi0 u v)‖ = |t| * ‖P_perp (D2Phi0 u v)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have h1 : |t| * (c2 * ‖v‖) ≤ |t| * ‖P_perp (D2Phi0 u v)‖ :=
      mul_le_mul_of_nonneg_left (hV2_coerc v hv) (abs_nonneg t)
    have h2 : ‖P_perp r‖ ≤ ‖r‖ := hP_le r
    have h3 : ‖P_perp (DPhi_t t (w + v))‖ ≤ ‖DPhi_t t (w + v)‖ := hP_le _
    have ht_sq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    rw [ht_sq] at hrem_wv
    have hM2tv : M2 * (|t| * |t|) * ‖v‖ ≤ (c2 / 2) * |t| * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right hM2t (mul_nonneg (abs_nonneg t) (norm_nonneg v))
      linarith
    linarith
  -- Estimate 2 (direct): ‖DPhi_t t (w+v)‖ ≥ (c0/2) * ‖w‖ - A * |t| * ‖v‖
  have hest2 : (c0 / 2) * ‖w‖ - A * |t| * ‖v‖ ≤ ‖DPhi_t t (w + v)‖ := by
    have hsum : DPhi_t t (w + v) = DPhi0 w + (t • D2Phi0 u v + r) := by
      rw [hr_def]; abel
    have htri : ‖DPhi0 w‖ - ‖t • D2Phi0 u v + r‖ ≤ ‖DPhi_t t (w + v)‖ := by
      have := norm_sub_le (DPhi_t t (w + v)) (t • D2Phi0 u v + r)
      have hsub : DPhi_t t (w + v) - (t • D2Phi0 u v + r) = DPhi0 w := by
        rw [hsum]; abel
      rw [hsub] at this
      linarith
    have hadd : ‖t • D2Phi0 u v + r‖ ≤ |t| * ‖D2Phi0 u v‖ + ‖r‖ := by
      calc ‖t • D2Phi0 u v + r‖ ≤ ‖t • D2Phi0 u v‖ + ‖r‖ := norm_add_le _ _
        _ = |t| * ‖D2Phi0 u v‖ + ‖r‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hlip : |t| * ‖D2Phi0 u v‖ ≤ |t| * (L2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hV2_lip v hv) (abs_nonneg t)
    have hW := hW0_coerc w hw
    have ht_sq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    rw [ht_sq] at hrem_wv
    have hM2_le : M2 * (|t| * |t|) ≤ M2 * |t| :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg t]) hM2
    have hM2tv : M2 * (|t| * |t|) * ‖v‖ ≤ M2 * |t| * ‖v‖ :=
      mul_le_mul_of_nonneg_right hM2_le (norm_nonneg v)
    have hM1tw : M1 * |t| * ‖w‖ ≤ (c0 / 2) * ‖w‖ :=
      mul_le_mul_of_nonneg_right hM1t (norm_nonneg w)
    dsimp [A]
    nlinarith [norm_nonneg v, norm_nonneg w, abs_nonneg t]
  have hy_pos : 0 < ‖DPhi_t t (w + v)‖ := by
    by_cases hcase : (4 * A / c0) * |t| * ‖v‖ ≤ ‖w‖
    · -- Case 1: w dominates; Estimate 2 gives ≥ (c0/4) * ‖w‖ > 0
      have hw_pos : 0 < ‖w‖ := by
        by_contra hle
        push Not at hle
        have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg w))
        have hv0 : v = 0 := by
          have : (4 * A / c0) * |t| * ‖v‖ ≤ 0 := by simpa [hw0] using hcase
          have hfac : 0 < (4 * A / c0) * |t| := mul_pos (div_pos (by linarith) hc0) ht_pos
          have : ‖v‖ ≤ 0 := by nlinarith
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg v))
        exact hwv (by simp [hw0, hv0])
      have hmul : A * |t| * ‖v‖ ≤ (c0 / 4) * ‖w‖ := by
        have := mul_le_mul_of_nonneg_left hcase (le_of_lt (div_pos hc0 (by norm_num : (0 : ℝ) < 4)))
        have hsimp : (c0 / 4) * ((4 * A / c0) * |t| * ‖v‖) = A * |t| * ‖v‖ := by
          field_simp
        linarith
      nlinarith [mul_pos hc0 hw_pos]
    · -- Case 2: v dominates; Estimate 1 gives > 0
      push Not at hcase
      have hv_pos : 0 < ‖v‖ := by
        by_contra hle
        push Not at hle
        have hv0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg v)
        rw [hv0] at hcase
        linarith [norm_nonneg w]
      have ht2_ineq : |t| * (4 * (4 * M1 * A + 1)) < c0 * c2 :=
        (lt_div_iff₀ (by nlinarith : (0 : ℝ) < 4 * (4 * M1 * A + 1))).mp ht_lt_t2
      have hM1w : M1 * |t| * ‖w‖ ≤ M1 * |t| * ((4 * A / c0) * |t| * ‖v‖) := by
        exact mul_le_mul_of_nonneg_left (le_of_lt hcase) (mul_nonneg hM1 (abs_nonneg t))
      have hcoef : M1 * |t| * (4 * A / c0) < c2 / 4 := by
        rw [div_eq_mul_inv]
        have h1 : 4 * M1 * A * |t| < c0 * c2 / 4 := by nlinarith [abs_nonneg t]
        have h2 : (4 * M1 * A * |t|) * c0⁻¹ < (c0 * c2 / 4) * c0⁻¹ :=
          mul_lt_mul_of_pos_right h1 (inv_pos.mpr hc0)
        have h3 : (c0 * c2 / 4) * c0⁻¹ = c2 / 4 := by field_simp
        linarith
      have hstrict : M1 * |t| * ((4 * A / c0) * |t| * ‖v‖) < (c2 / 4) * |t| * ‖v‖ := by
        have htv : 0 < |t| * ‖v‖ := mul_pos ht_pos hv_pos
        have := mul_lt_mul_of_pos_right hcoef htv
        linarith
      nlinarith [mul_pos ht_pos hv_pos]
  have hy_ne : DPhi_t t (w + v) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy_pos; exact lt_irrefl 0 hy_pos
  exact ⟨hy_ne, hD2l_pos _ hy_ne⟩

/-- **Theorem 3.1 (Bilinear Curvature–Birth Coupling and Automatic Inertness of `K₂`, `K₂_str`)**:
At any stationary point `D_θ L(θ₀) = 0` (i.e. `∀ w : E, Dl (DPhi0 w) = 0`) of `L = ℓ ∘ Φ`:
1. **Bilinear Curvature–Birth Coupling**: for *any* `(u, v) ∈ E × K₁`, if
   `H_L(u, v) = H_B(u, v) ≠ 0` (covering both pure singular saddles `u = v ∈ K₁ \ K₂` with
   `H_B(v, v) < 0`, positive-curvature singular minima `H_B(v, v) > 0`, and mixed saddles
   `u ∈ W₀, v ∈ K₂ \ K₂_str`), then `II_u(v) = mkQ (im DPhi0) (D2Phi0 u v) ≠ 0` (forcing
   `r₂(u) ≥ 1` quadratic Metric Birth along `u`).
2. **Automatic inertness of `K₂` on `K₁`**: for every `v ∈ porteousKernel DPhi0 D2Phi0` and every
   `u ∈ ker DPhi0`, `H_L(v, u) = D2l (DPhi0 v) (DPhi0 u) + Dl (D2Phi0 u v) = 0`.
3. **Global inertness of `K₂_str` across all of `E`**: for every `v ∈ strongPorteousKernel DPhi0 D2Phi0`
   and every `w : E`, `H_L(v, w) = D2l (DPhi0 v) (DPhi0 w) + Dl (D2Phi0 w v) = 0`. -/
theorem theorem_3_1_saddle_birth_and_K2_inert
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hstat : ∀ w : E, Dl (DPhi0 w) = 0) :
    (∀ u : E, ∀ v ∈ LinearMap.ker DPhi0,
      D2l (DPhi0 u) (DPhi0 v) + Dl (D2Phi0 u v) ≠ 0 →
      Submodule.mkQ (LinearMap.range DPhi0) (D2Phi0 u v) ≠ 0) ∧
    (∀ v ∈ porteousKernel DPhi0 D2Phi0, ∀ u ∈ LinearMap.ker DPhi0,
      D2l (DPhi0 v) (DPhi0 u) + Dl (D2Phi0 u v) = 0) ∧
    (∀ v ∈ strongPorteousKernel DPhi0 D2Phi0, ∀ w : E,
      D2l (DPhi0 v) (DPhi0 w) + Dl (D2Phi0 w v) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hv hne hzero
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv
    have hmem : D2Phi0 u v ∈ LinearMap.range DPhi0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range DPhi0)).mp hzero
    rcases hmem with ⟨w, hw⟩
    have h0 : Dl (D2Phi0 u v) = 0 := by rw [← hw]; exact hstat w
    rw [hv0, map_zero, zero_add, h0] at hne
    exact hne rfl
  · intro v hv u hu
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv.1
    rcases hv.2 u hu with ⟨z, hz⟩
    rw [hv0, map_zero, LinearMap.zero_apply, zero_add, ← hz, hstat z]
  · intro v hv w
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv.1
    rcases hv.2 w with ⟨z, hz⟩
    rw [hv0, map_zero, LinearMap.zero_apply, zero_add, ← hz, hstat z]

/-- **Continuous Function-Preserving Symmetry Lies in `K₂_str`**:
For any smooth family of function-preserving reparameterizations `Φ(ψ_α(θ)) ≡ Φ(θ)` (`ψ_0 = id`),
differentiating `DΦ_{ψ_α(θ)}(Dψ_α(θ) w) = DΦ_θ(w)` at `α = 0` yields the infinitesimal gauge
identities `DPhi0 v0 = 0` and `D2Phi0 w v0 = -DPhi0 (A0 w)` for all `w : E`, where `v0` is the
infinitesimal generator and `A0 = ∂²ψ_α / ∂α∂θ |_{0, θ_0}`. Consequently, every continuous
gauge-symmetry tangent `v0` lies unconditionally in the strong Porteous kernel `K₂_str`. -/
theorem theorem_continuous_gauge_symmetry_mem_K2_str
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (v0 : E) (A0 : E →ₗ[ℝ] E)
    (h_ker : DPhi0 v0 = 0)
    (h_gauge : ∀ w : E, D2Phi0 w v0 = -DPhi0 (A0 w)) :
    v0 ∈ strongPorteousKernel DPhi0 D2Phi0 := by
  refine ⟨LinearMap.mem_ker.mpr h_ker, fun w => ?_⟩
  refine ⟨-(A0 w), ?_⟩
  rw [map_neg, h_gauge w]

/-- **1-Jet Transversality Forces `K₂_str = {0}`**:
Under surjective `w ↦ II_w ∈ Hom(K₁, C₁)` with `C₁ ≠ {0}`, `strongPorteousKernel DPhi0 D2Phi0 = ⊥`. -/
theorem theorem_transversality_forces_K2_str_eq_bot
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hC1_nontriv : ∃ c : F ⧸ LinearMap.range DPhi0, c ≠ 0)
    (htransv : ∀ α : LinearMap.ker DPhi0 →ₗ[ℝ] (F ⧸ LinearMap.range DPhi0),
      ∃ w : E, ∀ v : LinearMap.ker DPhi0,
        Submodule.mkQ (LinearMap.range DPhi0) (D2Phi0 w v.1) = α v) :
    strongPorteousKernel DPhi0 D2Phi0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv; by_contra hv_ne
  rcases hC1_nontriv with ⟨c, hc⟩
  let v_sub : LinearMap.ker DPhi0 := ⟨v, hv.1⟩
  have hv_sub_ne : v_sub ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val h0)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℝ ({v_sub} : Set (LinearMap.ker DPhi0)))
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ (LinearMap.ker DPhi0) v_sub hv_sub_ne
  let α : LinearMap.ker DPhi0 →ₗ[ℝ] (F ⧸ LinearMap.range DPhi0) :=
    ((LinearMap.toSpanSingleton ℝ (F ⧸ LinearMap.range DPhi0) c).comp e.symm.toLinearMap).comp
      (Submodule.projectionOnto _ _ hQ)
  obtain ⟨w, hw⟩ := htransv α
  have hmem : Submodule.mkQ (LinearMap.range DPhi0) (D2Phi0 w v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hv.2 w)
  have hv_mem : v_sub ∈ Submodule.span ℝ ({v_sub} : Set (LinearMap.ker DPhi0)) :=
    Submodule.subset_span (Set.mem_singleton v_sub)
  have hproj : Submodule.projectionOnto _ _ hQ v_sub = ⟨v_sub, hv_mem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨v_sub, hv_mem⟩
  have he1 : e 1 = ⟨v_sub, hv_mem⟩ := by ext; simp [e]
  have hαv : α v_sub = c := by
    simp only [α, LinearMap.comp_apply, hproj, ← he1, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply, one_smul]
  exact hc (by have := hw v_sub; rw [hαv] at this; exact this.symm.trans hmem)

end
end
end Paper.JetFiltration.SingularFiltration
