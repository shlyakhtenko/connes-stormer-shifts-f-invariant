import Entropy.Matrix.ModuleVariationalUpper
import Entropy.Matrix.StateModel
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] (A : VonNeumannAlgebra H) (Ω : H)

def moduleVectorTrace : (H →L[ℂ] H) →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp ((vecForm Ω).restrictScalars ℝ)

theorem module_standard_projection
    (hd : DenseRange (fun a : A.toStarSubalgebra => a.val Ω)) :
    (vectorOrbit A Ω).starProjection = 1 := by
  ext z
  exact Submodule.starProjection_eq_self_iff.mpr (show z ∈ vectorOrbit A Ω from hd z)

theorem module_standard_separating
    (hd : DenseRange (fun a : A.toStarSubalgebra => a.val Ω))
    (x : H →L[ℂ] H) (hx : x ∈ A.commutant) (hz : x Ω = 0) : x = 0 := by
  ext z
  refine hd.induction_on (p := fun u => x u = 0) z
    (isClosed_eq x.continuous continuous_const) ?_
  intro a
  change x (a.val Ω) = 0
  rw [← ContinuousLinearMap.mul_apply,← mem_commutant_iff.mp hx _ a.property,
    ContinuousLinearMap.mul_apply,hz,map_zero]

theorem module_standard_trace (hΩ : ‖Ω‖ = 1)
    (hd : DenseRange (fun a : A.toStarSubalgebra => a.val Ω))
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (hu : ∀ g, U g Ω = Ω)
    (C : VonNeumannAlgebra H) (hc : C = (C ⊔ A).commutant)
    (hs : ∀ g x, x ∈ C ↔ (U g).conjStarAlgEquiv x ∈ C)
    (he : ∀ x ∈ C, (∀ g, (U g).conjStarAlgEquiv x = x) →
      ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)) :
    ModuleLabelTrace A.commutant C (moduleVectorTrace Ω) (vectorOrbit A Ω).starProjection 1 U := by
  have ht : A = stateCentralizer A Ω := by
    apply le_antisymm
    · exact fun x hx => (stateCentralizer_iff A Ω _).mpr ⟨hx,hτ _ hx⟩
    exact fun x hx => ((stateCentralizer_iff A Ω x).mp hx).1
  have h := trace_eigen_span A Ω (vecForm_one Ω hΩ) hd hτ
  have h' := (module_eigen_dual A Ω h).1
  have hc' (x : H →L[ℂ] H) (hx : x ∈ A.commutant) : x ∈ stateCentralizer A.commutant Ω := by
    apply (module_orbit_central _ _ (module_eigen_test _ _ h') hx).mpr
    rw [← module_eigen_orbit A Ω h,← ht]
    exact hd _
  have heq (c : ℂ) : moduleVectorTrace Ω (c • (1 : H →L[ℂ] H)) = c.re := by
    change (vecForm Ω (c • (1 : H →L[ℂ] H))).re = _
    rw [map_smul,vecForm_one Ω hΩ,smul_eq_mul,mul_one]
  rw [module_standard_projection A Ω hd]
  refine ⟨?_,?_,?_,A.commutant.one_mem,by simp,zero_lt_one,by simpa using heq,heq,?_,?_,
    fun x hx y hy => congrArg Complex.re (((stateCentralizer_iff _ _ _).mp (hc' x hx)).2 y hy),
    ?_,hs,?_,fun _ => map_one _,he⟩
  · rw [hc]; exact vn_commute_mono le_sup_right
  · exact le_trans hc.le (vn_commute_mono le_sup_left)
  · intro x hx hy
    rw [hc]
    have hle : C.commutant ⊓ A.commutant ≤ (C ⊔ A).commutant :=
      vn_commute_flip (sup_le (vn_commute_flip inf_le_left) (vn_commute_flip inf_le_right))
    apply hle
    rw [← sInf_pair,vn_intersection_iff]
    rintro _ (rfl|h)
    · exact hy
    rw [Set.mem_singleton_iff.mp h]
    exact hx
  · intro x y hxy
    have hh := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hxy)).2 Ω
    change (⟪Ω,x Ω⟫_ℂ).re ≤ (⟪Ω,y Ω⟫_ℂ).re
    change 0 ≤ (⟪(y-x) Ω,Ω⟫_ℂ).re at hh
    rw [← inner_conj_symm,Complex.conj_re] at hh
    rw [ContinuousLinearMap.sub_apply,inner_sub_right] at hh
    exact sub_nonneg.mp hh
  · intro x hx hz
    change (⟪Ω,x (star x Ω)⟫_ℂ).re = 0 at hz
    rw [← ContinuousLinearMap.adjoint_inner_left x,← ContinuousLinearMap.star_eq_adjoint] at hz
    change RCLike.re ⟪star x Ω,star x Ω⟫_ℂ = 0 at hz
    rw [← norm_sq_eq_re_inner] at hz
    have hz' := module_standard_separating A Ω hd _ (A.commutant.toStarSubalgebra.star_mem' hx)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    exact star_eq_zero.mp hz'
  · intro b _
    obtain ⟨w,hw⟩ := concrete_normal A.commutant Ω (b Ω)
    exact ⟨w,fun a => congrArg Complex.re (hw a)⟩
  intro g x _
  change (⟪Ω,(U g).conjStarAlgEquiv x Ω⟫_ℂ).re = (⟪Ω,x Ω⟫_ℂ).re
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show (U g).symm Ω = Ω from (U g).symm_apply_eq.mpr (hu g).symm]
  exact congrArg Complex.re ((congrArg (fun v => ⟪v,U g (x Ω)⟫_ℂ)
    (hu g).symm).trans ((U g).inner_map_map Ω _))
end
end Entropy
