import Entropy.Matrix.ModuleLabelLog
namespace Entropy
open ClosedSubmodule Real Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : VonNeumannAlgebra H) (Ω : H)
  (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
  (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
  (hn : ∀ z ∈ A.commutant, T ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re)

include hτ hn in
theorem module_corner_araki (D : H →L[ℂ] H) (hd : D ∈ A.commutant)
    (he : (vectorOrbit A Ω).starProjection * star D = star D) :
    HasArakiValue A (D Ω) (vectorPositive A Ω) (cornerDivergence T (star D * D)) := by
  let ρ := star D * D
  let B := modularContraction A (D Ω) (vectorPositive A Ω)
  have hp : 0 ≤ ρ := star_mul_self_nonneg D
  have ha := IsSelfAdjoint.of_nonneg hp
  have hm : ρ ∈ A.commutant := A.commutant.mul_mem (A.commutant.toStarSubalgebra.star_mem' hd) hd
  have hr : (vectorOrbit A Ω).starProjection * ρ = ρ := by
    unfold ρ
    rw [← mul_assoc,he]
  have hv (x) (hx : x ∈ A) : x (D Ω) = D (x Ω) :=
    DFunLike.congr_fun (mem_commutant_iff.mp hd x hx) Ω
  have hs (y : H) : star D y ∈ vectorOrbit A Ω :=
    Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun he y)
  have hi (x : H) : B (D x) = D (cfc labelRatio ρ x) :=
    module_label_intertwine A Ω D (D Ω) hv hs hτ x
  obtain ⟨h₁,h₂⟩ := modular_contraction_bounds A (D Ω) (vectorPositive A Ω)
  have hspec : spectrum ℝ (cfc labelRatio ρ) ⊆ Icc (0:ℝ) 1 := by
    rw [cfc_map_spectrum labelRatio ρ ha (label_ratio_cont hp)]
    rintro _ ⟨x,hx,rfl⟩
    exact label_ratio_mem (spectrum_nonneg_of_nonneg hp hx)
  have hb : spectrum ℝ B ⊆ Icc (0:ℝ) 1 := fun _ hx => positive_contraction_spectrum _ h₁ h₂ hx
  have limit := label_log_limit hp
  have hval : cornerDivergence T ρ = ⟪Ω,(-cfc negMulLog ρ) Ω⟫_ℝ := by
    have h := hn _ (module_eta_mem A.commutant ha hm)
    rw [module_eta_support ha hr] at h
    rw [cornerDivergence,h,ContinuousLinearMap.neg_apply,inner_neg_right,inner_real_eq_re_inner]
    rfl
  change Tendsto (fun n => ⟪D Ω,cfc (regularizedLog n) B (D Ω)⟫_ℝ) atTop
    (𝓝 (cornerDivergence T ρ))
  rw [hval]
  have hcont : Continuous (fun a : H →L[ℂ] H => ⟪Ω,a Ω⟫_ℝ) := by fun_prop
  apply (hcont.continuousAt.tendsto.comp limit).congr
  intro n
  rw [cfc_intertwine_on _ _ _ (cfc_predicate _ _) (IsSelfAdjoint.of_nonneg h₁) hi
    hspec hb (label_log_cont n)]
  simp only [Function.comp_apply,ρ,ContinuousLinearMap.mul_apply,inner_real_eq_re_inner,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
end
end Entropy
