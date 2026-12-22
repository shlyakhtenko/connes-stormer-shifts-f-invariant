import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import Entropy.Matrix.TracialAbelian

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

def realOrbitMap : selfAdjoint M.toStarSubalgebra →ₗ[ℝ] H where
  toFun a := a.val.val ξ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def realOrbit : ClosedSubmodule ℝ H := (LinearMap.range (realOrbitMap M ξ)).closure

theorem real_orbit_mem (a : selfAdjoint M.toStarSubalgebra) :
    a.val.val ξ ∈ realOrbit M ξ := subset_closure (s := Set.range (realOrbitMap M ξ)) ⟨a,rfl⟩

theorem real_orbit_cyclic (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ)) :
    realOrbit M ξ ⊔ (realOrbit M ξ).mulI = ⊤ := by
  let S := realOrbit M ξ
  apply top_unique
  intro x _
  refine hc.induction_on (p := fun w => w ∈ S ⊔ S.mulI) x (S ⊔ S.mulI).isClosed ?_
  intro a
  have e := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart a)
  change a.val ξ ∈ S ⊔ S.mulI
  rw [← e]
  change (realPart a).val.val ξ + I • (imaginaryPart a).val.val ξ ∈ S ⊔ S.mulI
  apply (S ⊔ S.mulI).toSubmodule.add_mem
  · exact (show S ≤ S ⊔ S.mulI from le_sup_left) (real_orbit_mem M ξ _)
  apply (show S.mulI ≤ S ⊔ S.mulI from le_sup_right)
  rw [mem_mapEquiv_iff,scalarSMulCLE_symm_apply,Units.smul_def,Units.val_inv_eq_inv_val,
    val_UnitI,inv_smul_smul₀ I_ne_zero]
  exact real_orbit_mem M ξ _

theorem real_orbit_im {x : H} (hx : x ∈ realOrbit M ξ)
    (b : selfAdjoint M.commutant.toStarSubalgebra) :
    (⟪x,b.val.val ξ⟫_ℂ).im = 0 := by
  refine closure_minimal (s := Set.range (realOrbitMap M ξ))
    (t := {w | (⟪w,b.val.val ξ⟫_ℂ).im = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hx
  rintro _ ⟨a,rfl⟩
  change (⟪a.val.val ξ,b.val.val ξ⟫_ℂ).im = 0
  have ha : star a.val.val = a.val.val := congrArg Subtype.val a.property.star_eq
  have hb : star b.val.val = b.val.val := congrArg Subtype.val b.property.star_eq
  have he := mem_commutant_iff.mp b.val.property a.val.val a.val.property
  have h : ⟪a.val.val ξ,b.val.val ξ⟫_ℂ = ⟪b.val.val ξ,a.val.val ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right a.val.val,← ContinuousLinearMap.star_eq_adjoint,
      ha,← ContinuousLinearMap.adjoint_inner_right b.val.val,← ContinuousLinearMap.star_eq_adjoint,
      hb,← ContinuousLinearMap.mul_apply,he]
    rfl
  have hh := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (a.val.val ξ) (b.val.val ξ))
  rw [conj_im,← h] at hh
  linarith

theorem real_orbit_separating (hs : ∀ a ∈ M, a ξ = 0 → a = 0) :
    realOrbit M ξ ⊓ (realOrbit M ξ).mulI = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨h₁,h₂⟩ := ClosedSubmodule.mem_inf.mp hx
  rw [mem_mapEquiv_iff,scalarSMulCLE_symm_apply,Units.smul_def,Units.val_inv_eq_inv_val,
    val_UnitI,inv_I] at h₂
  have he (b : selfAdjoint M.commutant.toStarSubalgebra) : ⟪x,b.val.val ξ⟫_ℂ = 0 := by
    have h := real_orbit_im M ξ h₂ b
    apply Complex.ext
    · simpa [inner_smul_left] using h
    exact real_orbit_im M ξ h₁ b
  apply ClosedSubmodule.mem_bot.mpr
  apply ext_inner_right ℂ
  intro v
  refine (separating_opposite_cyclic M ξ hs).induction_on
    (p := fun w => ⟪x,w⟫_ℂ = ⟪(0:H),w⟫_ℂ) v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  have e := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart b)
  rw [inner_zero_left,← e]
  change ⟪x,(realPart b).val.val ξ + I • (imaginaryPart b).val.val ξ⟫_ℂ = 0
  rw [inner_add_right,inner_smul_right,he,he,mul_zero,add_zero]

def orbitStandard (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hs : ∀ a ∈ M, a ξ = 0 → a = 0) : StandardSubspace H :=
  ⟨realOrbit M ξ,real_orbit_separating M ξ hs,real_orbit_cyclic M ξ hc⟩

end
end Entropy
