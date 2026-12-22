import Entropy.Matrix.ModuleVariationalMirror
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] {A : VonNeumannAlgebra H}
  (U : G →* (H ≃ₗᵢ[ℂ] H))

def moduleAction : G →* (operatorData H ≃⋆ₐ[ℂ] operatorData H) where
  toFun g := (U g).conjStarAlgEquiv
  map_one' := by
    apply StarAlgEquiv.ext
    intro a
    rw [map_one]
    rfl
  map_mul' g h := by
    apply StarAlgEquiv.ext
    intro a
    rw [map_mul]
    rfl

variable (m : ModularModel (vnData A) H)
  (ha : ∀ (a : A.toStarSubalgebra) x, m.act a x = a.val x)
  (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))
  (ht : ∀ x ∈ A, ∀ y ∈ A, vecForm m.ξ (x*y) = vecForm m.ξ (y*x))

include ha hd ht in
theorem module_tracial_flip (x : H →L[ℂ] H) (hx : x ∈ A) :
    m.J (x m.ξ) = star x m.ξ := by
  have hs := A.toStarSubalgebra.star_mem' hx
  have he : stateEigen A m.ξ ((1:ℝ)^2) (star x) :=
    ⟨hs,fun b hb => by simpa using ht _ hs b hb⟩
  simpa using spectral_conjugation m ha hd zero_lt_one he

include ha hd ht in
theorem module_mirror_covariant
    (hu : ∀ g, U g m.ξ = m.ξ)
    (hc : ∀ g x, x ∈ A → (U g).conjStarAlgEquiv x ∈ A) (g : G) (x : H →L[ℂ] H) :
    (U g).conjStarAlgEquiv (mirror m x) = mirror m ((U g).conjStarAlgEquiv x) := by
  have hj (z : H) : U g (m.J z) = m.J (U g z) := by
    have hJ := anti_continuous m.J m.anti
    refine (spectral_cyclic m hd).induction_on
      (p := fun w => U g (m.J w) = m.J (U g w)) z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    have he (b : H →L[ℂ] H) : U g (b m.ξ) = (U g).conjStarAlgEquiv b m.ξ := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        show (U g).symm m.ξ = m.ξ from (U g).symm_apply_eq.mpr (hu g).symm]
    rw [module_tracial_flip m ha hd ht _ a.property,he,he,
      module_tracial_flip m ha hd ht _ (hc g _ a.property),map_star]
  ext z
  obtain ⟨w,rfl⟩ := (U g).surjective z
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    mirror_apply,← hj]

theorem module_action_fixed (Ω : H) (hu : ∀ g, U g Ω = Ω) (g : G) (a : operatorData H) :
    moduleOperator (moduleAction U g a) Ω = U g (moduleOperator a Ω) := by
  change (U g).conjStarAlgEquiv (moduleOperator a) Ω = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,show (U g).symm Ω = Ω from (U g).symm_apply_eq.mpr (hu g).symm]
end
end Entropy
