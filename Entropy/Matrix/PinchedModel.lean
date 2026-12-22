import Entropy.Matrix.PinchedClosure
import Entropy.Matrix.LiftChannel
import Entropy.Matrix.Modular

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)

theorem pinched_channel :
    ∃ φ : Channel T (vnData (pinchedClosure π P)), ∀ x,
      (φ x : (pinchedClosure π P).toStarSubalgebra).val = π (P x) := by
  let A := pinchedClosure π P
  let N := normalClosure π
  let f : A.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
    A.toStarSubalgebra.subtype.codRestrict _ (fun a => pinched_le π P _ a.property)
  let u := (homChannel (A := T) (B := vnData N) (normalInclusion π)).comp P
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun y : N.toStarSubalgebra => y.val) h)
  have hu (x : T) : ∃ y, f y = u x := ⟨⟨_,pinched_contains π P x⟩,rfl⟩
  obtain ⟨φ,hφ⟩ := lift_channel (M := vnData A) (N := vnData N) f hi u hu
  exact ⟨φ,fun x => congrArg Subtype.val (hφ x)⟩

variable {A N : AlgebraData} (f : A →⋆ₐ[ℂ] N) (m : ModularModel N H)

def restrictModular : ModularModel A H where
  ξ := m.ξ
  norm := m.norm
  act := m.act.comp f.toAlgHom.toLinearMap
  one := by intro x; change m.act (f 1) x = x; rw [map_one,m.one]
  mul := by
    intro a b x
    change m.act (f (a*b)) x = m.act (f a) (m.act (f b) x)
    rw [map_mul,m.mul]
  adjoint := by
    intro a x y
    change ⟪x,m.act (f (star a)) y⟫_ℂ = ⟪m.act (f a) x,y⟫_ℂ
    rw [map_star,m.adjoint]
  J := m.J
  invol := m.invol
  anti := m.anti
  fixed := m.fixed
  commute a b := m.commute (f a) (f b)

omit [CompleteSpace H] in
theorem restrict_modular_form (a b : A) :
    (modularPair (restrictModular f m)).form a b = (modularPair m).form (f a) (f b) := by
  rw [modular_formula,modular_formula,← map_star]
  rfl

end
end Entropy
