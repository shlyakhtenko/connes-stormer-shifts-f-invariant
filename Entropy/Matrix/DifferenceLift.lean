import Entropy.Matrix.TomitaSolution

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


theorem difference_lift (b : H →L[ℂ] H) (hb : b ∈ M.commutant) :
    ∃ a ∈ M, tomitaDifference (orbitStandard M ξ hc hs) (b ξ) = a ξ ∧
      tomitaDifference (orbitStandard M ξ hc hs) (star b ξ) = star a ξ := by
  let z : M.commutant.toStarSubalgebra := ⟨b,hb⟩
  let x := realPart z
  let y := imaginaryPart z
  have h : x.val.val + Complex.I • y.val.val = b :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  obtain ⟨u,_,hu⟩ := selfadjoint_difference M ξ hc hs x
  obtain ⟨v,_,hv⟩ := selfadjoint_difference M ξ hc hs y
  have hx : star x.val.val = x.val.val := congrArg Subtype.val x.property.star_eq
  have hy : star y.val.val = y.val.val := congrArg Subtype.val y.property.star_eq
  have hu' : star u.val.val = u.val.val := congrArg Subtype.val u.property.star_eq
  have hv' : star v.val.val = v.val.val := congrArg Subtype.val v.property.star_eq
  refine ⟨u.val.val - Complex.I • v.val.val,M.toStarSubalgebra.sub_mem u.val.property
    (M.toStarSubalgebra.smul_mem v.val.property _),?_,?_⟩
  · rw [← h,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,
      tomita_difference_I,hu,hv,neg_smul,← sub_eq_add_neg]
    rfl
  rw [← h,star_add,star_smul,hx,hy,star_sub,star_smul,hu',hv',Complex.star_def,Complex.conj_I,
    neg_smul,neg_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply,map_add,map_neg,tomita_difference_I,hu,hv,neg_smul,
    neg_neg,sub_neg_eq_add]
  rfl

end
end Entropy
