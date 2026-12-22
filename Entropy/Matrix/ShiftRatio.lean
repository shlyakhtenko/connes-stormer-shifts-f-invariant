import Entropy.Matrix.MatrixMatch
import Entropy.Matrix.BaseRatio
namespace Entropy
open MeasureTheory Matrix MulOpposite
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (η : Measure J) [IsProbabilityMeasure η]
  {ι : Type} [DecidableEq ι] [Fintype ι]

open scoped NNReal

theorem shift_ratio_le (hrank : 1 < Fintype.card ι)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let p := matrixProductState ν (FreeGroup ι)
    let q := matrixProductState η (FreeGroup ι)
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η (FreeGroup ι)) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : (FreeGroup ι) →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν (FreeGroup ι) α → presentedAction η (FreeGroup ι) β →
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      massRatioGroup ν hν ≤ massRatioGroup η hη := by
  intro p q V W μ τ α β hα hβ θ hθ heq
  obtain ⟨S,T,b,c,u,v,hb,hc,_,_,hm⟩ := presented_matching ν η hrank hν hη α β hα hβ
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨i,k⟩,rfl⟩
  let z := massUnit ν hν i / massUnit ν hν k
  obtain ⟨x,hx,hne⟩ := base_ratio_eigen ν hν S b hb i k
  have hz : (z.val : ℝ) ≠ 0 := fun h => z.ne_zero (NNReal.eq h)
  obtain ⟨_,_,_,w,_,_,_,_,hw,hn,_⟩ := hm θ hθ heq _ x hz hx hne
  exact shift_ratio_mem η hη T c hc z w hw hn

/-- Theorem 6.5 for centralizer shifts of faithful finite probability vectors. -/
theorem shift_ratio_eq (hrank : 1 < Fintype.card ι)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let p := matrixProductState ν (FreeGroup ι)
    let q := matrixProductState η (FreeGroup ι)
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η (FreeGroup ι)) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : (FreeGroup ι) →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν (FreeGroup ι) α → presentedAction η (FreeGroup ι) β →
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      massRatioGroup ν hν = massRatioGroup η hη := by
  intro p q V W μ τ α β hα hβ θ hθ heq
  refine le_antisymm (shift_ratio_le ν η hrank hν hη α β hα hβ θ hθ heq)
    (shift_ratio_le η ν hrank hη hν β α hβ hα θ.symm ?_ ?_)
  · intro a
    exact (hθ (θ.symm a)).symm.trans (congrArg τ (θ.apply_symm_apply a))
  intro g a
  apply θ.injective
  change θ (θ.symm (β g a)) = θ (α g (θ.symm a))
  rw [θ.apply_symm_apply,heq,θ.apply_symm_apply]

end
end Entropy
