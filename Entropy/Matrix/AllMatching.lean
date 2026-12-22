import Entropy.Matrix.ShiftRatio
import Entropy.Matrix.RatioOccurs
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

theorem all_matching (hrank : 1 < Fintype.card ι)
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
      ∀ g : massRatioGroup ν hν, matchedCorner (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
        (shiftClosure η (FreeGroup ι)) (cyclicVector q) θ (g.val.val : ℝ) := by
  intro p q V W μ τ α β hα hβ θ hθ heq
  obtain ⟨S,T,b,c,u,v,hb,hc,_,_,hm⟩ := presented_matching ν η hrank hν hη α β hα hβ
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Infinite (FreeGroup ι) := free_rank_infinite ι
  let M := shiftClosure ν (FreeGroup ι)
  let ξ := cyclicVector p
  obtain ⟨hsep,_,_⟩ := shift_charts ν (FreeGroup ι) hν S b hb
  have hf (a) (ha : a ∈ stateCentralizer M ξ) (h : a ∈ (stateCentralizer M ξ).commutant) :
      ∃ c : ℂ, a = c • (1 : p.GNS →L[ℂ] p.GNS) :=
    matrix_centralizer_irreducible ν (FreeGroup ι) hν a ((stateCentralizer_iff _ _ _).mp ha).1
      (fun d hd => (VonNeumannAlgebra.mem_commutant_iff.mp h d hd).symm)
  let i := Classical.arbitrary I
  obtain ⟨x,hx,hn⟩ := base_ratio_eigen ν hν S b hb i i
  letI : Nontrivial p.GNS := ⟨x ξ,0,fun h => hn (hsep x hx.1 h)⟩
  have hne (u : ℝ≥0ˣ) : (u.val : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr u.ne_zero
  have hframe (u : ℝ≥0ˣ) (z) (hz : stateEigen M ξ (u.val : ℝ) z) (hnz : z ≠ 0) :=
    matched_frame M ξ _ _ θ hf hsep (hne u) (hm θ hθ heq _ z (hne u) hz hnz)
  intro g
  obtain ⟨z,hz,hnz⟩ := ratio_occurs M ξ ν hν (base_ratio_eigen ν hν S b hb) hframe g
  exact hm θ hθ heq _ z (hne g.val) hz hnz

end
end Entropy
