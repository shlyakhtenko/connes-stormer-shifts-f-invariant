import Entropy.Matrix.LawPresentedMatching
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
  {G : Type} [Group G] [DecidableEq G] [Countable G] [Infinite G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]

open scoped NNReal

theorem law_shift_ratio_le (law : GaboriauLyonsInput G)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν G α → presentedAction η G β →
      ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (Z : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
      implementsProductShift ν G U → implementsProductShift η G Z →
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val = (U g).conjStarAlgEquiv a.val) →
      (∀ g (a : W.toStarSubalgebra), (β g a : W.toStarSubalgebra).val = (Z g).conjStarAlgEquiv a.val) →
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      massRatioGroup ν hν ≤ massRatioGroup η hη := by
  intro p q V W μ τ α β hα hβ U Z hU hZ hU' hZ' θ hθ heq
  obtain ⟨S,T,b,c,u,v,hb,hc,_,_,hm⟩ := law_presented_matching ν η law hν hη α β hα hβ U Z hU hZ hU' hZ'
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨i,k⟩,rfl⟩
  let z := massUnit ν hν i / massUnit ν hν k
  obtain ⟨x,hx,hne⟩ := base_ratio_eigen ν hν S b hb i k
  have hz : (z.val : ℝ) ≠ 0 := fun h => z.ne_zero (NNReal.eq h)
  obtain ⟨_,_,_,w,_,_,_,_,hw,hn,_⟩ := hm θ hθ heq _ x hz hx hne
  exact shift_ratio_mem η hη T c hc z w hw hn


theorem law_shift_ratio_eq (law : GaboriauLyonsInput G)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν G α → presentedAction η G β →
      ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (Z : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
      implementsProductShift ν G U → implementsProductShift η G Z →
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val = (U g).conjStarAlgEquiv a.val) →
      (∀ g (a : W.toStarSubalgebra), (β g a : W.toStarSubalgebra).val = (Z g).conjStarAlgEquiv a.val) →
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      massRatioGroup ν hν = massRatioGroup η hη := by
  intro p q V W μ τ α β hα hβ U Z hU hZ hU' hZ' θ hθ heq
  refine le_antisymm (law_shift_ratio_le ν η law hν hη α β hα hβ U Z hU hZ hU' hZ' θ hθ heq)
    (law_shift_ratio_le η ν law hη hν β α hβ hα Z U hZ hU hZ' hU' θ.symm ?_ ?_)
  · intro a
    exact (hθ (θ.symm a)).symm.trans (congrArg τ (θ.apply_symm_apply a))
  intro g a
  apply θ.injective
  change θ (θ.symm (β g a)) = θ (α g (θ.symm a))
  rw [θ.apply_symm_apply,heq,θ.apply_symm_apply]

theorem law_all_matching (law : GaboriauLyonsInput G)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν G α → presentedAction η G β →
      ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (Z : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
      implementsProductShift ν G U → implementsProductShift η G Z →
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val = (U g).conjStarAlgEquiv a.val) →
      (∀ g (a : W.toStarSubalgebra), (β g a : W.toStarSubalgebra).val = (Z g).conjStarAlgEquiv a.val) →
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ∀ g : massRatioGroup ν hν, matchedCorner (shiftClosure ν G) (cyclicVector p)
        (shiftClosure η G) (cyclicVector q) θ (g.val.val : ℝ) := by
  intro p q V W μ τ α β hα hβ U Z hU hZ hU' hZ' θ hθ heq
  obtain ⟨S,T,b,c,u,v,hb,hc,_,_,hm⟩ := law_presented_matching ν η law hν hη α β hα hβ U Z hU hZ hU' hZ'
  let M := shiftClosure ν G
  let ξ := cyclicVector p
  obtain ⟨hsep,_,_⟩ := shift_charts ν G hν S b hb
  have hf (a) (ha : a ∈ stateCentralizer M ξ) (h : a ∈ (stateCentralizer M ξ).commutant) :
      ∃ c : ℂ, a = c • (1 : p.GNS →L[ℂ] p.GNS) :=
    matrix_centralizer_irreducible ν G hν a ((stateCentralizer_iff _ _ _).mp ha).1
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

theorem law_shift_lifting (law : GaboriauLyonsInput G)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let ξ := cyclicVector p
    let ζ := cyclicVector q
    let M := shiftClosure ν G
    let N := shiftClosure η G
    let A := stateCentralizer M ξ
    let B := stateCentralizer N ζ
    ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (V : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
      implementsProductShift ν G U → implementsProductShift η G V →
    ∀ θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] B.toStarSubalgebra,
      (∀ a, vecForm ζ (θ a).val = vecForm ξ a.val) →
      (∀ i (a : A.toStarSubalgebra), centralGraph A B θ
        ((U i).conjStarAlgEquiv a.val) ((V i).conjStarAlgEquiv (θ a).val)) →
      massRatioGroup ν hν = massRatioGroup η hη ∧ liftedShifts ν η (massRatioGroup η hη) U V θ := by
  intro p q ξ ζ M N A B U V hU hV θ hφ he
  obtain ⟨α,hα,hα'⟩ := implemented_presentation ν hν U hU
  obtain ⟨β,hβ,hβ'⟩ := implemented_presentation η hη V hV
  have hθ (i : G) (a : A.toStarSubalgebra) : θ (α i a) = β i (θ a) := by
    obtain ⟨u,hu,hv⟩ := he i a
    have e : (α i a : A.toStarSubalgebra) = u := Subtype.ext ((hα' i a).trans hu)
    exact (congrArg θ e).trans (Subtype.ext (hv.symm.trans (hβ' i (θ a)).symm))
  have hr := law_shift_ratio_eq ν η law hν hη α β hα hβ U V hU hV hα' hβ' θ hφ hθ
  refine ⟨hr,matrix_lifting ν η hν hη hr U V hU hV θ hφ he ?_⟩
  intro g
  have hg : g.val ∈ massRatioGroup ν hν := by rw [hr]; exact g.property
  exact law_all_matching ν η law hν hη α β hα hβ U V hU hV hα' hβ' θ hφ hθ ⟨g.val,hg⟩

end
end Entropy
