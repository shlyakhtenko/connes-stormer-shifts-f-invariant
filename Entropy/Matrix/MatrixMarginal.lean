import Entropy.Matrix.CentralMatching
import Entropy.Matrix.CentralizerShift
import Entropy.Matrix.CouplingLimits
namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem implemented_marginal (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i})
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (him : implementsProductShift ν G U) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (m : ModularModel (vnData (shiftClosure ν G)) p.GNS)
      (r : VectorPairing (vnData V) p.GNS)
      (z : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val =
          (U g).conjStarAlgEquiv a.val) ∧
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      m.ξ = cyclicVector p ∧
      CentralMarginal (A := T) p.gnsStarAlgHom m φ τ V.toStarSubalgebra.subtype ∧
      (∀ a b, r.form a b = τ (a*b)) ∧
      (∀ g a b, r.form (α g a) (α g b) = r.form a b) ∧ LocalEntropyLaw r q z ∧
      (∀ A i k, z.ch A (single i k 1) =
        φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) := by
  intro T p V q τ
  obtain ⟨S,b,P,hb,hP,φ,α,m',himp,hφ,hg,_,ha',hinv,htr,r,z,hproj,_,hz,hv⟩ :=
    implemented_shift_data ν G hν U him
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let s := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord s i k := hw' A i k
  have hr (A) : (j A).range = (S.incl A).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨w A x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (w A).surjective x
      exact ⟨y,rfl⟩
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  let ξ := cyclicVector p
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  have hq (i : I) : rootMass ν i ≠ 0 := (Real.sqrt_pos.mpr (hν i)).ne'
  have hw (a : T) : ⟪ξ,π a ξ⟫_ℂ = p a := by
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 a
  have hn : ⟪ξ,ξ⟫_ℂ = 1 := by
    simpa only [map_one,ContinuousLinearMap.one_apply,h1] using hw 1
  have hp (A) (i k : Config A I) : ⟪ξ,π (j A (single i k 1)) ξ⟫_ℂ =
      if i = k then (blockWeight (rootMass ν) i : ℂ)^2 else 0 := by
    rw [hw,hj,rootMass_sq]
    exact site_word_state ν S b hb A i k
  obtain ⟨m,hm,ha,he⟩ := product_modular_model π _ hq s j hj ξ hd' (cyclic_dense p) hn hp
  refine ⟨S,b,φ,α,m,modularPair m',z,himp,hb,hg,hm,?_,htr,hinv,?_,hz⟩
  · refine central_marginal_of_pinch (rootMass ν) (fun i => Real.sqrt_pos.mpr (hν i)) j ha
      (fun A X => by rw [hm]; exact he A X) P hd' ?_
      (by rw [hm]; exact cyclic_dense p) (by rw [hm]; exact fun a => a.property)
      (by rw [hm]; exact fun _ => rfl) hφ
    intro A i k
    have hs (l : Config A I) : blockWeight (rootMass ν) l ^ 2 = blockWeight q l := by
      simp only [blockWeight,rootMass,q]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun _ _ => Real.sq_sqrt measureReal_nonneg)
    rw [hj,hP,hs,hs]
  · exact ⟨modular_symmetry m',fun A => (hv A).1,fun A => (hv A).2.2,
      fun y => vn_exhaust V m' ha' S r φ α hg z hproj y⟩

theorem matrix_marginal (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (m : ModularModel (vnData (shiftClosure ν G)) p.GNS)
      (r : VectorPairing (vnData V) p.GNS)
      (z : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      m.ξ = cyclicVector p ∧
      CentralMarginal (A := T) p.gnsStarAlgHom m φ τ V.toStarSubalgebra.subtype ∧
      (∀ a b, r.form a b = τ (a*b)) ∧
      (∀ g a b, r.form (α g a) (α g b) = r.form a b) ∧ LocalEntropyLaw r q z ∧
      (∀ A i k, z.ch A (single i k 1) =
        φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) := by
  obtain ⟨U,h⟩ := matrix_product_normal_shift ν G
  obtain ⟨S,b,φ,α,m,r,z,_,k⟩ := implemented_marginal ν G hν U h
  exact ⟨S,b,φ,α,m,r,z,k⟩

end
end Entropy
