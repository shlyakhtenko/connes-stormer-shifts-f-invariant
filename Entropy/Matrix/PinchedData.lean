import Entropy.Matrix.PinchedAbstract
import Entropy.Matrix.LocalPairExtension
import Entropy.Matrix.CentralizerFactor
import Entropy.Matrix.PinchedGenerating
import Entropy.Matrix.ShiftChart
import Entropy.Matrix.ShiftDensity
import Entropy.Matrix.ProductAction

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

  {K : Type} [Fintype K] [DecidableEq K] (l : I → K)

theorem pinched_shift_data (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (P : Channel T T),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        tensorWord (labelUnits l S b) i k) ∧
      let V := pinchedClosure (T := T) p.gnsStarAlgHom P
      ∃ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (m : ModularModel (vnData V) p.GNS),
        (∀ x, (φ x : V.toStarSubalgebra).val = p.gnsStarAlgHom (P x)) ∧
        Generating (concretePredual V) S α φ ∧ m.ξ = cyclicVector p ∧
        (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
        (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
        EigenDetermines m ∧
        ∃ (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
          (v : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
          (∀ A, v.ch A = projectedRestriction S r φ A) ∧
          (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
          (∀ A i k, v.ch A (single i k 1) =
            φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
          ∀ A x y, (jointDensity (modularPair m) (v.ch A) (v.ch A)).matrix x y =
            ∏ g : A, (labelDensity ν l).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  intro T p
  let N := shiftClosure ν G
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  obtain ⟨U,hf,hu,hN⟩ := matrix_product_normal_shift ν G
  obtain ⟨ξ,_,hd,hw⟩ := matrix_product_cyclic ν G
  let α := vnAction N U hN
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  have hU (g : G) (a : T) : (U g).conjStarAlgEquiv (π a) = π (S.shift g a) :=
    (hu g a).trans (congrArg p.gnsStarAlgHom (Subtype.ext (hs g a)).symm)
  have he (g : G) (a : T) : shiftInclusion ν G (S.shift g a) = α g (shiftInclusion ν G a) :=
    Subtype.ext (hU g a).symm
  obtain ⟨_,u,_,hw',_⟩ := full_chart_units S b (shiftInclusion ν G) α he
  obtain ⟨m,hξ,ha,hj,heig,hp⟩ := shift_joint_power ν hν S b hb u hw'
  obtain ⟨P,hP,φ,β,m',hφ,hg,he',hdet,hJ,ha',hi,ht⟩ := pinched_model_data ν l S b π U hU ξ hd
    (productFunctional ν G) hw (productFunctional_one ν G) (site_word_state ν S b hb)
    m ha (fun g => by rw [hξ]; exact hf g) (fun g => hj g (U g) (hf g) (hU g))
    u hw' hp
  refine ⟨S,b,P,hb,hP,φ,β,m',hφ,hg,he'.trans hξ,ha',hi,?_,ht⟩
  apply local_eigen_determines S b φ hdet m'
  · intro a ha₀ hz
    rw [he',hξ] at hz
    exact cyclic_separates π (cyclicVector p) m hξ ha (cyclic_dense p) a (pinched_le π P a ha₀) hz
  intro A i k
  obtain ⟨c,hc,hx⟩ := heig A i k
  refine ⟨c,hc,?_⟩
  dsimp only
  rw [hJ,he',hφ,hP,label_word_apply]
  split
  · exact hx
  simp

end
end Entropy
