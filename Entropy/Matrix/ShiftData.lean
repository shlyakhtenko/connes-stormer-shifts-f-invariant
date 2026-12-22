import Entropy.Matrix.ShiftChart
import Entropy.Matrix.ShiftDensity
import Entropy.Matrix.ProductAction

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem matrix_shift_data (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    let N := shiftClosure ν G
    let p := matrixProductState ν G
    ∃ (S : TensorSystem G (infiniteMatrixAlgebra G I))
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (α : G →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (m : ModularModel (vnData N) p.GNS),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual N) S α (shiftInclusion ν G) ∧
      m.ξ = cyclicVector p ∧
      (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
      (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
      ∃ (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
        (u : ChannelFamily (vnData N) (fun A : Finset G => Config A I)),
        (∀ A, u.ch A = projectedRestriction S r (shiftInclusion ν G) A) ∧
        (∀ g, Translates u (Equiv.mulLeft g) (α g)) ∧
        (∀ A i k, u.ch A (single i k 1) = shiftInclusion ν G
          (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
        ∀ A x y, (jointDensity (modularPair m) (u.ch A) (u.ch A)).matrix x y =
          ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  intro N p
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  obtain ⟨U,hf,hu,hN⟩ := matrix_product_normal_shift ν G
  obtain ⟨ξ,_,hd,hw⟩ := matrix_product_cyclic ν G
  let α := vnAction N U hN
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  have hg : Generating (concretePredual N) S α (shiftInclusion ν G) := by
    refine matrix_product_generating (M := vnData N) (concretePredual N) S α (shiftInclusion ν G)
      p.gnsStarAlgHom N.toStarSubalgebra.subtype ξ ?_ Subtype.val_injective
      (vn_normal N) hd (fun a => a.property) (fun _ => rfl) (productFunctional ν G) hw
      (productFunctional_one ν G) b (fun t => (ν.real {t} : ℂ)) (site_word_state ν S b hb)
    intro g x
    apply Subtype.ext
    exact (congrArg p.gnsStarAlgHom (Subtype.ext (hs g x))).trans (hu g x).symm
  obtain ⟨r,u,hr,hw',ht⟩ := full_chart_units S b (shiftInclusion ν G) α hg.2.1
  obtain ⟨m,hξ,ha,hj,_,hp⟩ := shift_joint_power ν hν S b hb u hw'
  have hi := vn_pair_covariance N U hN m ha (fun g => by rw [hξ]; exact hf g)
    (fun g => hj g (U g) (hf g) (fun a => (hu g a).trans
      (congrArg p.gnsStarAlgHom (Subtype.ext (hs g a)).symm)))
  exact ⟨S,b,α,m,hb,hg,hξ,ha,hi,r,u,hr,ht,hw',hp⟩

end
end Entropy
