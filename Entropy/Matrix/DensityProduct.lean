import Entropy.Matrix.SumProduct
import Entropy.Matrix.ShiftData

namespace Entropy
open Matrix MeasureTheory Finset Unitary
noncomputable section
set_option maxHeartbeats 600000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (D : Density I)
  (ν : Measure I) [IsProbabilityMeasure ν]
  {G : Type} [Group G] [DecidableEq G]

theorem density_product_state (hν : ∀ i, ν.real {i} = weights D i)
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x) (A : Finset G) (X : G → Matrix I I ℂ) :
    productFunctional ν G (A.noncommProd
      (fun g => S.site g (b (conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D) (X g))))
      (fun i _ j _ hij => S.commute i j hij _ _)) =
      ∏ g ∈ A, (D.matrix * X g).trace := by
  have h1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg (productFunctional ν G) h
    exact one_ne_zero (h1.symm.trans (e.trans (map_zero _)))⟩⟩
  refine (product_site_state S b (productFunctional ν G) (fun i => (ν.real {i} : ℂ))
    (site_word_state ν S b hb) h1 A (fun g => conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D) (X g))).trans ?_
  apply prod_congr rfl
  intro g _
  simp only [hν,eigen_state]

end
end Entropy
