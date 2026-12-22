import Entropy.Matrix.UniformExterior
import Entropy.Matrix.StandardCoupling
import Entropy.Matrix.ShiftCharts
namespace Entropy
open MeasureTheory Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (S : TensorSystem G (infiniteMatrixAlgebra G I))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

theorem product_exhaustion (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) (f : ℕ → G) (hf : Function.Surjective f) :
    let p := matrixProductState ν G
    let π : (infiniteMatrixAlgebra G I).carrier →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    let η := cyclicVector p
    let D := normalClosure π
    oppositeCyclic D η ∧
    ∀ u ∈ stateCentralizer D η, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ y ∈ sitesJoin (leftSites S π) (initialSites f n),
        y ∈ stateCentralizer D η ∧ ‖(u-y) η‖ < ε := by
  intro p π η D
  obtain ⟨_,hcyc,j,hr,_,he⟩ := shift_word_charts ν G hν S b hb
  have hd : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set (infiniteMatrixAlgebra G I).carrier))
    simp_rw [hr]
    exact S.dense
  exact ⟨hcyc,local_central_exhaustion η S π f hf (rootMass ν) j hr he hd (cyclic_dense p)⟩
end
end Entropy
