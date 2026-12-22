import Entropy.Matrix.OppositeSites
import Entropy.Matrix.ShiftCharts
import Entropy.Matrix.CoupledImplementer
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

variable [Infinite G] {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem product_implementer (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) (A : Finset G) :
    let p := matrixProductState ν G
    let T := infiniteMatrixAlgebra G I
    let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    let ξ := cyclicVector p
    ∀ (U : G → p.GNS ≃ₗᵢ[ℂ] p.GNS) (_ : ∀ g, U g ξ = ξ)
      (_ : ∀ g a, (U g).conjStarAlgEquiv (π a) = π (S.shift g a))
      (_ : ∀ g a, a ∈ normalClosure π ↔ (U g).conjStarAlgEquiv a ∈ normalClosure π)
      (ρ : T →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L) (X : NormalRealization π ρ ξ Ω)
      (W : G → L →L[ℂ] L) (_ : ∀ g, W g Ω = Ω)
      (_ : ∀ g a v, W g (ρ a v) = ρ (S.shift g a) (W g v))
      (x : (normalClosure π).toStarSubalgebra), x.val ∈ sitesJoin (leftSites S π) A →
      ∀ g, ∃ u : (normalClosure π).toStarSubalgebra, u.val ∈ unitary (p.GNS →L[ℂ] p.GNS) ∧
        u.val ∈ stateCentralizer (normalClosure π) ξ ∧
        W g (X.act x Ω) = X.act (u*x*star u) Ω := by
  intro p T π ξ U hf hu hn ρ Ω X W hw hwρ x hx g
  obtain ⟨_,_,j,hr,hj,he⟩ := shift_word_charts ν G hν S b hb
  rw [image_block (left_site_image S π) A (j A) (hr A) (π.comp (j A)) rfl,represented_block] at hx
  obtain ⟨a,ha⟩ := hx
  rw [show x = normalInclusion π (j A a) from Subtype.ext ha.symm]
  exact coupling_local_implementer π ξ j (localUnits S.site S.commute (baseHom S b)) hj
    S.shift (fun g k _ _ => (S.shifted g k _).symm) U hf hu hn A
    (fun i k => (blockWeight (rootMass ν) i / blockWeight (rootMass ν) k)^2) (he A)
    ρ Ω X W hw hwρ a g
end
end Entropy
