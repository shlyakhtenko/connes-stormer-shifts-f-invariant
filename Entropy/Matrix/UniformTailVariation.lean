import Entropy.Matrix.ProductImplementer
import Entropy.Matrix.ProductExterior
import Entropy.Matrix.ExteriorVariation
namespace Entropy
open MeasureTheory Filter Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (S : TensorSystem G (infiniteMatrixAlgebra G I))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

variable [Infinite G] [Countable G] {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (η : Measure J) [IsProbabilityMeasure η]
  (R : TensorSystem G (infiniteMatrixAlgebra G J))
  (c : Matrix J J ℂ ≃⋆ₐ[ℂ] R.base)

/-- Lemma 7.5. The same bound applies to every compatible joint defect law.
The error is chosen before the family of projections or the exterior event. -/
theorem uniform_tail_variation (hη : ∀ i, 0 < η.real {i})
    (hc : ∀ g x, (R.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) (f : ℕ → G) (hf : Function.Surjective f) (hν : ∀ i, 0 < ν.real {i})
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
    ∀ t : ℝ, 0 < t → stateEigen (normalClosure π) ξ t x.val → x.val ξ ≠ 0 →
    (∀ g v, ‖W g v‖ = ‖v‖) →
    let q := matrixProductState η G
    let B := infiniteMatrixAlgebra G J
    let δ : B →⋆ₐ[ℂ] (q.GNS →L[ℂ] q.GNS) := q.gnsStarAlgHom
    ∀ (m : ModularModel (vnData (normalClosure δ)) q.GNS)
      (_ : m.ξ = cyclicVector q)
      (θ : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra)
      (Y : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
      (Z : NormalRealization (oppositeChart m δ) Y m.ξ Ω),
    let σ := rightCentral δ m Y Z
    (∀ a y, Commute (X.act a) (Z.act y)) →
    (∀ a, X.act (centralElement (normalClosure π) ξ a) Ω = σ (θ a) Ω) →
    (∀ a, vecForm m.ξ (θ a).val = vecForm ξ a.val) →
    let v := (‖X.act x Ω‖ : ℂ)⁻¹ • X.act x Ω
    let localOp := fun n => awayFrom (testLeft (normalClosure π) ξ (normalClosure δ) m.ξ θ (leftSites R δ) X.act)
      (testRight (normalClosure π) ξ (normalClosure δ) m.ξ θ (leftSites R δ) σ) LocalTest.support (initialSites f n)
    ∀ g, uniformExterior f (W g v) v localOp := by
  intro p T π ξ U hu hu' hn ρ Ω X W hw hwρ x ha t ht hx hne hW q B δ m hm θ Y Z σ hcomm hv hθ v localOp g
  have hs := product_implementer ν S b hν hb A U hu hu' hn ρ Ω X W hw hwρ x ha g
  exact product_exterior η R c hη hc f hf _ ξ X.act Ω X.state x ht hx hne
    (W g) (hW g) hs m hm θ Y Z hcomm hv hθ
end
end Entropy
