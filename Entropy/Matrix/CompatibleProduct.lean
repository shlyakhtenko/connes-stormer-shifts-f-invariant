import Entropy.Matrix.ProductSiteField
import Entropy.Matrix.SiteRerooting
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

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSingletonClass G]
  {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [MeasurableSpace L] [BorelSpace L]

/-- Lemma 7.3 for the matrix product coupling. The last density hypothesis
is Proposition 7.2, one almost-sure assertion for each finite prefix. -/
theorem compatible_product_projections (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x)
    (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (M : VonNeumannAlgebra H) (ξ : H) (X : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (Ω : L) (hΩ : ‖Ω‖ = 1) :
    let p := matrixProductState ν G
    let T := infiniteMatrixAlgebra G I
    let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    ∀ (m : ModularModel (vnData (normalClosure π)) p.GNS)
      (_ : m.ξ = cyclicVector p) (ζ : p.GNS) (_ : ζ = m.ξ)
      (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure π) ζ).toStarSubalgebra)
      (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
      (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω),
    let ρ := fun a => normalRight π m Y Z (centralElement (normalClosure π) ζ a)
    (∀ x y, Commute (X x) (Z.act y)) →
    (∀ a, ∃ (x : M.toStarSubalgebra) (y : (normalClosure (oppositeChart m π)).toStarSubalgebra),
      x.val = a.val ∧ y.val = mirror m (star (θ a).val) ∧ X x Ω = Z.act y Ω) →
    ∀ B : VonNeumannAlgebra L, (∀ a, X a ∈ B) →
    (∀ n : ℕ, ∀ᵐ i ∂r.law, let R := sitesJoin (rightSites S Y b) (enlargement f i (n+1))
      DenseRange (fun a : ((B ⊔ R).commutant ⊔ R).toStarSubalgebra => a.val Ω)) →
    let W := leftSites S π
    let A := testLeft M ξ _ _ θ W X
    let D := testRight M ξ _ _ θ W ρ
    ∃ Q : (RankTwo → G) → G → L →L[ℂ] L,
      (∀ i x y, Commute (Q i x) (Q i y)) ∧
      (∀ a (v : (RankTwo → G) → L), Measurable v → Measurable (fun i => Q i a (v i))) ∧
      (∀ᵐ i ∂r.law, (∀ n, SiteChart (enlargement f i (n+1))
        (localMirror A D LocalTest.support) (Q i)) ∧
      (∀ n, ∀ y ∈ enlargement f i (n+1), Q i y = vacantProjection (enlargement f i (n+1))
        (localMirror A D LocalTest.support) y) ∧
      ∀ y (K : Finset G), y ∉ K → ∀ a, (θ a).val ∈ sitesJoin W K →
        Commute (X (centralElement M ξ a)) (Q i y) ∧ Commute (ρ (θ a)) (Q i y)) ∧
      ∀ (α : G → (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
          (stateCentralizer M ξ).toStarSubalgebra)
        (V : G → p.GNS ≃ₗᵢ[ℂ] p.GNS) (U : G → L ≃ₗᵢ[ℂ] L),
        (∀ g a, (V g).conjStarAlgEquiv (π a) = π (S.shift g a)) →
        (∀ g a, (θ (α g a)).val = (V g).conjStarAlgEquiv (θ a).val) →
        (∀ g a v, U g (X (centralElement M ξ a) v) = X (centralElement M ξ (α g a)) (U g v)) →
        (∀ g a v, U g (ρ (θ a) v) = ρ (θ (α g a)) (U g v)) →
        ∀ᵐ i ∂r.law, ∀ s y,
          (U (i s)⁻¹).conjStarAlgEquiv (Q i y) = Q (rerootMap s i) ((i s)⁻¹ * y) := by
  intro p T π m hm ζ hz θ Y Z ρ hc hv B hx hd W A D
  obtain ⟨Q,hQ,hmQ,he⟩ := product_site_field ν S b hν hb r e f hf h₀ M ξ X Ω hΩ
    m hm ζ hz θ Y Z hc hv B hx hd
  refine ⟨Q,hQ,hmQ,he,?_⟩
  intro α V U hV hθ hX hY
  exact site_rerooting M ξ _ _ θ W X ρ r e f hf h₀ α V
    (fun g => image_covariance S (left_site_image S π) g (V g) (hV g))
    hθ U hX hY Q (he.mono fun _ h => h.1)
end
end Entropy
