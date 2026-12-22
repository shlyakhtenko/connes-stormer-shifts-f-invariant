import Entropy.Matrix.ProductImplementer
import Entropy.Matrix.ProductExterior
import Entropy.Matrix.UniformTailVariation
import Entropy.Matrix.MirrorReiter
import Entropy.Matrix.CompatibleProduct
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

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSingletonClass G]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

theorem product_local_reiter (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo) (hη : ∀ i, 0 < η.real {i})
    (hc : ∀ g x, (R.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1) (hν : ∀ i, 0 < ν.real {i})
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
      (W : G → L ≃ₗᵢ[ℂ] L) (_ : ∀ g, W g Ω = Ω)
      (_ : ∀ g a v, W g (ρ a v) = ρ (S.shift g a) (W g v))
      (x : (normalClosure π).toStarSubalgebra), x.val ∈ sitesJoin (leftSites S π) A →
    ∀ t : ℝ, 0 < t → stateEigen (normalClosure π) ξ t x.val → x.val ξ ≠ 0 →
    ‖Ω‖ = 1 →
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
    (∀ n : ℕ, ∀ᵐ i ∂r.law, let N := sitesJoin (rightSites R Y c) (enlargement f i (n+1))
      DenseRange (fun a : ((normalClosure ρ ⊔ N).commutant ⊔ N).toStarSubalgebra => a.val Ω)) →
    ∀ (α : G → (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure π) ξ).toStarSubalgebra)
      (V : G → q.GNS ≃ₗᵢ[ℂ] q.GNS),
      (∀ g a, (V g).conjStarAlgEquiv (δ a) = δ (R.shift g a)) →
      (∀ g a, (θ (α g a)).val = (V g).conjStarAlgEquiv (θ a).val) →
      (∀ g a v, W g (X.act (centralElement _ ξ a) v) = X.act (centralElement _ ξ (α g a)) (W g v)) →
      (∀ g a v, W g (σ (θ a) v) = σ (θ (α g a)) (W g v)) →
    let P := localMirror (testLeft _ ξ _ _ θ (leftSites R δ) X.act)
      (testRight _ ξ _ _ θ (leftSites R δ) σ) LocalTest.support
    (∀ K : Finset G, P (↑K)ᶜ (X.act x Ω) = 0) →
    ∃ μ : ℕ → Measure RankTwo, (∀ n, IsProbabilityMeasure (μ n)) ∧
      ∀ s : RankTwo, Tendsto (fun n => discreteVariation
        ((μ n).map (fun y => s⁻¹*y)) (μ n)) atTop (nhds 0) := by
  intro p T π ξ U hu hu' hn ρ Ω X W hw hwρ x ha t ht hx hne hΩ q B δ m hm θ Y Z σ hcomm hv hθ hd
    α V hV hα hX hY P hz
  obtain ⟨Q,hQ,hmeas,hch,hcov⟩ := compatible_product_projections η R c hη hc r e f hf h₀
    _ ξ X.act Ω hΩ m hm m.ξ rfl θ Y Z hcomm
    (fun a => ⟨centralElement _ ξ a,oppositeElement δ m (centralElement _ _ (θ a)),rfl,rfl,hv a⟩)
    _ X.inside hd
  have hv' := uniform_tail_variation ν S b η R c hη hc f hf hν hb A U hu hu' hn ρ Ω X
    (fun g => (W g).toContinuousLinearEquiv.toContinuousLinearMap) hw hwρ x ha t ht hx hne
    (fun g => (W g).norm_map) m hm θ Y Z hcomm hv hθ
  have hne' : X.act x Ω ≠ 0 := by
    rw [← norm_ne_zero_iff,coupled_orbit_norm _ ξ X.act Ω X.state]
    exact norm_ne_zero_iff.mpr hne
  exact mirror_reiter r e f hf h₀ _ hne' _ _ _ Q hQ hmeas (hch.mono fun _ h => h.1)
    W (hcov α V W hV hα hX hY) hv' hz
end
end Entropy
