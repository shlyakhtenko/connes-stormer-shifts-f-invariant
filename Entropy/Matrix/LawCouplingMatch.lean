import Entropy.Matrix.LawProductMatch
import Entropy.Matrix.ImplementationOnSites
import Entropy.Matrix.EnlargedMatrix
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

theorem law_coupling_match (r : GaboriauLyonsInput G) (hη : ∀ i, 0 < η.real {i})
    (hc : ∀ g x, (R.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) :
    let p := matrixProductState ν G
    let T := infiniteMatrixAlgebra G I
    let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    let ξ := cyclicVector p
    let q := matrixProductState η G
    let B := infiniteMatrixAlgebra G J
    let δ : B →⋆ₐ[ℂ] (q.GNS →L[ℂ] q.GNS) := q.gnsStarAlgHom
    ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (V : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
    implementsProductShift ν G U → implementsProductShift η G V →
    ∀ (ρ : T →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L) (ξ₀ : p.GNS) (_ : ξ₀ = ξ)
      (X : NormalRealization π ρ ξ₀ Ω)
      (W : G → L ≃ₗᵢ[ℂ] L) (_ : ∀ g, W g Ω = Ω)
      (_ : ∀ g a v, W g (ρ a v) = ρ (S.shift g a) (W g v)), ‖Ω‖ = 1 →
    ∀ (m : ModularModel (vnData (normalClosure δ)) q.GNS)
      (ζ : q.GNS) (_ : m.ξ = ζ) (_ : ζ = cyclicVector q)
      (θ : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure δ) ζ).toStarSubalgebra)
      (Y : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
      (Z : NormalRealization (oppositeChart m δ) Y m.ξ Ω),
    (∀ a y, Commute (X.act a) (Z.act y)) →
    (∀ a : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra,
      ∃ (x : (normalClosure π).toStarSubalgebra)
        (y : (normalClosure (oppositeChart m δ)).toStarSubalgebra),
        x.val = a.val ∧ y.val = mirror m (star (θ a).val) ∧ X.act x Ω = Z.act y Ω) →
    (∀ a, vecForm ζ (θ a).val = vecForm ξ a.val) →
    (∀ (f : ℕ → G) (k : ℕ), f 0 = 1 → 0 < k →
      ∀ᵐ i ∂r.law, DenseRange (fun a :
        (regionCondition (leftSites S ρ) (rightSites R Y c) f k i).toStarSubalgebra =>
          a.val Ω)) →
    ∀ (α : G → (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure π) ξ).toStarSubalgebra),
      (∀ g a, (θ (α g a)).val = (V g).conjStarAlgEquiv (θ a).val) →
      (∀ g a, (α g a).val = (U g).conjStarAlgEquiv a.val) →
      (∀ g b v, W g (Y (MulOpposite.op b) v) = Y (MulOpposite.op (R.shift g b)) (W g v)) →
    Dense (Submodule.span ℂ {z | ∃ a, ∃ b, Y b (ρ a Ω) = z} : Set L) →
    ∀ t : ℝ, ∀ x, t ≠ 0 → stateEigen (normalClosure π) ξ t x → x ≠ 0 →
      matchedCorner (normalClosure π) ξ (normalClosure δ) ζ θ t := by
  intro p T π ξ q B δ U V hu hv ρ Ω ξ₀ h₀ X W hw hwρ hΩ m ζ hm he θ Y Z hcomm hmir hθ hd
    α hα hU hy hjoint
  subst ξ₀ ζ
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI := joint_second_countable S R ρ Y Ω hjoint
  letI : MeasurableSpace RankTwo := ⊤
  letI : MeasurableSingletonClass RankTwo := ⟨fun _ => trivial⟩
  letI : Infinite RankTwo := free_rank_infinite (Fin 2)
  obtain ⟨g,hg⟩ := exists_surjective_nat G
  let f : ℕ → G := fun n => Nat.casesOn n 1 g
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨n,rfl⟩ := hg x
    exact ⟨n+1,rfl⟩
  refine law_product_match ν S b η R c r (Infinite.natEmbedding RankTwo) hη hc f hf rfl hν hb
    U hu.1 (implementation_on_sites ν S b hb U hu) hu.2.2 ρ Ω X W hw hwρ hΩ m he θ Y Z hcomm
    ?_ hθ ?_ α V (implementation_on_sites η R c hc V hv) hα (fun g => by rw [he]; exact hv.1 g)
    hU hy hjoint
  · intro a
    obtain ⟨x,y,hx,hy',e⟩ := hmir a
    have hx' : x = centralElement _ ξ a := Subtype.ext hx
    have hy'' : y = oppositeElement δ m (centralElement _ _ (θ a)) := Subtype.ext hy'
    rw [hx',hy''] at e
    exact e
  intro n
  have h := hd f (n+1) rfl (Nat.succ_pos n)
  unfold regionCondition regionQ at h
  rw [sites_full S ρ] at h
  exact h
end
end Entropy
