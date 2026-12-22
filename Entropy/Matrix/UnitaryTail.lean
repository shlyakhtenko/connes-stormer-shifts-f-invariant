import Entropy.Matrix.OppositeTail

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {H K G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {T : AlgebraData} (S : TensorSystem G T)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (K →L[ℂ] K))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

theorem unitary_tail (m : ModularModel (vnData (normalClosure π)) H)
    {Ω : K} (L : NormalRealization (oppositeChart m π) Y m.ξ Ω)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range) (A : Finset G)
    (x : H →L[ℂ] H) (hx : x ∈ sitesJoin (leftSites S π) (↑A : Set G)ᶜ)
    (y : (normalClosure (oppositeChart m π)).toStarSubalgebra)
    (hy : y.val = mirror m (star x))
    (hu : x ∈ unitary (H →L[ℂ] H)) :
    L.act y ∈ unitary (K →L[ℂ] K) ∧
    L.act y ∈ sitesJoin (rightSites S Y b) (↑A : Set G)ᶜ := by
  refine ⟨?_,opposite_tail S π Y b m L j hj A x hx y hy⟩
  have hone : mirror m 1 = 1 := by ext z; simp [mirror_apply,m.invol]
  have h₁ : star y*y = 1 := by
    apply Subtype.ext
    change star y.val*y.val = 1
    rw [hy,← mirror_star,star_star,← mirror_mul,hu.2,hone]
  have h₂ : y*star y = 1 := by
    apply Subtype.ext
    change y.val*star y.val = 1
    rw [hy,← mirror_star,star_star,← mirror_mul,hu.1,hone]
  exact ⟨by rw [← map_star,← map_mul,h₁,map_one],by rw [← map_star,← map_mul,h₂,map_one]⟩

end
end Entropy
