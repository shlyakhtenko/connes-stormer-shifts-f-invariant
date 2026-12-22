import Entropy.Matrix.ProjectedCorner
import Entropy.Matrix.ProductMatch
import Entropy.Matrix.CentralProjection
namespace Entropy
open VonNeumannAlgebra MulOpposite
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {H K L G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {U T : AlgebraData} (S : TensorSystem G T)
  (ρ : U →⋆ₐ[ℂ] (H →L[ℂ] H)) (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (X : U →⋆ₐ[ℂ] (L →L[ℂ] L))
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

include b in
theorem projected_product_match [Nontrivial H] (ξ : H)
    (m : ModularModel (vnData (normalClosure π)) K)
    (θ : (stateCentralizer (normalClosure ρ) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
      (stateCentralizer (normalClosure π) m.ξ).toStarSubalgebra)
    (hθ : ∀ a, vecForm m.ξ (θ a).val = vecForm ξ a.val)
    (Ω : L) (P : NormalRealization ρ X ξ Ω) (Q : NormalRealization (oppositeChart m π) Y m.ξ Ω)
    (hcomm : ∀ a d, Commute (P.act a) (Q.act d))
    (hmir : ∀ a, P.act (centralElement _ ξ a) Ω = rightCentral π m Y Q (θ a) Ω)
    (hd : DenseRange (fun a : (normalClosure ρ).toStarSubalgebra => a.val ξ))
    (hsep : ∀ a ∈ normalClosure ρ, a ξ = 0 → a = 0)
    (hf : ∀ a ∈ stateCentralizer (normalClosure ρ) ξ,
      a ∈ (stateCentralizer (normalClosure ρ) ξ).commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (ho : oppositeCyclic (normalClosure π) m.ξ)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range)
    (he : ∀ A i k, ∃ s, stateEigen (normalClosure π) m.ξ s (siteUnit (π.comp (j A)) i k))
    {x : H →L[ℂ] H} {t : ℝ} (hx : stateEigen (normalClosure ρ) ξ t x) (ht : t ≠ 0)
    (F : Finset G)
    (hp : mirrorProjection (fun a => P.act (centralElement _ ξ a))
      (fun a => rightCentral π m Y Q (θ a))
      {a | (θ a).val ∈ sitesJoin (leftSites S π) (↑F)ᶜ} (P.act ⟨x,hx.1⟩ Ω) ≠ 0) :
    matchedCorner (normalClosure ρ) ξ (normalClosure π) m.ξ θ t := by
  let W := leftSites S π
  refine projected_corner _ ξ _ m.ξ θ P.act Ω hd P.state hsep hx ht hf hθ ho
    (sitesJoin W F) (sitesJoin W (↑F)ᶜ) (π.comp (j F)) ?_
    (sitesJoin_commute W (left_sites_commute S π) disjoint_compl_right) ?_
    (he F) (rightCentral π m Y Q) ?_ hp
  · change representsFactor (sitesJoin (leftSites S π) F) (π.comp (j F))
    rw [image_block (left_site_image S π) F (j F) (hj F) (π.comp (j F)) rfl]
    exact represented_block _
  · rw [← sitesJoin_union,Set.union_compl_self]
    exact sites_full S π
  intro a ha hU
  have h₁ : star a*a = 1 := Subtype.ext (by
    change star a.val*a.val = 1
    rw [hU.1])
  have h₂ : a*star a = 1 := Subtype.ext (by
    change a.val*star a.val = 1
    rw [hU.2])
  have hθu : (θ a).val ∈ unitary (K →L[ℂ] K) := by
    have h (v : (stateCentralizer (normalClosure ρ) ξ).toStarSubalgebra) :
        star (θ v) * θ v = θ (star v*v) := by rw [map_mul,map_star]
    have h' : θ a * star (θ a) = θ (a*star a) := by rw [map_mul,map_star]
    have e₁ : star (θ a) * θ a = 1 := by rw [h a,h₁,map_one]
    have e₂ : θ a * star (θ a) = 1 := by rw [h',h₂,map_one]
    exact ⟨congrArg Subtype.val e₁,congrArg Subtype.val e₂⟩
  let y := oppositeElement π m (centralElement _ m.ξ (θ a))
  exact ⟨(unitary_tail S π Y b m Q j hj F _ ha y rfl hθu).1,fun z => (hcomm z y).eq,hmir a⟩
end
end Entropy
