import Entropy.Matrix.CouplingMatch
import Entropy.Matrix.UnitaryTail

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
theorem product_match [Nontrivial H] (ξ : H)
    (m : ModularModel (vnData (normalClosure π)) K)
    {ξ₀ : H} {η : K} (h₀ : ξ₀ = ξ) (hη : m.ξ = η)
    (θ : (stateCentralizer (normalClosure ρ) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
      (stateCentralizer (normalClosure π) η).toStarSubalgebra)
    (hθ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (Ω : L) (P : NormalRealization ρ X ξ₀ Ω) (Q : NormalRealization (oppositeChart m π) Y m.ξ Ω)
    (hcomm : ∀ a d, Commute (P.act a) (Q.act d))
    (hmir : ∀ a : (stateCentralizer (normalClosure ρ) ξ).toStarSubalgebra,
      ∃ (x : (normalClosure ρ).toStarSubalgebra)
        (y : (normalClosure (oppositeChart m π)).toStarSubalgebra),
        x.val = a.val ∧ y.val = mirror m (star (θ a).val) ∧ P.act x Ω = Q.act y Ω)
    (hcyc : DenseRange (fun a : ((normalClosure X ⊔ normalClosure Y).commutant ⊔
        normalClosure Y).toStarSubalgebra => a.val Ω))
    (hd : DenseRange (fun a : (normalClosure ρ).toStarSubalgebra => a.val ξ))
    (hsep : ∀ a ∈ normalClosure ρ, a ξ = 0 → a = 0)
    (hf : ∀ a ∈ stateCentralizer (normalClosure ρ) ξ,
      a ∈ (stateCentralizer (normalClosure ρ) ξ).commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (ho : oppositeCyclic (normalClosure π) η)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range)
    (he : ∀ A i k, ∃ s, stateEigen (normalClosure π) η s (siteUnit (π.comp (j A)) i k))
    {x : H →L[ℂ] H} {t : ℝ} (hx : stateEigen (normalClosure ρ) ξ t x) (hne : x ≠ 0) (ht : t ≠ 0) :
    matchedCorner (normalClosure ρ) ξ (normalClosure π) η θ t := by
  subst ξ₀ η
  have hn : normalClosure X ≤ (normalClosure Y).commutant := by
    intro a ha
    apply mem_commutant_iff.mpr
    intro d hd'
    symm
    apply mem_commutant_iff.mp hd'
    apply (commutant_iff Y _).mpr
    intro v
    apply mem_commutant_iff.mp ha
    apply (commutant_iff X _).mpr
    intro u
    have h := hcomm (normalInclusion ρ u) (normalInclusion (oppositeChart m π) v)
    rw [P.local_eq,Q.local_eq] at h
    exact h.eq
  let W := leftSites S π
  refine coupling_match _ ξ _ m.ξ θ (rightSites S Y b) (normalClosure X) P.act Ω
    P.inside ?_ (right_commuting S Y b) ?_ hd P.state hsep hx hne ht hf hθ ho
    (fun F => sitesJoin W F) (fun F => sitesJoin W (↑F : Set G)ᶜ)
    (fun F => Config F I) (fun F => π.comp (j F)) ?_ ?_ ?_ he ?_
  · rwa [right_full S Y b j hj]
  · rwa [right_full S Y b j hj]
  · intro F
    change representsFactor (sitesJoin (leftSites S π) F) (π.comp (j F))
    rw [image_block (left_site_image S π) F (j F) (hj F) (π.comp (j F)) rfl]
    exact represented_block _
  · intro F
    exact sitesJoin_commute W (left_sites_commute S π) disjoint_compl_right
  · intro F
    rw [← sitesJoin_union,Set.union_compl_self]
    exact sites_full S π
  intro F u a hu ha hU
  obtain ⟨z,y,hz,hy,hy'⟩ := hmir a
  have heq : z = u := Subtype.ext (hz.trans hu.symm)
  subst z
  have h₁ : star a*a = 1 := Subtype.ext (by
    change star a.val*a.val = 1
    rw [← hu,hU.1])
  have h₂ : a*star a = 1 := Subtype.ext (by
    change a.val*star a.val = 1
    rw [← hu,hU.2])
  have hθu : (θ a).val ∈ unitary (K →L[ℂ] K) := by
    have h (v : (stateCentralizer (normalClosure ρ) ξ).toStarSubalgebra) :
        star (θ v) * θ v = θ (star v*v) := by rw [map_mul,map_star]
    have h' : θ a * star (θ a) = θ (a*star a) := by rw [map_mul,map_star]
    have e₁ : star (θ a) * θ a = 1 := by rw [h a,h₁,map_one]
    have e₂ : θ a * star (θ a) = 1 := by rw [h',h₂,map_one]
    exact ⟨congrArg Subtype.val e₁,congrArg Subtype.val e₂⟩
  obtain ⟨hv,hm⟩ := unitary_tail S π Y b m Q j hj F _ ha y hy hθu
  exact ⟨_,hv,hm,hy'⟩

end
end Entropy
