import Entropy.Matrix.MatchedCorner
import Entropy.Matrix.CouplingTailCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem coupling_match [Nontrivial H] {G : Type} [DecidableEq G]
    (W : G → VonNeumannAlgebra L) (P : VonNeumannAlgebra L)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
    (hπ : ∀ a, π a ∈ P)
    (hn : P ≤ (sitesJoin W Set.univ).commutant)
    (hsites : ∀ i j, i ≠ j → W i ≤ (W j).commutant)
    (hcyc : DenseRange (fun a : ((P ⊔ sitesJoin W Set.univ).commutant ⊔
      sitesJoin W Set.univ).toStarSubalgebra => a.val Ω))
    (hd : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (hx : stateEigen M ξ t x) (hx' : x ≠ 0)
    (ht : t ≠ 0)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hθ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (ho : oppositeCyclic N η)
    (A D : Finset G → VonNeumannAlgebra K)
    (I : Finset G → Type) [∀ F, Fintype (I F)] [∀ F, DecidableEq (I F)]
    (f : ∀ F, Matrix (I F) (I F) ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hr : ∀ F, representsFactor (A F) (f F))
    (hc : ∀ F, A F ≤ (D F).commutant) (hj : ∀ F, A F ⊔ D F = N)
    (he : ∀ F i j, ∃ s, stateEigen N η s (siteUnit (f F) i j))
    (hm : ∀ F : Finset G, ∀ u : M.toStarSubalgebra,
      ∀ a : (stateCentralizer M ξ).toStarSubalgebra, u.val = a.val →
      (θ a).val ∈ D F → u.val ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ unitary (L →L[ℂ] L), b ∈ sitesJoin W (↑F : Set G)ᶜ ∧ π u Ω = b Ω) :
    matchedCorner M ξ N η θ t := by
  choose B p hb hD hp hcomp using fun F => block_pullback (stateCentralizer M ξ) ξ N η θ
    (f F) hθ ho (A F) (D F) (hr F) (hc F) (hj F) (he F)
  have hpart (F) := pulled_partition _ (B F) N η θ (f F) (A F) (D F) (hr F) (hc F)
    (hb F) (hD F) (p F) (hp F)
  obtain ⟨F,i,j,v,hv,hne,hl,hr',hw,ha⟩ := coupling_tail_corner M ξ W P π Ω hπ hn
    hsites hcyc hd hφ hsep hx hx' ht hf B hb
    (fun F u hu => hm F u ⟨_,hb F hu⟩ rfl (hD F _ hu))
    I (fun F i => (p F i).val) (fun F => (hpart F).1) (fun F i => (p F i).property)
    (fun F => (hpart F).2.1) (fun F => (hpart F).2.2.1) (fun F => (hpart F).2.2.2) hcomp
  exact finish_corner M (B F) ξ N η θ hθ hsep (A F) (D F) (f F) (hr F) (hc F)
    (hb F) (hD F) (p F) (hp F) i j (he F i j) (hcomp F j) v hv hne hl hr' hw ha

end
end Entropy
