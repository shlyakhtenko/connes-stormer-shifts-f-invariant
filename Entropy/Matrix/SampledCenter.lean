import Entropy.Matrix.CenterSampling
import Entropy.Matrix.CenterGenerating

namespace Entropy
open Matrix Finset
open scoped InnerProductSpace
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 800000
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (s : I → I) (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)
  (hP : ∀ A (i k : Config A I),
    P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      tensorWord (labelUnits s S b) i k)

include hP in
theorem sampled_center_generating (hs : ∀ i, s (s i) = s i)
    (ξ : H) (hd : DenseRange (fun x => π x ξ))
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (h1 : ω 1 = 1)
    (q : I → ℂ) (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass q i else 0) :
    let N := pinchedClosure π P
    ∀ (φ : Channel T (vnData N)) (α : G →* (vnData N ≃⋆ₐ[ℂ] vnData N))
      (β : G →* (vnData (vnCenter N) ≃⋆ₐ[ℂ] vnData (vnCenter N))),
      (∀ x, (φ x : N.toStarSubalgebra).val = π (P x)) →
      (∀ g x, φ (S.shift g x) = α g (φ x)) →
      (∀ g x, centerEmbedding N (β g x) = α g (centerEmbedding N x)) →
      ∃ (ψ : Channel T (vnData (vnCenter N))) (Q : Channel T T),
        (∀ A (i k : Config A I), Q (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
          if i = k then labelEvent s S b i else 0) ∧
        (∀ x, centerEmbedding N (ψ x) = φ (Q x)) ∧
        Generating (concretePredual (vnCenter N)) S β ψ := by
  intro N φ α β hφ he hβ
  obtain ⟨Q,hQ,hg⟩ := tensor_sampling S b s
  obtain ⟨ψ,hψ⟩ := center_sampling S b s π P Q hP hQ φ hφ
  refine ⟨ψ,Q,hQ,hψ,?_⟩
  refine center_product_generating (M := vnData (vnCenter N)) (concretePredual (vnCenter N))
    S β ψ π (vnCenter N).toStarSubalgebra.subtype ξ s ?_ Subtype.val_injective
    (vn_normal (vnCenter N)) hd (fun a => pinched_le π P _ ((vnCenter_iff N _).mp a.property).1)
    ω hw h1 b q hp s hs Q hQ ?_ ?_
  · intro g x
    apply center_embedding_injective N
    rw [hβ,hψ,hψ,hg,he]
  · intro x
    have hx := congrArg (fun z : N.toStarSubalgebra => z.val) (hψ x)
    dsimp only at hx
    rw [hφ,pinching_sampling S b s P Q hP hQ] at hx
    exact hx
  · intro a A i k hik
    apply ((vnCenter_iff N _).mp a.property).2
    have hx := pinched_contains π P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)
    rw [hP,label_word_apply,if_pos hik] at hx
    exact hx

end
end Entropy
