import Entropy.Matrix.ConcreteCenter

namespace Entropy
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)

theorem center_embedding_injective : Function.Injective (centerEmbedding N) := by
  intro a b h
  exact Subtype.ext (congrArg (fun x : N.toStarSubalgebra => x.val) h)

theorem center_embedding_range (a : vnData N) :
    a ∈ Set.range (centerEmbedding N) ↔ ∀ b : vnData N, Commute a b := by
  constructor
  · rintro ⟨x,rfl⟩ b
    exact Subtype.ext (((vnCenter_iff N _).mp x.property).2 b.val b.property).eq
  · intro h
    refine ⟨⟨a.val,(vnCenter_iff N _).mpr ⟨a.property,?_⟩⟩,rfl⟩
    intro b hb
    exact congrArg (fun x : N.toStarSubalgebra => x.val) (h ⟨b,hb⟩).eq

theorem center_preserved (θ : vnData N ≃⋆ₐ[ℂ] vnData N) (x : vnData (vnCenter N)) :
    (θ (centerEmbedding N x)).val ∈ vnCenter N := by
  apply (vnCenter_iff N _).mpr
  refine ⟨(θ _).property,?_⟩
  intro b hb
  obtain ⟨y,hy⟩ := θ.surjective (⟨b,hb⟩ : vnData N)
  have h := ((center_embedding_range N _).mp ⟨x,rfl⟩ y).map θ
  have he : θ y = (⟨b,hb⟩ : vnData N) := hy
  rw [he] at h
  exact congrArg (fun z : N.toStarSubalgebra => z.val) h.eq

def centerEquiv (θ : vnData N ≃⋆ₐ[ℂ] vnData N) :
    vnData (vnCenter N) ≃⋆ₐ[ℂ] vnData (vnCenter N) where
  toFun x := ⟨_,center_preserved N θ x⟩
  invFun x := ⟨_,center_preserved N θ.symm x⟩
  left_inv x := center_embedding_injective N (θ.symm_apply_apply (centerEmbedding N x))
  right_inv x := center_embedding_injective N (θ.apply_symm_apply (centerEmbedding N x))
  map_mul' x y := center_embedding_injective N (map_mul θ (centerEmbedding N x) (centerEmbedding N y))
  map_add' x y := center_embedding_injective N (map_add θ (centerEmbedding N x) (centerEmbedding N y))
  map_smul' c x := center_embedding_injective N (map_smul θ c (centerEmbedding N x))
  map_star' x := center_embedding_injective N (map_star θ (centerEmbedding N x))

variable {ι : Type} (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

def centerAction : FreeGroup ι →* (vnData (vnCenter N) ≃⋆ₐ[ℂ] vnData (vnCenter N)) where
  toFun g := centerEquiv N (α g)
  map_one' := by
    rw [map_one]
    apply StarAlgEquiv.ext
    intro x
    rfl
  map_mul' g h := by
    rw [map_mul]
    apply StarAlgEquiv.ext
    intro x
    rfl

def concreteCenterRestriction (m : ModularModel (vnData N) H) :
    CenterRestriction (modularPair m) (concretePredual N) α
      (modularPair (restrictModular (A := vnData (vnCenter N)) (centerEmbedding N) m))
      (concretePredual (vnCenter N)) (centerAction N α) where
  incl := centerEmbedding N
  injective := center_embedding_injective N
  image := center_embedding_range N
  equivariant _ _ := rfl
  pairing := restrict_modular_form _ _
  normal := center_normal N

end
end Entropy
