import Entropy.Matrix.StateConjugacy
import Entropy.Matrix.CenterStatePair

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

theorem centerIso_mem (θ : vnData M ≃⋆ₐ[ℂ] vnData N) (x : vnData (vnCenter M)) :
    (θ (centerEmbedding M x)).val ∈ vnCenter N := by
  apply (vnCenter_iff N _).mpr
  refine ⟨(θ _).property,?_⟩
  intro b hb
  obtain ⟨y,hy⟩ := θ.surjective (⟨b,hb⟩ : vnData N)
  have h := ((center_embedding_range M _).mp ⟨x,rfl⟩ y).map θ
  have he : θ y = (⟨b,hb⟩ : vnData N) := hy
  rw [he] at h
  exact congrArg (fun z : N.toStarSubalgebra => z.val) h.eq

def centerIso (θ : vnData M ≃⋆ₐ[ℂ] vnData N) :
    vnData (vnCenter M) ≃⋆ₐ[ℂ] vnData (vnCenter N) where
  toFun x := ⟨_,centerIso_mem θ x⟩
  invFun x := ⟨_,centerIso_mem θ.symm x⟩
  left_inv x := center_embedding_injective M (θ.symm_apply_apply (centerEmbedding M x))
  right_inv x := center_embedding_injective N (θ.apply_symm_apply (centerEmbedding N x))
  map_mul' x y := center_embedding_injective N (map_mul θ (centerEmbedding M x) (centerEmbedding M y))
  map_add' x y := center_embedding_injective N (map_add θ (centerEmbedding M x) (centerEmbedding M y))
  map_smul' c x := center_embedding_injective N (map_smul θ c (centerEmbedding M x))
  map_star' x := center_embedding_injective N (map_star θ (centerEmbedding M x))

variable (s : FaithfulNormalState M) (t : FaithfulNormalState N)
  (θ : vnData M ≃⋆ₐ[ℂ] vnData N)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

theorem state_left_right_conjugacy (hp : ∀ a, t.ρ (θ a) = s.ρ a)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    stateLeftRight s α = stateLeftRight t β := by
  have hc : ∀ a, (centerState t).ρ (centerIso θ a) = (centerState s).ρ a :=
    fun a => hp (centerEmbedding M a)
  have hi : ∀ g a, centerIso θ (centerAction M α g a) =
      centerAction N β g (centerIso θ a) :=
    fun g a => center_embedding_injective N (he g (centerEmbedding M a))
  have hn := state_iso_normal (centerState s) (centerState t) (centerIso θ) hc
  have hr := state_iso_normal (centerState t) (centerState s) (centerIso θ).symm fun b =>
    (hc ((centerIso θ).symm b)).symm.trans
      (congrArg (centerState t).ρ ((centerIso θ).apply_symm_apply b))
  have hpair : ∀ a b, (modularPair (stateCenterModel t)).form (centerIso θ a) (centerIso θ b) =
      (modularPair (stateCenterModel s)).form a b := by
    intro a b
    rw [state_center_pairing,state_center_pairing]
    exact state_pair_transport _ _ _ hc a b
  unfold stateLeftRight normalizedActionValue
  rw [(state_normalized_conjugacy s t θ α β hp he).1,
    conjugate_action_value (centerIso θ) hi hn hr hpair]

end
end Entropy
