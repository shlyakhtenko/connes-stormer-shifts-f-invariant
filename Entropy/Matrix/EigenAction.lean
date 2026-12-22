import Entropy.Matrix.EigenState

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

attribute [local instance] vpGroup vpSpace

def eigenModel (h : eigenSpanState M ξ) : ModularModel (vnData M) H :=
  ((eigen_state_model_iff M ξ).mp h).choose

theorem eigen_model_spec (h : eigenSpanState M ξ) :
    realizesEigenState M ξ (eigenModel M ξ h) :=
  ((eigen_state_model_iff M ξ).mp h).choose_spec

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (N : VonNeumannAlgebra K) (η : K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

theorem eigen_pair_transport (m : ModularModel (vnData M) H) (n : ModularModel (vnData N) K)
    (hm : realizesEigenState M ξ m) (hn : realizesEigenState N η n)
    (hs : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) (a b : M.toStarSubalgebra) :
    (modularPair n).form (θ a) (θ b) = (modularPair m).form a b := by
  obtain ⟨rfl,ha,hd⟩ := hm
  obtain ⟨rfl,hb,hk⟩ := hn
  obtain ⟨U,hξ,hu,hj⟩ := spectral_implementer m ha n θ hb hd hk hs
  refine modular_transport m n θ U.toLinearEquiv.toLinearMap U.inner_map_map hξ hj ?_ a b
  intro z x
  change U (m.act z x) = n.act (θ z) (U x)
  erw [ha,hb]
  exact hu z x

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

def eigenActionValue (h : eigenSpanState M ξ) : Option EReal :=
  actionValue (modularPair (eigenModel M ξ h)) (concretePredual M) α

theorem eigen_action_value (h : eigenSpanState M ξ)
    (hs : ∀ g (a : M.toStarSubalgebra), vecForm ξ (α g a).val = vecForm ξ a.val)
    {x : EReal} (hx : realizesValue (modularPair (eigenModel M ξ h)) (concretePredual M) α x) :
    eigenActionValue M ξ α h = some x := by
  let m := eigenModel M ξ h
  have hm := eigen_model_spec M ξ h
  refine actionValue_eq (modularPair m) (concretePredual M) α
    (fun g => eigen_pair_transport M ξ M ξ (α g) m m hm hm (hs g))
    (modular_symmetry m) (modular_normal m _ ?_) hx
  intro u v
  obtain ⟨w,hw⟩ := concrete_normal M u v
  refine ⟨w,fun a => ?_⟩
  erw [hm.2.1]
  exact hw a

theorem eigen_action_conjugacy (h : eigenSpanState M ξ) (k : eigenSpanState N η)
    (hs : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    eigenActionValue M ξ α h = eigenActionValue N η β k := by
  obtain ⟨hξ,ha,hd⟩ := eigen_model_spec M ξ h
  obtain ⟨hη,hb,hk⟩ := eigen_model_spec N η k
  exact (spectral_conjugacy _ _ θ α β ha hb hd hk (by rw [hη,hξ]; exact hs) he).1

end
end Entropy
