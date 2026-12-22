import Entropy.Matrix.PolarConjugacy

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)
  (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)
  (hn : ⟪ξ,ξ⟫_ℂ = 1)
local notation "P" => polarModel M ξ hc hs hn

theorem polar_pair_invariant (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hφ : ∀ a, vecForm ξ (θ a).val = vecForm ξ a.val)
    (a b : M.toStarSubalgebra) :
    (modularPair P).form (θ a) (θ b) = (modularPair P).form a b := by
  obtain ⟨U,hξ,hu,hj⟩ := state_polar_implementer ξ ξ θ hc hs hc hs hφ
  obtain ⟨hx,ha,hJ⟩ := polar_model_spec M ξ hc hs hn
  refine modular_transport P P θ U.toLinearEquiv.toLinearMap U.inner_map_map ?_ ?_ ?_ a b
  · change U (P).ξ = (P).ξ
    rw [hx,hξ]
  · intro x
    change U ((P).J x) = (P).J (U x)
    rw [hJ]
    exact hj x
  · intro z x
    change U ((P).act z x) = (P).act (θ z) (U x)
    erw [ha,ha]
    exact hu z x

theorem polar_pair_normal (a : vnData M) :
    ∃ w, ∀ b : vnData M, (modularPair P).form a b = (concretePredual M).symm b w := by
  refine modular_normal P _ ?_ a
  intro x y
  obtain ⟨w,hw⟩ := concrete_normal M x y
  refine ⟨w,fun b => ?_⟩
  erw [(polar_model_spec M ξ hc hs hn).2.1]
  exact hw b

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g (a : M.toStarSubalgebra), vecForm ξ (α g a).val = vecForm ξ a.val)

include hp in
theorem polar_action_value {x : EReal}
    (hx : realizesValue (modularPair P) (concretePredual M) α x) :
    actionValue (modularPair P) (concretePredual M) α = some x :=
  actionValue_eq _ _ α (fun g => polar_pair_invariant M ξ hc hs hn (α g) (hp g))
    (modular_symmetry P) (polar_pair_normal M ξ hc hs hn) hx

include hp in
theorem polar_value_unique {x y : EReal}
    (hx : realizesValue (modularPair P) (concretePredual M) α x)
    (hy : realizesValue (modularPair P) (concretePredual M) α y) : x = y :=
  Option.some.inj ((polar_action_value M ξ hc hs hn α hp hx).symm.trans
    (polar_action_value M ξ hc hs hn α hp hy))

end
end Entropy
