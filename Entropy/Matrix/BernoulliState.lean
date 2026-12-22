import Entropy.Matrix.LocalPairExtension
import Entropy.Matrix.EigenFormCompare
import Entropy.Matrix.StateCenterIso
import Entropy.Matrix.IntrinsicEntropy

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : VonNeumannAlgebra H}

theorem eigen_canonical_pair (m : ModularModel (vnData V) H)
    (ha : ∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x)
    (hd : EigenDetermines m) :
  ∃ s : FaithfulNormalState V, (∀ a : V.toStarSubalgebra, s.ρ a = ⟪m.ξ,a.val m.ξ⟫_ℂ) ∧
    ∀ a b, (modularPair s.model).form a b = (modularPair m).form a b := by
  obtain ⟨hs,he⟩ := hd
  let s := faithfulVector V m.ξ m.norm hs
  refine ⟨s,fun _ => rfl,?_⟩
  intro a
  obtain ⟨u,hu⟩ := modular_normal s.model (concretePredual V) s.model_normal a
  have hn (x y : H) : ∃ w, ∀ z : vnData V, ⟪x,m.act z y⟫_ℂ = (concretePredual V).symm z w := by
    obtain ⟨w,hw⟩ := vn_normal V x y
    exact ⟨w,fun z => by erw [ha]; exact hw z⟩
  obtain ⟨v,hv⟩ := modular_normal m (concretePredual V) hn a
  suffices hh : ∀ z : vnData V, (concretePredual V).symm z u = (concretePredual V).symm z v from
    fun z => (hu z).trans ((hh z).trans (hv z).symm)
  apply he
  intro z c hc hz
  exact (hu z).symm.trans ((eigen_form_compare m ha hs a z hc hz).trans (hv z))

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem equal_form_action {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (p : VectorPairing (vnData V) K) (q : VectorPairing (vnData V) H)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (he : ∀ a b, p.form a b = q.form a b) :
    actionValue p (concretePredual V) α = actionValue q (concretePredual V) α :=
  conjugate_action_value (StarAlgEquiv.refl : vnData V ≃⋆ₐ[ℂ] vnData V) (fun _ _ => rfl)
    (fun x => ⟨x, fun _ => rfl⟩) (fun x => ⟨x, fun _ => rfl⟩) (fun a b => (he a b).symm)

theorem canonical_center_value (s : FaithfulNormalState V) (m : ModularModel (vnData V) H)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (he : ∀ a b, (modularPair s.model).form a b = (modularPair m).form a b) :
    let n := restrictModular (A := vnData (vnCenter V)) (centerEmbedding V) m
    stateLeftRight s α = normalizedActionValue (modularPair m) (concretePredual V) α
      (modularPair n) (concretePredual (vnCenter V)) (centerAction V α)
      (concreteCenterRestriction V α m) := by
  intro n
  have h : ∀ a b, (modularPair (stateCenterModel s)).form a b = (modularPair n).form a b := by
    intro a b
    unfold stateCenterModel n
    rw [restrict_modular_form,restrict_modular_form,he]
  unfold stateLeftRight normalizedActionValue
  rw [equal_form_action _ _ α he,equal_form_action _ _ (centerAction V α) h]

omit [DecidableEq ι] [Fintype ι] in
theorem canonical_invariance (s : FaithfulNormalState V)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (hi : ∀ g a b, (modularPair s.model).form (α g a) (α g b) =
      (modularPair s.model).form a b) : ∀ g a, s.ρ (α g a) = s.ρ a := by
  have h (a : vnData V) : (modularPair s.model).form a 1 = s.ρ a := by
    rw [modular_formula,star_one,s.model.one,s.model.fixed,s.model_act,s.model_vector]
    have hv := s.vector_eq a
    rw [s.equiv_apply] at hv
    exact hv
  intro g a
  simpa only [map_one,h] using hi g a 1

/-- Theorem 3.6 for the product action and every state-preserving conjugate. -/
theorem bernoulli_state_entropy (B : Block) (ρ : B →ₚ[ℂ] ℂ)
    (h1 : ρ 1 = 1) (hf : ∀ x, 0 < x → 0 < ρ x)
    (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (M : VonNeumannAlgebra L) (ξ : L) (s : FaithfulNormalState M)
      (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M)),
      BernoulliModel (A := B.toAlgebraData) ρ M α ξ ∧
      (∀ a : M.toStarSubalgebra, s.ρ a = ⟪ξ,a.val ξ⟫_ℂ) ∧
      (∀ g a, s.ρ (α g a) = s.ρ a) ∧
      stateLeftRight s α = some (baseStateEntropy B.toAlgebraData ρ : EReal) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (N : VonNeumannAlgebra K) (t : FaithfulNormalState N)
        (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))
        (θ : vnData M ≃⋆ₐ[ℂ] vnData N),
        (∀ a, t.ρ (θ a) = s.ρ a) → (∀ g a, θ (α g a) = β g (θ a)) →
        stateLeftRight t β = some (baseStateEntropy B.toAlgebraData ρ : EReal) := by
  obtain ⟨c,L,g,i,k,M,m,α,hb,hd,ha,hi,_,_,hv⟩ := bernoulli_base_entropy B ρ h1 hf ι
  obtain ⟨s,hs,he⟩ := eigen_canonical_pair m ha hd
  have h : stateLeftRight s α = some (baseStateEntropy B.toAlgebraData ρ : EReal) :=
    (canonical_center_value s m α he).trans hv
  refine ⟨L,g,i,k,M,m.ξ,s,α,hb,hs,canonical_invariance s α ?_,h,?_⟩
  · intro u a b
    rw [he,he,hi]
  intro K _ _ _ N t β θ hp ht
  exact (state_left_right_conjugacy s t θ α β hp ht).symm.trans h

end
end Entropy
