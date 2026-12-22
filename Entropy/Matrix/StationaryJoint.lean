import Entropy.Matrix.JointChannel
import Entropy.Matrix.StateTransport
import Entropy.Matrix.TwoSite
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ
variable (α : Γ →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g a, s.ρ (α g a) = s.ρ a)
  {J : D → Type} [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)] [∀ B, Nonempty (J B)]
  (q : ∀ A, J A → J A → vnData M → ℂ)
open Matrix
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

/-- Finite restrictions of a stationary coupling, with the auxiliary opposite
matrix units indexed by J. All consistency requirements concern joint moments. -/
structure StationaryJoint where
  gram : ∀ A, HasJointGram (A := vnData M) (q A)
  marginal : ∀ A x, ∑ i, q A i i x = s.ρ x
  split : ∀ {A B C : D}, Disjoint A B → A ∪ B = C → J A × J B ≃ J C
  left : ∀ {A B C : D} (h : Disjoint A B) (e : A ∪ B = C) (i j : J A) x,
    ∑ k : J B, q C (split h e (i,k)) (split h e (j,k)) x = q A i j x
  right : ∀ {A B C : D} (h : Disjoint A B) (e : A ∪ B = C) (i j : J B) x,
    ∑ k : J A, q C (split h e (k,i)) (split h e (k,j)) x = q B i j x
  assoc : ∀ {A B C U V W : D}
    (hab : Disjoint A B) (hbc : Disjoint B C) (huc : Disjoint U C) (hav : Disjoint A V)
    (eab : A ∪ B = U) (ebc : B ∪ C = V) (euc : U ∪ C = W) (eav : A ∪ V = W)
    (a : J A) (b : J B) (c : J C),
    split huc euc (split hab eab (a,b),c) = split hav eav (a,split hbc ebc (b,c))
  shift : ∀ g A, ∃ e : J A ≃ J (A.map (Equiv.mulLeft g).toEmbedding),
    ∀ i j x, q _ (e i) (e j) (α g x) = q A i j x
include hp in
theorem stationary_joint_iff :
    Nonempty (StationaryJoint s α q) ↔ ∃ v : ChannelFamily (vnData M) J,
      (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧ ∀ A, jointEntries s (v.ch A) = q A := by
  constructor
  · rintro ⟨h⟩
    choose u hu using fun A => recover_joint_channel s (q A) (h.gram A) (h.marginal A)
    have hu' (A) (i j : J A) (x : vnData M) :
        (p).form x (u A (single i j 1)) = q A i j x := by
      rw [← hu]; rfl
    let v : ChannelFamily (vnData M) J := {
      ch := u
      split := h.split
      assoc := h.assoc
      left := by
        intro A B C hd he i j
        apply joint_separates s
        intro x
        simp only [map_sum,hu']
        exact h.left hd he i j x
      right := by
        intro A B C hd he i j
        apply joint_separates s
        intro x
        simp only [map_sum,hu']
        exact h.right hd he i j x }
    refine ⟨v,?_,hu⟩
    intro g A
    obtain ⟨e,he⟩ := h.shift g A
    refine ⟨e,fun i j => ?_⟩
    apply joint_separates s
    intro y
    obtain ⟨x,rfl⟩ := (α g).surjective y
    change (p).form (α g x) (u _ _) = (p).form (α g x) (α g (u A _))
    rw [state_pair_transport s s (α g) (hp g),hu',hu',he]
  rintro ⟨v,hv,he⟩
  have eq : q = fun A => jointEntries s (v.ch A) := funext fun A => (he A).symm
  rw [eq]
  refine ⟨⟨fun A => joint_entries_gram s _,fun A => joint_entries_marginal s _,
    v.split,?_,?_,v.assoc,?_⟩⟩
  · intro A B C h e i j x
    simp only [jointEntries,← map_sum,v.left h e]
  · intro A B C h e i j x
    simp only [jointEntries,← map_sum,v.right h e]
  intro g A
  obtain ⟨e,he'⟩ := hv g A
  refine ⟨e,fun i j x => ?_⟩
  rw [jointEntries,jointEntries,he',state_pair_transport s s (α g) (hp g)]
end
end Entropy
