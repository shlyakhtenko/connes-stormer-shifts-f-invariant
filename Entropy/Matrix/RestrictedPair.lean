import Entropy.Matrix.RestrictedOrbit

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 700000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B N : VonNeumannAlgebra H) (h : N ≤ B)
  (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "Ω" => cyclicVector (M := vnData B) ψ

variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ) (σ : (vnData N).carrier →ₚ[ℂ] ℂ) (v : H)

def MatchesRestriction (h : N ≤ B) : Prop :=
  (∀ x, ψ (vnLift B N h x) = vecForm v x.val) ∧
  (∀ x, φ (vnLift B N h x) = σ x) ∧
  ∀ a : vnData B, ∃ b : vnData N, ∀ x : vnData N,
    ψ (star a * vnLift B N h x) = vecForm v (star b.val * x.val) ∧
    φ (a * vnLift B N h x) = σ (b * x)

theorem restricted_pair (h : N ≤ B) (hh : MatchesRestriction B N ψ φ σ v h) :
    ∃ (P : H →L[ℂ] ψ.GNS) (Q : σ.GNS →L[ℂ] φ.GNS),
      (∀ a : vnData N, P (a.val v) = gnsVectorMap B ψ (vnLift B N h a)) ∧
      (∀ a, Q (gnsVectorMap N σ a) = gnsVectorMap B φ (vnLift B N h a)) ∧
      ContinuousLinearMap.adjoint P Ω = v ∧
      ∀ a : vnData B, ∃ b : vnData N,
        ContinuousLinearMap.adjoint P (gnsVectorMap B ψ a) = b.val v ∧
        ContinuousLinearMap.adjoint Q (gnsVectorMap B φ (star a)) = gnsVectorMap N σ (star b) := by
  let e : vnData N →ₗ[ℂ] H := {
    toFun a := a.val v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ei (a b : vnData N) : ⟪e a,e b⟫_ℂ = vecForm v (star a.val * b.val) := by
    change ⟪a.val v,b.val v⟫_ℂ = ⟪v,star a.val (b.val v)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨P,hp,ap⟩ := restricted_orbit B N ψ h e (fun a b => (ei a b).trans (hh.1 (star a * b)).symm)
  obtain ⟨Q,hq,aq⟩ := restricted_orbit B N φ h (gnsVectorMap N σ)
    (fun a b => (gns_vector_pair N σ a b).trans (hh.2.1 _).symm)
  refine ⟨P,Q,hp,hq,?_,?_⟩
  · have ha := ap 1 1 (by
      intro x
      rw [star_one,one_mul,hh.1,ei]
      change _ = vecForm v (star (1 : H →L[ℂ] H) * x.val)
      rw [star_one,one_mul])
    change ContinuousLinearMap.adjoint P (ψ.gnsStarAlgHom 1 Ω) = v at ha
    rwa [map_one,ContinuousLinearMap.one_apply] at ha
  intro a
  obtain ⟨b,hb⟩ := hh.2.2 a
  refine ⟨b,ap a b (fun x => (hb x).1.trans (ei b x).symm),aq _ _ ?_⟩
  intro x
  rw [star_star,gns_vector_pair,star_star]
  exact (hb x).2
end
end Entropy
