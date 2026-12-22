import Entropy.Matrix.TraceRestriction
import Entropy.Matrix.FinitePull

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

variable (v : H)
local notation "Ω₁" => cyclicVector (M := vnData B) ψ
local notation "Ω₂" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v


local notation "M" => finiteRows D (Fin 3)
local notation "F" => PiLp 2 (fun _ : Fin 3 => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS))
variable (N : VonNeumannAlgebra H) (σ : (vnData N).carrier →ₚ[ℂ] ℂ)
  (P : H →L[ℂ] ψ.GNS) (Q : σ.GNS →L[ℂ] φ.GNS)



theorem smaller_push (hi : N ≤ B)
    (hp : ∀ a : vnData N, P (a.val v) = gnsVectorMap B ψ (vnLift B N hi a))
    (hq : ∀ a, Q (gnsVectorMap N σ a) = gnsVectorMap B φ (vnLift B N hi a))
    (x : WithLp 2 (H × σ.GNS)) (hx : x ∈ relativeTomitaGraph N v σ) :
    (finiteCorner (1 : Fin 3) 2 ((siteIncl B ψ φ).comp P) ((jointIncl B ψ φ).comp Q)) x ∈ realOrbit M η := by
  refine closure_minimal (s := Set.range (relativeTomitaCore N v σ))
    (t := ((finiteCorner (1 : Fin 3) 2 ((siteIncl B ψ φ).comp P) ((jointIncl B ψ φ).comp Q))) ⁻¹' (realOrbit M η : Set F))
    ?_ ((realOrbit M η).isClosed.preimage ((finiteCorner (1 : Fin 3) 2 ((siteIncl B ψ φ).comp P) ((jointIncl B ψ φ).comp Q))).continuous) hx
  rintro _ ⟨a,rfl⟩
  exact finite_corner_push (1 : Fin 3) 2 ((siteIncl B ψ φ).comp P) ((jointIncl B ψ φ).comp Q)
    D η (fun z => tripleAction B ψ φ (vnLift B N hi z)) (fun z => z.val v) (gnsVectorMap N σ)
    (fun _ => triple_action_mem B ψ φ _) (fun _ => triple_action_star B ψ φ _)
    (fun z => (congrArg (siteIncl B ψ φ) (hp z)).trans (site_row B ψ φ v _))
    (fun z => (congrArg (jointIncl B ψ φ) (hq z)).trans (joint_row B ψ φ v _)) a

theorem smaller_pull (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (ht : ∀ a : vnData B, ∃ b : vnData N,
      ContinuousLinearMap.adjoint P (gnsVectorMap B ψ a) = b.val v ∧
      ContinuousLinearMap.adjoint Q (gnsVectorMap B φ (star a)) = gnsVectorMap N σ (star b))
    (y : F) (hy : y ∈ realOrbit M η) :
    ContinuousLinearMap.adjoint (finiteCorner (1 : Fin 3) 2 ((siteIncl B ψ φ).comp P) ((jointIncl B ψ φ).comp Q)) y ∈ relativeTomitaGraph N v σ := by
  refine finite_pull_mem 1 2 _ _ D η (tripleAction B ψ φ)
    (fun a => ContinuousLinearMap.adjoint P (gnsVectorMap B ψ a))
    (fun a => ContinuousLinearMap.adjoint Q (gnsVectorMap B φ a))
    (triple_action_star B ψ φ) hsur ?_ ?_ _ ?_ y hy
  · intro a k
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,site_test]
    split <;> simp [gnsVectorMap]
  · intro a k
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,joint_test]
    split <;> simp [gnsVectorMap]
  intro a
  obtain ⟨b,hb,hc⟩ := ht a
  dsimp only
  rw [hb,hc]
  exact relative_core_mem N v σ b
end
end Entropy
