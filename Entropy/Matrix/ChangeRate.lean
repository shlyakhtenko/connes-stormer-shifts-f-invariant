import Entropy.Matrix.ChangeSource
import Entropy.Matrix.ReferenceRate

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
theorem triple_change_rate [Nontrivial H]
    (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (hc : DenseRange (fun a : (M).toStarSubalgebra => a.val η))
    (hs : ∀ X ∈ M, X η = 0 → X = 0)
    (S : StandardSubspace E) (hS : S.toClosedSubmodule = relativeTomitaGraph B v ψ)
    (U : StandardSubspace G) (hU : U.toClosedSubmodule = relativeTomitaGraph B v φ)
    (X : ℝ → vnData B)
    (he : ∀ t, (X t).val = columnPhase U t * star (columnPhase S t))
    (d : ℝ) (hr : phaseRate Ω₁ (fun t => ψ.gnsStarAlgHom (X t)) d) :
    phaseRate (oneSlot 2 (η 1)) (modularPhase (orbitStandard M η hc hs)) d := by
  have h (t : ℝ) := triple_change_source B ψ φ v hsur hc hs S hS U hU t _ (he t)
  have h₀ : ⟪Ω₁,Ω₁⟫_ℂ = ⟪oneSlot (2 : Fin 3) (η 1),oneSlot 2 (η 1)⟫_ℂ := by
    rw [finite_slot_pair_left,slot_apply,if_pos rfl]
    change _ = ⟪siteIncl B ψ φ Ω₁,siteIncl B ψ φ Ω₁⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,site_adjoint_eval]
    rfl
  unfold phaseRate at *
  simpa only [h,h₀] using hr

theorem triple_rate_of_domination [Nontrivial H] {κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → H) (u : κ → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (hu : ∀ a : vnData B, φ a = ∑ i, ⟪u i,a.val (u i)⟫_ℂ)
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (c e : ℝ) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c * (ψ (star a * a)).re)
    (he : ∀ a : vnData B, ‖a.val v‖^2 ≤ e * (φ (star a * a)).re)
    (S : StandardSubspace E) (hS : S.toClosedSubmodule = relativeTomitaGraph B v ψ)
    (U : StandardSubspace G) (hU : U.toClosedSubmodule = relativeTomitaGraph B v φ)
    (X : ℝ → vnData B)
    (hx : ∀ t, (X t).val = columnPhase U t * star (columnPhase S t))
    (d : ℝ) (hr : phaseRate Ω₁ (fun t => ψ.gnsStarAlgHom (X t)) d) :
    ∃ W : StandardSubspace F, W.toClosedSubmodule = realOrbit M η ∧
      phaseRate (oneSlot 2 (η 1)) (modularPhase W) d := by
  have h₁ := triple_cyclic B ψ φ v hc
  have h₂ := triple_separating B ψ φ v w u hw hu hs c e hd he
  exact ⟨orbitStandard M η h₁ h₂,rfl,triple_change_rate B ψ φ v
    (fun _ h => triple_action_surjective B ψ φ w u hw hu h) h₁ h₂ S hS U hU X hx d hr⟩
end
end Entropy
