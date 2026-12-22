import Entropy.Matrix.ReferenceRows
import Entropy.Matrix.RowCorners

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
local notation "Ω" => cyclicVector (M := vnData B) ψ
variable (v : H)
local notation "D" => pairAlgebra B ψ
local notation "F" => PiLp 2 (fun _ : Bool => WithLp 2 (H × ψ.GNS))
local notation "η" => referenceRows B ψ v

theorem reference_pull [Fintype ι] (w : ι → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (y : F) (hy : y ∈ realOrbit (twoRows D) η) :
    ContinuousLinearMap.adjoint rowDiagonal y ∈ realOrbit B v ∧
    ContinuousLinearMap.adjoint rowCross y ∈ relativeTomitaGraph B v ψ := by
  rw [row_diagonal_adjoint,row_cross_adjoint]
  refine closure_minimal (s := Set.range (realOrbitMap (twoRows D) η))
    (t := {u : F | (u false).ofLp.1 ∈ realOrbit B v ∧
      toLp 2 ((u true).ofLp.1,(u false).ofLp.2) ∈ relativeTomitaGraph B v ψ})
    ?_ (IsClosed.inter ((realOrbit B v).isClosed.preimage (show Continuous
      (fun u : F => (u false).ofLp.1) by fun_prop))
      ((relativeTomitaGraph B v ψ).isClosed.preimage (show Continuous
        (fun u : F => toLp 2 ((u true).ofLp.1,(u false).ofLp.2)) by fun_prop))) hy
  rintro _ ⟨X,rfl⟩
  let A := X.val.val
  have ha : A ∈ twoRows D := X.val.property
  have hs : star A = A := congrArg Subtype.val X.property
  obtain ⟨a,h₀⟩ := pair_action_surjective B ψ w hw (row_entry_mem D false false ha)
  obtain ⟨b,h₁⟩ := pair_action_surjective B ψ w hw (row_entry_mem D true false ha)
  obtain ⟨c,h₂⟩ := pair_action_surjective B ψ w hw (row_entry_mem D true true ha)
  have h₃ : rowEntry false true A = pairAction B ψ (star b) := by
    rw [← pair_action_star, ← h₁, ← row_entry_star, hs]
  have he : pairAction B ψ (star a) = pairAction B ψ a := by
    rw [← pair_action_star, ← h₀, ← row_entry_star, hs]
  have sa : IsSelfAdjoint a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun L : E →L[ℂ] E => (L (firstColumn x)).ofLp.1) he
  change (A η false).ofLp.1 ∈ realOrbit B v ∧
    toLp 2 ((A η true).ofLp.1,(A η false).ofLp.2) ∈ relativeTomitaGraph B v ψ
  rw [row_entry_decomposition η A false,row_entry_decomposition η A true,
    h₀,h₁,h₂,h₃,reference_eval,reference_eval]
  exact ⟨real_orbit_mem B v ⟨a,sa⟩,relative_core_mem B v ψ b⟩
end
end Entropy
