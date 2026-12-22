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

theorem reference_diagonal_push (x : H) (hx : x ∈ realOrbit B v) :
    rowDiagonal x ∈ realOrbit (twoRows D) η := by
  refine closure_minimal (s := Set.range (realOrbitMap B v))
    (t := rowDiagonal ⁻¹' (realOrbit (twoRows D) η : Set F))
    ?_ ((realOrbit (twoRows D) η).isClosed.preimage (rowDiagonal (H := H) (K := ψ.GNS)).continuous) hx
  rintro _ ⟨a,rfl⟩
  let X := rowBlock false false (pairAction B ψ a.val)
  have hm := row_block_mem D false false (pair_action_mem B ψ a.val)
  have hs : star X = X := by
    unfold X
    rw [row_block_star,pair_action_star]
    exact congrArg (fun b : vnData B => rowBlock false false (pairAction B ψ b)) a.property
  have he : X η = rowDiagonal (a.val.val v) := by
    change oneSlot false (toLp 2 (a.val.val v,ψ.gnsStarAlgHom a.val 0)) = _
    rw [map_zero]
    rfl
  change rowDiagonal (a.val.val v) ∈ realOrbit (twoRows D) η
  rw [← he]
  exact real_orbit_mem _ _ ⟨⟨X,hm⟩,Subtype.ext hs⟩

theorem reference_cross (x : E) (hx : x ∈ relativeTomitaGraph B v ψ) :
    rowCross x ∈ realOrbit (twoRows D) η := by
  refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
    (t := rowCross ⁻¹' (realOrbit (twoRows D) η : Set F))
    ?_ ((realOrbit (twoRows D) η).isClosed.preimage (rowCross (H := H) (K := ψ.GNS)).continuous) hx
  rintro _ ⟨a,rfl⟩
  let X := rowBlock true false (pairAction B ψ a)
  have hm := row_block_mem D true false (pair_action_mem B ψ a)
  have hs : star (X + star X) = X + star X := IsSelfAdjoint.add_star_self X
  have he : (X + star X) η = rowCross (relativeTomitaCore B v ψ a) := by
    unfold X
    rw [row_block_star,pair_action_star]
    change oneSlot true (toLp 2 (a.val v,ψ.gnsStarAlgHom a 0)) +
      oneSlot false (toLp 2 ((star a).val 0,ψ.gnsStarAlgHom (star a) Ω)) = _
    rw [map_zero,map_zero]
    rfl
  change rowCross (relativeTomitaCore B v ψ a) ∈ realOrbit (twoRows D) η
  rw [← he]
  exact real_orbit_mem _ _ ⟨⟨X + star X,(twoRows D).toStarSubalgebra.add_mem hm
    ((twoRows D).toStarSubalgebra.star_mem' hm)⟩,Subtype.ext hs⟩
end
end Entropy
