import Entropy.Matrix.ArcRecovery

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

theorem bounded_tomita_commutant (x : H →L[ℂ] H) :
    polarMirror S x ∈ M.commutant ↔ x ∈ M :=
  polar_commutant_of_recovery M ξ hc hs arcsine_recovery x

theorem bounded_tomita_image :
    polarMirror S '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)) := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (bounded_tomita_commutant M ξ hc hs a).mpr ha
  · intro hx
    exact ⟨polarMirror S x, (bounded_tomita_commutant M ξ hc hs _).mp
      (by rw [polar_mirror_invol]; exact hx), polar_mirror_invol S x⟩

variable (hn : ⟪ξ,ξ⟫_ℂ = 1)
def polarModel (hn : ⟪ξ,ξ⟫_ℂ = 1) : ModularModel (vnData M) H :=
  (polar_model_of_recovery M ξ hc hs arcsine_recovery hn).choose

theorem polar_model_spec : (polarModel M ξ hc hs hn).ξ = ξ ∧
    (∀ (a : M.toStarSubalgebra) x, (polarModel M ξ hc hs hn).act a x = a.val x) ∧
    (polarModel M ξ hc hs hn).J = polarJ S :=
  (polar_model_of_recovery M ξ hc hs arcsine_recovery hn).choose_spec

end
end Entropy
