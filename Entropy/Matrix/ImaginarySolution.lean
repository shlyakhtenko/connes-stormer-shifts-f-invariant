import Entropy.Matrix.DiskSeries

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

theorem imaginary_solution (b : H →L[ℂ] H) (hb : b ∈ M.commutant) (hsb : IsSelfAdjoint b)
    {z : ℂ} (hz : ‖z‖ < 1) (hr : z.re = 0) :
    ∃ x ∈ M, IsSelfAdjoint x ∧ ‖x‖ ≤ ‖b‖ ∧
      ∀ v : H, ∑' n : ℕ, diskTerm S (tomitaAbsolute S * polarMirror S b * tomitaAbsolute S)
        ((tomitaAbsolute S ^ 4) v) n z = x ((tomitaAbsolute S ^ 4) v) := by
  obtain ⟨x,hx,hsa,hn,he⟩ := bounded_equation M ξ hc hs (1+z) (by simp [hr]) b hb hsb
  have h : star (1+z) = 1-z := by
    apply Complex.ext <;> simp [hr]
  simp only [h] at he
  exact ⟨x,hx,hsa,hn,disk_series_solution S _ x hz (disk_equation S z b x he)⟩

end
end Entropy
