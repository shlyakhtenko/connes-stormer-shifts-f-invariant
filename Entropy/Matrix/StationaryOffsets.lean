import Entropy.Matrix.OffsetUnits
namespace Entropy
open Finset Matrix
noncomputable section
set_option maxHeartbeats 1500000
local notation "Γ" => FreeGroup Unit
variable {T M : AlgebraData} (S : TensorSystem Γ T) {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (u : Channel (fullMatrix I) (S.block (lineBlock n)).toAlgebraData)

theorem stationary_offsets (φ : Channel T M) (α : Γ →* (M ≃⋆ₐ[ℂ] M))
    (he : ∀ g x, φ (S.shift g x) = α g (φ x)) :
    ∃ v : ChannelFamily M (fun A : Finset Γ => Config A (Option I)),
      (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
      ∀ A (x y : Config A (Option I)), v.ch A (single x y 1) =
        (n : ℝ)⁻¹ • ∑ j : ZMod n, φ (tensorWord (offsetUnits S u j) x y) := by
  choose w hw using offset_channel S u
  refine ⟨meanFamily (offsetUnits S u) w φ hw,fun g =>
    mean_family_shift (offsetUnits S u) w hw φ (Equiv.mulLeft g) (S.shift g) (α g) (he g)
      (Equiv.addLeft (offsetClass n g)) (fun j => offset_shift S u j g),?_⟩
  intro A x y
  simpa only [offset_count] using mean_family_units (offsetUnits S u) w hw φ A x y
end
end Entropy
