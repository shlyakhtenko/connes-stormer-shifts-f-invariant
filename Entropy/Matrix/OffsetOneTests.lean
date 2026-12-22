import Entropy.Matrix.FlaggedConditional
import Entropy.Matrix.StationaryLine
namespace Entropy
open Matrix Finset
noncomputable section
local notation "Γ" => FreeGroup Unit
variable {T M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (S : TensorSystem Γ T) (φ : Channel T M)
  (α : Γ →* (M ≃⋆ₐ[ℂ] M)) (z : GeneratorChart S φ α)

theorem offset_one_tests (n : ℕ) [NeZero n]
    (he : ∀ g x, φ (S.shift g x) = α g (φ x)) :
    let I := z.index (lineBlock n)
    let u := (z.retract (lineBlock n)).project
    ∃ v : ChannelFamily M (fun A : Finset Γ => Config A (Option I)),
      (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
      (∀ A (x y : Config A (Option I)), v.ch A (single x y 1) =
        (n : ℝ)⁻¹ • ∑ j : ZMod n, φ (tensorWord (offsetUnits S u j) x y)) ∧
      lineTests p v {1} ≤ offsetEntropy n + lineTests p z.family (lineBlock n) / n := by
  intro I u
  obtain ⟨v,hv,h⟩ := stationary_offsets S u φ α he
  refine ⟨v,hv,h,?_⟩
  unfold lineTests offsetEntropy
  rw [div_eq_inv_mul,z.restrict]
  exact flagged_tests p (projectedRestriction S z.retract φ (lineBlock n)) (v.ch {1})
    singleConfig _ (offset_one_entry S u φ v h) (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
end
end Entropy
