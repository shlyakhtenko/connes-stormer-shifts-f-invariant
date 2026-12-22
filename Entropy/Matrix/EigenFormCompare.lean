import Entropy.Matrix.StateEigenPair
import Entropy.Matrix.ModularEigen
import Entropy.Matrix.FaithfulVector

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (m : ModularModel (vnData M) H)

theorem eigen_form_compare (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)
    (hs : ∀ a ∈ M, a m.ξ = 0 → a = 0)
    (a b : M.toStarSubalgebra) {c : ℝ} (hc : 0 < c)
    (he : m.J (star b.val m.ξ) = (c : ℂ) • b.val m.ξ) :
    (modularPair (faithfulVector M m.ξ m.norm hs).model).form a b = (modularPair m).form a b := by
  have ht := modular_eigen m ha b.val b.property c he
  rw [state_eigen_pair _ a b hc (fun z => ht.2 z.val z.property),modular_formula]
  erw [ha,ha]
  change _ = ⟪m.ξ,a.val (m.J (star b.val m.ξ))⟫_ℂ
  rw [he,map_smul,inner_smul_right]
  rfl

end
end Entropy
