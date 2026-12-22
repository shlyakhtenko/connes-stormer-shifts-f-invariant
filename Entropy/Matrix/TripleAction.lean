import Entropy.Matrix.GeneratedCompression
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
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

def tripleAction (a : vnData B) : T →L[ℂ] T :=
  (prodContinuousLinearEquiv 2 ℂ E φ.GNS).symm.toContinuousLinearMap.comp
    (((pairAction B ψ a).comp (fstL 2 ℂ E φ.GNS)).prod
      ((φ.gnsStarAlgHom a).comp (sndL 2 ℂ E φ.GNS)))

def tripleAlgebra := generatedVN (Set.range (tripleAction B ψ φ))

theorem triple_action_star (a : vnData B) :
    star (tripleAction B ψ φ a) = tripleAction B ψ φ (star a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    prod_inner_apply,prod_inner_apply]
  change ⟪x.ofLp.1,pairAction B ψ a y.ofLp.1⟫_ℂ + ⟪x.ofLp.2,φ.gnsStarAlgHom a y.ofLp.2⟫_ℂ =
    ⟪pairAction B ψ (star a) x.ofLp.1,y.ofLp.1⟫_ℂ + ⟪φ.gnsStarAlgHom (star a) x.ofLp.2,y.ofLp.2⟫_ℂ
  rw [← pair_action_star,map_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

def tripleDrop : T →L[ℂ] G :=
  (prodContinuousLinearEquiv 2 ℂ H φ.GNS).symm.toContinuousLinearMap.comp
    (((fstL 2 ℂ H ψ.GNS).comp (fstL 2 ℂ E φ.GNS)).prod (sndL 2 ℂ E φ.GNS))

def tripleInsert : G →L[ℂ] T :=
  (prodContinuousLinearEquiv 2 ℂ E φ.GNS).symm.toContinuousLinearMap.comp
    ((firstColumn.comp (fstL 2 ℂ H φ.GNS)).prod (sndL 2 ℂ H φ.GNS))

theorem triple_action_mem (a : vnData B) : tripleAction B ψ φ a ∈ tripleAlgebra B ψ φ :=
  subset_generatedVN _ (Set.mem_range_self a)
end
end Entropy
