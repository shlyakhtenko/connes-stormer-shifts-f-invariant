import Entropy.Matrix.RelativeMinimum
import Entropy.Matrix.ProductGNS
import Entropy.Matrix.FaithfulVector

namespace Entropy
open ClosedSubmodule WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

def relativeTomitaCore : (vnData B).carrier →ₗ[ℝ] WithLp 2 (H × ψ.GNS) where
  toFun x := toLp 2 (x.val v,ψ.gnsStarAlgHom (star x) (cyclicVector (M := vnData B) ψ))
  map_add' x y := by rw [star_add,map_add]; rfl
  map_smul' r x := by
    rw [← Complex.coe_smul,star_smul,Complex.star_def,Complex.conj_ofReal,map_smul,
      ContinuousLinearMap.smul_apply,Complex.coe_smul]
    rfl

def relativeTomitaGraph : ClosedSubmodule ℝ (WithLp 2 (H × ψ.GNS)) :=
  (LinearMap.range (relativeTomitaCore B v ψ)).closure

theorem relative_core_mem (x : vnData B) :
    relativeTomitaCore B v ψ x ∈ relativeTomitaGraph B v ψ :=
  subset_closure (s := Set.range (relativeTomitaCore B v ψ)) ⟨x,rfl⟩

theorem relative_core_norm (x : vnData B) :
    ‖(relativeTomitaCore B v ψ x).snd‖^2 = (ψ (x * star x)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪ψ.gnsStarAlgHom (star x) (cyclicVector (M := vnData B) ψ),
    ψ.gnsStarAlgHom (star x) (cyclicVector (M := vnData B) ψ)⟫_ℂ).re = _
  rw [cyclic_pair (M := vnData B),star_star]

/-- The positive relation associated with the closed relative Tomita graph. -/
def relativeModularRelation := graphDelta (relativeTomitaGraph B v ψ)

def relativeResolvent (t : ℝ) := graphResolvent (relativeTomitaGraph B v ψ) t

theorem relative_resolvent_iff {t : ℝ} (ht : 0 < t) (a x : H) :
    relativeModularRelation B v ψ x (t⁻¹ • (a-x)) ↔ x = relativeResolvent B v ψ t a :=
  graph_resolvent_iff _ ht a x

end
end Entropy
