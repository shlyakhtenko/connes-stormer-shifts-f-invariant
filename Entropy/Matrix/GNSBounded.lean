import Entropy.Matrix.GNSCoefficient
import Entropy.Matrix.PredualCluster

namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ρ : (vnData M).carrier →ₚ[ℂ] ℂ)
local notation "B" => M.toStarSubalgebra
local notation "Ω" => cyclicVector (M := vnData M) ρ

theorem gns_bounded_limit (w : vectorSpacePredual M) (hw : ∀ z : B, ρ z = w.val z)
    {J : Type} (F : Ultrafilter J) (u : J → B) {c : ℝ} (hu : ∀ j, ‖u j‖ ≤ c)
    (T : ρ.GNS →L[ℂ] ρ.GNS)
    (ht : ∀ x y : ρ.GNS, Tendsto (fun j => ⟪x,ρ.gnsStarAlgHom (u j) y⟫_ℂ)
      (F : Filter J) (𝓝 ⟪x,T y⟫_ℂ)) :
    ∃ a : B, ‖a‖ ≤ c ∧ ρ.gnsStarAlgHom a = T := by
  obtain ⟨a,ha,hl⟩ := predual_cluster (concretePredual M) F u hu
  refine ⟨a,ha,?_⟩
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let v : vectorSpacePredual M := ⟨_,gns_normal_coeff M ρ w hw x y⟩
  exact tendsto_nhds_unique (hl v) (ht x y)

theorem gns_separating
    (hf : ∀ a : (vnData M).carrier, ρ (star a * a) = 0 → a = 0)
    (a : (vnData M).carrier) (ha : ρ.gnsStarAlgHom a Ω = 0) : a = 0 := by
  apply hf a
  rw [← cyclic_pair (M := vnData M) ρ a a, ha, inner_zero_left]

theorem gns_faithful
    (hf : ∀ a : (vnData M).carrier, ρ (star a * a) = 0 → a = 0) :
    Function.Injective ρ.gnsStarAlgHom := by
  intro a b h
  apply sub_eq_zero.mp
  apply gns_separating M ρ hf
  rw [map_sub, h, sub_self, ContinuousLinearMap.zero_apply]

end
end Entropy
