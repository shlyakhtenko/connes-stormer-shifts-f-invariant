import Entropy.Matrix.OrbitCost

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

variable {I : Type} [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hm : ∀ X, f X ∈ M) (he : ∀ X, Commute (orbitSupport M v) (f X))
local notation "p" => orbitSupport M v
local notation "u" => orbitPoint M v

theorem orbit_inf {N : VonNeumannAlgebra H} (hn : N ≤ M) (hp : p ∈ N) (t : ℝ) (ht : 0 ≤ t) :
    siteInf (orbitChart M v f hm he) u (orbitAlgebra M v N) t = siteInf f v N t := by
  apply le_antisymm
  · apply le_site_inf
    intro x hx
    refine (site_inf_le _ _ _ ht _ (orbit_compress_mem M v hx)).trans ?_
    rw [orbit_cost M v f hm he (hn hx)]
    exact projected_cost_le M v f hm he x ht
  apply le_site_inf
  intro X hx
  refine cost_transfer _ _ _ (orbitTests M v hn hp) _ ?_ X (orbit_tests_le M v hn hp hx)
  rintro _ ⟨x,hx,rfl⟩
  rw [orbit_cost M v f hm he (hn hx)]
  exact site_inf_le f v N ht _ (N.mul_mem (N.mul_mem hp hx) hp)

theorem orbit_divergence {N : VonNeumannAlgebra H} (hn : N ≤ M) (hp : p ∈ N) :
    siteDivergence (orbitChart M v f hm he) u (orbitAlgebra M v N) = siteDivergence f v N := by
  have hk : siteKernel (orbitChart M v f hm he) u (orbitAlgebra M v N) = siteKernel f v N := by
    funext s
    unfold siteKernel
    rw [orbit_inf M v f hm he hn hp _ (le_max_right _ _)]
  unfold siteDivergence
  rw [hk]
end
end Entropy
