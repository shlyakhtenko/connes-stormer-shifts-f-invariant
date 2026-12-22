import Entropy.Matrix.SiteJoins
import Entropy.Matrix.RelativeJoin

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem tail_membership {G I : Type} [Fintype I] [DecidableEq I]
    (W : G → VonNeumannAlgebra H) (U : Set G)
    (hw : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor (sitesJoin W U) f)
    (hx : x ∈ sitesJoin W Set.univ) (hc : x ∈ (sitesJoin W U).commutant) :
    x ∈ sitesJoin W Uᶜ := by
  have he := relative_commutant_join f hf (sitesJoin_commute W hw disjoint_compl_right)
  rw [← sitesJoin_union,Set.union_compl_self] at he
  have h : (sitesJoin W Uᶜ).commutant ≤
      ((sitesJoin W U).commutant ⊓ sitesJoin W Set.univ).commutant := by
    rw [he]
    exact sup_le (vn_commute_flip inf_le_left) (vn_commute_mono inf_le_right)
  have hm := vn_commute_flip h
  rw [commutant_commutant] at hm
  exact hm (vn_inf_mem hc hx)

end
end Entropy
