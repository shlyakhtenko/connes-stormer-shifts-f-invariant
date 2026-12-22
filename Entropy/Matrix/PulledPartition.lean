import Entropy.Matrix.BlockPullback
import Entropy.Matrix.TailCompression
import Entropy.Matrix.PullbackCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K) (η : K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
  {I : Type} [Fintype I] [DecidableEq I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))

theorem pulled_partition (A D : VonNeumannAlgebra K)
    (hf : representsFactor A f) (hc : A ≤ D.commutant)
    (hb : B ≤ M) (hD : ∀ a : M.toStarSubalgebra, a.val ∈ B → (θ a).val ∈ D)
    (p : I → M.toStarSubalgebra) (hp : ∀ i, (θ (p i)).val = siteUnit f i i) :
    (∑ i, (p i).val) = 1 ∧ (∀ i, star (p i).val = (p i).val) ∧
    (∀ i, (p i).val*(p i).val = (p i).val) ∧ (∀ i, (p i).val ∈ B.commutant) := by
  let π := (stateCentralizer N η).toStarSubalgebra.subtype.comp
    (StarAlgHomClass.toStarAlgHom (R := ℂ) θ)
  have hin : Function.Injective π := fun _ _ h => θ.injective (Subtype.ext h)
  have h (i) : π (p i) = siteUnit f i i := hp i
  have hs : ∑ i, p i = 1 := by
    apply hin
    rw [map_sum,map_one]
    simp only [h,site_unit_sum]
  refine ⟨?_,?_,?_,?_⟩
  · exact (map_sum M.toStarSubalgebra.subtype p Finset.univ).symm.trans
      (congrArg Subtype.val hs)
  · intro i
    have he : star (p i) = p i := hin (by rw [map_star,h,site_unit_star])
    exact congrArg Subtype.val he
  · intro i
    have he : p i*p i = p i := hin (by rw [map_mul,h,site_unit_mul,if_pos rfl])
    exact congrArg Subtype.val he
  intro i
  apply mem_commutant_iff.mpr
  intro a ha
  let d : M.toStarSubalgebra := ⟨a,hb ha⟩
  have he : d*p i = p i*d := by
    apply hin
    rw [map_mul,map_mul,h]
    exact mem_commutant_iff.mp (hc (unit_mem_factor f hf i i)) _ (hD d ha)
  exact congrArg Subtype.val he

end
end Entropy
