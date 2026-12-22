import Entropy.Matrix.ProductCorrection
namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}



theorem agree_on_sites {S : Set (H →L[ℂ] H)} (hs : spansProduct M ξ S)
    (A B : H ≃ₗᵢ[ℂ] H) (he : A ξ = B ξ)
    (h : ∀ x ∈ S, A.conjStarAlgEquiv x = B.conjStarAlgEquiv x) : A = B := by
  have hP := hs.2 (fun x => A.conjStarAlgEquiv x = B.conjStarAlgEquiv x)
    (by simp) (fun x y hx hy => by simp only [map_mul,hx,hy]) h
  let P := LinearMap.ker (A.toLinearEquiv.toLinearMap - B.toLinearEquiv.toLinearMap)
  have hd := hP.1 P (by
    intro a ha
    change A (a ξ) - B (a ξ) = 0
    apply sub_eq_zero.mpr
    have k := DFunLike.congr_fun ha (A ξ)
    change A (a (A.symm (A ξ))) = B (a (B.symm (A ξ))) at k
    rwa [A.symm_apply_apply,he,B.symm_apply_apply] at k)
  ext v
  exact closure_minimal (show (P : Set H) ⊆ {x | A x = B x} from
    fun _ hv => sub_eq_zero.mp hv) (isClosed_eq A.continuous B.continuous) (hd v)

end
end Entropy
