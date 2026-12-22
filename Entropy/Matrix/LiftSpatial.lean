import Entropy.Matrix.SpectralGram
import Entropy.Matrix.LocalEigen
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

variable {G : Type} [Group G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))


omit [CompleteSpace K] in
theorem spectral_ext (hx : spectralTotal d M ξ) (f k : H →L[ℂ] K)
    (h : ∀ g (x : homogeneousSpace M ξ (d g)), f (x.val ξ) = k (x.val ξ)) :
    f = k := by
  let P := LinearMap.ker (f-k).toLinearMap
  have hd := hx P (by
    intro g x
    change f (x.val ξ)-k (x.val ξ) = 0
    exact sub_eq_zero.mpr (h g x))
  ext v
  exact closure_minimal (show (P : Set H) ⊆ {z | f z = k z} from
    fun _ hv => sub_eq_zero.mp hv) (isClosed_eq f.continuous k.continuous) (hd v)

theorem lift_spatial (hd : Function.Injective d)
    (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)
    (hx : spectralTotal d M ξ) (hy : spectralTotal d N η)
    (hm : liftMultiplication d L (fun _ _ => 1)) :
    ∃ W : H ≃ₗᵢ[ℂ] K, W ξ = η ∧ ∀ g (x : homogeneousSpace M ξ (d g)),
      W.conjStarAlgEquiv x.val = ((L g).T x).val := by
  obtain ⟨W,hW⟩ := spectral_unitary d L hd hφ hx hy
  refine ⟨W,?_,?_⟩
  · have e := hW 1 (centralAt d (1 : (stateCentralizer M ξ).toStarSubalgebra))
    rw [lift_at_one d L hm,map_one θ] at e
    exact e
  intro g x
  have e : W.toContinuousLinearEquiv.toContinuousLinearMap.comp x.val =
      ((L g).T x).val.comp W.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply spectral_ext d hx
    intro h y
    change W ((x.val*y.val) ξ) = ((L g).T x).val (W (y.val ξ))
    have k := hm g h x y (pairAt d g h x y) rfl
    rw [one_smul] at k
    rw [hW,← ContinuousLinearMap.mul_apply,k]
    exact hW (g*h) (pairAt d g h x y)
  ext z
  change W (x.val (W.symm z)) = ((L g).T x).val z
  have k := DFunLike.congr_fun e (W.symm z)
  change W (x.val (W.symm z)) = ((L g).T x).val (W (W.symm z)) at k
  rwa [W.apply_symm_apply] at k

end
end Entropy
