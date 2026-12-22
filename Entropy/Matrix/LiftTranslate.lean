import Entropy.Matrix.ProductPhase
import Entropy.Matrix.SpectralGeneration
import Entropy.Matrix.LocalTranslate

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

def translateEigen (U : H ≃ₗᵢ[ℂ] H) (hf : U ξ = ξ)
    (hn : ∀ a, a ∈ M ↔ U.conjStarAlgEquiv a ∈ M)
    (x : homogeneousSpace M ξ t) : homogeneousSpace M ξ t :=
  ⟨U.conjStarAlgEquiv x.val,eigen_covariant ξ _ _ hf hn (x := x.val) x.property⟩

theorem lift_translate [Nontrivial K] (L : HomogeneousLift M ξ N η θ t)
    (hf : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
      ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))
    (ht : t ≠ 0) (hu : eigenFrame M ξ t)
    (U : H ≃ₗᵢ[ℂ] H) (V : K ≃ₗᵢ[ℂ] K)
    (hU : U ξ = ξ) (hV : V η = η)
    (hm : ∀ a, a ∈ M ↔ U.conjStarAlgEquiv a ∈ M)
    (hn : ∀ a, a ∈ N ↔ V.conjStarAlgEquiv a ∈ N)
    (he : ∀ a : (stateCentralizer M ξ).toStarSubalgebra,
      centralGraph _ _ θ (U.conjStarAlgEquiv a.val) (V.conjStarAlgEquiv (θ a).val)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, (L.T (translateEigen U hU hm x)).val =
      c • V.conjStarAlgEquiv (L.T x).val := by
  obtain ⟨n,u,h,e⟩ := hu
  let X : Fin n → homogeneousSpace M ξ t := fun i => ⟨u i,h i⟩
  let Y := fun x : homogeneousSpace M ξ t => translateEigen U hU hm x
  refine frame_phase _ η hf ht (fun x => (L.T (Y x)).val)
    (fun x => V.conjStarAlgEquiv (L.T x).val) X
    (fun x => (L.T (Y x)).property)
    (fun x => eigen_covariant η N V hV hn (x := (L.T x).val) (L.T x).property)
    (L.frame (fun i => Y (X i)) ?_) ?_ ?_
  · change ∑ i, U.conjStarAlgEquiv (u i)*star (U.conjStarAlgEquiv (u i)) = 1
    simp only [← map_star,← map_mul,← map_sum,e,map_one]
  · simp only [← map_star,← map_mul,← map_sum,L.frame X e,map_one]
  · intro x y b hb
    obtain ⟨z,hz⟩ := V.conjStarAlgEquiv.surjective b
    change V.conjStarAlgEquiv z = b at hz
    subst b
    have hz₁ := (centralizer_covariant η N V hV hn z).mpr hb
    obtain ⟨a,ha⟩ := θ.surjective ⟨z,hz₁⟩
    have hza : (θ a).val = z := congrArg Subtype.val ha
    rw [← hza]
    obtain ⟨d,hd,hd'⟩ := he a
    obtain ⟨z,hz,hz'⟩ := L.middle x y a
    have hh := he z
    rw [← hz,← hz',map_mul,map_mul,map_star,map_mul,map_mul,map_star,hd,hd'] at hh
    rw [hd']
    exact graph_unique _ _ θ (L.middle (Y x) (Y y) d) hh

end
end Entropy
