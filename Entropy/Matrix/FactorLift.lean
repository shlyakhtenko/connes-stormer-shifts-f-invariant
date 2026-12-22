import Entropy.Matrix.FactorCover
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

theorem factor_lift
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (ht : t ≠ 0) (h : matchedCorner M ξ N η θ t) :
    ∃ T : homogeneousSpace M ξ t ≃ₗ[ℂ] homogeneousSpace N η t,
      (∀ a b : homogeneousSpace M ξ t, centralGraph _ _ θ (star a.val*b.val) (star (T a).val*(T b).val) ∧
        centralGraph _ _ θ (a.val*star b.val) ((T a).val*star (T b).val)) ∧
      ∀ a b : (stateCentralizer M ξ).toStarSubalgebra,
        ∀ x y : homogeneousSpace M ξ t, y.val = a.val*x.val*b.val →
          (T y).val = (θ a).val*(T x).val*(θ b).val := by
  apply matched_lift M ξ N η θ ht h
  intro q hq hn hs hi
  refine factor_cover _ ξ hf (fun a ha => hsep a ((stateCentralizer_iff M ξ a).mp ha).1)
    ?_ hq hn hs hi
  intro a ha
  obtain ⟨hm,hc⟩ := (stateCentralizer_iff M ξ a).mp ha
  exact (hc (star a) (M.toStarSubalgebra.star_mem' hm)).symm

end
end Entropy
