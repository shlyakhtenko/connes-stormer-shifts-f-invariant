import Entropy.Matrix.FiniteDiagonal
import Entropy.Matrix.ProductCorrection
namespace Entropy
open Matrix Filter
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : I → Circle)


variable {J G : Type} [Group J] [CommGroup G] {M : VonNeumannAlgebra H} {ξ : H}
    (F : J → Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hs : spansProduct M ξ {x | ∃ g i k, x = siteUnit (F g) i k})
    (hc : ∀ i j, i ≠ j → ∀ X Y, Commute (F i X) (F j Y))
    (hd : ∀ i k, siteUnit (F i) k k ∈ stateCentralizer M ξ)

include hs hc hd in
theorem site_correction (χ : J →* (G →* Circle)) (p : I → G) :
    ∃ W : H ≃ₗᵢ[ℂ] H, W ξ = ξ ∧ (∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ M) ∧
      ∀ i a b, W.conjStarAlgEquiv (siteUnit (F i) a b) =
        (χ i (p a / p b) : ℂ) • siteUnit (F i) a b := by
  let z := fun i a => χ i (p a)
  let u := fun i => siteDiagonal (F i) (z i)
  have h := finite_diagonal_mem u (fun i => diagonal_unitary _ _)
    (fun i => diagonal_central _ _ (hd i))
  obtain ⟨W,hW,hM,e⟩ := product_phase_unitary (l := atTop) (finiteDiagonal u) hs
    (fun i => (h i).1) (fun i => (h i).2) (by
      rintro _ ⟨g,a,b,rfl⟩
      exact ⟨_,site_phase F hc z g a b⟩)
  refine ⟨W,hW,hM,fun i a b => ?_⟩
  rw [map_div]
  exact e _ (hs.1 ⟨i,a,b,rfl⟩) _ (site_phase F hc z i a b)

end
end Entropy
