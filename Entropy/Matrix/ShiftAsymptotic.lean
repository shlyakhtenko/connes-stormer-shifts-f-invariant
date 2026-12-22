import Entropy.Matrix.LocalTranslate
import Entropy.Matrix.LocalEigen
import Entropy.Matrix.Separated

namespace Entropy
open Filter Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (q : I → ℝ)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

theorem shift_asymptotic (s : SiteUnits G I T)
    (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
    (β : G → T ≃⋆ₐ[ℂ] T)
    (hs : ∀ g a i k, s.unit (g*a) i k = β g (s.unit a i k))
    (U : G → H ≃ₗᵢ[ℂ] H) (hf : ∀ g, U g ξ = ξ)
    (hu : ∀ g a, (U g).conjStarAlgEquiv (π a) = π (β g a))
    (hn : ∀ g a, a ∈ normalClosure π ↔ (U g).conjStarAlgEquiv a ∈ normalClosure π)
    (hd : Dense (⋃ A, Set.range (j A))) (hg : DenseRange (fun a => π a ξ))
    (he : ∀ A i k, stateEigen (normalClosure π) ξ ((blockWeight q i / blockWeight q k)^2)
      (π (j A (single i k 1))))
    {t r : ℝ} {x y : H →L[ℂ] H} (ht : 0 < t) (hr : 0 < r)
    (hx : stateEigen (normalClosure π) ξ t x) (hy : stateEigen (normalClosure π) ξ r y) :
    Tendsto (fun g => ‖(x*(U g).conjStarAlgEquiv y-(U g).conjStarAlgEquiv y*x) ξ‖)
      cofinite (nhds 0) := by
  let D : Set (H →L[ℂ] H) := {b | ∃ A X, b = π (j A X)}
  have hD (w : ℝ) : eigenDense (normalClosure π) ξ D w := by
    intro z hz ε hε
    obtain ⟨A,Y,hY,h⟩ := local_eigen_dense π ξ q j he hd hg hz hε
    exact ⟨_,⟨A,Y,rfl⟩,hY,h⟩
  refine asymptotic_eigen _ ξ (fun g => (U g).conjStarAlgEquiv)
    (fun g _ hz => eigen_covariant ξ _ _ (hf g) (hn g) hz) ?_ (hD t) (hD r) ?_ ht hr hx hy
  · intro g z
    change ‖U g (z ((U g).symm ξ))‖ = _
    rw [show (U g).symm ξ = ξ from (U g).symm_apply_eq.mpr (hf g).symm,
      LinearIsometryEquiv.norm_map]
  · rintro _ ⟨A,X,rfl⟩ _ ⟨B,Y,rfl⟩
    filter_upwards [translated_blocks j s hj β hs A B X Y] with g h
    rw [hu]
    exact h.map π

end
end Entropy
