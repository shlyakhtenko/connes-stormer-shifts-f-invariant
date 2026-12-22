import Entropy.Matrix.ProductExhaustion
namespace Entropy
open MeasureTheory Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (S : TensorSystem G (infiniteMatrixAlgebra G I))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)


variable [Countable G]
  {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem product_exterior (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) (f : ℕ → G) (hf : Function.Surjective f)
    (M : VonNeumannAlgebra H) (ξ : H) (X : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (Ω : L) (hφ : ∀ a, ⟪Ω,X a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (x : M.toStarSubalgebra) {t : ℝ} (ht : 0 < t)
    (hx : stateEigen M ξ t x.val) (hne : x.val ξ ≠ 0)
    (U : L →L[ℂ] L) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (hs : ∃ u : M.toStarSubalgebra, u.val ∈ unitary (H →L[ℂ] H) ∧
      u.val ∈ stateCentralizer M ξ ∧ U (X x Ω) = X (u*x*star u) Ω) :
    let p := matrixProductState ν G
    let T := infiniteMatrixAlgebra G I
    let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    ∀ (m : ModularModel (vnData (normalClosure π)) p.GNS)
      (_ : m.ξ = cyclicVector p)
      (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure π) m.ξ).toStarSubalgebra)
      (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
      (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω),
    let ρ := rightCentral π m Y Z
    (∀ x y, Commute (X x) (Z.act y)) →
    (∀ a, X (centralElement M ξ a) Ω = ρ (θ a) Ω) →
    (∀ a, vecForm m.ξ (θ a).val = vecForm ξ a.val) →
    let v := (‖X x Ω‖ : ℂ)⁻¹ • X x Ω
    uniformExterior f (U v) v (fun n => awayFrom (testLeft M ξ _ _ θ (leftSites S π) X)
      (testRight M ξ _ _ θ (leftSites S π) ρ) LocalTest.support (initialSites f n)) := by
  intro p T π m hm θ Y Z ρ hc hv hθ
  have he := product_exhaustion ν S b hν hb f hf
  refine coupled_exterior f M ξ X Ω hφ x ht hx hne _ _ θ (leftSites S π) ρ (left_sites_commute S π)
    (fun x y => hc x (oppositeElement π m (centralElement _ _ y)))
    (fun a b => normalRight_mul π m Y Z (centralElement _ _ a) (centralElement _ _ b))
    (fun a => normalRight_star π m Y Z (centralElement _ _ a))
    (fun a => normalRight_norm π m Y Z (centralElement _ _ a))
    hv hθ ?_ ?_ U hu hs
  · rw [hm]; exact he.1
  rw [hm]; exact he.2
end
end Entropy
