import Entropy.Matrix.CouplingSiteField
import Entropy.Matrix.EnlargedMatrix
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

variable [MeasurableSpace G] [MeasurableSingletonClass G]
  {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [MeasurableSpace L] [BorelSpace L]

/-- Lemma 7.3 for the matrix product coupling. The last density hypothesis
is Proposition 7.2, one almost-sure assertion for each finite prefix. -/
theorem product_site_field (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x)
    (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (M : VonNeumannAlgebra H) (ξ : H) (X : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (Ω : L) (hΩ : ‖Ω‖ = 1) :
    let p := matrixProductState ν G
    let T := infiniteMatrixAlgebra G I
    let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    ∀ (m : ModularModel (vnData (normalClosure π)) p.GNS)
      (_ : m.ξ = cyclicVector p) (ζ : p.GNS) (_ : ζ = m.ξ)
      (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure π) ζ).toStarSubalgebra)
      (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
      (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω),
    let ρ := fun a => normalRight π m Y Z (centralElement (normalClosure π) ζ a)
    (∀ x y, Commute (X x) (Z.act y)) →
    (∀ a, ∃ (x : M.toStarSubalgebra) (y : (normalClosure (oppositeChart m π)).toStarSubalgebra),
      x.val = a.val ∧ y.val = mirror m (star (θ a).val) ∧ X x Ω = Z.act y Ω) →
    ∀ B : VonNeumannAlgebra L, (∀ a, X a ∈ B) →
    (∀ n : ℕ, ∀ᵐ i ∂r.law, let R := sitesJoin (rightSites S Y b) (enlargement f i (n+1))
      DenseRange (fun a : ((B ⊔ R).commutant ⊔ R).toStarSubalgebra => a.val Ω)) →
    let W := leftSites S π
    let A := testLeft M ξ _ _ θ W X
    let D := testRight M ξ _ _ θ W ρ
    ∃ Q : (RankTwo → G) → G → L →L[ℂ] L,
      (∀ i x y, Commute (Q i x) (Q i y)) ∧
      (∀ a (v : (RankTwo → G) → L), Measurable v → Measurable (fun i => Q i a (v i))) ∧
      ∀ᵐ i ∂r.law, (∀ n, SiteChart (enlargement f i (n+1))
        (localMirror A D LocalTest.support) (Q i)) ∧
      (∀ n, ∀ y ∈ enlargement f i (n+1), Q i y = vacantProjection (enlargement f i (n+1))
        (localMirror A D LocalTest.support) y) ∧
      ∀ y (K : Finset G), y ∉ K → ∀ a, (θ a).val ∈ sitesJoin W K →
        Commute (X (centralElement M ξ a)) (Q i y) ∧ Commute (ρ (θ a)) (Q i y) := by
  intro p T π m hm ζ hz
  subst ζ
  intro θ Y Z ρ hc hv B hx hd
  letI := product_nontrivial ν G
  let F := fun a => (π.comp (S.site a)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)
  obtain ⟨_,_,j,hr,hj,he⟩ := shift_word_charts ν G hν S b hb
  have e' (x : G) (i k : I) : stateEigen (shiftClosure ν G) (cyclicVector p)
      (ν.real {i} / ν.real {k}) (siteUnit (F x) i k) := by
    let A : Finset G := {x}
    let a : I → Config A I := fun t _ => t
    have hw (l : I) : blockWeight (rootMass ν) (a l) ^ 2 = ν.real {l} := by
      simp [blockWeight,a,A,rootMass,Real.sq_sqrt measureReal_nonneg]
    have z := he A (a i) (a k)
    rw [div_pow,hw,hw,hj] at z
    simp only [A,tensorWord,Finset.noncommProd_singleton,wordEntry,
      dif_pos (Finset.mem_singleton_self x)] at z
    exact z
  refine coupling_site_field π m Y Z S b M ξ θ X r e f hf h₀ j hr
    (fun i k => ν.real {i} / ν.real {k}) ?_ (productFunctional ν G)
    (fun i => (ν.real {i} : ℂ)) ?_ (site_word_state ν S b hb) hΩ hc ?_ B hx (ae_all_iff.mpr hd)
  · rw [hm]
    exact e'
  · intro a
    rw [hm]
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 a
  intro a
  obtain ⟨x,y,hx',hy',h⟩ := hv a
  have ex : x = centralElement M ξ a := Subtype.ext hx'
  have ey : y = oppositeElement π m (centralElement _ _ (θ a)) := Subtype.ext hy'
  rw [ex,ey] at h
  exact h
end
end Entropy
