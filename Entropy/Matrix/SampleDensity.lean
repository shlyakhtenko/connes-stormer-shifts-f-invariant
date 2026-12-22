import Entropy.Matrix.SamplePair

namespace Entropy
open MeasureTheory Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq K] [Fintype K] (r : I → K) {A : Finset G}
  {T M : AlgebraData} (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : VectorPairing M H)
  (φ : Channel T M) (s : I → I)


theorem sampled_density {N : AlgebraData}
    (q : VectorPairing N H) (f : N →⋆ₐ[ℂ] M)
    (hf : ∀ a b, q.form a b = p.form (f a) (f b))
    (u : Channel (fullMatrix (Config A I)) M)
    (v : Channel (fullMatrix (Config A I)) N)
    (hu : ∀ i k, u (single i k 1) =
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k))
    (hv : ∀ i k, f (v (single i k 1)) =
      φ (if i = k then labelEvent s S b i else 0))
    (hp : ∀ x y, (jointDensity p u u).matrix x y =
      ∏ g : A, (labelDensity ν r).matrix (x.1 g,x.2 g) (y.1 g,y.2 g))
    [IsProbabilityMeasure (ν.map s)] (x y : Config A I × Config A I) :
    (jointDensity q v v).matrix x y =
      ∏ g : A, (labelDensity (ν.map s) id).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  have hd (i k : Config A I) :
      p.form (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i i))
        (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) k k)) =
        if i = k then configMass (fun x => (ν.real {x} : ℂ)) i else 0 := by
    rw [← hu,← hu]
    exact (hp (i,k) (i,k)).trans (label_diagonal_power ν r i k)
  obtain ⟨i,j⟩ := x
  obtain ⟨k,t⟩ := y
  dsimp only
  change q.form (v (single k i 1)) (v (single j t 1)) = _
  rw [hf,hv,hv,copied_label_power]
  by_cases hk : k = i <;> by_cases hj : j = t
  · subst k; subst t
    simp only [if_true,true_and]
    exact sampled_pair ν S b p φ s hd i j
  all_goals simp [hk,hj]

end
end Entropy
