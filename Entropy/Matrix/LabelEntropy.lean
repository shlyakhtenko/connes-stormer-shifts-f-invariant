import Entropy.Matrix.LabelPinching
import Entropy.Matrix.PinchedDensity
import Entropy.Matrix.Rates

namespace Entropy
open MeasureTheory Matrix Finset
noncomputable section
variable {I K ι : Type} [DecidableEq ι] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype K] [DecidableEq K] (r : I → K)
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  (u v : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A I))

theorem label_nested_entropy
    (hi : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (hs : ∀ a b, p.form a b = p.form b a)
    (hv : ∀ A X, v.ch A X = u.ch A (pinch (labels r) X))
    (ht : ∀ g, Translates v (Equiv.mulLeft g) (α g))
    (hp : ∀ A x y, (jointDensity p (u.ch A) (u.ch A)).matrix x y =
      ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g))
    {A B : Finset (FreeGroup ι)} (hab : A ⊆ B) :
    vonEntropy (jointDensity p (v.ch A) (v.ch B)) =
      size A * spectralSum (fun k => ∑ i, if r i = k then ν.real {i} else 0) +
        size (B \ A) * spectralSum (fun i => ν.real {i}) := by
  letI : Subsingleton (Config (∅ : Finset (FreeGroup ι)) I) :=
    ⟨fun _ _ => funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩
  have he (D) := pinched_product_entropies ν r p (u.ch D) (v.ch D)
    (hv D) (hp D) (labelPinching r) (fun _ => rfl)
  have hk := pair_law (twoSite_submodular p v v)
    (fun g => twoSite_invariant p v v (Equiv.mulLeft g) (α g) (hi g) (ht g) (ht g))
  have h := bernoulli_nested hk
    (fun D => (twoSite_second p v v hs D).trans (he D).2)
    (fun D => (twoSite_eval p v v D D).trans (he D).1) hab
  unfold pairEval at h
  rw [twoSite_eval,twoSite_second p v v hs,(he B).2] at h
  have hc : size (B \ A) + size A = size B := by
    unfold size
    exact_mod_cast card_sdiff_add_card_eq_card hab
  rw [← hc] at h
  linarith

end
end Entropy
