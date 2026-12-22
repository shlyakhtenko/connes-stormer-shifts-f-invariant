import Entropy.Matrix.LabelPinching
import Entropy.Matrix.WeightedInclusion

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq I] [Fintype I] [DecidableEq K] (r : I → K)

theorem labelProjection_commutes (t : K) (i k : I) (he : r i = r k) :
    Commute (labelProjection r t) (single i k 1) := by
  show _ * _ = _ * _
  ext a b
  rw [labelProjection,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases ha : i = a
  · subst a
    by_cases hb : k = b
    · subst b; simp [he]
    · simp [hb]
  · simp [ha]

variable [DecidableEq G] {T : AlgebraData} (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)

include hj in
theorem label_commutes_larger {A C : Finset G} (hac : A ⊆ C) (t : Config A K)
    (i k : Config C I) (he : labels r i = labels r k) :
    Commute (j A (labelProjection (labels r) t)) (tensorWord s i k) := by
  let B := C \ A
  have h : Disjoint A B := disjoint_sdiff
  have e : A ∪ B = C := union_sdiff_of_subset hac
  obtain ⟨⟨x,y⟩,rfl⟩ := (mergeConfig h e).surjective i
  obtain ⟨⟨z,w⟩,rfl⟩ := (mergeConfig h e).surjective k
  have hx : labels r x = labels r z := by
    funext a
    let c : C := ⟨a.val,hac a.property⟩
    have h' := congrFun he c
    change r (mergeConfig h e (x,y) c) = r (mergeConfig h e (z,w) c) at h'
    rw [merge_left h e _ _ c a.property,merge_left h e _ _ c a.property] at h'
    exact h'
  rw [word_split s h e,← hj]
  exact ((labelProjection_commutes (labels r) t x z hx).map (j A)).mul_right
    (word_commutes_block s j hj h y w _).symm

include hj in
theorem label_commutes_word {A B : Finset G} (t : Config A K)
    (i k : Config B I) (he : labels r i = labels r k) :
    Commute (j A (labelProjection (labels r) t)) (tensorWord s i k) := by
  let C := B ∪ A
  let D := C \ B
  have h : Disjoint B D := disjoint_sdiff
  have e : B ∪ D = C := union_sdiff_of_subset subset_union_left
  rw [← hj,← enlarge_single s j hj h e i k 1,map_sum]
  apply Commute.sum_right
  intro u _
  rw [hj]
  apply label_commutes_larger r s j hj (show A ⊆ C from subset_union_right)
  funext a
  by_cases ha : a.val ∈ B
  · change r (mergeConfig h e (i,u) a) = r (mergeConfig h e (k,u) a)
    rw [merge_left h e _ _ _ ha,merge_left h e _ _ _ ha]
    exact congrFun he ⟨a.val,ha⟩
  · simp [labels,mergeConfig,ha]

end
end Entropy
