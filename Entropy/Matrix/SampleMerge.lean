import Entropy.Matrix.SampleDiagonal

namespace Entropy
open Matrix Finset
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G] (s : I → I)
  {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C)

omit [Fintype I] [DecidableEq I] in
theorem labels_merge (i : Config A I) (j : Config B I) :
    labels s (mergeConfig h e (i,j)) = mergeConfig h e (labels s i,labels s j) := by
  funext a
  simp only [labels,Function.comp_apply,mergeConfig,Equiv.coe_fn_mk]
  split <;> rfl

theorem sample_merge_entry (i k x : Config A I) (y : Config B I) :
    (∑ t : Config B I, sampleDiagonal (labels s)
      (single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) 1))
        (mergeConfig h e (x,y)) (mergeConfig h e (x,y)) =
    sampleDiagonal (labels s) (single i k 1) x x := by
  rw [Matrix.sum_apply,sum_eq_single (labels s y)]
  · erw [sample_apply (labels s),sample_apply (labels s)]
    simp [labels_merge,single_apply]
  · intro t _ ht
    erw [sample_apply (labels s)]
    simp [labels_merge,single_apply,ht]
  · simp

theorem sample_merge (i k : Config A I) :
    (∑ t : Config B I, sampleDiagonal (labels s)
      (single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) 1)) =
    ∑ x : Config A I, ∑ y : Config B I,
      single (mergeConfig h e (x,y)) (mergeConfig h e (x,y))
        (sampleDiagonal (labels s) (single i k 1) x x) := by
  ext u v
  obtain ⟨⟨x,y⟩,rfl⟩ := (mergeConfig h e).surjective u
  by_cases hv : mergeConfig h e (x,y) = v
  · subst v
    rw [sample_merge_entry]
    simp [Matrix.sum_apply,single_apply,ite_and]
  · rw [Matrix.sum_apply,Matrix.sum_apply]
    trans (0 : ℂ)
    · apply sum_eq_zero
      intro t _
      erw [sample_apply (labels s)]
      exact diagonal_apply_ne _ hv
    symm
    apply sum_eq_zero
    intro z _
    rw [Matrix.sum_apply]
    apply sum_eq_zero
    intro t _
    rw [single_apply,if_neg (fun p => hv (p.1.symm.trans p.2))]

variable {T : AlgebraData} (j : ∀ D : Finset G, Matrix (Config D I) (Config D I) ℂ →⋆ₐ[ℂ] T)
  (u : SiteUnits G I T) (hj : ∀ D i k, j D (single i k 1) = tensorWord u i k)

include hj in
theorem sample_compatible (i k : Config A I) :
    (∑ t : Config B I, j C (sampleDiagonal (labels s)
      (single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) 1))) =
    j A (sampleDiagonal (labels s) (single i k 1)) := by
  rw [← map_sum,sample_merge]
  let X := sampleDiagonal (labels s) (single i k (1 : ℂ))
  have hX : ∑ x, single x x (X x x) = X := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply,single_apply]
    · have hn : X a b = 0 := by simp [X,sample_apply,hab]
      rw [hn,Matrix.sum_apply]
      exact sum_eq_zero fun t _ => by rw [single_apply,if_neg (fun p => hab (p.1.symm.trans p.2))]
  rw [map_sum]
  exact (sum_congr rfl fun x _ => enlarge_single u j hj h e x x (X x x)).trans
    (by rw [← map_sum,hX])

end
end Entropy
