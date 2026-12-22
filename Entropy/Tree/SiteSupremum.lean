import Entropy.Tree.CompatibleSites

namespace Entropy
open Filter
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : Set G} {p : Set G → H →L[ℂ] H} {Q : G → H →L[ℂ] H}

/-- Lemma 7.3 in the order on orthogonal projections given by their ranges.
For an increasing family the range of its supremum is the closure of their union. -/
theorem site_projection_supremum (c : SiteChart V p Q) {y : G} (hy : y ∈ V)
    (C : Set G) (hc : C ⊆ V) (hi : C.Infinite) :
    let P := fun K : Finset G => p (insert y (C \ (K : Set G)))
    Monotone (fun K => Set.range (P K)) ∧
      Set.range (Q y) = closure (⋃ K, Set.range (P K)) := by
  classical
  let A := fun K : Finset G => insert y (C \ (K : Set G))
  have sub (K) : A K ⊆ V := Set.insert_subset hy (Set.diff_subset.trans hc)
  have inf (K) : (A K).Infinite := (hi.diff K.finite_toSet).mono (Set.subset_insert _ _)
  have fixed (K) (v : H) : v ∈ Set.range (p (A K)) ↔ ∀ x ∈ A K, Q x v = v := by
    rw [← c.fixed _ (sub K) (inf K)]
    exact ⟨by rintro ⟨w,rfl⟩; exact c.meetIdem _ (sub K) (inf K) w, fun h => ⟨v,h⟩⟩
  have atY : Set.range (Q y) = {v | Q y v = v} := by
    ext v
    exact ⟨by rintro ⟨w,rfl⟩; exact c.idem y hy w, fun h => ⟨v,h⟩⟩
  intro P
  constructor
  · intro K L h v hv
    apply (fixed L v).mpr
    intro x hx
    apply (fixed K v).mp hv
    rcases hx with rfl | hx
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨hx.1,fun hK => hx.2 (h hK)⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨v,rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image (Q y).continuous (Set.mem_image_of_mem _ (c.dense v)))
    rintro _ ⟨w,⟨K,hK⟩,rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨K,w,?_⟩
    exact block_agreement c hy _ (Set.diff_subset.trans hc) (hi.diff K.finite_toSet)
      w (fun x hx => hK x (hc hx.1) hx.2)
  rw [atY]
  apply closure_minimal _ (isClosed_eq (Q y).continuous continuous_id)
  apply Set.iUnion_subset
  intro K v hv
  exact (fixed K v).mp hv y (Set.mem_insert _ _)

end
end Entropy
