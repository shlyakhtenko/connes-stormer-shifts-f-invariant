import Entropy.Tree.LocalProjection

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (V : Set G) (p : Set G → H →L[ℂ] H)

def hasExcitations (F : Finset G) (v : H) :=
  ∀ A ⊆ V, A.Infinite → (Disjoint (↑F : Set G) A → p A v = v) ∧
    (∀ x ∈ F, x ∈ A → p A v = 0)

def excitationVectors : Set H := {v | ∃ F, hasExcitations V p F v}

def vacantSpace (y : G) : Submodule ℂ H :=
  (Submodule.span ℂ {v : H | ∃ F : Finset G, y ∉ F ∧ hasExcitations V p F v}).topologicalClosure

instance vacantComplete [CompleteSpace H] (y : G) : CompleteSpace (vacantSpace V p y) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable [CompleteSpace H]

def vacantProjection (y : G) := (vacantSpace V p y).starProjection

omit [CompleteSpace H] in
theorem excitation_orthogonal (hV : V.Infinite) (hp : LocalProjection p)
    {F K : Finset G} {v w : H} (hv : hasExcitations V p F v) (hw : hasExcitations V p K w)
    {y : G} (hy : y ∈ V) (hF : y ∈ F) (hK : y ∉ K) : ⟪v,w⟫_ℂ = 0 := by
  let A := V \ ↑K
  have hA : A ⊆ V := fun _ h => h.1
  have hi := hV.diff K.finite_toSet
  have h₁ := (hv A hA hi).2 y hF ⟨hy,hK⟩
  have h₂ := (hw A hA hi).1 (Set.disjoint_left.mpr fun _ hx hk => hk.2 hx)
  rw [← h₂,← hp.symm A,h₁,inner_zero_left]

theorem vacant_on_vector (hV : V.Infinite) (hp : LocalProjection p)
    {F : Finset G} {v : H} (hv : hasExcitations V p F v) {y : G} (hy : y ∈ V) :
    (y ∉ F → vacantProjection V p y v = v) ∧ (y ∈ F → vacantProjection V p y v = 0) := by
  constructor
  · intro h
    apply Submodule.starProjection_eq_self_iff.mpr
    exact (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨F,h,hv⟩)
  intro h
  have hl : vacantSpace V p y ≤ (innerSL ℂ v).ker := by
    apply Submodule.topologicalClosure_minimal
    all_goals try exact (innerSL ℂ v).isClosed_ker
    apply Submodule.span_le.mpr
    rintro w ⟨K,hK,hw⟩
    exact excitation_orthogonal V p hV hp hv hw hy h hK
  unfold vacantProjection
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.zero_mem _
  intro w hw
  rw [sub_zero]
  exact hl hw

end
end Entropy
