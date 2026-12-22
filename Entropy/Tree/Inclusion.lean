import Entropy.Tree.Strip
import Mathlib.MeasureTheory.Measure.Restrict

namespace Entropy
open MeasureTheory MeasurableSpace
noncomputable section
variable {G : Type}

def inclusionEvent (A : Finset G) : Set (Set G) := {S | ∀ x ∈ A, x ∈ S}

theorem inclusion_measurable (A : Finset G) : MeasurableSet (inclusionEvent A) := by
  have e : inclusionEvent A = ⋂ x : A, {S : Set G | x.val ∈ S} := by
    ext S
    simp [inclusionEvent]
  rw [e]
  exact MeasurableSet.iInter (fun x => measurableSet_mem _)

theorem inclusion_generates :
    (inferInstance : MeasurableSpace (Set G)) =
      generateFrom (Set.range (inclusionEvent (G := G))) := by
  classical
  let m := generateFrom (Set.range (inclusionEvent (G := G)))
  refine le_antisymm ?_ (generateFrom_le (by rintro _ ⟨A,rfl⟩; exact inclusion_measurable A))
  have h : @Measurable (Set G) (Set G) m Set.instMeasurableSpace id := by
    apply measurable_set_iff.mpr
    intro x
    apply measurableSet_setOf.mp
    apply measurableSet_generateFrom
    exact ⟨{x},by ext S; simp [inclusionEvent]⟩
  exact fun _ ha => h ha

theorem inclusion_ext {μ ν : Measure (Set G)} [IsFiniteMeasure μ]
    (h : ∀ A : Finset G, μ (inclusionEvent A) = ν (inclusionEvent A)) : μ = ν := by
  classical
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ) inclusion_generates ?_
    (Set.iUnion_const _) (fun _ => ⟨∅,by ext; simp [inclusionEvent]⟩) (fun _ => measure_ne_top _ _)
    (by rintro _ ⟨A,rfl⟩; exact h A)
  rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ _
  refine ⟨A ∪ B,?_⟩
  ext S
  simp only [inclusionEvent,Set.mem_setOf_eq,Set.mem_inter_iff,Finset.mem_union]
  grind

variable [Group G]

theorem reroot_spectral_law (i : RankTwo → G) (s : RankTwo)
    {μ ν : Measure (Set G)} [IsFiniteMeasure μ]
    (h : ∀ A : Finset G, μ (inclusionEvent (A.map (Equiv.mulLeft (i s)).toEmbedding)) =
      ν (inclusionEvent A)) : μ.map (fun S => rerootSet i S s) = ν := by
  apply inclusion_ext
  intro A
  rw [Measure.map_apply (show Measurable (fun S => rerootSet i S s) from
    measurable_set_iff.mpr fun x => measurable_set_mem (i s*x))
    (inclusion_measurable A),← h]
  congr 1
  ext S
  simp [inclusionEvent,rerootSet]
  constructor
  · intro h x hx
    simpa using h _ hx
  · intro h x hx
    exact h _ (by simpa using hx)

end
end Entropy
