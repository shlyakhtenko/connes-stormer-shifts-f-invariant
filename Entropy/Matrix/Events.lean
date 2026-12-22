import Entropy.Matrix.Preserve
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.PiSystem

namespace Entropy
open MeasureTheory MeasurableSpace
noncomputable section
variable {Ω G K : Type} (Y : G → Ω → K)

def wordEvent (A : Finset G) (w : Config A K) : Set Ω := {x | ∀ i : A, Y i x = w i}

def wordEvents : Set (Set Ω) := {s | ∃ A w, s = wordEvent Y A w}

theorem words_pi : IsPiSystem (wordEvents Y) := by
  classical
  rintro _ ⟨A,u,rfl⟩ _ ⟨B,v,rfl⟩ ⟨x,hx,hx'⟩
  refine ⟨A ∪ B,fun i => Y i x,?_⟩
  ext y
  constructor
  · rintro ⟨ha,hb⟩ i
    rcases Finset.mem_union.mp i.property with h|h
    · exact (ha ⟨i,h⟩).trans (hx ⟨i,h⟩).symm
    · exact (hb ⟨i,h⟩).trans (hx' ⟨i,h⟩).symm
  · intro h
    exact ⟨fun i => (h ⟨i,Finset.mem_union_left _ i.property⟩).trans (hx i),
      fun i => (h ⟨i,Finset.mem_union_right _ i.property⟩).trans (hx' i)⟩

def coordinateEvents : Set (Set Ω) := {s | ∃ g i, s = {x | Y g x = i}}

theorem words_generate : generateFrom (wordEvents Y) = generateFrom (coordinateEvents Y) := by
  classical
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨A,w,rfl⟩
    have he : wordEvent Y A w = ⋂ i : A, {x | Y i x = w i} := by
      ext x
      simp [wordEvent]
    rw [he]
    exact @MeasurableSet.iInter _ _ _ _ _ (fun i =>
      measurableSet_generateFrom (show {x | Y i x = w i} ∈ coordinateEvents Y from ⟨i,w i,rfl⟩))
  · apply generateFrom_le
    rintro _ ⟨g,i,rfl⟩
    apply measurableSet_generateFrom
    refine ⟨{g},fun _ => i,?_⟩
    ext x
    simp [wordEvent]

variable [m : MeasurableSpace Ω] {μ : Measure Ω}

theorem word_integrals_separate
    (hm : generateFrom (wordEvents Y) ≤ m)
    (hg : ∀ s : Set Ω, MeasurableSet s →
      ∃ t, MeasurableSet[generateFrom (wordEvents Y)] t ∧ s =ᵐ[μ] t)
    {f : Ω → ℂ} (hf : Integrable f μ)
    (h : ∀ A w, ∫ x in wordEvent Y A w, f x ∂μ = 0) :
    f =ᵐ[μ] (fun _ => 0) := by
  have hu : ∫ x, f x ∂μ = 0 := by
    let w : Config (∅ : Finset G) K := fun i => False.elim (Finset.notMem_empty _ i.property)
    have he : wordEvent Y ∅ w = Set.univ := by
      ext x
      simp [wordEvent]
    simpa only [he,Measure.restrict_univ] using h ∅ w
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf (integrable_zero _ _ _)
  intro s hs _
  obtain ⟨t,ht,e⟩ := hg s hs
  rw [setIntegral_congr_set e,integral_zero]
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => ∫ x in t, f x ∂μ = 0) rfl (words_pi Y) ?_ ?_ ?_ ?_ t ht
  · simp
  · rintro _ ⟨A,w,rfl⟩
    exact h A w
  · intro u hu' ih
    rw [setIntegral_compl (hm u hu') hf,hu,ih,sub_zero]
  · intro u hd hmeas ih
    rw [integral_iUnion (fun n => hm _ (hmeas n)) hd hf.integrableOn]
    simp [ih]

end
end Entropy
