import Entropy.Matrix.OrbitBlocks
import Entropy.Matrix.ChannelUpper

namespace Entropy
open Matrix Finset
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  {M : AlgebraData} (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (r : M →ₗ[ℂ] (H →L[ℂ] H))
  (h1 : r 1 = 1) (hm : ∀ x y, r (x*y) = r y * r x) (hs : ∀ x, r (star x) = star (r x))

include h1 hm hs in
def rightBlock (A : Finset (FreeGroup ι)) : LabelPartition (Config A I) (operatorData H) where
  atom i := r (orbitWord α P A i)
  total := by
    change ∑ i, r (orbitWord α P A i) = 1
    rw [← map_sum,orbit_total,h1]
  ortho := by
    intro i j
    change r (orbitWord α P A i) * r (orbitWord α P A j) =
      if i = j then r (orbitWord α P A j) else 0
    rw [← hm,orbit_ortho]
    by_cases h : i = j
    · subst j; simp
    simp [h,Ne.symm h]
  adj := by
    intro i
    change star (r (orbitWord α P A i)) = r _
    rw [← hs,orbit_adj]

include h1 hm hs in
theorem right_refines :
    Monotone (fun A => partitionAlgebra (rightBlock α P r h1 hm hs A)) := by
  intro A B hab
  apply partition_le
  intro i
  let C := B \ A
  have hd : Disjoint A C := Finset.disjoint_left.mpr fun _ ha hc => (mem_sdiff.mp hc).2 ha
  have he : A ∪ C = B := union_sdiff_of_subset hab
  have ht : ∑ j : Config C I, orbitWord α P B (mergeConfig hd he (i,j)) = orbitWord α P A i := by
    simp only [orbit_split,← Finset.mul_sum,orbit_total,mul_one]
  change r (orbitWord α P A i) ∈ partitionAlgebra _
  rw [← ht,map_sum]
  exact (partitionAlgebra (rightBlock α P r h1 hm hs B)).toStarSubalgebra.sum_mem
    (fun j _ => partition_mem _ (mergeConfig hd he (i,j)))

include h1 hm hs in
theorem right_trivial :
    partitionAlgebra (rightBlock α P r h1 hm hs ∅) = ⊥ := by
  apply eq_bot_iff.mpr
  apply partition_le
  intro i
  change r (orbitWord α P ∅ i) ∈ (⊥ : VonNeumannAlgebra H)
  simp only [orbitWord,tensorWord,noncommProd_empty,h1]
  exact (⊥ : VonNeumannAlgebra H).one_mem

include h1 hm hs in
theorem right_trivial_entropy (v : H) (hv : ‖v‖ = 1) :
    spectralSum (branchMass (rightBlock α P r h1 hm hs ∅) v) = 0 := by
  have he (i : Config (∅ : Finset (FreeGroup ι)) I) :
      branchMass (rightBlock α P r h1 hm hs ∅) v i = 1 := by
    change ‖r (orbitWord α P ∅ i) v‖^2 = 1
    simp [orbitWord,tensorWord,h1,hv]
  simp [spectralSum,he]

end
end Entropy
