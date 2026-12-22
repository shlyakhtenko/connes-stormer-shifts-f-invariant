import Entropy.Matrix.StrongPair
import Entropy.Matrix.OrbitBlocks

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I] {M : AlgebraData}
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)

def leftBlock (A : Finset (FreeGroup ι)) : LabelPartition (Config A I) (operatorData H) where
  atom i := ρ (orbitWord α P A i)
  total := by
    change ∑ i, ρ (orbitWord α P A i) = 1
    rw [← map_sum,orbit_total,map_one]
  ortho := by
    intro i j
    change ρ (orbitWord α P A i) * ρ (orbitWord α P A j) =
      if i = j then ρ (orbitWord α P A j) else 0
    rw [← map_mul,orbit_ortho,apply_ite ρ,map_zero]
  adj := by
    intro i
    change star (ρ (orbitWord α P A i)) = ρ _
    rw [← map_star,orbit_adj]

def leftOrbit := sSup (Set.range (fun A => partitionAlgebra (leftBlock ρ α P A)))

theorem left_refines :
    Monotone (fun A => partitionAlgebra (leftBlock ρ α P A)) := by
  intro A B hab
  apply partition_le
  intro i
  let C := B \ A
  have hd : Disjoint A C := Finset.disjoint_left.mpr fun _ ha hc => (mem_sdiff.mp hc).2 ha
  have he : A ∪ C = B := union_sdiff_of_subset hab
  have ht : ∑ j : Config C I, orbitWord α P B (mergeConfig hd he (i,j)) = orbitWord α P A i := by
    simp only [orbit_split,← Finset.mul_sum,orbit_total,mul_one]
  change ρ (orbitWord α P A i) ∈ partitionAlgebra _
  rw [← ht,map_sum]
  exact (partitionAlgebra (leftBlock ρ α P B)).toStarSubalgebra.sum_mem
    (fun j _ => partition_mem _ (mergeConfig hd he (i,j)))

theorem left_word_mem (A : Finset (FreeGroup ι)) (i : Config A I) :
    ρ (orbitWord α P A i) ∈ leftOrbit ρ α P :=
  (show partitionAlgebra (leftBlock ρ α P A) ≤ leftOrbit ρ α P from
    le_sSup (Set.mem_range_self A)) (partition_mem _ i)

theorem left_atom_mem (g : FreeGroup ι) (i : I) : ρ (α g (P.atom i)) ∈ leftOrbit ρ α P := by
  have h : orbitWord α P {g} (fun _ => i) = α g (P.atom i) := by
    simp [orbitWord,tensorWord,wordEntry,orbitSites]
  rw [← h]
  exact left_word_mem ρ α P _ _

variable (N : VonNeumannAlgebra H) (v : H)
  (hr : ∀ a, ρ a ∈ stateCentralizer N v)

include hr in
theorem left_central : leftOrbit ρ α P ≤ stateCentralizer N v := by
  apply sSup_le
  rintro _ ⟨A,rfl⟩
  exact partition_le _ (fun i => hr (orbitWord α P A i))

include hr in
theorem left_maximal (hd : oppositeCyclic N v) (hi : Function.Injective ρ)
    (ho : ∀ x ∈ stateCentralizer N v, ∃ a, ρ a = x)
    (hg : generatesMASA α (fun a => vecForm v (ρ a)) P)
    (x : H →L[ℂ] H) (hx : x ∈ stateCentralizer N v)
    (hc : x ∈ (leftOrbit ρ α P).commutant) : x ∈ leftOrbit ρ α P := by
  obtain ⟨a,rfl⟩ := ho _ hx
  have h : commutesOrbit α P a := by
    intro g i
    apply hi
    rw [map_mul,map_mul]
    exact (mem_commutant_iff.mp hc _ (left_atom_mem ρ α P g i)).symm
  apply central_approx_mem N v hd _ (left_central ρ α P N v hr) hx
  intro ε hε
  obtain ⟨A,c,he⟩ := hg.2 a h ε hε
  let y := ∑ i, c i • orbitWord α P A i
  have hy : ρ y ∈ leftOrbit ρ α P := by
    unfold y
    rw [map_sum]
    apply (leftOrbit ρ α P).toStarSubalgebra.sum_mem
    intro i _
    rw [map_smul]
    exact (leftOrbit ρ α P).toStarSubalgebra.smul_mem (left_word_mem ρ α P A i) _
  refine ⟨ρ y,hy,?_⟩
  change (vecForm v (ρ (star (a-y) * (a-y)))).re < ε at he
  rw [map_mul,map_star,map_sub] at he
  change (⟪v,star (ρ a - ρ y) ((ρ a - ρ y) v)⟫_ℂ).re < ε at he
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at he
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact he

end
end Entropy
