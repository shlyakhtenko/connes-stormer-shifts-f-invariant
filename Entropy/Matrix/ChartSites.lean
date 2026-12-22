import Entropy.Matrix.PairedExchange
import Entropy.Matrix.BlockExhaustion
import Entropy.Matrix.BlockJoins

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {T : AlgebraData} (S : TensorSystem G T)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (H →L[ℂ] H))

def rightPull (N : VonNeumannAlgebra H) : StarSubalgebra ℂ T where
  carrier := {a | Y (op a) ∈ N}
  add_mem' := fun {a b} ha hb => by
    change Y (op (a+b)) ∈ N
    erw [op_add,map_add Y]
    exact N.add_mem ha hb
  mul_mem' := fun {a b} ha hb => by
    change Y (op (a*b)) ∈ N
    erw [op_mul,map_mul Y]
    exact N.mul_mem hb ha
  algebraMap_mem' := fun c => by
    change Y (op (algebraMap ℂ T c)) ∈ N
    erw [Algebra.algebraMap_eq_smul_one,op_smul,op_one,map_smul Y,map_one Y]
    exact N.toStarSubalgebra.smul_mem N.one_mem c
  star_mem' := fun {a} ha => by
    change Y (star (op a)) ∈ N
    rw [map_star]
    exact N.toStarSubalgebra.star_mem' ha

structure SiteImage (F : T → (H →L[ℂ] H)) (W : G → VonNeumannAlgebra H) : Prop where
  preimage : ∀ N : VonNeumannAlgebra H, ∃ B : StarSubalgebra ℂ T, ∀ a, a ∈ B ↔ F a ∈ N
  local_range : ∀ i x, x ∈ W i ↔ ∃ a, F (S.site i a) = x

variable {S} {F : T → (H →L[ℂ] H)} {W : G → VonNeumannAlgebra H}

theorem image_block (h : SiteImage S F W) (U : Finset G)
    (j : Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] T)
    (hj : j.range = (S.incl U).range)
    (f : Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : Set.range f = Set.range (F ∘ j)) :
    sitesJoin W U = representedBlock f := by
  have he (x) : x ∈ representedBlock f ↔ ∃ y ∈ (S.incl U).range, F y = x := by
    rw [← hj,represented_block,← Set.mem_range,hf]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨j a,⟨a,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
  apply le_antisymm
  · apply (sitesJoin_le W).mpr
    intro i hi x hx
    obtain ⟨a,rfl⟩ := (h.local_range i x).mp hx
    apply (he _).mpr
    refine ⟨_,?_,rfl⟩
    obtain ⟨y,hy⟩ := site_block_range S U i a
    rw [if_pos (show i ∈ U from hi)] at hy
    exact ⟨y,hy⟩
  obtain ⟨B,hB⟩ := h.preimage (sitesJoin W U)
  have hb : (S.incl U).range ≤ B := by
    rw [S.generated]
    apply StarAlgebra.adjoin_le
    refine Set.iUnion₂_subset fun i hi => ?_
    rintro _ ⟨a,rfl⟩
    exact (hB _).mpr ((sitesJoin_le W).mp le_rfl i hi ((h.local_range i _).mpr ⟨a,rfl⟩))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (he x).mp hx
  exact (hB a).mp (hb ha)

end
end Entropy
