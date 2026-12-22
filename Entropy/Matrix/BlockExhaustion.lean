import Entropy.Matrix.CouplingBlocks
import Entropy.Matrix.LocalCoupling
import Entropy.Matrix.FiniteClosure

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {G I H : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T A : AlgebraData} (S : TensorSystem G T)
    (j : ∀ U : Finset G, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] T)

def representedBlock (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :=
  normalClosure (M := fullMatrix I) f

theorem represented_block (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    representsFactor (representedBlock f) f :=
  finite_representation_closed (M := fullMatrix I) f

def transposedBlock (ρ : (oppositeData T).carrier →⋆ₐ[ℂ] (H →L[ℂ] H))
    (k : Matrix I I ℂ →⋆ₐ[ℂ] T) : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun X := ρ (op (k Xᵀ))
  map_add' X Y := by rw [transpose_add,map_add,op_add]; exact map_add ρ _ _
  map_zero' := by rw [transpose_zero,map_zero,op_zero]; exact map_zero ρ
  map_one' := by rw [transpose_one,map_one,op_one]; exact map_one ρ
  map_mul' X Y := by rw [transpose_mul,map_mul,op_mul]; exact map_mul ρ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,transpose_smul,transpose_one,map_smul,map_one]
    exact (map_smul ρ c 1).trans (by rw [map_one,Algebra.algebraMap_eq_smul_one])
  map_star' X := by
    have h : (star X)ᵀ = star Xᵀ := by ext; rfl
    rw [h,map_star]
    exact map_star ρ (op (k Xᵀ))

theorem block_exhaustion (hj : ∀ U, (j U).range = (S.incl U).range)
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : T → (H →L[ℂ] H)) (hc : Continuous F)
    (hr : Set.range F = Set.range ρ)
    (f : ∀ U : Finset G, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : ∀ U, Set.range (f U) = Set.range (F ∘ j U)) :
    let X := fun U => representedBlock (f U)
    Monotone X ∧ sSup (Set.range X) = normalClosure ρ := by
  intro X
  have he (U : Finset G) (x : H →L[ℂ] H) :
      x ∈ X U ↔ ∃ y ∈ (S.incl U).range, F y = x := by
    rw [← hj]
    change x ∈ representedBlock (f U) ↔ _
    rw [represented_block,← Set.mem_range,hf]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨j U y,⟨y,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
  constructor
  · intro U V h x hx
    obtain ⟨y,hy,rfl⟩ := (he U x).mp hx
    exact (he V _).mpr ⟨y,block_inclusion S h hy,rfl⟩
  let L := sSup (Set.range X)
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨U,rfl⟩ x hx
    obtain ⟨y,_,rfl⟩ := (he U x).mp hx
    obtain ⟨a,ha⟩ := (show F y ∈ Set.range ρ from hr ▸ Set.mem_range_self y)
    rw [← ha]
    exact normalClosure_contains ρ a
  have hm (a : A) : ρ a ∈ L := by
    have hl : IsClosed (L : Set (H →L[ℂ] H)) := by
      rw [← L.centralizer_centralizer]
      exact Set.isClosed_centralizer _
    obtain ⟨z,hz⟩ := (show ρ a ∈ Set.range F from hr.symm ▸ Set.mem_range_self a)
    rw [← hz]
    refine S.dense.denseRange_val.induction_on (p := fun t => F t ∈ L) z (hl.preimage hc) ?_
    rintro ⟨t,ht⟩
    obtain ⟨U,hu⟩ := Set.mem_iUnion.mp ht
    exact (show X U ≤ L from le_sSup (Set.mem_range_self U)) ((he U _).mpr ⟨t,hu,rfl⟩)
  intro x hx
  change x ∈ L
  rw [← commutant_commutant L,mem_commutant_iff]
  intro y hy
  exact mem_commutant_iff.mp hx y ((commutant_iff ρ y).mpr fun z => mem_commutant_iff.mp hy _ (hm z))

end
end Entropy
