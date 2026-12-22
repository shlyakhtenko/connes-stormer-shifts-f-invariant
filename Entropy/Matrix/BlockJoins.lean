import Entropy.Matrix.OrbitComplement
import Entropy.Matrix.FullCoordinates

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Matrix
variable {G : Type} [Group G] [DecidableEq G] {T : AlgebraData} (S : TensorSystem G T)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))

def leftSites (g : G) := normalClosure (M := S.base.toAlgebraData) (π.comp (S.site g))

omit [DecidableEq G] in
theorem left_sites_commute (g k : G) (h : g ≠ k) :
    leftSites S π g ≤ (leftSites S π k).commutant := by
  intro x hx
  apply mem_commutant_iff.mpr
  intro y hy
  obtain ⟨a,rfl⟩ := (finite_representation_closed (M := S.base.toAlgebraData)
    (π.comp (S.site g)) x).mp hx
  obtain ⟨b,rfl⟩ := (finite_representation_closed (M := S.base.toAlgebraData)
    (π.comp (S.site k)) y).mp hy
  exact ((S.commute k g (Ne.symm h) b a).map π).eq

omit [DecidableEq G] in
theorem incl_mem_join (A : Finset G) (x : S.block A) :
    π (S.incl A x) ∈ sitesJoin (leftSites S π) A := by
  let L := sitesJoin (leftSites S π) A
  suffices he : (S.incl A).range ≤ L.toStarSubalgebra.comap π from he ⟨x,rfl⟩
  rw [S.generated]
  apply StarAlgebra.adjoin_le
  refine Set.iUnion₂_subset fun g hg => ?_
  rintro _ ⟨y,rfl⟩
  have hl : leftSites S π g ≤ L := (sitesJoin_le _).mp le_rfl g hg
  exact hl (normalClosure_contains (M := S.base.toAlgebraData) (π.comp (S.site g)) y)

omit [DecidableEq G] in
theorem sites_full : sitesJoin (leftSites S π) Set.univ = normalClosure π := by
  let L := sitesJoin (leftSites S π) Set.univ
  apply le_antisymm
  · apply (sitesJoin_le _).mpr
    intro g _ x hx
    obtain ⟨a,rfl⟩ := (finite_representation_closed (M := S.base.toAlgebraData)
      (π.comp (S.site g)) x).mp hx
    exact normalClosure_contains π _
  have he (x : T) : π x ∈ L := by
    have hl : IsClosed (L : Set (H →L[ℂ] H)) := by
      rw [← L.centralizer_centralizer]
      exact Set.isClosed_centralizer _
    have hπ : Continuous π := by fun_prop
    refine S.dense.denseRange_val.induction_on (p := fun t => π t ∈ L) x (hl.preimage hπ) ?_
    rintro ⟨t,ht⟩
    obtain ⟨A,y,rfl⟩ := Set.mem_iUnion.mp ht
    exact (sitesJoin_mono (leftSites S π) (Set.subset_univ (↑A : Set G))) (incl_mem_join S π A y)
  intro a ha
  change a ∈ L
  rw [← commutant_commutant L,mem_commutant_iff]
  intro y hy
  exact mem_commutant_iff.mp ha y ((commutant_iff π y).mpr fun x =>
    mem_commutant_iff.mp hy _ (he x))

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq G] in
theorem site_is_matrix (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (g : G) :
    matrixFactor (leftSites S π g) := by
  let f := π.comp (S.site g)
  refine ⟨I,inferInstance,inferInstance,inferInstance,
    f.comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b),fun x => ?_⟩
  rw [leftSites,finite_representation_closed]
  exact ⟨fun ⟨a,h⟩ => ⟨b.symm a,by change f (b (b.symm a)) = x; rwa [b.apply_symm_apply]⟩,
    fun ⟨a,h⟩ => ⟨b a,h⟩⟩

omit [Nonempty I] in
theorem block_represents (A : Finset G)
    (w : Matrix (Config A I) (Config A I) ℂ ≃⋆ₐ[ℂ] S.block A) :
    representsFactor (sitesJoin (leftSites S π) A)
      (π.comp ((S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) w))) := by
  let L := normalClosure (M := (S.block A).toAlgebraData) (π.comp (S.incl A))
  have he : sitesJoin (leftSites S π) A ≤ L := by
    apply (sitesJoin_le _).mpr
    intro g hg x hx
    obtain ⟨a,rfl⟩ := (finite_representation_closed (M := S.base.toAlgebraData)
      (π.comp (S.site g)) x).mp hx
    obtain ⟨b,hb⟩ := site_block_range S A g a
    rw [if_pos (show g ∈ A from hg)] at hb
    change π (S.site g a) ∈ L
    rw [← hb]
    exact normalClosure_contains (M := (S.block A).toAlgebraData) (π.comp (S.incl A)) b
  intro x
  constructor
  · intro hx
    obtain ⟨b,rfl⟩ := (finite_representation_closed (M := (S.block A).toAlgebraData)
      (π.comp (S.incl A)) x).mp (he hx)
    refine ⟨w.symm b,?_⟩
    change π (S.incl A (w (w.symm b))) = π (S.incl A b)
    rw [w.apply_symm_apply]
  · rintro ⟨b,rfl⟩
    exact incl_mem_join S π A (w b)

end
end Entropy
