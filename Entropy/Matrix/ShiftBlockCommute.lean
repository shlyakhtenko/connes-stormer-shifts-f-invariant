import Entropy.Matrix.LineOffsets
import Entropy.Matrix.BlockChannel
namespace Entropy
open Finset
noncomputable section
variable {T : AlgebraData} {G : Type} [Group G] (S : TensorSystem G T)

theorem shift_block_commute {A B : Finset G} {g h : G}
    (hd : ∀ a ∈ A, ∀ b ∈ B, g*a ≠ h*b)
    (x : S.block A) (y : S.block B) :
    Commute (S.shift g (S.incl A x)) (S.shift h (S.incl B y)) := by
  let R := (S.shift g : T →⋆ₐ[ℂ] T)
  let Q := (S.shift h : T →⋆ₐ[ℂ] T)
  have ha (b : G) (hb : b ∈ B) (z : S.base) :
      Commute (Q (S.site b z)) (R (S.incl A x)) := by
    let C := StarSubalgebra.centralizer ℂ ({Q (S.site b z)} : Set T)
    have he : (S.incl A).range ≤ C.comap R := by
      rw [S.generated]
      apply StarAlgebra.adjoin_le
      refine Set.iUnion₂_subset fun a ha => ?_
      rintro _ ⟨w,rfl⟩
      change S.shift g (S.site a w) ∈ StarSubalgebra.centralizer ℂ {S.shift h (S.site b z)}
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      rintro _ rfl
      rw [S.shifted,S.shifted,← map_star]
      exact ⟨(S.commute _ _ (hd a ha b hb).symm z w).eq,
        (S.commute _ _ (hd a ha b hb).symm (star z) w).eq⟩
    have hh : R (S.incl A x) ∈ C := he ⟨x,rfl⟩
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hh _ (Set.mem_singleton _)).1
  let C := StarSubalgebra.centralizer ℂ ({R (S.incl A x)} : Set T)
  have he : (S.incl B).range ≤ C.comap Q := by
    rw [S.generated]
    apply StarAlgebra.adjoin_le
    refine Set.iUnion₂_subset fun b hb => ?_
    rintro _ ⟨z,rfl⟩
    change Q (S.site b z) ∈ C
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    refine ⟨(ha b hb z).symm.eq,?_⟩
    have hs := congrArg star (ha b hb (star z)).eq
    rwa [star_mul,star_mul,← map_star Q,← map_star (S.site b),star_star] at hs
  have hh : Q (S.incl B y) ∈ C := he ⟨y,rfl⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hh _ (Set.mem_singleton _)).1
end
end Entropy
