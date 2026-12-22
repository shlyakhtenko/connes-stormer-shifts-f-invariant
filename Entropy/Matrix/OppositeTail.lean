import Entropy.Matrix.TailMembership
import Entropy.Matrix.ChartMarginal
import Entropy.Matrix.JointExtension
import Entropy.Matrix.OppositeChart

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {H K G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {T : AlgebraData} (S : TensorSystem G T)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (K →L[ℂ] K))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

theorem opposite_tail (m : ModularModel (vnData (normalClosure π)) H)
    {Ω : K} (L : NormalRealization (oppositeChart m π) Y m.ξ Ω)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range) (A : Finset G)
    (x : H →L[ℂ] H) (hx : x ∈ sitesJoin (leftSites S π) (↑A : Set G)ᶜ)
    (y : (normalClosure (oppositeChart m π)).toStarSubalgebra)
    (hy : y.val = mirror m (star x)) :
    L.act y ∈ sitesJoin (rightSites S Y b) (↑A : Set G)ᶜ := by
  have hf : representsFactor (sitesJoin (rightSites S Y b) A) (transposedBlock Y (j A)) := by
    rw [right_block_join S Y b A (j A) (hj A)]
    exact represented_block _
  apply tail_membership _ _ (right_commuting S Y b) _ hf
  · rw [right_full S Y b j hj]
    exact L.inside y
  apply mem_commutant_iff.mpr
  intro z hz
  obtain ⟨a,rfl⟩ := (hf _).mp hz
  let u := j A aᵀ
  have hu : π u ∈ sitesJoin (leftSites S π) A := by
    have hh : u ∈ (S.incl A).range := by rw [← hj]; exact ⟨_,rfl⟩
    obtain ⟨d,he⟩ := hh
    rw [← he]
    exact incl_mem_join S π A d
  have hcomm := mem_commutant_iff.mp
    (sitesJoin_commute (leftSites S π) (left_sites_commute S π) disjoint_compl_left hx) _ hu
  change Y (op u) * L.act y = L.act y * Y (op u)
  rw [← L.local_eq,← map_mul,← map_mul]
  apply congrArg L.act
  apply Subtype.ext
  change mirror m (star (π u)) * y.val = y.val * mirror m (star (π u))
  rw [hy,← mirror_mul,← mirror_mul,← star_mul,← star_mul,hcomm]

end
end Entropy
