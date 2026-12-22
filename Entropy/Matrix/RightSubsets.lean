import Entropy.Matrix.CompressedCommutation

namespace Entropy
open MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure π)) K)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)) {Ω : L}
  (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω)

variable {I G : Type} [Group G] [Fintype I] [DecidableEq I]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)


theorem normalRight_sites {J : Type} (D : J → L →L[ℂ] L)
    (hg : DenseRange (fun a => π a m.ξ))
    (hc : ∀ i a, Commute (Z.act a) (D i))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, D i (Y a Ω) = z} : Set L))
    (A : Set G) (a : (normalClosure π).toStarSubalgebra)
    (ha : a.val ∈ sitesJoin (leftSites S π) A) :
    normalRight π m Y Z a ∈ sitesJoin (rightSites S Y b) A := by
  let σ := oppositeChart m π
  obtain ⟨B,hd',hw⟩ := marginal_intertwiners σ Y Z (opposite_chart_cyclic m π hg) D hc hd
  have hi (i : J) (x : oppositeData T) (z : K) : B i (σ x z) = Y x (B i z) := by
    rw [← Z.local_eq]
    exact (hw (normalInclusion σ x) i z).symm
  rw [← commutant_commutant (sitesJoin (rightSites S Y b) A)]
  apply mem_commutant_iff.mpr
  intro U hu
  apply compressed_commutation σ B hd' Z.act hw (oppositeElement π m a) U
  intro i k
  let C := (B i).adjoint.comp (U.comp (B k))
  have h : mirror m C ∈ (sitesJoin (leftSites S π) A).commutant := by
    apply commute_sites
    intro x hx
    rw [leftSites,normalClosure,commutant_commutant,commutant_iff]
    intro y
    let u := op (star (S.site x y))
    have hu' : Y u ∈ sitesJoin (rightSites S Y b) A := by
      apply (sitesJoin_le _).mp le_rfl x hx
      exact ((right_site_image S Y b).local_range x _).mpr ⟨star y,by rw [map_star]⟩
    have h₁ : (B i).comp (σ (star u)) = (Y (star u)).comp (B i) :=
      ContinuousLinearMap.ext (hi i (star u))
    rw [map_star,map_star] at h₁
    have h₂ := congrArg ContinuousLinearMap.adjoint h₁
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at h₂
    have h₃ : σ u * C = C * σ u := by
      ext z
      change ((σ u).comp (B i).adjoint) (U (B k z)) = (B i).adjoint (U (B k (σ u z)))
      rw [h₂,hi,ContinuousLinearMap.comp_apply]
      exact congrArg (B i).adjoint (DFunLike.congr_fun (mem_commutant_iff.mp hu _ hu') (B k z))
    change mirror m (star (π (star (S.site x y)))) * C = _ * mirror m (star (π (star (S.site x y)))) at h₃
    rw [map_star,star_star] at h₃
    have h₄ := congrArg (mirror m) h₃
    rw [mirror_mul,mirror_mul,mirror_invol] at h₄
    exact h₄
  have h' := congrArg (mirror m) (mem_commutant_iff.mp h _
    ((sitesJoin (leftSites S π) A).toStarSubalgebra.star_mem' ha))
  rw [mirror_mul,mirror_mul,mirror_invol] at h'
  exact h'

end
end Entropy
