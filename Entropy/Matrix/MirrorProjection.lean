import Entropy.Matrix.MirrorAction

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)

variable (V : Submodule ℂ H) [V.HasOrthogonalProjection]
  (hl : ∀ w ∈ V, ∃ a ∈ N, a m.ξ = w ∧ star a m.ξ ∈ V)
  (hj : ∀ w ∈ V, m.J w ∈ V)

include ha hl hj in
theorem mirror_projection (x : H →L[ℂ] H) (hx : x ∈ N.commutant) :
    ∃ z ∈ N, mirror m z m.ξ = V.starProjection (x m.ξ) ∧
      star (mirror m z) m.ξ = V.starProjection (star x m.ξ) := by
  obtain ⟨z,hz,he,hs⟩ := hl _ (hj _ (V.starProjection_apply_mem (x m.ξ)))
  have he' : mirror m z m.ξ = V.starProjection (x m.ξ) := by
    rw [mirror_apply,m.fixed,he,m.invol]
  refine ⟨z,hz,he',Eq.symm (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_)⟩
  · rw [← mirror_star,mirror_apply,m.fixed]
    exact hj _ hs
  intro w hw
  obtain ⟨a,ha',rfl,hsa⟩ := hl w hw
  let b := x - mirror m z
  have hb : b ∈ N.commutant := N.commutant.toStarSubalgebra.sub_mem hx (mirror_commutes m ha z hz)
  have ho : ⟪b m.ξ,star a m.ξ⟫_ℂ = 0 := by
    unfold b
    rw [ContinuousLinearMap.sub_apply,he']
    exact V.starProjection_inner_eq_zero _ _ hsa
  rw [← ContinuousLinearMap.sub_apply,← star_sub]
  change ⟪star b m.ξ,a m.ξ⟫_ℂ = 0
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.mul_apply,← mem_commutant_iff.mp hb _ ha',
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact inner_eq_zero_symm.mp ho

omit [CompleteSpace H] in
theorem projection_best (u w : H) (hw : w ∈ V) :
    ‖u - V.starProjection u‖ ≤ ‖u - w‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le (f := fun y : V => ‖u - y.val‖)
    ⟨0,by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩ ⟨w,hw⟩

theorem mirror_distance (a b : H →L[ℂ] H) :
    dist (mirror m a m.ξ) (mirror m b m.ξ) = ‖a m.ξ - b m.ξ‖ := by
  rw [dist_eq_norm,mirror_apply,mirror_apply,m.fixed,← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),m.anti,← norm_sq_eq_re_inner]

include ha in
theorem mirror_surjective (hd : DenseRange (fun a : N.toStarSubalgebra => a.val m.ξ))
    (hu : ∀ u w : H, ∀ ε : ℝ, 0 < ε →
      ∃ V : Submodule ℂ H, V.HasOrthogonalProjection ∧
        (∀ y ∈ V, ∃ a ∈ N, a m.ξ = y ∧ star a m.ξ ∈ V) ∧
        (∀ y ∈ V, m.J y ∈ V) ∧ (∃ a ∈ V, ‖u-a‖ < ε) ∧ ∃ b ∈ V, ‖w-b‖ < ε)
    (x : H →L[ℂ] H) (hx : x ∈ N.commutant) : mirror m x ∈ N := by
  have hu' : ∀ ε : ℝ, 0 < ε → ∃ z ∈ N, dist (mirror m x m.ξ,star (mirror m x) m.ξ)
      (z m.ξ,star z m.ξ) < ε := by
    intro ε hε
    obtain ⟨L,hL,h₁,h₂,⟨a,ha',haε⟩,b,hb,hbε⟩ := hu (x m.ξ) (star x m.ξ) ε hε
    obtain ⟨z,hz,hs,ht⟩ := mirror_projection m ha L h₁ h₂ x hx
    refine ⟨z,hz,?_⟩
    rw [Prod.dist_eq,max_lt_iff,← mirror_star]
    constructor
    · rw [← mirror_invol m z,mirror_distance,hs]
      exact (projection_best L _ _ ha').trans_lt haε
    · rw [← mirror_invol m (star z),mirror_distance,mirror_star,ht]
      exact (projection_best L _ _ hb).trans_lt hbε
  let D := fun a : N.toStarSubalgebra => mirror m a.val
  have hj := anti_continuous m.J m.anti
  have hd' : DenseRange (fun a => D a m.ξ) := by
    have h : DenseRange m.J := (show Function.Surjective m.J from
      fun u => ⟨m.J u,m.invol u⟩).denseRange
    simpa only [Function.comp_def,D,mirror_apply,m.fixed] using h.comp hd hj
  apply pair_dense_mem m.ξ N D hd' (fun a => mirror_commutes m ha _ a.property)
  · intro a
    unfold D
    rw [← mirror_mul,← mirror_mul,mem_commutant_iff.mp hx _ a.property]
  · intro a
    unfold D
    rw [← mirror_star,← mirror_mul,← mirror_mul,
      mem_commutant_iff.mp (N.commutant.toStarSubalgebra.star_mem' hx) _ a.property]
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z,hz,he'⟩ := hu' ε hε
    exact ⟨_,⟨z,hz,rfl⟩,he'⟩

end
end Entropy
