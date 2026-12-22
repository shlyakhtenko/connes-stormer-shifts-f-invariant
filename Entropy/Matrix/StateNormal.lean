import Entropy.Matrix.StateModel

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (s : FaithfulNormalState M) (t : FaithfulNormalState N)

theorem state_iso_normal (θ : vnData M ≃⋆ₐ[ℂ] vnData N)
    (hp : ∀ a, t.ρ (θ a) = s.ρ a) (w : vectorSpacePredual N) :
    ∃ v : vectorSpacePredual M, ∀ a : vnData M,
      (concretePredual N).symm (θ a) w = (concretePredual M).symm a v := by
  let L : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra :=
    ⟨θ.toAlgEquiv.toLinearEquiv.toLinearMap, (NonUnitalStarAlgHom.isometry θ θ.injective).continuous⟩
  let P : vectorSpacePredual N →L[ℂ] StrongDual ℂ M.toStarSubalgebra :=
    (ContinuousLinearMap.precomp ℂ L).comp (vectorSpacePredual N).subtypeL
  let S := (vectorSpacePredual M).comap P.toLinearMap
  haveI hc : IsClosed (S : Set (vectorSpacePredual N)) :=
    (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  suffices hw : w ∈ S from ⟨⟨P w,hw⟩,fun a => rfl⟩
  by_contra hw
  have hw' : S.mkQL w ≠ 0 := fun h => hw ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ (S.mkQL w) (norm_ne_zero_iff.mpr hw')
  let l : StrongDual ℂ (vectorSpacePredual N) := g.comp S.mkQL
  let b : (vnData N).carrier := concretePredual N l
  let a : (vnData M).carrier := θ.symm b
  obtain ⟨u,hu⟩ := t.normal
  obtain ⟨v,hv⟩ := s.normal
  let y : vectorSpacePredual N := ⟨_,preSandwich_mem N b 1 u⟩
  have hy : y ∈ S := by
    have he : P y = preSandwich M a 1 v.val := by
      apply ContinuousLinearMap.ext
      intro z
      let z' : (vnData M).carrier := z
      have hz : θ (star a * (z' * 1)) = star b * (θ z' * 1) := by
        rw [map_mul,map_star,map_mul,map_one]
        simp only [a,θ.apply_symm_apply]
      have hφ := hp (star a * (z' * 1))
      rw [hz] at hφ
      exact (hu _).symm.trans (hφ.trans (hv _))
    change P y ∈ vectorSpacePredual M
    rw [he]
    exact preSandwich_mem M a 1 v
  have hz : l y = 0 := by
    change g (S.mkQL y) = 0
    rw [show S.mkQL y = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hy,map_zero]
  have hb : b = 0 := by
    apply t.faithful
    have h : (concretePredual N).symm b y = 0 := by
      unfold b
      rw [LinearIsometryEquiv.symm_apply_apply,hz]
    have he := hu (star b * (b * (1 : (vnData N).carrier)))
    have hz' : t.ρ (star b * (b * (1 : (vnData N).carrier))) = 0 := he.trans h
    rwa [mul_one] at hz'
  have hl : l = 0 := (concretePredual N).injective (hb.trans (map_zero _).symm)
  have he : g (S.mkQL w) = 0 := congrArg (fun f : StrongDual ℂ (vectorSpacePredual N) => f w) hl
  rw [hg] at he
  exact hw' (norm_eq_zero.mp (by simpa using he))

end
end Entropy
