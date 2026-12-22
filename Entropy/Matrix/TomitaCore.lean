import Entropy.Matrix.SpectralImplementer

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (m : ModularModel (vnData M) H)
  (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)

def tomitaCoreRange : Prop := ∀ c : ℝ, 0 < c →
  DenseRange (fun x : M.toStarSubalgebra =>
    (c : ℂ) • x.val m.ξ + m.J (star x.val m.ξ))

include ha in
theorem tomita_symmetry (a x : M.toStarSubalgebra) :
    ⟪m.J (star a.val m.ξ),x.val m.ξ⟫_ℂ = ⟪a.val m.ξ,m.J (star x.val m.ξ)⟫_ℂ := by
  let p := modularActions m
  have h : ⟪p.left a p.ξ,p.right x p.ξ⟫_ℂ = ⟪p.right (star x) p.ξ,p.left (star a) p.ξ⟫_ℂ := by
    rw [← p.left_star,p.commute,← p.right_star,star_star]
  change ⟪m.act a m.ξ,m.J (m.act (star x) (m.J m.ξ))⟫_ℂ =
    ⟪m.J (m.act (star (star x)) (m.J m.ξ)),m.act (star a) m.ξ⟫_ℂ at h
  rw [m.fixed,star_star] at h
  erw [ha,ha,ha,ha] at h
  have k := m.anti (star a.val m.ξ) (m.J (x.val m.ξ))
  rw [m.invol] at k
  exact k.trans h.symm

include ha in
theorem tomita_eigen (hd : tomitaCoreRange m)
    {a : H →L[ℂ] H} {c : ℝ} (hc : 0 < c) (he : stateEigen M m.ξ (c^2) a) :
    m.J (star a m.ξ) = (c : ℂ) • a m.ξ := by
  apply ext_inner_right ℂ
  intro v
  refine (hd c hc).induction_on (p := fun z =>
    ⟪m.J (star a m.ξ),z⟫_ℂ = ⟪(c : ℂ) • a m.ξ,z⟫_ℂ) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  have h := eigen_adjoint M m.ξ he x.val x.property
  change ⟪m.ξ,x.val (star a m.ξ)⟫_ℂ = _ * ⟪m.ξ,star a (x.val m.ξ)⟫_ℂ at h
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint] at h
  have hs : ⟪m.J (star a m.ξ),x.val m.ξ⟫_ℂ = ⟪a m.ξ,m.J (star x.val m.ξ)⟫_ℂ :=
    tomita_symmetry m ha ⟨a,he.1⟩ x
  rw [inner_add_right,inner_smul_right,hs,m.anti,h,inner_smul_left,
    Complex.conj_ofReal,inner_add_right,inner_smul_right,Complex.ofReal_pow]
  ring

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} (n : ModularModel (vnData N) K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

include ha in
theorem spectral_span_transport
    (hb : ∀ (b : N.toStarSubalgebra) y, n.act b y = b.val y)
    (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))
    (hk : DenseRange (fun b : N.toStarSubalgebra => b.val n.ξ))
    (ht : tomitaCoreRange n)
    (hs : ∀ a, vecForm n.ξ (θ a).val = vecForm m.ξ a.val) :
    Dense (Submodule.span ℂ (spectralVectors n) : Set K) := by
  obtain ⟨U,hξ,hu⟩ := state_implementer m.ξ n.ξ θ (spectral_cyclic m hd) hk hs
  have hy := U.surjective.denseRange.comp hd.denseRange_val U.continuous
  refine Dense.mono ?_ hy
  rintro _ ⟨⟨v,hv⟩,rfl⟩
  change U v ∈ Submodule.span ℂ (spectralVectors n)
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem v hv =>
    obtain ⟨e,hem,d,hdp,hj,rfl⟩ := hv
    let a : M.toStarSubalgebra := ⟨e,hem⟩
    have he := state_eigen_transport m n θ hs a (modular_eigen m ha e hem d hj)
    apply Submodule.subset_span
    refine ⟨(θ a).val,(θ a).property,d,hdp,tomita_eigen n hb ht hdp he,?_⟩
    exact (hu a m.ξ).trans (by rw [hξ])

end
end Entropy
