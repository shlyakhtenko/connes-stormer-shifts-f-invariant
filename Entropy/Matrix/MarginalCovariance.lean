import Entropy.Matrix.CentralActions
namespace Entropy
open VonNeumannAlgebra MulOpposite
noncomputable section
set_option maxHeartbeats 1200000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
  {ξ : H} {Ω : K} (Z : NormalRealization π ρ ξ Ω)

theorem marginal_covariance (hg : DenseRange (fun a => π a ξ))
    (D : I → K →L[ℂ] K) (hc : ∀ i a, Commute (Z.act a) (D i))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, D i (ρ a Ω) = z} : Set K))
    (U : H → H) (hu : Continuous U) (W : K ≃ₗᵢ[ℂ] K)
    (s : A → A) (t : I → I)
    (hs : ∀ a, U (π a ξ) = π (s a) ξ)
    (hw : ∀ a, W (ρ a Ω) = ρ (s a) Ω)
    (ht : ∀ i z, W (D i z) = D (t i) (W z))
    (a b : (normalClosure π).toStarSubalgebra)
    (ha : ∀ z, U (a.val z) = b.val (U z)) (v : K) :
    W (Z.act a v) = Z.act b (W v) := by
  obtain ⟨V,hV,hv⟩ := realization_vectors Z hg
  have he (z : H) : W (V z) = V (U z) := by
    refine hg.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    rw [hv,hs,hv,hw]
  have h (c : (normalClosure π).toStarSubalgebra) (x : A) :
      Z.act c (ρ x Ω) = V (c.val (π x ξ)) := by
    have h' := hV (c * normalInclusion π x)
    rw [map_mul,Z.local_eq] at h'
    exact h'.symm
  have e (i c z) : Z.act c (D i z) = D i (Z.act c z) := DFunLike.congr_fun (hc i c).eq z
  refine hd.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) v
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul r x _ hx => simp only [map_smul,hx]
  | mem z hz =>
    obtain ⟨x,i,rfl⟩ := hz
    rw [e,ht,ht,e,hw,h,h,he,ha,hs]

theorem mirror_motion (m : ModularModel (vnData (normalClosure π)) H)
    (U : H ≃ₗᵢ[ℂ] H) {a b : H →L[ℂ] H} (h : U.conjStarAlgEquiv a = b) (z : H) :
    mirror m U.toContinuousLinearEquiv.toContinuousLinearMap (mirror m (star a) z) =
      mirror m (star b) (mirror m U.toContinuousLinearEquiv.toContinuousLinearMap z) := by
  subst b
  rw [← map_star]
  simp only [mirror_apply,m.invol,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply]
end
end Entropy
