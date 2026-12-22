import Entropy.Matrix.MarginalCovariance
namespace Entropy
open MulOpposite VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 1700000
variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {A B : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (δ : B →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure δ)) K) {ξ : H} {Ω : L}
  (θ : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
    (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra)
  {ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)} (X : NormalRealization π ρ ξ Ω)
  (Y : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
  (Z : NormalRealization (oppositeChart m δ) Y m.ξ Ω)

theorem joint_covariance
    (hg : DenseRange (fun a => π a ξ)) (hg' : DenseRange (fun a => δ a m.ξ))
    (hc : ∀ a y, Commute (X.act a) (Z.act y))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ b, Y b (ρ a Ω) = z} : Set L))
    (U : H ≃ₗᵢ[ℂ] H) (V : K ≃ₗᵢ[ℂ] K) (W : L ≃ₗᵢ[ℂ] L)
    (s : A ≃⋆ₐ[ℂ] A) (t : B ≃⋆ₐ[ℂ] B)
    (hu : U ξ = ξ) (hv : V m.ξ = m.ξ) (hw : W Ω = Ω)
    (hs : ∀ a, U.conjStarAlgEquiv (π a) = π (s a))
    (ht : ∀ b, V.conjStarAlgEquiv (δ b) = δ (t b))
    (hx : ∀ a z, W (ρ a z) = ρ (s a) (W z))
    (hy : ∀ b z, W (Y (op b) z) = Y (op (t b)) (W z))
    (a b : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra)
    (ha : U.conjStarAlgEquiv a.val = b.val)
    (hb : V.conjStarAlgEquiv (θ a).val = (θ b).val) (z : L) :
    W (X.act (centralElement _ ξ a) z) = X.act (centralElement _ ξ b) (W z) ∧
    W (rightCentral δ m Y Z (θ a) z) = rightCentral δ m Y Z (θ b) (W z) := by
  let t' : (oppositeData B).carrier → (oppositeData B).carrier := fun d => op (t (unop d))
  constructor
  · refine marginal_covariance π ρ X hg Y (fun d c => by rw [← Z.local_eq]; exact hc c _)
      hd U U.continuous W s t' ?_ (fun x => by rw [hx,hw]) (fun d => hy (unop d))
      (centralElement _ ξ a) (centralElement _ ξ b) ?_ z
    · intro x
      rw [← hs,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      exact congrArg (fun y => U (π x y)) (show U.symm ξ = ξ from U.symm_apply_eq.mpr hu.symm).symm
    intro y
    change U (a.val y) = b.val (U y)
    rw [← ha,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_apply]
  let D := mirror m V.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : D m.ξ = m.ξ := by
    change m.J (V (m.J m.ξ)) = _
    rw [m.fixed,hv,m.fixed]
  refine marginal_covariance _ Y Z (opposite_chart_cyclic m δ hg') ρ
    (fun x y => by rw [← X.local_eq]; exact (hc _ y).symm) ?_
    D D.continuous W t' s ?_ ?_ hx
    (oppositeElement δ m (centralElement _ _ (θ a)))
    (oppositeElement δ m (centralElement _ _ (θ b))) (mirror_motion δ m V hb) z
  · apply hd.mono
    apply Submodule.span_mono
    rintro _ ⟨x,y,rfl⟩
    refine ⟨y,x,?_⟩
    rw [← X.local_eq,← Z.local_eq]
    exact DFunLike.congr_fun (hc _ _).eq Ω
  · intro y
    exact (mirror_motion δ m V (ht (unop y)) m.ξ).trans
      (congrArg (oppositeChart m δ (t' y)) hf)
  intro y
  exact (hy (unop y) Ω).trans (congrArg (Y (t' y)) hw)
end
end Entropy
