import Entropy.Matrix.MarginalLimit
import Entropy.Matrix.ConcreteSwaps
namespace Entropy
open VonNeumannAlgebra Filter Topology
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

abbrev sourceMirror : (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L) where
  toFun a := X.act (centralElement (normalClosure π) ξ (θ.symm a))
  map_add' a b := by rw [map_add]; exact map_add X.act (centralElement _ _ (θ.symm a)) (centralElement _ _ (θ.symm b))
  map_smul' c a := by rw [map_smul]; exact map_smul X.act c (centralElement _ _ (θ.symm a))

abbrev targetMirror : (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L) where
  toFun := rightCentral δ m Y Z
  map_add' a b := map_add (normalRight δ m Y Z) (centralElement _ _ a) (centralElement _ _ b)
  map_smul' c a := by
    let x := centralElement (normalClosure δ) m.ξ a
    have h : oppositeElement δ m (c • x) = c • oppositeElement δ m x :=
      Subtype.ext (map_smul (oppositeAction m) c x)
    exact (congrArg Z.act h).trans (map_smul Z.act c _)

theorem target_mirror_norm (a : (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra) :
    ‖targetMirror δ m Y Z a Ω‖ = ‖a.val m.ξ‖ := by
  have hn (v : K) : ‖m.J v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),m.anti,norm_sq_eq_re_inner (𝕜 := ℂ)]
  change ‖Z.act (oppositeElement δ m (centralElement _ _ a)) Ω‖ = _
  rw [coupled_orbit_norm _ _ Z.act Ω Z.state]
  change ‖mirror m (star a.val) m.ξ‖ = _
  rw [mirror_apply,m.fixed,hn,central_norm (normalClosure δ) m.ξ a.property]
end
end Entropy
