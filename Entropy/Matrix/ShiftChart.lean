import Entropy.Matrix.FullCoordinates
import Entropy.Matrix.NormalAction
import Entropy.Matrix.Modular

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {G F : Type} [DecidableEq G] {T : AlgebraData} [DecidableEq F] [Fintype F]
  [Group G] [Nonempty F] (S : TensorSystem G T)
  (b : Matrix F F ℂ ≃⋆ₐ[ℂ] S.base) {M : AlgebraData}

include b in
theorem full_chart_units [Nontrivial T] (φ : Channel T M) (α : G →* (M ≃⋆ₐ[ℂ] M))
    (he : ∀ g x, φ (S.shift g x) = α g (φ x)) :
    ∃ (r : ∀ U, MatrixRetract (S.block U).toAlgebraData (Config U F))
      (v : ChannelFamily M (fun U : Finset G => Config U F)),
      (∀ A, v.ch A = projectedRestriction S r φ A) ∧
      (∀ A i k, v.ch A (single i k 1) =
        φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
      ∀ g, Translates v (Equiv.mulLeft g) (α g) := by
  choose w hw using full_block_equiv S b
  let r := fun U => chartRetract (A := (S.block U).toAlgebraData) (w U)
  let inc := fun U => (homChannel (A := (S.block U).toAlgebraData) (B := T)
    (S.incl U)).comp (r U).project
  let m := localUnits S.site S.commute (baseHom S b)
  have hi : ∀ U i j, inc U (single i j 1) = tensorWord m i j := hw
  refine ⟨r,tensorFamily m inc hi φ,fun A => ?_,fun A i k => congrArg φ.cp (hi A i k),fun g A => ?_⟩
  · apply channel_ext
    intro x
    rfl
  · refine ⟨mapConfig (Equiv.mulLeft g) A,?_⟩
    exact tensorFamily_shift m (Equiv.mulLeft g) (S.shift g)
      (fun a i j => (S.shifted g a _).symm) inc hi φ (α g) (he g) A

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [DecidableEq G] in
theorem vn_pair_covariance (N : VonNeumannAlgebra H)
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (hu : ∀ g a, a ∈ N ↔ (U g).conjStarAlgEquiv a ∈ N)
    (m : ModularModel (vnData N) H)
    (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)
    (hf : ∀ g, U g m.ξ = m.ξ) (hj : ∀ g x, U g (m.J x) = m.J (U g x))
    (g : G) (a b : vnData N) :
    (modularPair m).form (vnAction N U hu g a) (vnAction N U hu g b) =
      (modularPair m).form a b := by
  refine modular_transport m m (vnAction N U hu g) (U g).toLinearEquiv.toLinearMap
    (fun x y => (U g).inner_map_map x y) (hf g) (hj g) ?_ a b
  intro c x
  erw [ha,ha]
  change U g (c.val x) = (U g).conjStarAlgEquiv c.val (U g x)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]

end
end Entropy
