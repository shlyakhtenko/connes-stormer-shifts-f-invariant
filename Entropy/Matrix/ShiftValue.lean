import Entropy.Matrix.ShiftData
import Entropy.Matrix.ScalarCenter

namespace Entropy
open MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] vpGroup vpSpace labelShift
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  {ι : Type} [DecidableEq ι] [Fintype ι]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (m : ModularModel (vnData N) H)
  (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

def MatrixShiftValues : Prop :=
  let μ := labelMeasure pointLaw ι
  let β := inducedAction (label_preserving (ι := ι) pointLaw)
  actionValue (modularPair m) (concretePredual N) α =
    some ((2 * spectralSum (fun i => ν.real {i}) : ℝ) : EReal) ∧
  ∃ c : CenterRestriction (modularPair m) (concretePredual N) α
      (probabilityPair μ) (functionPredual μ) β,
    normalizedActionValue (modularPair m) (concretePredual N) α
      (probabilityPair μ) (functionPredual μ) β c =
      some (spectralSum (fun i => ν.real {i}) : EReal)

theorem vn_shift_values {T : AlgebraData} (S : TensorSystem (FreeGroup ι) T)
    (φ : Channel T (vnData N))
    (hg : Generating (concretePredual N) S α φ)
    (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)
    (hi : ∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b)
    (hc : ∀ a : vnData N, (∀ b : vnData N, Commute a b) → ∃ c : ℂ, a = c • (1 : vnData N))
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
    (u : ChannelFamily (vnData N) (fun A : Finset (FreeGroup ι) => Config A I))
    (hr : ∀ A, u.ch A = projectedRestriction S r φ A)
    (ht : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (hp : ∀ A x y, (jointDensity (modularPair m) (u.ch A) (u.ch A)).matrix x y =
      ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g)) :
    MatrixShiftValues ν N m α := by
  have hn := modular_normal m (concretePredual N) (by
    intro x y
    obtain ⟨w,hw⟩ := vn_normal N x y
    refine ⟨w,fun a => ?_⟩
    erw [ha]
    exact hw a)
  have hv := product_action_value (modularPair m) (concretePredual N) α S r φ
    u hr ht hi (modular_symmetry m) hn hg (siteJoint ν) hp
  rw [siteJoint_pure,siteJoint_marginal,sub_zero] at hv
  exact ⟨hv,normalized_factor_value _ _ _ hc _ hv⟩

theorem matrix_shift_normalized (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    let N := shiftClosure ν (FreeGroup ι)
    let p := matrixProductState ν (FreeGroup ι)
    ∃ (S : TensorSystem (FreeGroup ι) (infiniteMatrixAlgebra (FreeGroup ι) I))
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (m : ModularModel (vnData N) p.GNS),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (FreeGroup ι → I)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual N) S α (shiftInclusion ν (FreeGroup ι)) ∧
      m.ξ = cyclicVector p ∧
      (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
      (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
      MatrixShiftValues ν N m α := by
  intro N p
  obtain ⟨S,b,α,m,hb,hg,hξ,ha,hi,r,u,hr,ht,_,hp⟩ := matrix_shift_data ν (FreeGroup ι) hν
  exact ⟨S,b,α,m,hb,hg,hξ,ha,hi,vn_shift_values ν N m α S _ hg ha hi
    (matrix_shift_factor ν (FreeGroup ι)) r u hr ht hp⟩

end
end Entropy
