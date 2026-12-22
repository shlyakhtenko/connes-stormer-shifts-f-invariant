import Entropy.Matrix.LabelGenerating
import Entropy.Matrix.PinchedModel

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} [Nontrivial T]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

theorem local_normal_ext {M : AlgebraData}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (φ : Channel T M) (hd : DeterminesNormal e S φ)
    (u v : X)
    (h : ∀ A (i k : Config A I),
      let x := φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)
      e.symm x u = e.symm x v) :
    ∀ a : M, e.symm a u = e.symm a v := by
  apply hd
  intro A a
  obtain ⟨w,hw⟩ := full_block_equiv S b A
  obtain ⟨Y,rfl⟩ := w.surjective a
  change e.symm (φ (S.incl A (w Y))) u = e.symm (φ (S.incl A (w Y))) v
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [map_add,ContinuousLinearMap.add_apply,hx,hy]
  | h_std_basis i k z =>
    rw [show single i k z = z • single i k (1 : ℂ) by rw [smul_single,smul_eq_mul,mul_one],
      map_smul,map_smul,hw,map_smul,map_smul,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply]
    exact congrArg (z • ·) (h A i k)

def EigenDetermines {V : VonNeumannAlgebra H} (m : ModularModel (vnData V) H) : Prop :=
  (∀ a ∈ V, a m.ξ = 0 → a = 0) ∧
  ∀ u v : vectorSpacePredual V,
    (∀ a : V.toStarSubalgebra, ∀ c : ℝ, 0 < c →
      m.J (star a.val m.ξ) = (c : ℂ) • a.val m.ξ →
      (concretePredual V).symm a u = (concretePredual V).symm a v) →
    ∀ a : vnData V, (concretePredual V).symm a u = (concretePredual V).symm a v

theorem local_eigen_determines {V : VonNeumannAlgebra H} (φ : Channel T (vnData V))
    (hd : DeterminesNormal (concretePredual V) S φ)
    (m : ModularModel (vnData V) H)
    (hs : ∀ a ∈ V, a m.ξ = 0 → a = 0)
    (he : ∀ A (i k : Config A I), ∃ c : ℝ, 0 < c ∧
      let x := (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) : V.toStarSubalgebra).val
      m.J (star x m.ξ) = (c : ℂ) • x m.ξ) : EigenDetermines m := by
  refine ⟨hs,?_⟩
  intro u v h
  apply local_normal_ext S b _ φ hd
  intro A i k
  obtain ⟨c,hc,hc'⟩ := he A i k
  exact h _ c hc hc'

end
end Entropy
