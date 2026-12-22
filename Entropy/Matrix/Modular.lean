import Entropy.Matrix.Transport
import Entropy.Channel.Normalization

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {M N : AlgebraData} {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Data used from a standard representation, without faithfulness of the state vector. -/
structure ModularModel (M : AlgebraData) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  ξ : H
  norm : ⟪ξ,ξ⟫_ℂ = 1
  act : M →ₗ[ℂ] H →ₗ[ℂ] H
  one : ∀ x, act 1 x = x
  mul : ∀ a b x, act (a * b) x = act a (act b x)
  adjoint : ∀ a x y, ⟪x,act (star a) y⟫_ℂ = ⟪act a x,y⟫_ℂ
  J : H →ₗ⋆[ℂ] H
  invol : ∀ x, J (J x) = x
  anti : ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ
  fixed : J ξ = ξ
  commute : ∀ a b x, act a (J (act b (J x))) = J (act b (J (act a x)))

variable (s : ModularModel M H)

theorem conjugation_inner (x y : H) : ⟪x,s.J y⟫_ℂ = ⟪y,s.J x⟫_ℂ := by
  have h := s.anti (s.J x) y
  rwa [s.invol] at h

def modularRight : M →ₗ[ℂ] H →ₗ[ℂ] H where
  toFun a := {
    toFun := fun x => s.J (s.act (star a) (s.J x))
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [star_smul]

def modularActions : PairActions M H where
  ξ := s.ξ
  norm := s.norm
  left := s.act
  right := modularRight s
  left_one := s.one
  left_mul := s.mul
  left_star := s.adjoint
  right_one := by intro x; simp [modularRight,s.one,s.invol]
  right_mul := by intros; simp [modularRight,star_mul,s.mul,s.invol]
  right_star := by
    intro a x y
    change ⟪x,s.J (s.act (star (star a)) (s.J y))⟫_ℂ =
      ⟪s.J (s.act (star a) (s.J x)),y⟫_ℂ
    rw [star_star,conjugation_inner,← s.adjoint]
    have h := s.anti (s.act (star a) (s.J x)) (s.J y)
    rw [s.invol] at h
    exact h.symm
  commute := fun a b x => s.commute a (star b) x

def modularPair := actionPairing (modularActions s)

theorem modular_formula (a b : M) :
    (modularPair s).form a b = ⟪s.ξ,s.act a (s.J (s.act (star b) s.ξ))⟫_ℂ := by
  change ⟪s.ξ,s.act a (s.J (s.act (star b) (s.J s.ξ)))⟫_ℂ = _
  rw [s.fixed]

theorem modular_symmetry (a b : M) : (modularPair s).form a b = (modularPair s).form b a := by
  apply action_pair_symmetric (modularActions s) s.J s.anti s.invol _ a b
  intro x
  change s.J (s.act (star x) s.ξ) = s.J (s.act (star x) (s.J s.ξ))
  rw [s.fixed]

theorem modular_normal {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
    (normal : ∀ x y : H, ∃ w : X, ∀ a : M, ⟪x,s.act a y⟫_ℂ = e.symm a w)
    (a : M) : ∃ w : X, ∀ b : M, (modularPair s).form a b = e.symm b w := by
  obtain ⟨w,hw⟩ := normal s.ξ (s.J (s.act (star a) s.ξ))
  exact ⟨w,fun b => by rw [modular_symmetry,modular_formula,hw]⟩

theorem modular_transport (t : ModularModel N K) (θ : M ≃⋆ₐ[ℂ] N)
    (U : H →ₗ[ℂ] K) (hu : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hξ : U s.ξ = t.ξ) (hj : ∀ x, U (s.J x) = t.J (U x))
    (ha : ∀ a x, U (s.act a x) = t.act (θ a) (U x)) (a b : M) :
    (modularPair t).form (θ a) (θ b) = (modularPair s).form a b := by
  rw [modular_formula,modular_formula,← hu,ha,hj,ha,hξ,map_star θ b]

theorem modular_value_transport (t : ModularModel N K) (θ : M ≃⋆ₐ[ℂ] N)
    (U : H →ₗ[ℂ] K) (hu : ∀ x y, ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hξ : U s.ξ = t.ξ) (hj : ∀ x, U (s.J x) = t.J (U x))
    (ha : ∀ a x, U (s.act a x) = t.act (θ a) (U x))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {δ : Finset (FreeGroup ι) → Type} [∀ A, Fintype (δ A)]
    [∀ A, DecidableEq (δ A)] [∀ A, Nonempty (δ A)]
    (v : ∀ A, Channel (fullMatrix (δ A)) M) :
    channelValue (fun A => matrixSiteEntropy (modularPair t) (transportChannel θ (v A)))
      (fun A => sInf (matrixTestValues (modularPair t) (transportChannel θ (v A)))) =
    channelValue (fun A => matrixSiteEntropy (modularPair s) (v A))
      (fun A => sInf (matrixTestValues (modularPair s) (v A))) := by
  have hp := modular_transport s t θ U hu hξ hj ha
  apply congrArg₂ channelValue
  · funext A
    unfold matrixSiteEntropy
    rw [transport_joint θ _ _ hp]
  · funext A
    rw [transport_tests θ _ _ hp]

end
end Entropy
