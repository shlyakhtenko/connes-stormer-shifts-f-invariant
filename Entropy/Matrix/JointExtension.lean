import Entropy.Matrix.MarginalExtension
import Entropy.Matrix.CoupledShift

namespace Entropy
open MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
attribute [local instance] vpGroup vpSpace
variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M A B : AlgebraData}

def oppositeData (B : AlgebraData) : AlgebraData where
  carrier := B.carrierᵐᵒᵖ
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

structure NormalRealization (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ξ : H) (Ω : K) where
  act : (normalClosure π).toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)
  faithful : Function.Injective act
  local_eq : ∀ a, act (normalInclusion π a) = ρ a
  state : ∀ a, ⟪Ω,act a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ
  normal : ∀ x y, ∃ w : vectorSpacePredual (normalClosure π),
    ∀ a, ⟪x,act a y⟫_ℂ = (concretePredual (normalClosure π)).symm a w
  inside : ∀ a, act a ∈ normalClosure ρ

theorem normal_commute {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)} {δ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {ξ : H} {η : L} {Ω : K} (X : NormalRealization π ρ ξ Ω) (Y : NormalRealization σ δ η Ω)
    (h : ∀ a b, Commute (ρ a) (δ b)) (x y) : Commute (X.act x) (Y.act y) := by
  have hx : X.act x ∈ representationCommutant δ := by
    apply (commutant_iff δ _).mpr
    intro b
    exact mem_commutant_iff.mp (X.inside x) (δ b) ((commutant_iff ρ _).mpr fun a => (h a b).eq)
  exact mem_commutant_iff.mp (Y.inside y) _ hx

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (p : VectorPairing M Z) (u : Channel A M) (v : Channel B M)

theorem joint_normal_extension
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
    (ξ : H) (η : L) (hξ : DenseRange (fun a => π a ξ)) (hη : DenseRange (fun b => σ b η))
    (h₁ : ∀ a, p.form (u a) 1 = ⟪ξ,π a ξ⟫_ℂ)
    (h₂ : ∀ b, p.form 1 (v b) = ⟪η,σ (op b) η⟫_ℂ) :
    ∃ (X : NormalRealization π (couplingLeftHom p u v) ξ (couplingVector p u v))
      (Y : NormalRealization σ (couplingRightHom p u v) η (couplingVector p u v)),
      (∀ x y, Commute (X.act x) (Y.act y)) ∧
      ∀ a b, ⟪couplingVector p u v,X.act (normalInclusion π a)
        (Y.act (normalInclusion σ (op b)) (couplingVector p u v))⟫_ℂ = p.form (u a) (v b) := by
  let Ω := couplingVector p u v
  let U := couplingLeftHom p u v
  let V : (oppositeData B).carrier →⋆ₐ[ℂ] (couplingSpace p u v →L[ℂ] couplingSpace p u v) :=
    couplingRightHom p u v
  have hc (a : A) (b : oppositeData B) : Commute (U a) (V b) :=
    coupled_commute p u v a (unop b)
  have hm (a : A) : ⟪Ω,U a Ω⟫_ℂ = ⟪ξ,π a ξ⟫_ℂ := by
    have he := coupling_coefficient p u v a 1
    rw [op_one,map_one,ContinuousLinearMap.one_apply,v.unital,h₁] at he
    exact he
  have hn (b : oppositeData B) : ⟪Ω,V b Ω⟫_ℂ = ⟪η,σ b η⟫_ℂ := by
    have he := coupling_coefficient p u v 1 (unop b)
    rw [map_one,ContinuousLinearMap.one_apply,u.unital,h₂] at he
    exact he
  obtain ⟨X,hX,eX,sX,nX,iX⟩ := marginal_extension π U ξ Ω hξ hm
    (fun b : B => V (op b)) (fun b a => hc a (op b)) (coupling_cyclic p u v)
  have hd : Dense (Submodule.span ℂ {z | ∃ b : oppositeData B, ∃ a : A, U a (V b Ω) = z} :
      Set (couplingSpace p u v)) := by
    apply (coupling_cyclic p u v).mono
    apply Submodule.span_mono
    rintro _ ⟨a,b,rfl⟩
    exact ⟨op b,a,DFunLike.congr_fun (hc a (op b)).eq Ω⟩
  obtain ⟨Y,hY,eY,sY,nY,iY⟩ := marginal_extension σ V η Ω hη hn U (fun a b => (hc a b).symm) hd
  let X' : NormalRealization π U ξ Ω := ⟨X,hX,eX,sX,nX,iX⟩
  let Y' : NormalRealization σ V η Ω := ⟨Y,hY,eY,sY,nY,iY⟩
  refine ⟨X',Y',normal_commute X' Y' hc,?_⟩
  intro a b
  rw [X'.local_eq,Y'.local_eq]
  exact coupling_coefficient p u v a b

end
end Entropy
