import Entropy.Matrix.DomainOutput
import Entropy.Matrix.DomainPinched
namespace Entropy
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  {M : AlgebraData} (i : ι)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (τ : M →L[ℂ] ℂ)
  (y : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A I))
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

/-- The product is represented in the integrated trace. Its local generators are
the products of the centralizer matrix coefficients and the binary cylinders. -/
def domainProduct : Prop :=
  ∃ (ω : domainBase M →ₚ[ℂ] ℂ) (_ : ∀ x, ω x = domainIntegral τ x)
    (hi : ∀ g x, ω (domainShift i α g x) = ω x)
    (w : ∀ A B : D, Channel (fullMatrix (Config A I × Config B Bool)) (domainBase M))
    (hw : ∀ A B a b, w A B (single a b 1) =
      (domainY y).ch A (single a.1 b.1 1) * (domainZ i α).ch B (single a.2 b.2 1)),
    let π := ω.gnsStarAlgHom
    let N := generatedVN (domainLocals (domainFamily (domainY y) (domainZ i α) w hw) π)
    ∃ (β : G →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (s : FaithfulNormalState N),
      (∀ a : N.toStarSubalgebra, s.ρ a = ⟪cyclicVector ω,a.val (cyclicVector ω)⟫_ℂ) ∧
      (∀ a b, s.ρ (a*b) = s.ρ (b*a)) ∧ (∀ g a, s.ρ (β g a) = s.ρ a) ∧
      (∀ g (a : N.toStarSubalgebra), (β g a : N.toStarSubalgebra).val =
        (cyclicShift ω (domainShift i α) hi g).conjStarAlgEquiv a.val) ∧
      domainFailure (modularPair s.model) (concretePredual N) β ∧
      ∃ (S : TensorSystem G (infiniteMatrixAlgebra G (I × Bool)))
        (φ : Channel (infiniteMatrixAlgebra G (I × Bool)) (vnData N))
        (c : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I × Config A Bool)),
        Generating (concretePredual N) S β φ ∧
        ∀ A a b, (projectedRestriction S c φ A (single a b 1) : N.toStarSubalgebra).val =
          π (w A A (single a b 1))

theorem domain_build_product (hr : 1 < Fintype.card ι)
    (hp : ∀ a, 0 ≤ τ (star a * a)) (h₁ : τ 1 = 1)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (hi : ∀ g a, τ (α g a) = τ a)
    (ty : domainConfigCovariant α y)
    {L : D → Type} (r : ∀ A, Config A I → L A)
    (hrb : ∀ A, DomainBlock (fun a b => y.ch A (single a b 1)) (r A))
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (q : VectorPairing M K)
    (hq : ∀ a b, q.form a b = τ (a*b)) (hy : domainExhausts q y.ch)
    (hb₀ : matrixSiteEntropy q (y.ch ∅) = 0)
    (hb : f (fun A => matrixSiteEntropy q (y.ch A)) ≠ ⊥)
    (hbot : f (fun A => sInf (matrixTestValues q (y.ch A))) = ⊥) :
    domainProduct i α τ y := by
  let ω := domainState τ hp
  let δ := domainShift i α
  let z := domainZ i α
  let u := domainY y
  let d := fun A => orbitBlock δ (domainBits i α) A
  have hω : ω 1 = 1 := by
    have h := domain_integral_const τ 1
    rw [map_one,h₁] at h
    exact h
  have inv : ∀ g a, ω (δ g a) = ω a := domain_integral_shift τ i α hi
  choose w hw using fun A B => domain_joint_exists (u.ch A) (d B) (domain_orbit_central i α B)
  have hW (A B a b) : w A B (single a b 1) =
      u.ch A (single a.1 b.1 1) * z.ch B (single a.2 b.2 1) := hw A B a b
  have hu (A) : DomainBlock (fun a b => u.ch A (single a b 1)) (r A) := by
    constructor
    · intro a b
      rw [← channel_star,star_eq_conjTranspose,conjTranspose_single,star_one]
    · intro a b h
      change domainConst M (y.ch A (single a b 1)) = 0
      rw [(hrb A).van a b h,map_zero]
    intro a b c e ha hc
    change domainConst M (y.ch A (single a b 1)) * domainConst M (y.ch A (single c e 1)) = _
    rw [← map_mul,(hrb A).mul a b c e ha hc]
    split
    · rfl
    rw [map_zero]
  let t := fun A (x : Config A I × Config A Bool) => (r A x.1,x.2)
  have hblock (A) : DomainBlock (fun a b => w A A (single a b 1)) (t A) :=
    domain_product_block (u.ch A) (d A) _ (hw A A) (domain_orbit_central i α A) _ (hu A)
  let π := ω.gnsStarAlgHom
  let N := generatedVN (domainLocals (domainFamily u z w hW) π)
  obtain ⟨β,s,Y,Z,W,hs,tr,hβ,hact,hY,hZ,tY,tZ,hjoint,S,φ,c,hg,hc⟩ :=
    domain_realize ω δ u z w hW (domain_integral_trace τ ht) hω inv
      (domain_y_covariant i α y ty) (domain_z_covariant i α) t hblock
  refine ⟨ω,fun _ => rfl,inv,w,hW,β,s,hs,tr,hβ,hact,?_,S,φ,c,hg,?_⟩
  · refine domain_output i α τ q y π s hr h₁ hq hy hb₀ hb hbot β Y Z W ?_ tr hβ hY hZ tY tZ hjoint ?_
    · intro x a hx
      rw [hs,hx]
      exact domain_vector_eval ω a
    exact domain_exhausts (modularPair s.model) (concretePredual N) β S φ c (fun A => W A A)
      (modular_symmetry s.model) (modular_normal s.model _ s.model_normal) hg hc
  intro A a b
  rw [← hc,hjoint,hW,map_mul]
  change (Y.ch A _ : N.toStarSubalgebra).val * (Z.ch A _ : N.toStarSubalgebra).val = _
  rw [hY,hZ]
end
end Entropy
