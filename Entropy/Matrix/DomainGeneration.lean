import Entropy.Matrix.DomainRange
import Entropy.Matrix.DomainGNS
import Entropy.Matrix.Retract
namespace Entropy
open Matrix Finset Filter
open scoped InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 120000
variable {G : Type} [Group G] [DecidableEq G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (ξ : H)
  {D : Finset G → Type} [∀ A, Fintype (D A)] [∀ A, DecidableEq (D A)] [∀ A, Nonempty (D A)]
  (u : ChannelFamily (vnData N) D) (α : G →* (vnData N ≃⋆ₐ[ℂ] vnData N))

theorem domain_generating {T : AlgebraData} (S : TensorSystem G T) (φ : Channel T (vnData N))
    (c : ∀ A, MatrixRetract (S.block A).toAlgebraData (D A))
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hu : ∀ A, u.ch A = projectedRestriction S c φ A)
    {R : Finset G → Type} (r : ∀ A, D A → R A)
    (h : ∀ A, DomainBlock (fun i j => u.ch A (single i j 1)) (r A))
    (hn : ⟪ξ,ξ⟫_ℂ = 1) (hs : ∀ a ∈ N, a ξ = 0 → a = 0)
    (ht : ∀ a ∈ N, ∀ b ∈ N, ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ)
    (hd : N ≤ generatedVN (domainLocals u N.toStarSubalgebra.subtype)) :
    Generating (concretePredual N) S α φ := by
  let τ : vnData N →ₗ[ℂ] ℂ := (vectorForm N ξ ξ).toLinearMap
  let π := N.toStarSubalgebra.subtype
  have tr (a b : N.toStarSubalgebra) : τ (a*b) = τ (b*a) := ht _ a.property _ b.property
  choose E hE using fun A => domain_block_expectation _ _ (h A) τ tr π ξ
    (fun _ => rfl) hn (u.ch A) (fun _ _ => rfl)
  have hfix (A) (a : vnData N) (X : Matrix (D A) (D A) ℂ) :
      τ (u.ch A X * u.ch A (E A a)) = τ (u.ch A X * a) := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp only [map_add,add_mul,hx,hy]
    | h_std_basis i j z =>
      have hz : single i j z = z • single i j (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,map_smul,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hE A a i j]
  let F := fun A => (c A).project.comp (E A)
  apply generating_of_separation (concretePredual N) S α φ he F
  intro a ha
  apply Subtype.ext
  apply hs _ a.property
  have ho : 1 ∈ domainLocals u π := ⟨∅,1,by rw [(u.ch ∅).unital,map_one]⟩
  apply domain_generated_orbit _ ho (domain_locals_mul u π r h) (domain_locals_star u π)
    ξ _ (hd a.property)
  rintro _ ⟨A,X,rfl⟩
  obtain ⟨w,hw⟩ := vn_normal N (star (π (u.ch A X)) ξ) ξ
  have hw' (y : vnData N) : τ (u.ch A X * y) = (concretePredual N).symm y w := by
    rw [← hw,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
    rfl
  change τ (u.ch A X * a) = 0
  rw [hw']
  apply ha
  change ∀ᶠ B in atTop, ∀ y : vnData N, (concretePredual N).symm
    (projectedRestriction S c φ B (E B y)) w = (concretePredual N).symm y w
  filter_upwards [eventually_ge_atTop A] with B hab
  intro y
  obtain ⟨Z,hz⟩ := domain_range_nested u hab X
  change u.ch B Z = u.ch A X at hz
  rw [← hu,← hw',← hw',← hz,hfix]
end
end Entropy
