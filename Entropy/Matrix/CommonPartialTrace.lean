import Entropy.Matrix.RestrictedOrbit
namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f) (h : A ≤ N.commutant)
  (ψ φ ω σ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
  (hp : ∀ X, ∀ y ∈ N, ψ (f X * y) = siteTrace I X * ω y)
  (hq : ∀ X, ∀ y ∈ N, φ (f X * y) = siteTrace I X * σ y)

include hf h hp hq in
theorem common_partial_trace (x : H →L[ℂ] H) (hx : x ∈ A ⊔ N) :
    ∃ y ∈ N, ∀ b ∈ N, ψ (star x * b) = ω (star y * b) ∧ φ (x * b) = σ (y * b) := by
  let P := fun a : H →L[ℂ] H =>
    ∃ y ∈ N, ∀ b ∈ N, ψ (star a * b) = ω (star y * b) ∧ φ (a * b) = σ (y * b)
  have h0 : P 0 := by
    exact ⟨0,N.zero_mem,fun b _ => by simp⟩
  have hadd : ∀ a b, P a → P b → P (a+b) := by
    rintro a b ⟨u,hu,eu⟩ ⟨w,hw,ew⟩
    refine ⟨u+w,N.toStarSubalgebra.add_mem hu hw,fun z hz => ?_⟩
    simp only [star_add,add_mul,map_add,(eu z hz).1,(eu z hz).2,(ew z hz).1,(ew z hz).2,and_self]
  change P x
  rw [← site_reconstruct f x]
  refine Finset.sum_induction _ P hadd h0 ?_
  intro i _
  refine Finset.sum_induction _ P hadd h0 ?_
  intro j _
  let u := siteEntry f i j x
  have hu : u ∈ N := entry_mem_conditioning f hf h i j x hx
  let X := single i j (1 : ℂ)
  have ht : siteTrace I (star X) = star (siteTrace I X) := by
    simp [siteTrace,X,Matrix.trace,Matrix.single_apply]
  refine ⟨siteTrace I X • u,N.toStarSubalgebra.smul_mem hu _,fun b hb => ?_⟩
  change ψ (star (f X * u) * b) = ω (star (siteTrace I X • u) * b) ∧
    φ (f X * u * b) = σ ((siteTrace I X • u) * b)
  have hm := N.toStarSubalgebra.star_mem' hu
  have he := mem_commutant_iff.mp (h (A.toStarSubalgebra.star_mem' (unit_mem_factor f hf i j))) _ hm
  have hx' : star u * f (star X) = f (star X) * star u := by
    rw [map_star]
    exact he
  rw [star_mul,← map_star,hx',mul_assoc,mul_assoc (f X),hp _ _ (N.mul_mem hm hb),
    hq _ _ (N.mul_mem hu hb),star_smul,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,ht]
  exact ⟨rfl,rfl⟩
end
end Entropy
