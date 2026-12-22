import Entropy.Matrix.MirrorNonvanishing
import Entropy.Matrix.PullbackExhaustion

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {G H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (M : VonNeumannAlgebra H) (ξ : H) (D : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
  (W : G → VonNeumannAlgebra K)

structure LocalTest where
  support : Finset G
  elem : (stateCentralizer M ξ).toStarSubalgebra
  local_mem : (θ elem).val ∈ sitesJoin W support

abbrev centralElement (a : (stateCentralizer M ξ).toStarSubalgebra) : M.toStarSubalgebra :=
  ⟨a.val,((stateCentralizer_iff M ξ _).mp a.property).1⟩

abbrev testLeft (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (i : LocalTest M ξ D η θ W) := π (centralElement M ξ i.elem)

abbrev testRight (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)
    (i : LocalTest M ξ D η θ W) := ρ (θ i.elem)

theorem test_commutes (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (a : (stateCentralizer M ξ).toStarSubalgebra) {A : Set G} (ha : (θ a).val ∈ sitesJoin W A)
    (j : LocalTest M ξ D η θ W) (hd : Disjoint (↑j.support : Set G) A) :
    Commute a j.elem ∧ Commute (star a) j.elem := by
  have h : ∀ b : (stateCentralizer M ξ).toStarSubalgebra, (θ b).val ∈ sitesJoin W A →
      Commute b j.elem := by
    intro b hb
    apply θ.injective
    rw [map_mul,map_mul]
    exact Subtype.ext (mem_commutant_iff.mp (sitesJoin_commute W hs hd j.local_mem) _ hb)
  refine ⟨h a ha,h _ ?_⟩
  rw [map_star]
  exact (sitesJoin W A).toStarSubalgebra.star_mem' ha

variable (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
  (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)

theorem test_away (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (hc : ∀ x y, Commute (π x) (ρ y))
    (hm : ∀ x y, ρ (x*y) = ρ y * ρ x) (ht : ∀ x, ρ (star x) = star (ρ x))
    (a : (stateCentralizer M ξ).toStarSubalgebra) {A : Set G} (ha : (θ a).val ∈ sitesJoin W A) :
    awayFrom (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support A
      (π (centralElement M ξ a) * ρ (θ (star a))) := by
  intro j hd
  obtain ⟨h,k⟩ := test_commutes M ξ D η θ W hs a ha j hd
  have hl (b : (stateCentralizer M ξ).toStarSubalgebra) (hb : Commute b j.elem) :
      Commute (π (centralElement M ξ b)) (testLeft M ξ D η θ W π j) :=
    Commute.map (show Commute (centralElement M ξ b) (centralElement M ξ j.elem) from
      Subtype.ext (congrArg (fun t : (stateCentralizer M ξ).toStarSubalgebra => t.val) hb.eq)) π
  have hr (b : (stateCentralizer M ξ).toStarSubalgebra) (hb : Commute b j.elem) :
      Commute (ρ (θ b)) (testRight M ξ D η θ W ρ j) := by
    have e := congrArg ρ (hb.map θ).eq
    rw [hm,hm] at e
    exact e.symm
  rw [star_mul,← map_star,← ht,← map_star,star_star]
  exact ⟨(hl a h).mul_left (hc _ _).symm,(hc _ _).mul_left (hr _ k),
    (hc _ _).symm.mul_left (hl _ k),(hr a h).mul_left (hc _ _)⟩

end
end Entropy
